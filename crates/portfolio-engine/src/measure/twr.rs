use chrono::NaiveDate;
use rust_decimal::prelude::{FromPrimitive, ToPrimitive};
use rust_decimal::{Decimal, MathematicalOps};
use rust_decimal_macros::dec;

use crate::arith;
use crate::model::*;

use super::{
    PeriodFlow, ReturnSample, RiskFreeRate, RiskSample, TwrComputation, DAYS_PER_YEAR,
    MIN_ANNUALIZATION_DAYS, MIN_RETURN_BASE,
};

/// One in every `N` observations falls in the tail at each VaR confidence level,
/// so a series shorter than `N` has no observation there and no historical
/// estimate to report.
const VAR_95_TAIL_DENOMINATOR: usize = 20;
const VAR_99_TAIL_DENOMINATOR: usize = 100;
/// The longest period a daily observation may cover: a weekend with a holiday
/// on each side, as at Easter on exchanges closed Good Friday and Easter
/// Monday. A longer one is a gap in the series, or a coarser series.
const MAX_DAILY_PERIOD_DAYS: i64 = 5;
/// The classic Sterling adjustment. Adding it to the drawdown is the only thing
/// that separates the Sterling ratio from Calmar.
const STERLING_DRAWDOWN_ADJUSTMENT: Decimal = dec!(0.10);

/// Each day's external flow as the value stage stamped it, with its
/// provenance: measure infers nothing from stored rows.
pub(super) fn period_flows(history: &[DailyValuation]) -> Vec<PeriodFlow> {
    history
        .iter()
        .skip(1)
        .map(|day| PeriodFlow {
            date: day.date,
            inflow: day.flow.inflow_base,
            outflow: day.flow.outflow_base,
            source: day.flow.source,
        })
        .collect()
}

pub(super) fn flow_quality_warnings(flows: &[PeriodFlow]) -> Vec<QualityNote> {
    let mut warnings = Vec::new();
    if flows
        .iter()
        .any(|f| f.source == FlowSource::NetContributionFallback)
    {
        warnings.push(QualityNote::NetContributionFlows);
    }
    if flows.iter().any(|f| f.source.is_degraded()) {
        warnings.push(QualityNote::DegradedFlowProvenance);
    }
    warnings
}

/// Money has come in by this close: a contribution, in either currency (a
/// conversion can round the base amount away).
pub(super) fn contributed(day: &DailyValuation) -> bool {
    day.net_contribution_base > Decimal::ZERO || day.net_contribution > Decimal::ZERO
}

/// The close a history measured from inception is funded on: the first one
/// with money contributed, or the close before the first money comes in
/// (a deposit, or any inflow such as a transfer from another account).
/// Income earned before it has no capital behind it, so both return methods
/// start here. `None` when no money ever comes in.
pub(super) fn funded_index(history: &[DailyValuation], flows: &[PeriodFlow]) -> Option<usize> {
    (0..history.len()).find(|&index| {
        let day = &history[index];
        contributed(day)
            || (index == 0 && day.flow.inflow_base > Decimal::ZERO)
            || flows
                .get(index)
                .is_some_and(|flow| flow.inflow > Decimal::ZERO)
    })
}

/// `from_inception`: the period starts when the scope does, so the chain
/// waits for money to come in; a later period starts already funded.
pub(super) fn time_weighted_returns(
    history: &[DailyValuation],
    flows: &[PeriodFlow],
    from_inception: bool,
) -> TwrComputation {
    let mut factor = Decimal::ONE;
    let mut samples = Vec::new();
    let mut warnings = Vec::new();
    let mut reasons = Vec::new();
    let mut chain_started = false;
    let mut chain_start = None;
    let mut warned_partial = false;
    // From inception the chain waits for money to come in; a later period
    // starts already funded.
    let funded_from = if from_inception {
        funded_index(history, flows)
    } else {
        Some(0)
    };

    let excluded = |factor: Decimal| ReturnSample {
        twr: Decimal::ZERO,
        cumulative: factor - Decimal::ONE,
        excluded: true,
    };

    for (index, (pair, flow)) in history.windows(2).zip(flows).enumerate() {
        let (prev, curr) = (&pair[0], &pair[1]);
        let prev_value = prev.total_value_base;
        let curr_value = curr.total_value_base;

        if flow.source.is_unavailable_for_returns() {
            reasons.push(QualityNote::TwrUnknownFlow { date: curr.date });
            samples.push((curr.date, excluded(factor)));
            continue;
        }
        if prev.value_status.is_unavailable_for_returns()
            || curr.value_status.is_unavailable_for_returns()
        {
            reasons.push(QualityNote::TwrCoverageUnavailable { date: curr.date });
            samples.push((curr.date, excluded(factor)));
            continue;
        }
        if !warned_partial && (prev.value_status.is_degraded() || curr.value_status.is_degraded()) {
            warnings.push(QualityNote::PartialUnpricedRows);
            warned_partial = true;
        }

        // A contiguous negative prefix before the chain starts is skipped;
        // afterwards any negative value is fatal.
        let leading_negative_prefix = !chain_started && prev_value.is_sign_negative();
        if (prev_value.is_sign_negative() || curr_value.is_sign_negative())
            && !leading_negative_prefix
        {
            reasons.push(QualityNote::TwrNegativeValue { date: curr.date });
            samples.push((curr.date, excluded(factor)));
            continue;
        }

        let denominator = prev_value + flow.inflow;
        let benign_low_base = denominator >= Decimal::ZERO && denominator < MIN_RETURN_BASE;
        if denominator < Decimal::ZERO && (chain_started || prev_value > Decimal::ZERO) {
            reasons.push(QualityNote::TwrNegativeDenominator { date: curr.date });
            samples.push((curr.date, excluded(factor)));
            continue;
        }
        // The chain starts once money has come in: closes funded only by
        // income before the first deposit are too small a base to compound
        // (a few dollars of dividends would multiply into thousands of percent).
        let funded = funded_from.is_some_and(|from| index >= from);
        if !chain_started && (prev_value <= Decimal::ZERO || benign_low_base || !funded) {
            samples.push((
                curr.date,
                ReturnSample {
                    twr: Decimal::ZERO,
                    cumulative: Decimal::ZERO,
                    excluded: true,
                },
            ));
            continue;
        }
        if !chain_started {
            chain_start = Some(prev.date);
        }
        chain_started = true;

        // A near-zero positive denominator is a dormant/dust day: pause
        // compounding without nulling the headline.
        let step = if benign_low_base {
            Some((Decimal::ZERO, factor))
        } else {
            arith::div(
                curr_value + flow.outflow - prev_value - flow.inflow,
                denominator,
            )
            .and_then(|twr| arith::mul(factor, Decimal::ONE + twr).map(|next| (twr, next)))
        };
        let Some((twr, next_factor)) = step else {
            reasons.push(QualityNote::TwrOutOfRange { date: curr.date });
            samples.push((curr.date, excluded(factor)));
            continue;
        };
        factor = next_factor;
        samples.push((
            curr.date,
            ReturnSample {
                twr,
                cumulative: factor - Decimal::ONE,
                excluded: benign_low_base,
            },
        ));
    }

    let cumulative = if !chain_started {
        reasons.push(QualityNote::TwrNoChain);
        None
    } else if !reasons.is_empty() {
        None
    } else {
        Some(factor - Decimal::ONE)
    };
    TwrComputation {
        start: chain_start,
        cumulative,
        samples,
        warnings,
        reasons,
    }
}

pub(super) fn annualize(
    start: NaiveDate,
    end: NaiveDate,
    value: Option<Decimal>,
) -> Option<Decimal> {
    annualize_from(MIN_ANNUALIZATION_DAYS, start, end, value)
}

/// `annualize` with the shortest span that counts as a year given.
pub(super) fn annualize_from(
    min_days: i64,
    start: NaiveDate,
    end: NaiveDate,
    value: Option<Decimal>,
) -> Option<Decimal> {
    if (end - start).num_days() < min_days {
        return None;
    }
    value.and_then(|v| annualized_return(start, end, v).map(|a| a.round_dp(STORED_PRECISION)))
}

/// `None` when the power overflows `Decimal` (a >100x move inside a short
/// window): the annualised figure is not representable, so it is not
/// applicable rather than a panic.
pub(super) fn annualized_return(
    start: NaiveDate,
    end: NaiveDate,
    total_return: Decimal,
) -> Option<Decimal> {
    if start > end {
        return Some(Decimal::ZERO);
    }
    if total_return <= dec!(-1) {
        return Some(dec!(-1));
    }
    let days = (end - start).num_days();
    if days <= 0 {
        return Some(total_return);
    }
    let years = Decimal::from(days) / DAYS_PER_YEAR;
    let base = Decimal::ONE + total_return;
    if base <= Decimal::ZERO {
        return Some(dec!(-1));
    }
    base.checked_powd(Decimal::ONE / years)
        .map(|p| p - Decimal::ONE)
}

/// Observations a year implied by the periods the samples actually cover:
/// 365.25 for a calendar-daily series, about 252 for trading days, correct
/// for gapped and weekly series too.
pub(super) fn periods_per_year(samples: &[RiskSample]) -> Option<Decimal> {
    let covered_days = samples
        .iter()
        .try_fold(0i64, |total, sample| total.checked_add(sample.period_days))?;
    if samples.is_empty() || covered_days <= 0 {
        return None;
    }
    arith::div(
        Decimal::from(samples.len()) * DAYS_PER_YEAR,
        Decimal::from(covered_days),
    )
}

/// The samples that have a log return, with it. A loss of 100% or more has
/// none, so it is left out.
fn usable_log_returns(samples: &[RiskSample]) -> (Vec<RiskSample>, Vec<Decimal>) {
    samples
        .iter()
        .filter_map(|sample| {
            let factor = Decimal::ONE + sample.simple_return;
            if factor <= Decimal::ZERO {
                return None;
            }
            let log_return = factor.to_f64().and_then(|f| Decimal::from_f64(f.ln()))?;
            Some((*sample, log_return))
        })
        .unzip()
}

/// Annualised standard deviation of log returns, scaled by the frequency of
/// the samples the variance is taken over.
pub(super) fn volatility(samples: &[RiskSample]) -> Option<Decimal> {
    if samples.len() < 2 {
        return None;
    }
    let (usable, log_returns) = usable_log_returns(samples);
    if log_returns.len() < 2 {
        return None;
    }
    let count = Decimal::from(log_returns.len());
    let mean = log_returns.iter().sum::<Decimal>() / count;
    let sum_squared: Decimal = log_returns
        .iter()
        .map(|r| {
            let diff = *r - mean;
            diff * diff
        })
        .sum();
    let variance = sum_squared / (count - Decimal::ONE);
    if variance.is_sign_negative() {
        return None;
    }
    let period = variance.sqrt().unwrap_or(Decimal::ZERO);
    let factor = periods_per_year(&usable)?.sqrt()?;
    Some((period * factor).round_dp(STORED_PRECISION))
}

/// A yearly rate in log terms, `ln(1 + rate)`: a period earns its share of
/// it by the calendar days it covers, as `periods_per_year` counts them.
/// `None` for a rate of -100% or less, which has no log return.
pub(super) fn yearly_log_rate(rate: Decimal) -> Option<Decimal> {
    let factor = Decimal::ONE + rate;
    if factor <= Decimal::ZERO {
        return None;
    }
    // `ln_1p` keeps a small rate's digits that `1 + rate` would round away.
    // Nearer -100%, the rate's own float loses the factor's digits instead,
    // so the factor, which Decimal holds exactly, takes the logarithm.
    let log = if rate > dec!(-0.5) {
        rate.to_f64()?.ln_1p()
    } else {
        factor.to_f64()?.ln()
    };
    Decimal::from_f64(log)
}

/// Annualised downside deviation of the same log returns `volatility` reads:
/// the root mean square of each return's shortfall below its period's share
/// of `log_rate` (a yearly rate from `yearly_log_rate`; zero without one),
/// averaged over every observation, scaled the same way. `None` without a
/// shortfall to measure. Unrounded: it is only a divisor, and rounding a
/// small one to zero would withhold a ratio that exists.
fn downside_deviation(samples: &[RiskSample], log_rate: Decimal) -> Option<Decimal> {
    let (usable, log_returns) = usable_log_returns(samples);
    if log_returns.len() < 2 {
        return None;
    }
    let sum_squared: Decimal = usable
        .iter()
        .zip(&log_returns)
        .map(|(sample, r)| *r - log_rate * Decimal::from(sample.period_days) / DAYS_PER_YEAR)
        .filter(|shortfall| shortfall.is_sign_negative())
        .map(|shortfall| shortfall * shortfall)
        .sum();
    let period = (sum_squared / Decimal::from(log_returns.len())).sqrt()?;
    if period.is_zero() {
        return None;
    }
    let factor = periods_per_year(&usable)?.sqrt()?;
    Some(period * factor)
}

/// The annualised return the ratios divide, or why there is none: a window
/// shorter than `min_days`, or a return missing over a longer one.
pub(super) fn ratio_return(
    annualized: Option<Decimal>,
    start: NaiveDate,
    end: NaiveDate,
    min_days: i64,
) -> Result<Decimal, RatioNote> {
    annualized.ok_or(if (end - start).num_days() < min_days {
        RatioNote::UnderAYear
    } else {
        RatioNote::IncompleteHistory
    })
}

/// `ratio_return` is the annualised return the caller reports for the same
/// window, or why it has none. Calmar, Sterling, Sharpe and Sortino divide it, so they
/// agree with it and are absent, with that reason, whenever it is. Sharpe and
/// Sortino divide the part of it above `risk_free`.
pub(super) fn risk_from_samples(
    samples: &[RiskSample],
    opening_date: Option<NaiveDate>,
    ratio_return: Result<Decimal, RatioNote>,
    risk_free: RiskFreeRate,
) -> Risk {
    let returns: Vec<Decimal> = samples.iter().map(|sample| sample.simple_return).collect();
    // VaR and the shape read beside it come only from a daily series long
    // enough to put an observation in the 95% tail: a longer return fattens
    // the tails and shifts the skew by its horizon alone, and fewer
    // observations leave the moments mostly noise.
    let daily_tail = samples.len() >= VAR_95_TAIL_DENOMINATOR && tail_gap(samples).is_none();
    let (tail_95, tail_99) = if daily_tail {
        let mut sorted_returns = returns.clone();
        sorted_returns.sort();
        (
            historical_var_cvar(&sorted_returns, VAR_95_TAIL_DENOMINATOR),
            historical_var_cvar(&sorted_returns, VAR_99_TAIL_DENOMINATOR),
        )
    } else {
        (None, None)
    };
    let mut risk = Risk {
        volatility: volatility(samples),
        var_95: tail_95.map(|(value_at_risk, _)| value_at_risk),
        var_99: tail_99.map(|(value_at_risk, _)| value_at_risk),
        cvar_95: tail_95.map(|(_, conditional)| conditional),
        cvar_99: tail_99.map(|(_, conditional)| conditional),
        var_method: (tail_95.is_some() || tail_99.is_some()).then_some(VarMethod::Historical),
        skewness: daily_tail.then(|| skewness(&returns)).flatten(),
        excess_kurtosis: daily_tail.then(|| excess_kurtosis(&returns)).flatten(),
        period_count: Some(samples.len()),
        risk_free_rate: match risk_free {
            RiskFreeRate::Zero => None,
            RiskFreeRate::Yearly(rate) | RiskFreeRate::OtherCurrency(rate) => Some(rate),
        },
        ..Risk::default()
    };
    if samples.is_empty() {
        return risk;
    }
    let mut cumulative = Decimal::ONE;
    let mut peak_value = Decimal::ONE;
    let mut peak_date = opening_date.unwrap_or(samples[0].date);
    let mut max_drawdown = Decimal::ZERO;
    let mut max_peak_date = peak_date;
    let mut trough_date = samples[0].date;
    let mut recovery_date = None;
    let mut in_max_drawdown = false;
    // Squared drawdowns weighted by the days spent in them, so a drawdown
    // counts for its time under water rather than the closes quoted in it.
    // Each close counts for its own day; the days before it with no close
    // carry the previous close's drawdown, as a price holds while a market is
    // shut. `None` once a term is too large to hold: the Ulcer index is then
    // declined, and the rest of the pass still runs.
    let mut weighted_squared_drawdown = Some(Decimal::ZERO);
    let mut covered_days: i64 = 0;
    let mut previous_drawdown = Decimal::ZERO;
    for sample in samples {
        // A path outside the kernel range has no drawdown to report.
        let Some(next) = arith::mul(cumulative, Decimal::ONE + sample.simple_return) else {
            return risk;
        };
        cumulative = next;
        if cumulative >= peak_value {
            peak_value = cumulative;
            peak_date = sample.date;
            if in_max_drawdown && recovery_date.is_none() {
                recovery_date = Some(sample.date);
            }
        }
        if peak_value > Decimal::ZERO {
            let drawdown = (cumulative - peak_value) / peak_value;
            let unquoted_days = (sample.period_days - 1).max(0);
            let term = arith::mul(previous_drawdown, previous_drawdown)
                .and_then(|carried| arith::mul(carried, Decimal::from(unquoted_days)))
                .zip(arith::mul(drawdown, drawdown))
                .and_then(|(carried, own)| carried.checked_add(own));
            weighted_squared_drawdown = weighted_squared_drawdown
                .zip(term)
                .and_then(|(sum, term)| sum.checked_add(term));
            covered_days = covered_days.saturating_add(1 + unquoted_days);
            previous_drawdown = drawdown;
            if drawdown < max_drawdown {
                max_drawdown = drawdown;
                max_peak_date = peak_date;
                trough_date = sample.date;
                recovery_date = None;
                in_max_drawdown = true;
            }
        }
    }
    let duration_end = recovery_date.unwrap_or(trough_date);
    let max_drawdown = max_drawdown.round_dp(STORED_PRECISION);
    risk.max_drawdown = Some(max_drawdown);
    risk.peak_date = Some(max_peak_date);
    risk.trough_date = Some(trough_date);
    risk.recovery_date = recovery_date;
    risk.drawdown_duration_days = Some((duration_end - max_peak_date).num_days());
    // Every sample contributes a drawdown term: `peak_value` starts at one and
    // only ever rises, so the guard above never skips one. On a calendar-daily
    // series every weight is one, and this is the plain root mean square.
    risk.ulcer_index = weighted_squared_drawdown
        .filter(|_| covered_days > 0)
        .and_then(|sum| arith::div(sum, Decimal::from(covered_days)))
        .and_then(|mean| mean.sqrt())
        .map(|value| value.round_dp(STORED_PRECISION));
    let annualized = match ratio_return {
        Ok(annualized) => annualized,
        Err(note) => {
            risk.calmar_unavailable_reason = Some(note);
            risk.sharpe_unavailable_reason = Some(note);
            risk.sortino_unavailable_reason = Some(note);
            risk.sterling_unavailable_reason = Some(note);
            return risk;
        }
    };
    let (calmar, sterling) = drawdown_ratios(annualized, max_drawdown);
    risk.calmar_ratio = calmar;
    risk.sterling_ratio = sterling;
    if max_drawdown.is_zero() {
        risk.calmar_unavailable_reason = Some(RatioNote::NoDrawdown);
    }
    // The series' own history comes first: a loss of 100% or more is in the
    // return but has no log return, so the deviations leave it out and cannot
    // divide that return.
    if usable_log_returns(samples).1.len() < samples.len() {
        risk.sharpe_unavailable_reason = Some(RatioNote::TotalLoss);
        risk.sortino_unavailable_reason = Some(RatioNote::TotalLoss);
        return risk;
    }
    // Neither deviation can be taken from a single return.
    if samples.len() < 2 {
        risk.sharpe_unavailable_reason = Some(RatioNote::IncompleteHistory);
        risk.sortino_unavailable_reason = Some(RatioNote::IncompleteHistory);
        return risk;
    }
    // Sharpe and Sortino measure the return above the risk-free rate: 0%
    // without one. A rate set for another currency says nothing about what
    // cash in this series' currency earns.
    let rate = match risk_free {
        RiskFreeRate::Zero => Decimal::ZERO,
        RiskFreeRate::Yearly(rate) => rate,
        RiskFreeRate::OtherCurrency(_) => {
            risk.sharpe_unavailable_reason = Some(RatioNote::OtherCurrency);
            risk.sortino_unavailable_reason = Some(RatioNote::OtherCurrency);
            return risk;
        }
    };
    // Nor has a rate of -100% or less a log return, which Sortino's target is
    // taken from.
    let Some(log_rate) = yearly_log_rate(rate) else {
        risk.sharpe_unavailable_reason = Some(RatioNote::TotalLoss);
        risk.sortino_unavailable_reason = Some(RatioNote::TotalLoss);
        return risk;
    };
    let excess = annualized - rate;
    // Sharpe divides the volatility shown, so it is the slope of the line
    // from the rate through the series on the risk and return map. Returns
    // less each period's share of a fixed rate vary as much when the periods
    // are equal, as calendar-daily ones are; a trading-day series' weekends
    // would move that volatility a little.
    risk.sharpe_ratio = return_over(excess, risk.volatility);
    if risk
        .volatility
        .is_none_or(|volatility| volatility.is_zero())
    {
        risk.sharpe_unavailable_reason = Some(RatioNote::NoVolatility);
    }
    let downside = downside_deviation(samples, log_rate);
    risk.sortino_ratio = return_over(excess, downside);
    if downside.is_none() {
        risk.sortino_unavailable_reason = Some(if rate.is_zero() {
            RatioNote::NoLosses
        } else {
            RatioNote::NoneBelowRiskFree
        });
    }
    risk
}

/// Annualised return over an annualised deviation; undefined without one.
fn return_over(annualized_return: Decimal, deviation: Option<Decimal>) -> Option<Decimal> {
    deviation
        .filter(|deviation| !deviation.is_zero())
        .and_then(|deviation| arith::div(annualized_return, deviation))
        .map(|value| value.round_dp(STORED_PRECISION))
}

/// The first observation covering more than [`MAX_DAILY_PERIOD_DAYS`], in a
/// series long enough to report VaR at all. Historical VaR and CVaR are read
/// on daily returns only, so every figure reported carries the same one-day
/// horizon. A longer return reaches the tail more often than a day's would,
/// so with one in the series they are withheld rather than overstated; an
/// evenly spaced weekly series has none to report either. Skewness and excess
/// kurtosis are withheld with them.
pub(super) fn tail_gap(samples: &[RiskSample]) -> Option<NaiveDate> {
    if samples.len() < VAR_95_TAIL_DENOMINATOR {
        return None;
    }
    samples
        .iter()
        .find(|sample| sample.period_days > MAX_DAILY_PERIOD_DAYS)
        .map(|sample| sample.date)
}

/// Historical VaR and the conditional loss beyond it, read off the sorted
/// return series. `tail_denominator` is the reciprocal of the tail
/// probability - 20 for 95%, 100 for 99%.
///
/// A series shorter than that denominator has no observation in the tail at
/// all, so there is nothing to measure and the answer is `None` rather than
/// the worst return dressed up as a quantile.
///
/// The tail holds `count / tail_denominator` observations, rarely a whole
/// number. VaR is the observation the tail ends in; CVaR counts that boundary
/// observation only for the share of it inside the tail.
fn historical_var_cvar(
    sorted_returns: &[Decimal],
    tail_denominator: usize,
) -> Option<(Decimal, Decimal)> {
    let count = sorted_returns.len();
    if count < tail_denominator {
        return None;
    }
    let whole = count / tail_denominator;
    let tail_weight = Decimal::from(count) / Decimal::from(tail_denominator);
    let boundary_share = tail_weight - Decimal::from(whole);
    let value_at_risk = sorted_returns[count.div_ceil(tail_denominator) - 1];
    let tail_sum = sorted_returns[..whole].iter().sum::<Decimal>() + boundary_share * value_at_risk;
    let conditional = arith::div(tail_sum, tail_weight)?;
    Some((
        value_at_risk.round_dp(STORED_PRECISION),
        conditional.round_dp(STORED_PRECISION),
    ))
}

/// Calmar and Sterling, both annualised return over drawdown depth. Calmar is
/// undefined without a drawdown to divide by; Sterling stays defined because
/// its adjustment keeps the denominator away from zero.
fn drawdown_ratios(
    annualized_return: Decimal,
    max_drawdown: Decimal,
) -> (Option<Decimal>, Option<Decimal>) {
    let depth = max_drawdown.abs();
    let calmar = (!depth.is_zero())
        .then(|| arith::div(annualized_return, depth))
        .flatten()
        .map(|value| value.round_dp(STORED_PRECISION));
    let sterling = arith::div(annualized_return, depth + STERLING_DRAWDOWN_ADJUSTMENT)
        .map(|value| value.round_dp(STORED_PRECISION));
    (calmar, sterling)
}

/// Sample standard deviation of the raw returns, on an n-1 divisor. `None` for
/// a flat series, where the standardised moments below have nothing to divide
/// by, and for one whose deviations are too wide to square.
fn sample_standard_deviation(returns: &[Decimal], mean: Decimal) -> Option<Decimal> {
    if returns.len() < 2 {
        return None;
    }
    let sum_squared_diff = returns.iter().try_fold(Decimal::ZERO, |sum, value| {
        let diff = *value - mean;
        arith::mul(diff, diff).map(|square| sum + square)
    })?;
    let variance = sum_squared_diff / (Decimal::from(returns.len()) - Decimal::ONE);
    if variance.is_sign_negative() {
        return None;
    }
    let deviation = variance.sqrt()?;
    (!deviation.is_zero()).then_some(deviation)
}

/// Sum of the standardised deviations raised to `power`. Checked throughout:
/// a near-flat series with one outlier produces a large standardised value,
/// and the fourth power of one can leave the range a `Decimal` holds.
fn standardized_moment_sum(
    returns: &[Decimal],
    mean: Decimal,
    deviation: Decimal,
    power: u32,
) -> Option<Decimal> {
    returns.iter().try_fold(Decimal::ZERO, |acc, value| {
        let standardized = (*value - mean).checked_div(deviation)?;
        let mut term = Decimal::ONE;
        for _ in 0..power {
            term = term.checked_mul(standardized)?;
        }
        acc.checked_add(term)
    })
}

/// Sample skewness, adjusted Fisher-Pearson - the estimator Excel `SKEW`
/// reports, chosen to match the n-1 divisor volatility uses.
pub(super) fn skewness(returns: &[Decimal]) -> Option<Decimal> {
    if returns.len() < 3 {
        return None;
    }
    let count = Decimal::from(returns.len());
    let mean = returns.iter().sum::<Decimal>() / count;
    let deviation = sample_standard_deviation(returns, mean)?;
    let cubed = standardized_moment_sum(returns, mean, deviation, 3)?;
    let factor = count / ((count - Decimal::ONE) * (count - dec!(2)));
    Some((factor * cubed).round_dp(STORED_PRECISION))
}

/// Sample excess kurtosis, matching Excel `KURT`. Already net of the 3.0 a
/// normal distribution carries, so zero means normal-tailed and positive
/// means a normal tail assumption is optimistic.
pub(super) fn excess_kurtosis(returns: &[Decimal]) -> Option<Decimal> {
    if returns.len() < 4 {
        return None;
    }
    let count = Decimal::from(returns.len());
    let mean = returns.iter().sum::<Decimal>() / count;
    let deviation = sample_standard_deviation(returns, mean)?;
    let quartic = standardized_moment_sum(returns, mean, deviation, 4)?;
    let scale = (count * (count + Decimal::ONE))
        / ((count - Decimal::ONE) * (count - dec!(2)) * (count - dec!(3)));
    let normal_correction = (dec!(3) * (count - Decimal::ONE) * (count - Decimal::ONE))
        / ((count - dec!(2)) * (count - dec!(3)));
    Some((scale * quartic - normal_correction).round_dp(STORED_PRECISION))
}
