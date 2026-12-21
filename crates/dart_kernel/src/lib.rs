//! DART-PSM v1.2 (Direction- and TBTT-Aware Risk-adaptive Tail-time PSM)
//! Pure scalar, `no_std`, zero-dependency MAC decision kernel.
//!
//! Designed strictly for **Google Anneal MIR Profile v1 ("Scalar Profile")**:
//! - Pure primitive scalars (`u64`, `u8`, `bool`) only — zero `enum`s, zero `struct`s,
//!   zero tuples, zero references (`&T`/`&mut T`), zero slices, zero loops,
//!   zero `f32`/`f64`, and zero `TerminatorKind::Call` helper invocations
//!   (all internal expressions expand via `macro_rules!`).
//! - Enables **whole-crate Profile v1 formal verification** (`scope: crate`, `[OK] VERIFIED`)
//!   with zero unverified bodies under Anneal's Lean 4 MIR semantics.
//!
//! v1.2 Refinements (motivated by Stage 4 Ablation diagnostics):
//! 1. Shifted baseline `base = mu_s + shift * sigma_s` (`OneSigma` default) to prevent
//!    sleeping at the 50% median RTT and avoid second-Beacon wrap-around spikes.
//! 2. Bi-beacon floored TBTT risk weight:
//!    `w_tbtt = w_min + (1 - w_min) * (T_rem_proj / BI)` with `w_min = 0.25` (`W_MIN_Q16 = 16384`),
//!    and exact geometric-mean constant `W_GEOM_Q16 = 38271` (`exp(E[ln(W)]) = 0.583972`)
//!    for Jensen-unbiased Ablation 2 comparison and exact 2-step TBTT phase alignment.
//! 3. Recalibrated MIAD feedback (`gamma_up = 1.20 = 6/5`, `delta_down = 20/1024`)
//!    so `beta` converges unsaturated in normal traffic and scales up under high jitter.

#![cfg_attr(not(test), no_std)]

/// Default IEEE 802.11 Beacon Interval: 100 TU = 102.4 ms (in microseconds).
pub const BI_US_DEFAULT: u64 = 102_400;
/// Minimum supported Beacon Interval guard: 1 ms.
pub const BI_US_MIN: u64 = 1_000;
/// Maximum supported Beacon Interval guard: 1000 TU = 1024 ms.
pub const BI_US_MAX: u64 = 1_024_000;

/// Q16 fixed-point unit (1.0 = 65536).
pub const Q16_ONE: u64 = 65_536;
/// floor(ln(2) * 2^16) = 45426 (error < 1.5e-6).
pub const LN2_Q16: u64 = 45_426;
/// Upper clamp for `ln_q16_approx`: (1 << 32) - 1, covering v in [1.0, 65536.0).
pub const LN_X_MAX_Q16: u64 = 0xFFFF_FFFF;

/// Q10 fixed-point unit (1.0 = 1024).
pub const Q10_ONE: u64 = 1_024;
/// Continuation probability in UL_WAIT phase: 0.85 * 1024 = 870.
pub const P_UL_Q10: u64 = 870;
/// Continuation probability in DL_BURST phase: 0.55 * 1024 = 563.
pub const P_DL_Q10: u64 = 563;

/// Bi-beacon TBTT risk weight parameters in Q16: w_tbtt in [0.25, 1.00].
pub const W_MIN_Q16: u64 = 16_384; // 0.25 * 65536
pub const W_SPAN_Q16: u64 = 49_152; // (1.0 - 0.25) * 65536
/// Exact geometric mean of Uniform(0.25, 1.0): exp(E[ln(W)]) = 0.583972 -> 38271 in Q16.
pub const W_GEOM_Q16: u64 = 38_271;

/// Dispersion (RTTVAR / IATVAR) safety bounds in microseconds.
pub const SIGMA_MIN_US: u64 = 2_000;
pub const SIGMA_MAX_US: u64 = 40_000;

/// MIAD safety weight bounds in Q10 (0.25 .. 4.00).
pub const BETA_MIN_Q10_DEFAULT: u64 = 256;
pub const BETA_MAX_Q10_DEFAULT: u64 = 4_096;
/// Hard upper bound on beta_q10 for MIAD arithmetic safety.
pub const BETA_HARD_MAX_Q10: u64 = 100_000;

/// Upper clamp on trade-off knob kappa in microseconds (1000 ms).
pub const KAPPA_MAX_US: u64 = 1_000_000;

/// MIAD v1.2 update constants: gamma_up = 1.20 (6/5), delta_down = 0.02 (~20/1024).
/// Equilibrium False-Sleep target at beta=1.0: q_eq = 0.02 / (0.02 + 0.20) = 9.1%.
pub const MIAD_UP_NUM: u64 = 6;
pub const MIAD_UP_DEN: u64 = 5;
pub const MIAD_DOWN_STEP_Q10: u64 = 20;

/// Scalar MAC power/traffic state tags (Anneal Profile v1 `u8` representation).
pub const STATE_DOZE: u8 = 0;
pub const STATE_BEACON_POLL: u8 = 1;
pub const STATE_CAM_UL_WAIT: u8 = 2;
pub const STATE_CAM_DL_BURST: u8 = 3;

/// Scalar uplink decision action tags (Anneal Profile v1 `u8` representation).
/// - `ACTION_STAY_DOZE_PM1`: transmit with PM=1 and immediately return to DOZE (post-DL Pure ACK).
/// - `ACTION_ENTER_CAM_UL_WAIT`: transmit with PM=0 and enter/refresh CAM_UL_WAIT (new UL incl. DNS/SYN).
/// - `ACTION_KEEP_CAM_STATE`: transmit with PM=0 without resetting CAM Tail Timer (in-CAM Pure ACK).
pub const ACTION_STAY_DOZE_PM1: u8 = 0;
pub const ACTION_ENTER_CAM_UL_WAIT: u8 = 1;
pub const ACTION_KEEP_CAM_STATE: u8 = 2;

macro_rules! min_u64 {
    ($a:expr, $b:expr) => {{
        let a_val: u64 = $a;
        let b_val: u64 = $b;
        if a_val < b_val { a_val } else { b_val }
    }};
}

macro_rules! max_u64 {
    ($a:expr, $b:expr) => {{
        let a_val: u64 = $a;
        let b_val: u64 = $b;
        if a_val > b_val { a_val } else { b_val }
    }};
}

macro_rules! clamp_u64 {
    ($v:expr, $lo:expr, $hi:expr) => {{
        let v_val: u64 = $v;
        let lo_val: u64 = $lo;
        let hi_val: u64 = $hi;
        if v_val < lo_val {
            lo_val
        } else if v_val > hi_val {
            hi_val
        } else {
            v_val
        }
    }};
}

macro_rules! t_rem_proj_expr {
    ($t_now:expr, $ref_off:expr, $bi:expr) => {{
        let t_now_v: u64 = $t_now;
        let ref_off_v: u64 = $ref_off;
        let bi_v: u64 = $bi;
        if bi_v == 0 {
            0u64
        } else {
            let rem = bi_v - (t_now_v % bi_v);
            let off_mod = ref_off_v % bi_v;
            if rem > off_mod {
                rem - off_mod
            } else {
                bi_v - (off_mod - rem)
            }
        }
    }};
}

macro_rules! w_tbtt_q16_expr {
    ($t_rem_proj:expr, $bi:expr) => {{
        let bi_c = clamp_u64!($bi, BI_US_MIN, BI_US_MAX);
        let rem_c = clamp_u64!($t_rem_proj, 1, bi_c);
        // Max product: 49_152 * 1_024_000 = 5.03e10 << u64::MAX.
        W_MIN_Q16 + (W_SPAN_Q16 * rem_c) / bi_c
    }};
}

macro_rules! ln_q16_expr {
    ($x_q16:expr) => {{
        let x_val: u64 = $x_q16;
        if x_val <= Q16_ONE {
            0u64
        } else {
            let mut m = min_u64!(x_val, LN_X_MAX_Q16);
            let mut k: u64 = 0;

            if m >= (1u64 << 24) {
                m >>= 8;
                k += 8;
            }
            if m >= (1u64 << 20) {
                m >>= 4;
                k += 4;
            }
            if m >= (1u64 << 18) {
                m >>= 2;
                k += 2;
            }
            if m >= (1u64 << 17) {
                m >>= 1;
                k += 1;
            }

            // Guaranteed: Q16_ONE (65536) <= m <= 131071, so f in [0, 65535].
            let f = m - Q16_ONE;
            let q = Q16_ONE;
            let num = 3u64 * f * (2u64 * q + f) * q;
            let den = 6u64 * q * q + 6u64 * q * f + f * f;
            let frac_ln_q16 = num / den;

            k * LN2_Q16 + frac_ln_q16
        }
    }};
}

macro_rules! tail_time_with_weight_expr {
    (
        $is_ul_wait:expr,
        $is_one_sigma:expr,
        $mu_us:expr,
        $sigma_us:expr,
        $beta_q10:expr,
        $kappa_us:expr,
        $w_q16:expr,
        $t_min_us:expr,
        $t_max_us:expr
    ) => {{
        let lo_us = min_u64!($t_min_us, $t_max_us);
        let hi_us = max_u64!($t_min_us, $t_max_us);

        let sigma_c = clamp_u64!($sigma_us, SIGMA_MIN_US, SIGMA_MAX_US);
        let beta_c = clamp_u64!($beta_q10, BETA_MIN_Q10_DEFAULT, BETA_MAX_Q10_DEFAULT);
        let kappa_c = min_u64!($kappa_us, KAPPA_MAX_US);
        let w_c = clamp_u64!($w_q16, W_MIN_Q16, Q16_ONE);
        let p_q10: u64 = if $is_ul_wait { P_UL_Q10 } else { P_DL_Q10 };
        let base_shift_us: u64 = if $is_one_sigma { sigma_c } else { sigma_c >> 1 };

        // beta_c (Q10) * p_q10 (Q10) >> 4 -> bp_q16 in Q16 (max 222_720).
        let bp_q16 = (beta_c * p_q10) >> 4;
        // bp_q16 * w_c <= 222_720 * 65_536 = 1.46e10 << u64::MAX -> bpw_q16 in Q16 (max 222_720).
        let bpw_q16 = (bp_q16 * w_c) >> 16;
        // Max numerator: 222_720 * 1_000_000 = 2.23e11 << u64::MAX (80M x headroom).
        let num = bpw_q16 * kappa_c;
        // Min denominator: SIGMA_MIN_US = 2_000 > 0.
        let arg_q16 = num / sigma_c;

        let ln_q16 = ln_q16_expr!(arg_q16);
        // Max m_star_us: (40_000 * 726_816) >> 16 = 443_613 us.
        let m_star_us = (sigma_c * ln_q16) >> 16;
        let total_margin_us = base_shift_us + m_star_us; // max <= 483_613 us

        // Overflow-safe addition and clamping into [lo_us, hi_us].
        let mu_v: u64 = $mu_us;
        if mu_v >= hi_us || (hi_us - mu_v) <= total_margin_us {
            hi_us
        } else {
            let total = mu_v + total_margin_us;
            if total < lo_us { lo_us } else { total }
        }
    }};
}

/// Computes the projected remaining time until the next TBTT evaluated at
/// the candidate baseline finish instant `(t_now_us + ref_offset_us)`, wrapped into `(0, bi_us]`.
///
/// Uses overflow-free modular differencing so it never overflows even when
/// `t_now_us == u64::MAX` and `ref_offset_us == u64::MAX`.
/// Returns `0` defensively if `bi_us == 0`.
pub fn compute_t_rem_proj(t_now_us: u64, ref_offset_us: u64, bi_us: u64) -> u64 {
    t_rem_proj_expr!(t_now_us, ref_offset_us, bi_us)
}

/// Computes the bi-beacon floored TBTT risk weight in Q16:
/// `w_tbtt_q16 = W_MIN_Q16 + (W_SPAN_Q16 * t_rem_proj_us) / bi_c`, strictly in `[16384, 65536]`.
pub fn compute_w_tbtt_q16(t_rem_proj_us: u64, bi_us: u64) -> u64 {
    w_tbtt_q16_expr!(t_rem_proj_us, bi_us)
}

/// Loop-free, pure-scalar Q16 fixed-point approximation of `max(0, ln(x_q16 / 2^16)) * 2^16`.
///
/// Globally UB-free over all `u64`, strictly monotonic non-decreasing, bounded by `<= 16 * LN2_Q16`.
pub fn ln_q16_approx(x_q16: u64) -> u64 {
    ln_q16_expr!(x_q16)
}

/// Core v1.2 fixed-point Tail Time formula accepting an explicit risk weight `w_q16` (in Q16).
///
/// - `is_ul_wait`: `true` for `CAM_UL_WAIT` (`p = P_UL_Q10`), `false` for `CAM_DL_BURST` (`p = P_DL_Q10`).
/// - `is_one_sigma`: `true` for `base = mu + sigma`, `false` for `base = mu + 0.5 * sigma`.
///
/// Used both by `compute_tail_time_us` (with dynamic `w_tbtt_q16`) and by
/// Ablation 2 (`DART w/o TBTT-Risk`) with Jensen-unbiased geometric mean `W_GEOM_Q16 = 38271`.
pub fn compute_tail_time_with_weight_us(
    is_ul_wait: bool,
    is_one_sigma: bool,
    mu_us: u64,
    sigma_us: u64,
    beta_q10: u64,
    kappa_us: u64,
    w_q16: u64,
    t_min_us: u64,
    t_max_us: u64,
) -> u64 {
    tail_time_with_weight_expr!(
        is_ul_wait,
        is_one_sigma,
        mu_us,
        sigma_us,
        beta_q10,
        kappa_us,
        w_q16,
        t_min_us,
        t_max_us
    )
}

/// Computes the DART-PSM v1.2 risk-adaptive dynamic Tail Time (in microseconds),
/// strictly bounded within `[min(t_min_us, t_max_us), max(t_min_us, t_max_us)]`.
///
/// Uses exact two-step TBTT phase alignment (loop-free, Profile v1 pure scalar):
/// 1. Compute nominal candidate sleep instant `t_nom` under geometric-mean weight `W_GEOM_Q16`.
/// 2. Evaluate projected remaining time `T_rem_proj` AT `t_now + t_nom` (zero phase lag),
///    map to `w_tbtt_q16`, and compute the final risk-modulated Tail Time.
pub fn compute_tail_time_us(
    is_ul_wait: bool,
    is_one_sigma: bool,
    t_now_us: u64,
    mu_us: u64,
    sigma_us: u64,
    beta_q10: u64,
    kappa_us: u64,
    bi_us: u64,
    t_min_us: u64,
    t_max_us: u64,
) -> u64 {
    let bi_c = clamp_u64!(bi_us, BI_US_MIN, BI_US_MAX);
    let sigma_c = clamp_u64!(sigma_us, SIGMA_MIN_US, SIGMA_MAX_US);

    // Step 1: Nominal sleep instant under Jensen-unbiased geometric mean weight W_GEOM_Q16
    let t_nom_us = tail_time_with_weight_expr!(
        is_ul_wait,
        is_one_sigma,
        mu_us,
        sigma_c,
        beta_q10,
        kappa_us,
        W_GEOM_Q16,
        t_min_us,
        t_max_us
    );

    // Step 2: Evaluate exact remaining time to next TBTT AT the actual candidate sleep instant
    let t_rem_proj = t_rem_proj_expr!(t_now_us, t_nom_us, bi_c);
    let w_tbtt_q16 = w_tbtt_q16_expr!(t_rem_proj, bi_c);

    tail_time_with_weight_expr!(
        is_ul_wait,
        is_one_sigma,
        mu_us,
        sigma_c,
        beta_q10,
        kappa_us,
        w_tbtt_q16,
        t_min_us,
        t_max_us
    )
}

/// Updates the online MIAD safety weight `beta_q10` upon receiving the first Beacon
/// after an early CAM->DOZE sleep transition (v1.2: gamma_up = 1.20 = 6/5, delta_down = 20/1024).
pub fn update_beta_miad(
    beta_q10: u64,
    tim_set: bool,
    beta_min_q10: u64,
    beta_max_q10: u64,
) -> u64 {
    let lo = min_u64!(beta_min_q10, BETA_HARD_MAX_Q10);
    let hi_raw = min_u64!(beta_max_q10, BETA_HARD_MAX_Q10);
    let hi = max_u64!(lo, hi_raw);
    let b = clamp_u64!(beta_q10, lo, hi);

    if tim_set {
        let grown = (b * MIAD_UP_NUM) / MIAD_UP_DEN;
        let inc = if grown > b {
            grown
        } else if b < hi {
            b + 1
        } else {
            hi
        };
        min_u64!(inc, hi)
    } else {
        let dec = if b > MIAD_DOWN_STEP_Q10 {
            b - MIAD_DOWN_STEP_Q10
        } else {
            0
        };
        max_u64!(dec, lo)
    }
}

/// Decides the MAC power/phase action upon local uplink frame arrival (Revised Event 2).
///
/// Accepts `state_tag` (`STATE_DOZE..STATE_CAM_DL_BURST`) and returns one of
/// `ACTION_STAY_DOZE_PM1`, `ACTION_ENTER_CAM_UL_WAIT`, or `ACTION_KEEP_CAM_STATE`.
pub fn next_phase_on_ul(
    state_tag: u8,
    pkt_len_bytes: u64,
    t_now_us: u64,
    has_last_dl: bool,
    t_last_dl_us: u64,
    l_th_bytes: u64,
    w_ack_us: u64,
) -> u8 {
    let is_post_dl_ack = (pkt_len_bytes <= l_th_bytes)
        && has_last_dl
        && (t_now_us >= t_last_dl_us)
        && ((t_now_us - t_last_dl_us) <= w_ack_us);

    if state_tag == STATE_DOZE || state_tag == STATE_BEACON_POLL {
        if is_post_dl_ack {
            ACTION_STAY_DOZE_PM1
        } else {
            ACTION_ENTER_CAM_UL_WAIT
        }
    } else if pkt_len_bytes > l_th_bytes {
        ACTION_ENTER_CAM_UL_WAIT
    } else {
        ACTION_KEEP_CAM_STATE
    }
}

/// Break-even sleep guard: returns `true` if remaining time to the next TBTT
/// at timer expiration `t_exp_us` is at or below the hardware break-even threshold `t_be_us`.
pub fn should_defer_sleep_to_beacon(t_exp_us: u64, bi_us: u64, t_be_us: u64) -> bool {
    if bi_us == 0 {
        return false;
    }
    let t_rem = bi_us - (t_exp_us % bi_us);
    t_rem <= t_be_us
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tail_time_v12_f64_reference(
        is_ul_wait: bool,
        is_one_sigma: bool,
        t_now_us: u64,
        mu_us: u64,
        sigma_us: u64,
        beta_q10: u64,
        kappa_us: u64,
        bi_us: u64,
        t_min_us: u64,
        t_max_us: u64,
    ) -> f64 {
        let bi_u = bi_us.clamp(BI_US_MIN, BI_US_MAX);
        let sigma_u = sigma_us.clamp(SIGMA_MIN_US, SIGMA_MAX_US);
        let base_shift_u = if is_one_sigma { sigma_u } else { sigma_u >> 1 };
        let sigma_c = sigma_u as f64;
        let beta = beta_q10.clamp(BETA_MIN_Q10_DEFAULT, BETA_MAX_Q10_DEFAULT) as f64 / 1024.0;
        let kappa = kappa_us.min(KAPPA_MAX_US) as f64;
        let p = if is_ul_wait {
            P_UL_Q10 as f64 / 1024.0
        } else {
            P_DL_Q10 as f64 / 1024.0
        };
        let w_geom = W_GEOM_Q16 as f64 / 65536.0;
        let arg_nom = (beta * kappa * p * w_geom) / sigma_c;
        let m_nom = if arg_nom > 1.0 { sigma_c * arg_nom.ln() } else { 0.0 };
        let t_nom_u = ((mu_us as f64) + (base_shift_u as f64) + m_nom)
            .clamp(t_min_us as f64, t_max_us as f64)
            .round() as u64;

        let t_rem_proj = compute_t_rem_proj(t_now_us, t_nom_u, bi_u) as f64;
        let w_tbtt = 0.25 + 0.75 * (t_rem_proj / (bi_u as f64));
        let arg = (beta * kappa * p * w_tbtt) / sigma_c;
        let m_star = if arg > 1.0 { sigma_c * arg.ln() } else { 0.0 };
        ((mu_us as f64) + (base_shift_u as f64) + m_star).clamp(t_min_us as f64, t_max_us as f64)
    }

    #[test]
    fn test_compute_t_rem_proj_and_w_tbtt() {
        let bi = BI_US_DEFAULT;
        let samples = [0u64, 1, 52_400, 77_400, 102_399, 102_400, u64::MAX - 5, u64::MAX];
        let offs = [0u64, 1, 8_000, 40_000, 50_000, 102_400, u64::MAX];

        for &t in &samples {
            for &off in &offs {
                let proj = compute_t_rem_proj(t, off, bi);
                assert!(proj >= 1 && proj <= bi);
                let lhs = ((t as u128) + (off as u128) + (proj as u128)) % (bi as u128);
                assert_eq!(lhs, 0);
                let w = compute_w_tbtt_q16(proj, bi);
                assert!(w >= W_MIN_Q16 && w <= Q16_ONE);
            }
        }
        let exact_geom = ((-0.25_f64 * 0.25_f64.ln() - 0.75) / 0.75).exp();
        assert_eq!((exact_geom * 65536.0).round() as u64, W_GEOM_Q16);
    }

    #[test]
    fn test_ln_q16_accuracy_monotonicity_and_bounds() {
        for x in [0u64, 1, Q16_ONE - 1, Q16_ONE] {
            assert_eq!(ln_q16_approx(x), 0);
        }
        let mut prev = 0u64;
        let mut max_abs_err = 0.0f64;
        for x in Q16_ONE..(4 * Q16_ONE) {
            let approx = ln_q16_approx(x);
            assert!(approx >= prev);
            prev = approx;
            let exact = ((x as f64) / (Q16_ONE as f64)).ln();
            let err = ((approx as f64) / (Q16_ONE as f64) - exact).abs();
            if err > max_abs_err {
                max_abs_err = err;
            }
        }
        let mut prev_b = 0u64;
        for &x in &[
            (1u64 << 17) - 1, 1u64 << 17,
            (1u64 << 20) - 1, 1u64 << 20,
            (1u64 << 24) - 1, 1u64 << 24,
            LN_X_MAX_Q16, 1u64 << 32, u64::MAX,
        ] {
            let approx = ln_q16_approx(x);
            assert!(approx >= prev_b && approx <= 16 * LN2_Q16);
            prev_b = approx;
        }
        assert!(max_abs_err < 0.0009, "max_abs_err={max_abs_err}");
    }

    #[test]
    fn test_compute_tail_time_v12_accuracy_and_monotonicity() {
        let mut max_err_us = 0.0f64;

        for is_one_sigma in [false, true] {
            for is_ul_wait in [true, false] {
                for &t_now in &[0u64, 15_000, 52_400, 77_400, 95_000] {
                    for &mu in &[8_000u64, 25_000, 40_000, 75_000] {
                        for &sigma in &[2_000u64, 5_000, 15_000, 40_000] {
                            let mut prev_beta = 0u64;
                            for &beta in &[256u64, 512, 1024, 2048, 4096] {
                                let res = compute_tail_time_us(
                                    is_ul_wait, is_one_sigma, t_now, mu, sigma, beta, 150_000,
                                    BI_US_DEFAULT, 5_000, 150_000,
                                );
                                assert!(res >= 5_000 && res <= 150_000);
                                assert!(res >= prev_beta);
                                prev_beta = res;

                                let ref_us = tail_time_v12_f64_reference(
                                    is_ul_wait, is_one_sigma, t_now, mu, sigma, beta, 150_000,
                                    BI_US_DEFAULT, 5_000, 150_000,
                                );
                                let err = ((res as f64) - ref_us).abs();
                                if err > max_err_us {
                                    max_err_us = err;
                                }
                            }
                            let mut prev_k = 0u64;
                            for &kappa in &[0u64, 10_000, 60_000, 150_000, 250_000] {
                                let res = compute_tail_time_us(
                                    is_ul_wait, is_one_sigma, t_now, mu, sigma, 1024, kappa,
                                    BI_US_DEFAULT, 5_000, 150_000,
                                );
                                assert!(res >= prev_k);
                                prev_k = res;
                            }
                        }
                    }
                }
            }
        }
        println!("compute_tail_time_us (v1.2) verified max_err_vs_f64 = {:.3} us", max_err_us);
        assert!(max_err_us < 40.0, "v1.2 fixed-point error too large: {max_err_us} us");

        let extreme = compute_tail_time_us(
            true, true, u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX, 5_000, u64::MAX,
        );
        assert_eq!(extreme, u64::MAX);
    }

    #[test]
    fn test_update_beta_miad_v12_invariants() {
        let lo = BETA_MIN_Q10_DEFAULT;
        let hi = BETA_MAX_Q10_DEFAULT;
        for b in [0u64, lo, 1024, 2048, hi - 1, hi, u64::MAX] {
            let up = update_beta_miad(b, true, lo, hi);
            let down = update_beta_miad(b, false, lo, hi);
            assert!(up >= lo && up <= hi);
            assert!(down >= lo && down <= hi);
            if b >= lo && b <= hi {
                assert!(up >= b);
                assert!(down <= b);
                if b < hi {
                    assert!(up > b);
                }
            }
        }
    }

    #[test]
    fn test_next_phase_on_ul_invariants() {
        assert_eq!(
            next_phase_on_ul(STATE_DOZE, 60, 10_000, false, 0, 56, 5_000),
            ACTION_ENTER_CAM_UL_WAIT
        );
        assert_eq!(
            next_phase_on_ul(STATE_DOZE, 52, 102_000, true, 100_000, 56, 5_000),
            ACTION_STAY_DOZE_PM1
        );
        assert_eq!(
            next_phase_on_ul(STATE_CAM_DL_BURST, 52, 102_000, true, 100_000, 56, 5_000),
            ACTION_KEEP_CAM_STATE
        );
        assert_eq!(
            next_phase_on_ul(STATE_CAM_DL_BURST, 60, 102_000, true, 100_000, 56, 5_000),
            ACTION_ENTER_CAM_UL_WAIT
        );
    }

    #[test]
    fn test_should_defer_sleep_to_beacon() {
        assert!(should_defer_sleep_to_beacon(98_000, 102_400, 5_000));
        assert!(!should_defer_sleep_to_beacon(97_399, 102_400, 5_000));
        assert!(!should_defer_sleep_to_beacon(99_000, 0, 5_000));
    }
}
