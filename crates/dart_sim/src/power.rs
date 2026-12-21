//! IEEE 802.11 smartphone Wi-Fi power profiles and MAC airtime timing constants.
//!
//! Includes:
//! - Primary: Smartphone integrated 802.11n/ac SoC profile grounded in
//!   Saha et al. (IEEE INFOCOM 2015) and Halperin et al. (HotPower 2010) ratios.
//! - Cross-validation: ns-3 `WifiRadioEnergyModel` default profile grounded in
//!   Halperin et al. (HotPower 2010).

/// IEEE 802.11 MAC timing constants (in microseconds).
pub const BI_US: u64 = dart_kernel::BI_US_DEFAULT; // 102.4 ms (100 TU)
pub const SIFS_US: u64 = 16;
pub const DIFS_US: u64 = 34;
pub const AVG_BACKOFF_US: u64 = 68; // ~7.5 slots * 9 us (CWmin = 15)
pub const CONTENTION_US: u64 = DIFS_US + AVG_BACKOFF_US; // 102 us
pub const PHY_PREAMBLE_US: u64 = 20;

/// Control / management frame airtime durations (at 6 Mbps basic rate + PHY preamble).
pub const BEACON_RX_US: u64 = 1_000; // ~1.0 ms typical Beacon frame duration
pub const BEACON_JITTER_MAX_US: u64 = 2_000; // Uniform(0, 2 ms) CSMA/CA Beacon deferral jitter
pub const NULL_TX_US: u64 = 60; // 24-byte Null Data frame + PHY header
pub const PS_POLL_TX_US: u64 = 56; // 20-byte PS-Poll frame + PHY header
pub const ACK_TX_US: u64 = 44; // 14-byte MAC ACK frame + PHY header

/// Effective 802.11n/ac data PHY rate for payload duration calculation (54 Mbps).
pub const DATA_RATE_MBPS: u64 = 54;
/// MAC header + FCS overhead per data frame (bytes).
pub const MAC_HEADER_BYTES: u64 = 36;

/// Returns data frame airtime in microseconds (PHY preamble + (header + payload) / rate).
pub fn data_frame_airtime_us(payload_bytes: u64) -> u64 {
    let total_bits = (payload_bytes + MAC_HEADER_BYTES) * 8;
    // ceil(total_bits / DATA_RATE_MBPS) in us
    let payload_us = (total_bits + DATA_RATE_MBPS - 1) / DATA_RATE_MBPS;
    PHY_PREAMBLE_US + payload_us
}

#[derive(Copy, Clone, Debug)]
pub struct PowerProfile {
    pub name: &'static str,
    pub p_tx_mw: f64,
    pub p_rx_mw: f64,
    pub p_idle_mw: f64,
    pub p_sleep_mw: f64,
    pub p_tr_mw: f64,
    /// CAM -> Doze transition duration (us).
    pub t_s2d_us: u64,
    /// Doze -> Awake PLL/RF stabilization duration (us).
    pub t_d2a_us: u64,
}

impl PowerProfile {
    /// Primary smartphone integrated 802.11n/ac SoC profile (Saha et al., INFOCOM 2015).
    pub const fn saha_2015() -> Self {
        Self {
            name: "saha2015",
            p_tx_mw: 550.0,
            p_rx_mw: 400.0,
            p_idle_mw: 300.0,
            p_sleep_mw: 10.0,
            p_tr_mw: 250.0,
            t_s2d_us: 1_000,
            t_d2a_us: 2_000,
        }
    }

    /// Cross-validation ns-3 `WifiRadioEnergyModel` profile (Halperin et al., HotPower 2010).
    pub const fn halperin_2010() -> Self {
        Self {
            name: "halperin2010",
            p_tx_mw: 1_140.0,
            p_rx_mw: 940.0,
            p_idle_mw: 820.0,
            p_sleep_mw: 100.0,
            p_tr_mw: 600.0,
            t_s2d_us: 1_000,
            t_d2a_us: 2_000,
        }
    }

    /// Automatically computes the closed-form hardware break-even sleep time `T_be` (in us):
    /// `T_be = (E_ov - P_sleep * t_ov) / (P_idle - P_sleep)` + average Beacon jitter margin.
    pub fn break_even_us(&self) -> u64 {
        let t_null_idle = (CONTENTION_US + SIFS_US) as f64;
        let t_null_tx = NULL_TX_US as f64;
        let t_ack_rx = ACK_TX_US as f64;
        let t_tr = (self.t_s2d_us + self.t_d2a_us) as f64;

        let t_ov = t_null_idle + t_null_tx + t_ack_rx + t_tr;
        // Energy in nanojoules (mW * us = nJ)
        let e_null_nj = self.p_idle_mw * t_null_idle
            + self.p_tx_mw * t_null_tx
            + self.p_rx_mw * t_ack_rx;
        let e_tr_nj = self.p_tr_mw * t_tr;
        let e_ov_nj = e_null_nj + e_tr_nj;

        let t_be_raw = (e_ov_nj - self.p_sleep_mw * t_ov) / (self.p_idle_mw - self.p_sleep_mw);
        // Add mean Beacon contention jitter (1.0 ms) as physical safety margin
        let avg_bcn_jitter = (BEACON_JITTER_MAX_US / 2) as f64;
        (t_be_raw + avg_bcn_jitter).ceil().max(1.0) as u64
    }

    /// Computes energy breakdown in millijoules (mJ) from exact microsecond buckets.
    /// Since `1 mW * 1 us = 1 nJ = 1e-6 mJ`, divide `mW * us` by `1e6`.
    pub fn energy_mj(
        &self,
        t_tx_us: u64,
        t_rx_us: u64,
        t_idle_us: u64,
        t_sleep_us: u64,
        t_tr_us: u64,
    ) -> EnergyBreakdownMj {
        let tx = self.p_tx_mw * (t_tx_us as f64) * 1e-6;
        let rx = self.p_rx_mw * (t_rx_us as f64) * 1e-6;
        let idle = self.p_idle_mw * (t_idle_us as f64) * 1e-6;
        let sleep = self.p_sleep_mw * (t_sleep_us as f64) * 1e-6;
        let tr = self.p_tr_mw * (t_tr_us as f64) * 1e-6;
        EnergyBreakdownMj {
            tx,
            rx,
            idle,
            sleep,
            tr,
            total: tx + rx + idle + sleep + tr,
        }
    }
}

#[derive(Copy, Clone, Debug, Default)]
pub struct EnergyBreakdownMj {
    pub tx: f64,
    pub rx: f64,
    pub idle: f64,
    pub sleep: f64,
    pub tr: f64,
    pub total: f64,
}
