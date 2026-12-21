module
prelude
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.BitVec.Basic
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-! ## Common Scalar Constants and Encoding -/

def u64Mod : Nat := 18446744073709551616
def u8Mod : Nat := 256

def u64Val (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩
def u8Val (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

def BI_US_MIN : Nat := 1000
def BI_US_MAX : Nat := 1024000
def Q16_ONE : Nat := 65536
def LN2_Q16 : Nat := 45426
def LN_X_MAX_Q16 : Nat := 4294967295
def P_UL_Q10 : Nat := 870
def P_DL_Q10 : Nat := 563
def W_MIN_Q16 : Nat := 16384
def W_SPAN_Q16 : Nat := 49152
def W_GEOM_Q16 : Nat := 38271
def SIGMA_MIN_US : Nat := 2000
def SIGMA_MAX_US : Nat := 40000
def BETA_MIN_Q10_DEFAULT : Nat := 256
def BETA_MAX_Q10_DEFAULT : Nat := 4096
def BETA_HARD_MAX_Q10 : Nat := 100000
def KAPPA_MAX_US : Nat := 1000000
def MIAD_UP_NUM : Nat := 6
def MIAD_UP_DEN : Nat := 5
def MIAD_DOWN_STEP_Q10 : Nat := 20

def STATE_DOZE : Nat := 0
def STATE_BEACON_POLL : Nat := 1
def STATE_CAM_UL_WAIT : Nat := 2
def STATE_CAM_DL_BURST : Nat := 3

def ACTION_STAY_DOZE_PM1 : Nat := 0
def ACTION_ENTER_CAM_UL_WAIT : Nat := 1
def ACTION_KEEP_CAM_STATE : Nat := 2

def minNat (a b : Nat) : Nat := if a < b then a else b
def maxNat (a b : Nat) : Nat := if a > b then a else b
def clampNat (v lo hi : Nat) : Nat :=
  if v < lo then lo else if v > hi then hi else v

/-! ## Pure Unbounded-Nat Mathematical Models for All 8 Kernel Functions -/

/-- Body 0: `dart_kernel::compute_t_rem_proj`. -/
def tRemProjModel (t_now ref_off bi : Nat) : Nat :=
  if bi == 0 then 0
  else
    let rem := bi - (t_now % bi)
    let off_mod := ref_off % bi
    if rem > off_mod then rem - off_mod else bi - (off_mod - rem)

/-- Body 1: `dart_kernel::compute_w_tbtt_q16`. -/
def wTbttModel (t_rem_proj bi : Nat) : Nat :=
  let bi_c := clampNat bi BI_US_MIN BI_US_MAX
  let rem_c := clampNat t_rem_proj 1 bi_c
  W_MIN_Q16 + (W_SPAN_Q16 * rem_c) / bi_c

/-- Body 2: `dart_kernel::ln_q16_approx` (loop-free Q16 Pade [2/2]). -/
def lnQ16Model (x : Nat) : Nat :=
  if x ≤ Q16_ONE then 0
  else
    let m0 := minNat x LN_X_MAX_Q16
    let m1 := if m0 ≥ 16777216 then Nat.shiftRight m0 8 else m0
    let k1 := if m0 ≥ 16777216 then 8 else 0
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let f := m4 - Q16_ONE
    let q := Q16_ONE
    let num := 3 * f * (2 * q + f) * q
    let den := 6 * q * q + 6 * q * f + f * f
    k4 * LN2_Q16 + num / den

/-- Body 3: `dart_kernel::compute_tail_time_with_weight_us`. -/
def tailTimeWithWeightModel (is_ul_wait is_one_sigma : Bool)
    (mu sigma beta kappa w t_min t_max : Nat) : Nat :=
  let lo := minNat t_min t_max
  let hi := maxNat t_min t_max
  let sigma_c := clampNat sigma SIGMA_MIN_US SIGMA_MAX_US
  let beta_c := clampNat beta BETA_MIN_Q10_DEFAULT BETA_MAX_Q10_DEFAULT
  let kappa_c := minNat kappa KAPPA_MAX_US
  let w_c := clampNat w W_MIN_Q16 Q16_ONE
  let p_q10 := if is_ul_wait then P_UL_Q10 else P_DL_Q10
  let base_shift := if is_one_sigma then sigma_c else Nat.shiftRight sigma_c 1
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * w_c) 16
  let arg_q16 := (bpw_q16 * kappa_c) / sigma_c
  let ln_q16 := lnQ16Model arg_q16
  let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
  let total_margin := base_shift + m_star
  if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
  else
    let total := mu + total_margin
    if total < lo then lo else total

/-- Body 4: `dart_kernel::compute_tail_time_us` (exact 2-step TBTT phase alignment). -/
def tailTimeModel (is_ul_wait is_one_sigma : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat) : Nat :=
  let bi_c := clampNat bi BI_US_MIN BI_US_MAX
  let sigma_c := clampNat sigma SIGMA_MIN_US SIGMA_MAX_US
  let t_nom := tailTimeWithWeightModel is_ul_wait is_one_sigma mu sigma_c beta kappa W_GEOM_Q16 t_min t_max
  let t_rem_proj := tRemProjModel t_now t_nom bi_c
  let w_tbtt := wTbttModel t_rem_proj bi_c
  tailTimeWithWeightModel is_ul_wait is_one_sigma mu sigma_c beta kappa w_tbtt t_min t_max

/-- Body 5: `dart_kernel::update_beta_miad`. -/
def updateBetaModel (beta : Nat) (tim_set : Bool) (b_min b_max : Nat) : Nat :=
  let lo := minNat b_min BETA_HARD_MAX_Q10
  let hi_raw := minNat b_max BETA_HARD_MAX_Q10
  let hi := maxNat lo hi_raw
  let b := clampNat beta lo hi
  if tim_set then
    let grown := (b * MIAD_UP_NUM) / MIAD_UP_DEN
    let inc := if grown > b then grown else if b < hi then b + 1 else hi
    minNat inc hi
  else
    let dec := if b > MIAD_DOWN_STEP_Q10 then b - MIAD_DOWN_STEP_Q10 else 0
    maxNat dec lo

/-- Body 6: `dart_kernel::next_phase_on_ul`. -/
def nextPhaseModel (state_tag pkt_len t_now : Nat) (has_last_dl : Bool)
    (t_last_dl l_th w_ack : Nat) : Nat :=
  let is_post_dl_ack : Bool :=
    decide (pkt_len ≤ l_th) && has_last_dl && decide (t_now ≥ t_last_dl) &&
      decide (t_now - t_last_dl ≤ w_ack)
  if state_tag == STATE_DOZE || state_tag == STATE_BEACON_POLL then
    if is_post_dl_ack then ACTION_STAY_DOZE_PM1 else ACTION_ENTER_CAM_UL_WAIT
  else if pkt_len > l_th then
    ACTION_ENTER_CAM_UL_WAIT
  else
    ACTION_KEEP_CAM_STATE

/-- Body 7: `dart_kernel::should_defer_sleep_to_beacon`. -/
def shouldDeferModel (t_exp bi t_be : Nat) : Bool :=
  if bi == 0 then false
  else decide (bi - (t_exp % bi) ≤ t_be)

/-! ## Total-Correctness + Formal-Invariant Contracts for All 8 Bodies -/

noncomputable def bodyReturns (program : Program) (defId : DefId)
    (args : List Val) (ret : Val) : Prop :=
  let entry := entryProgForBody program defId
  let call : Query := { args := args }
  let expected := TerminalOut.returned ⟨ret, ⟨[]⟩⟩
  SatisfiesPost entry call (fun outcome => outcome = expected) ∧
    (¬ Diverges entry call) ∧
    Behavior entry call expected

/-- Contract 0 (`compute_t_rem_proj`): exact total evaluation, range `[1, bi]`,
and exact modular TBTT congruence `(t_now + ref_off + ret) % bi = 0`. -/
noncomputable def specTRemProj (program : Program) : Prop :=
  ∀ (t_now ref_off bi : Nat),
    t_now < u64Mod → ref_off < u64Mod → bi < u64Mod →
    let ret := tRemProjModel t_now ref_off bi
    bodyReturns program 0 [u64Val t_now, u64Val ref_off, u64Val bi] (u64Val ret) ∧
      (bi = 0 → ret = 0) ∧
      (bi > 0 → 1 ≤ ret ∧ ret ≤ bi ∧ (t_now + ref_off + ret) % bi = 0)

/-- Contract 1 (`compute_w_tbtt_q16`): exact total evaluation, bi-beacon range
`[16384, 65536]`, and monotonicity in `t_rem_proj`. -/
noncomputable def specWTbtt (program : Program) : Prop :=
  (∀ (t_rem bi : Nat),
    t_rem < u64Mod → bi < u64Mod →
    let ret := wTbttModel t_rem bi
    bodyReturns program 1 [u64Val t_rem, u64Val bi] (u64Val ret) ∧
      W_MIN_Q16 ≤ ret ∧ ret ≤ Q16_ONE) ∧
  (∀ (r1 r2 bi : Nat), r1 ≤ r2 → wTbttModel r1 bi ≤ wTbttModel r2 bi)

/-- Contract 2 (`ln_q16_approx`): exact total evaluation over all `u64`, zero floor,
global upper bound `<= 16 * LN2_Q16`, and global monotonicity over all `Nat`. -/
noncomputable def specLnQ16 (program : Program) : Prop :=
  (∀ (x : Nat),
    x < u64Mod →
    let ret := lnQ16Model x
    bodyReturns program 2 [u64Val x] (u64Val ret) ∧
      (x ≤ Q16_ONE → ret = 0) ∧
      ret ≤ 16 * LN2_Q16) ∧
  (∀ (x1 x2 : Nat), x1 ≤ x2 → lnQ16Model x1 ≤ lnQ16Model x2)

/-- Contract 3 (`compute_tail_time_with_weight_us`): exact total evaluation,
safety envelope `[min(t_min, t_max), max(t_min, t_max)]`, and monotonicity in
`beta_q10`, `kappa_us`, and `w_q16`. -/
noncomputable def specTailTimeWithWeight (program : Program) : Prop :=
  (∀ (is_ul is_1s : Bool) (mu sigma beta kappa w t_min t_max : Nat),
    mu < u64Mod → sigma < u64Mod → beta < u64Mod → kappa < u64Mod →
    w < u64Mod → t_min < u64Mod → t_max < u64Mod →
    let ret := tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max
    bodyReturns program 3
      [.bool is_ul, .bool is_1s, u64Val mu, u64Val sigma, u64Val beta,
       u64Val kappa, u64Val w, u64Val t_min, u64Val t_max]
      (u64Val ret) ∧
      minNat t_min t_max ≤ ret ∧ ret ≤ maxNat t_min t_max) ∧
  (∀ (is_ul is_1s : Bool) (mu sigma b1 b2 kappa w t_min t_max : Nat),
    b1 ≤ b2 →
    tailTimeWithWeightModel is_ul is_1s mu sigma b1 kappa w t_min t_max ≤
      tailTimeWithWeightModel is_ul is_1s mu sigma b2 kappa w t_min t_max) ∧
  (∀ (is_ul is_1s : Bool) (mu sigma beta k1 k2 w t_min t_max : Nat),
    k1 ≤ k2 →
    tailTimeWithWeightModel is_ul is_1s mu sigma beta k1 w t_min t_max ≤
      tailTimeWithWeightModel is_ul is_1s mu sigma beta k2 w t_min t_max) ∧
  (∀ (is_ul is_1s : Bool) (mu sigma beta kappa w1 w2 t_min t_max : Nat),
    w1 ≤ w2 →
    tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w1 t_min t_max ≤
      tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w2 t_min t_max)

/-- Contract 4 (`compute_tail_time_us`): exact total 2-step TBTT-aligned evaluation
and global safety envelope `[min(t_min, t_max), max(t_min, t_max)]`. -/
noncomputable def specTailTime (program : Program) : Prop :=
  ∀ (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat),
    t_now < u64Mod → mu < u64Mod → sigma < u64Mod → beta < u64Mod →
    kappa < u64Mod → bi < u64Mod → t_min < u64Mod → t_max < u64Mod →
    let ret := tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
    bodyReturns program 4
      [.bool is_ul, .bool is_1s, u64Val t_now, u64Val mu, u64Val sigma,
       u64Val beta, u64Val kappa, u64Val bi, u64Val t_min, u64Val t_max]
      (u64Val ret) ∧
      minNat t_min t_max ≤ ret ∧ ret ≤ maxNat t_min t_max

/-- Contract 5 (`update_beta_miad`): exact total evaluation, invariant bounds,
and MIAD directionality (strict increase below upper bound on `tim_set = true`,
monotonic decay on `tim_set = false`). -/
noncomputable def specUpdateBeta (program : Program) : Prop :=
  ∀ (beta : Nat) (tim_set : Bool) (b_min b_max : Nat),
    beta < u64Mod → b_min < u64Mod → b_max < u64Mod →
    let ret := updateBetaModel beta tim_set b_min b_max
    let lo := minNat b_min BETA_HARD_MAX_Q10
    let hi := maxNat lo (minNat b_max BETA_HARD_MAX_Q10)
    bodyReturns program 5 [u64Val beta, .bool tim_set, u64Val b_min, u64Val b_max] (u64Val ret) ∧
      lo ≤ ret ∧ ret ≤ hi ∧
      (lo ≤ beta → beta ≤ hi → tim_set = true → beta ≤ ret ∧ (beta < hi → beta < ret)) ∧
      (lo ≤ beta → beta ≤ hi → tim_set = false → ret ≤ beta)

/-- Contract 6 (`next_phase_on_ul`): exact total evaluation (incl. `t_now < t_last_dl`),
DNS/SYN liveness from DOZE/BEACON_POLL, immediate post-DL Pure ACK filtering,
and in-CAM Pure ACK non-reset. -/
noncomputable def specNextPhase (program : Program) : Prop :=
  ∀ (st pkt_len t_now : Nat) (has_dl : Bool) (t_last_dl l_th w_ack : Nat),
    st < u8Mod → pkt_len < u64Mod → t_now < u64Mod →
    t_last_dl < u64Mod → l_th < u64Mod → w_ack < u64Mod →
    let ret := nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack
    bodyReturns program 6
      [u8Val st, u64Val pkt_len, u64Val t_now, .bool has_dl,
       u64Val t_last_dl, u64Val l_th, u64Val w_ack]
      (u8Val ret) ∧
      ((st = STATE_DOZE ∨ st = STATE_BEACON_POLL) →
        (has_dl = false ∨ t_now < t_last_dl ∨ t_now - t_last_dl > w_ack) →
        ret = ACTION_ENTER_CAM_UL_WAIT) ∧
      ((st = STATE_DOZE ∨ st = STATE_BEACON_POLL) →
        pkt_len ≤ l_th → has_dl = true → t_now ≥ t_last_dl → t_now - t_last_dl ≤ w_ack →
        ret = ACTION_STAY_DOZE_PM1) ∧
      ((st = STATE_CAM_UL_WAIT ∨ st = STATE_CAM_DL_BURST) →
        pkt_len ≤ l_th → ret = ACTION_KEEP_CAM_STATE) ∧
      ((st = STATE_CAM_UL_WAIT ∨ st = STATE_CAM_DL_BURST) →
        pkt_len > l_th → ret = ACTION_ENTER_CAM_UL_WAIT)

/-- Contract 7 (`should_defer_sleep_to_beacon`): exact total evaluation,
zero-BI safety, and exact break-even guard equivalence. -/
noncomputable def specShouldDefer (program : Program) : Prop :=
  ∀ (t_exp bi t_be : Nat),
    t_exp < u64Mod → bi < u64Mod → t_be < u64Mod →
    let ret := shouldDeferModel t_exp bi t_be
    bodyReturns program 7 [u64Val t_exp, u64Val bi, u64Val t_be] (.bool ret) ∧
      (bi = 0 → ret = false) ∧
      (bi > 0 → (ret = true ↔ bi - (t_exp % bi) ≤ t_be))

/-- Whole-crate DART-PSM v1.2 kernel specification: all 8 public functions verified. -/
noncomputable def allKernelSpecs (program : Program) : Prop :=
  specTRemProj program ∧
  specWTbtt program ∧
  specLnQ16 program ∧
  specTailTimeWithWeight program ∧
  specTailTime program ∧
  specUpdateBeta program ∧
  specNextPhase program ∧
  specShouldDefer program

noncomputable def specs : Specs := ⟨fun _ _ => True, allKernelSpecs⟩

end Spec

end
