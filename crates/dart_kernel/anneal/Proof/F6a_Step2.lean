module
prelude
import Init.Omega
public import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.MarkerCrate
public import Proof.MirExec
import Proof.F0_TRemProj
import Proof.F4_LnQ16
import Proof.F5_TailWeight

@[expose] public section
noncomputable section

set_option maxRecDepth 8192

namespace Proof.F6

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 4 Shared Definitions & Step 2 / Mid-Section (`bb76 -> bb157 ret`) -/

def ttEnv (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  { natVar := fun i => match i with
      | 3 => t_now | 4 => mu | 5 => sigma | 6 => beta | 7 => kappa
      | 8 => bi | 9 => t_min | 10 => t_max | _ => 0
    boolVar := fun i => match i with | 1 => is_ul | 2 => is_1s | _ => false }

def ttArgs : List DVal :=
  [.bool (.var 1), .bool (.var 2), .scalar (.var 3 .i64), .scalar (.var 4 .i64),
   .scalar (.var 5 .i64), .scalar (.var 6 .i64), .scalar (.var 7 .i64),
   .scalar (.var 8 .i64), .scalar (.var 9 .i64), .scalar (.var 10 .i64)]

def d1Bp : DScalar :=
  .bin .shr (.bin .mul (.var 22 .i64) (.var 24 .i64)) (.lit (4#128).toNat .i32 true)
def d1Bpw : DScalar :=
  .bin .shr (.bin .mul d1Bp (.lit (38271#128).toNat .i64 false)) (.lit (16#128).toNat .i32 true)
def d1Num : DScalar :=
  .bin .mul d1Bpw (.var 23 .i64)
def d1Arg : DScalar :=
  .bin .div d1Num (.var 12 .i64)

def d2Bp : DScalar :=
  .bin .shr (.bin .mul (.var 22 .i64) (.var 24 .i64)) (.lit (4#128).toNat .i32 true)
def d2Bpw : DScalar :=
  .bin .shr (.bin .mul d2Bp (.var 15 .i64)) (.lit (16#128).toNat .i32 true)
def d2Num : DScalar :=
  .bin .mul d2Bpw (.var 23 .i64)
def d2Arg : DScalar :=
  .bin .div d2Num (.var 12 .i64)

theorem c_bp_div_le : (4096 * 870) / 16 ≤ 222720 := by decide
theorem c_bpw_div_le : (222720 * 65536) / 65536 ≤ 222720 := by decide
theorem c_mstar_div_le : (40000 * 726816) / 65536 ≤ 443613 := by decide
theorem c_bp_lt : 4096 * 870 < 18446744073709551616 := by decide
theorem c_bpw_lt : 222720 * 65536 < 18446744073709551616 := by decide
theorem c_num_tw_lt : 222720 * 1000000 < 18446744073709551616 := by decide
theorem c_mstar_mul_lt : 40000 * 726816 < 18446744073709551616 := by decide

theorem clampNat_id {v lo hi : Nat} (hLo : lo ≤ v) (hHi : v ≤ hi) :
    Spec.clampNat v lo hi = v := by
  unfold Spec.clampNat; split <;> first | omega | (split <;> omega)

def b4TopEnv (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  ((ttEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 11 bi_c).setNat 12 sigma_c

def b4S1Env3 (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  (((b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 20 lo).setNat 21 hi).setNat 22 beta_c

def b4S1Env6 (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  (((b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c).setNat 24 p_q10).setNat 25 base_shift

def b4S1Arg (is_ul : Bool) (sigma beta kappa : Nat) : Nat :=
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * Spec.W_GEOM_Q16) 16
  (bpw_q16 * kappa_c) / sigma_c

def b4S1EnvLn (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26
    (Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa))

def b4MidEnv (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  (b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 13 t_nom

def b4BaseEnv (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  (b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 14 t_rem

def b4S2Env3 (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let w_tbtt := Spec.wTbttModel t_rem bi_c
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  ((((b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 15 w_tbtt).setNat 20 lo).setNat 21 hi).setNat 22 beta_c

def b4S2Env6 (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  (((b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c).setNat 24 p_q10).setNat 25 base_shift

def b4S2Arg (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : Nat :=
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let w_tbtt := Spec.wTbttModel t_rem bi_c
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * w_tbtt) 16
  (bpw_q16 * kappa_c) / sigma_c

def b4S2EnvLn (is_ul is_1s : Bool) (t_now mu sigma beta kappa bi t_min t_max : Nat) : DEnv :=
  (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26
    (Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max))


def b4S76 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 13 .i64)), .val (.scalar (.var 11 .i64)), .uninit, .uninit, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S78 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 13 .i64)), .val (.scalar (.var 11 .i64)), .uninit, .dead,
  .val (.scalar (.bin .sub (.var 11 .i64) (.bin .rem (.var 3 .i64) (.var 11 .i64)))), .dead, .dead, .dead, .dead,
  .uninit, .uninit, .val (.scalar (.var 13 .i64)), .val (.scalar (.var 11 .i64)), .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S80 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 13 .i64)), .val (.scalar (.var 11 .i64)), .uninit, .dead,
  .val (.scalar (.bin .sub (.var 11 .i64) (.bin .rem (.var 3 .i64) (.var 11 .i64)))), .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.bin .rem (.var 13 .i64) (.var 11 .i64))), .dead, .dead, .uninit, .uninit, .uninit,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S82 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)),
  .val (.scalar (.var 3 .i64)), .val (.scalar (.var 13 .i64)), .val (.scalar (.var 11 .i64)), .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead
]

private def b4S88 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 11 .i64)),
  .val (.scalar (.var 11 .i64)), .val (.scalar (.lit (1000#128).toNat .i64 false)),
  .val (.scalar (.lit (1024000#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead
]

private def b4S94 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .val (.scalar (.var 14 .i64)),
  .val (.scalar (.lit (1#128).toNat .i64 false)), .val (.scalar (.var 11 .i64)), .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S95 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit,
  .val (.scalar (.bin .mul (.lit (49152#128).toNat .i64 false) (.var 14 .i64))), .dead,
  .val (.scalar (.var 11 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S98 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S101 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .val (.scalar (.var 9 .i64)), .val (.scalar (.var 10 .i64)), .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S107 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)),
  .val (.scalar (.var 12 .i64)), .val (.scalar (.lit (2000#128).toNat .i64 false)),
  .val (.scalar (.lit (40000#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S109 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 6 .i64)),
  .val (.scalar (.lit (256#128).toNat .i64 false)), .val (.scalar (.lit (4096#128).toNat .i64 false)), .uninit,
  .uninit, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S113 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.lit (256#128).toNat .i64 false)), .val (.scalar (.lit (4096#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S116 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .val (.scalar (.var 7 .i64)),
  .val (.scalar (.lit (1000000#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S122 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .val (.scalar (.var 15 .i64)), .val (.scalar (.lit (16384#128).toNat .i64 false)),
  .val (.scalar (.lit (65536#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead
]

private def b4S125 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S128 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S128_a : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .uninit, .val (.scalar (.bin .mul d2Bp (.var 15 .i64))), .uninit, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S128_b : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead, .uninit,
  .val (.scalar d2Num), .val (.scalar (.var 12 .i64)),
  .val (.bool (.cmp .eq (.var 12 .i64) (.lit (0#128).toNat .i64 false))), .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S129 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead, .uninit,
  .val (.scalar d2Num), .val (.scalar (.var 12 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S131 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S134 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 30 .i64)), .val (.scalar d2Arg), .val (.scalar (.lit (4294967295#128).toNat .i64 false)),
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S137 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 31 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 32 .i64)), .val (.unit),
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S140 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 33 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 34 .i64)), .dead, .dead,
  .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S143 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 35 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 36 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S146 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S146_a : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))), .dead,
  .val (.scalar (.lit (65536#128).toNat .i64 false)), .uninit, .uninit,
  .val (.scalar (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))),
  .dead,
  .val (.scalar (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S146_b : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))), .dead,
  .val (.scalar (.lit (65536#128).toNat .i64 false)),
  .val (.scalar (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .uninit,
  .val (.scalar (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false))),
  .dead, .dead, .dead, .uninit,
  .val (.scalar (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))), .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S146_c : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))), .dead,
  .val (.scalar (.lit (65536#128).toNat .i64 false)),
  .val (.scalar (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .val (.scalar (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false))),
  .val (.scalar (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))),
  .val (.bool (.cmp .eq (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (0#128).toNat .i64 false))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S147 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d2Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))), .dead,
  .val (.scalar (.lit (65536#128).toNat .i64 false)),
  .val (.scalar (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .val (.scalar (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false))),
  .val (.scalar (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))),
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S148 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .val (.scalar d2Arg), .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S150 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .uninit, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S153 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .dead, .dead, .uninit, .uninit, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S157a : List DSlot := [
  .val (.scalar (.var 21 .i64)), .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4S157b : List DSlot := [
  .val (.scalar (.var 27 .i64)), .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 14 .i64)), .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 15 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d2Bp), .dead,
  .dead, .dead, .val (.scalar d2Bpw), .dead, .dead, .dead, .val (.scalar d2Num), .dead, .dead,
  .val (.scalar d2Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]

private def b4G128_a : List DGuard := [
  .mulOk (.var 22 .i64) (.var 24 .i64),
  .shrOk .i64 (.lit (4#128).toNat .i32 true),
  .mulOk d2Bp (.var 15 .i64)
]

private def b4G128_b : List DGuard := [
  .mulOk (.var 22 .i64) (.var 24 .i64),
  .shrOk .i64 (.lit (4#128).toNat .i32 true),
  .mulOk d2Bp (.var 15 .i64),
  .shrOk .i64 (.lit (16#128).toNat .i32 true),
  .mulOk d2Bpw (.var 23 .i64)
]

private def b4B128 : DBool := (.cmp .eq (.var 12 .i64) (.lit (0#128).toNat .i64 false))

private def b4G146_a : List DGuard := [
  .subOk (.var 37 .i64) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .mulOk (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .addOk (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))
]

private def b4G146_b : List DGuard := [
  .subOk (.var 37 .i64) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .mulOk (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .addOk (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .mulOk (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))),
  .mulOk (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .mulOk (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)
]

private def b4G146_c : List DGuard := [
  .subOk (.var 37 .i64) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .mulOk (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .addOk (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .mulOk (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))),
  .mulOk (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))) (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .mulOk (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .mulOk (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .addOk (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))),
  .mulOk (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .addOk (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))
]

private def b4B146 : DBool := (.cmp .eq (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (0#128).toNat .i64 false))


/-! ### Part 3: Step 2 Final Tail-Time Computation (`bb95 -> bb157 ret`) -/

private theorem exec_b4_bb157a (env : DEnv) (ret : Val)
    (hWf157 : SlotsWf env b4S157a)
    (hRet : Val.scalar ⟨.i64, false, BitVec.ofNat 128 (env.natVar 21)⟩ = ret) :
    Executes Captured.body_4 (mkState 157 0 (evalSlots env b4S157a)) ret :=
  stepRet env Captured.body_4 157 b4S157a hWf157 rfl trivial hRet

private theorem exec_b4_bb157b (env : DEnv) (ret : Val)
    (hWf157 : SlotsWf env b4S157b)
    (hRet : Val.scalar ⟨.i64, false, BitVec.ofNat 128 (env.natVar 27)⟩ = ret) :
    Executes Captured.body_4 (mkState 157 0 (evalSlots env b4S157b)) ret :=
  stepRet env Captured.body_4 157 b4S157b hWf157 rfl trivial hRet

private theorem exec_b4_bb153 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat) :
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let lo := Spec.minNat t_min t_max
    let hi := Spec.maxNat t_min t_max
    let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
    let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
    let total_margin := base_shift + m_star
    hi < 18446744073709551616 →
    ¬ (mu ≥ hi) →
    ¬ (hi - mu ≤ total_margin) →
    (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin) →
    SlotsWf ((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S153 →
    Executes Captured.body_4
      (mkState 153 0 (evalSlots ((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S153))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro sigma_c lo hi base_shift m_star total_margin hHiLt hLtN hGtN hModelEq hWf153
  let envLn := (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16
  refine stepBranch envLn Captured.body_4 153 b4S153 hWf153 rfl
    ⟨by change mu + total_margin < 18446744073709551616; omega, trivial⟩
    (fun hTotLt hWf154 => ?_) (fun hTotGe hWf155 => ?_)
  · have hTLtN : mu + total_margin < lo := by
      change decide (mu + total_margin < lo) = true at hTotLt; exact of_decide_eq_true hTotLt
    refine stepGoto envLn Captured.body_4 154 _ hWf154 rfl trivial (fun hWf156 => ?_)
    refine stepGoto envLn Captured.body_4 156 _ hWf156 rfl trivial (fun hWf157 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 157 0 27 .i64 _ b4S157b _ _ hWf157 rfl rfl rfl rfl rfl (fun hW => ?_)
    refine exec_b4_bb157b _ _ hW ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 lo⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)⟩
    rw [hModelEq]; simp only [hLtN, hGtN, or_self, ↓reduceIte, hTLtN]
  · have hTGeN : ¬ (mu + total_margin < lo) := by
      change decide (mu + total_margin < lo) = false at hTotGe; exact of_decide_eq_false hTotGe
    refine stepGoto envLn Captured.body_4 155 _ hWf155 rfl trivial (fun hWf156 => ?_)
    refine stepGoto envLn Captured.body_4 156 _ hWf156 rfl trivial (fun hWf157 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 157 0 27 .i64 _ b4S157b _ _ hWf157 rfl rfl rfl rfl rfl (fun hW => ?_)
    refine exec_b4_bb157b _ _ hW ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 (mu + total_margin)⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)⟩
    rw [hModelEq]; simp only [hLtN, hGtN, or_self, ↓reduceIte, hTGeN]

private theorem exec_b4_bb150 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat) :
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let lo := Spec.minNat t_min t_max
    let hi := Spec.maxNat t_min t_max
    let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
    let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
    let total_margin := base_shift + m_star
    hi < 18446744073709551616 →
    ¬ (mu ≥ hi) →
    (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin) →
    SlotsWf ((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S150 →
    Executes Captured.body_4
      (mkState 150 0 (evalSlots ((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S150))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro sigma_c lo hi base_shift m_star total_margin hHiLt hLtN hModelEq hWf150
  let envLn := (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16
  refine stepBranch envLn Captured.body_4 150 b4S150 hWf150 rfl
    ⟨by change mu ≤ hi; omega, trivial⟩
    (fun hDiffLe hWf151 => ?_) (fun hDiffGt hWf153 => ?_)
  · have hLeN : hi - mu ≤ total_margin := by
      change decide (hi - mu ≤ total_margin) = true at hDiffLe; exact of_decide_eq_true hDiffLe
    refine stepGoto envLn Captured.body_4 151 _ hWf151 rfl trivial (fun hWf152 => ?_)
    refine stepGoto envLn Captured.body_4 152 _ hWf152 rfl trivial (fun hWf157 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 157 0 27 .i64 _ b4S157b _ _ hWf157 rfl rfl rfl rfl rfl (fun hW => ?_)
    refine exec_b4_bb157b _ _ hW ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 hi⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)⟩
    rw [hModelEq]; simp only [hLeN, or_true, ↓reduceIte]
  · have hGtN : ¬ (hi - mu ≤ total_margin) := by
      change decide (hi - mu ≤ total_margin) = false at hDiffGt; exact of_decide_eq_false hDiffGt
    exact exec_b4_bb153 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 hHiLt hLtN hGtN hModelEq hWf153

private theorem exec_b4_bb148 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hLnLe : ln_q16 ≤ 726816)
    (hLnEq : ln_q16 = Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max))
    (hWf148 : SlotsWf ((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S148) :
    Executes Captured.body_4
      (mkState 148 0 (evalSlots ((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S148))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envLn := (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let w_tbtt := Spec.wTbttModel t_rem bi_c
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
  let total_margin := base_shift + m_star
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 := Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  have hWBounds : 16384 ≤ w_tbtt ∧ w_tbtt ≤ 65536 := Proof.F0.wTbtt_bounds t_rem bi_c
  have hHiLt : hi < 18446744073709551616 := by
    dsimp only [hi, Spec.maxNat]; dsimp only [Proof.MirExec.u64Mod] at htmin htmax; split <;> omega
  have hBaseLe : base_shift ≤ 40000 := by
    dsimp only [base_shift]; cases is_1s
    · rw [Proof.F4.shr_eq_div_pow]; change sigma_c / 2 ≤ 40000; omega
    · exact hSigBounds.2
  have hMStarMulLe : sigma_c * ln_q16 ≤ 40000 * 726816 := Nat.mul_le_mul hSigBounds.2 hLnLe
  have hMStarLe : m_star ≤ 443613 := by
    dsimp only [m_star]; rw [Proof.F4.shr_eq_div_pow]
    change (sigma_c * ln_q16) / 65536 ≤ 443613
    exact Nat.le_trans (Nat.div_le_div_right hMStarMulLe) c_mstar_div_le
  have hModelEq : Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin := by
    unfold Spec.tailTimeModel; dsimp only
    change Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa w_tbtt t_min t_max = _
    unfold Spec.tailTimeWithWeightModel; dsimp only [Spec.SIGMA_MIN_US, Spec.SIGMA_MAX_US, Spec.W_MIN_Q16, Spec.Q16_ONE]
    rw [clampNat_id hSigBounds.1 hSigBounds.2, clampNat_id hWBounds.1 hWBounds.2]
    change (if mu ≥ hi ∨ hi - mu ≤ base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) 16 then hi
      else if mu + (base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) 16) < lo then lo
      else mu + (base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) 16)) = _
    rw [← hLnEq]
  refine stepBranch envLn Captured.body_4 148 b4S148 hWf148 rfl
    ⟨by change sigma_c * ln_q16 < 18446744073709551616; exact Nat.lt_of_le_of_lt hMStarMulLe c_mstar_mul_lt,
     by change 16 < 64; omega,
     by change base_shift + m_star < 18446744073709551616; omega,
     trivial⟩
    (fun hMuGe hWf149 => ?_) (fun hMuLt hWf150 => ?_)
  · have hGeN : mu ≥ hi := by change decide (mu ≥ hi) = true at hMuGe; exact of_decide_eq_true hMuGe
    refine stepGoto envLn Captured.body_4 149 _ hWf149 rfl trivial (fun hWf152 => ?_)
    refine stepGoto envLn Captured.body_4 152 _ hWf152 rfl trivial (fun hWf157 => ?_)
    refine exec_b4_bb157a envLn _ hWf157 ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 hi⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)⟩
    rw [hModelEq]; simp only [hGeN, true_or, ↓reduceIte]
  · have hLtN : ¬ (mu ≥ hi) := by change decide (mu ≥ hi) = false at hMuLt; exact of_decide_eq_false hMuLt
    exact exec_b4_bb150 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 hHiLt hLtN hModelEq hWf150

private theorem b4_146_p1 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 146).take 27) b4S146 [] = some (b4S146_a, b4G146_a) := rfl
private theorem b4_146_p2 :
    runStmts Captured.body_4.locals (((bbStmts Captured.body_4 146).drop 27).take 26) b4S146_a b4G146_a = some (b4S146_b, b4G146_b) := rfl
private theorem b4_146_p3 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 146).drop 53) b4S146_b b4G146_b = some (b4S146_c, b4G146_c) := rfl
private theorem b4_146_cond :
    dEvalPrim Captured.body_4.locals b4S146_c (.move { localId := 355, projection := [] }) = some (.bool b4B146, b4S147) := rfl
private theorem b4_146_run :
    runBlock Captured.body_4 146 b4S146 = some (.goto 147 b4S147 (b4G146_c ++ [.assertEq b4B146 false])) :=
  runBlock_assert_by_chunks3 Captured.body_4 146 27 26
    b4S146 b4S146_a b4S146_b b4S146_c b4S147 b4G146_a b4G146_b b4G146_c
    (.move { localId := 355, projection := [] }) false 147 b4B146
    ⟨rfl, rfl⟩ b4_146_p1 b4_146_p2 b4_146_p3 b4_146_cond

private theorem exec_b4_bb146 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 m3 k3 m4 k4 : Nat)
    (hk4Le : k4 ≤ 15) (hm4Lo : 65536 ≤ m4) (hm4Hi : m4 ≤ 131071)
    (hLnEq : k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) :
    let envM4 := (((((((((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1).setNat 33 m2).setNat 34 k2).setNat 35 m3).setNat 36 k3).setNat 37 m4).setNat 38 k4
    SlotsWf envM4 b4S146 →
    Executes Captured.body_4 (mkState 146 0 (evalSlots envM4 b4S146))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro envM4 hWf146
  let ln_q16 := Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)
  have hfLe : m4 - 65536 ≤ 65535 := by omega
  let f := m4 - 65536
  have h2q : 2 * 65536 = 131072 := rfl
  have h6q : 6 * 65536 = 393216 := rfl
  have h6q2 : 6 * 65536 * 65536 = 25769803776 := rfl
  have hF2 : f * f ≤ 4294836225 := Nat.mul_le_mul hfLe hfLe
  have hProd1 : 3 * f * (2 * 65536 + f) ≤ 3 * 65535 * (2 * 65536 + 65535) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hfLe) (by rw [h2q]; omega)
  have hNumLnLt : 3 * f * (2 * 65536 + f) * 65536 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 65536 hProd1) Proof.F4.c_num_lt
  have hFracLe : (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f) ≤ 45425 :=
    Proof.F4.pade_frac_le_45425 hfLe
  refine stepGoto envM4 Captured.body_4 146 b4S146 hWf146 b4_146_run ?_ (fun hWf147 => ?_)
  · refine ⟨by change 65536 ≤ m4; omega,
      by change 3 * f < 18446744073709551616; omega,
      by change 2 * 65536 < 18446744073709551616; exact Proof.F4.c_2q_lt,
      by change 2 * 65536 + f < 18446744073709551616; rw [h2q]; omega,
      by change 3 * f * (2 * 65536 + f) < 18446744073709551616; exact Nat.lt_of_le_of_lt hProd1 Proof.F4.c_prod1_lt,
      by change 3 * f * (2 * 65536 + f) * 65536 < 18446744073709551616; exact hNumLnLt,
      by change 6 * 65536 < 18446744073709551616; exact Proof.F4.c_6q_lt,
      by change 6 * 65536 * 65536 < 18446744073709551616; exact Proof.F4.c_6q2_lt,
      by change 6 * 65536 < 18446744073709551616; exact Proof.F4.c_6q_lt,
      by change 6 * 65536 * f < 18446744073709551616; rw [h6q]; omega,
      by change 6 * 65536 * 65536 + 6 * 65536 * f < 18446744073709551616; rw [h6q2, h6q]; omega,
      by change f * f < 18446744073709551616; omega,
      by change 6 * 65536 * 65536 + 6 * 65536 * f + f * f < 18446744073709551616; rw [h6q2, h6q]; omega,
      by change decide (6 * 65536 * 65536 + 6 * 65536 * f + f * f = 0) = false
         rw [h6q2, h6q]; exact decide_eq_false (by omega),
      trivial⟩
  · have hkMul : k4 * 45426 ≤ 15 * 45426 := Nat.mul_le_mul_right 45426 hk4Le
    refine stepGoto envM4 Captured.body_4 147 b4S147 hWf147 rfl
      ⟨by change 0 < 6 * 65536 * 65536 + 6 * 65536 * f + f * f; rw [h6q2, h6q]; omega,
       by change k4 * 45426 < 18446744073709551616; exact Nat.lt_of_le_of_lt hkMul Proof.F4.c_k4_lt,
       by change k4 * 45426 + (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f) < 18446744073709551616
          exact Nat.lt_of_le_of_lt (Nat.add_le_add hkMul hFracLe) Proof.F4.c_ln_lt,
       trivial⟩
      (fun hWf148 => ?_)
    refine rebindScalar_exec envM4 Captured.body_4 148 300 26 .i64 _ b4S148 _ _ hWf148 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnvLn : envM4.setNat 26
        (DScalar.evalN envM4 (.bin .add (.bin .mul (.var 38 .i64) (.lit (45426#128).toNat .i64 false))
          (.bin .div (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false)
            (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))
            (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))
              (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))
            (.lit (65536#128).toNat .i64 false))
            (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))
              (.lit (65536#128).toNat .i64 false))
              (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))
                (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))
              (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))
                (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))))))) =
        envM4.setNat 26 ln_q16 :=
      congrArg (envM4.setNat 26) hLnEq
    rw [hEnvLn] at hW ⊢
    refine dropNatVar_under_exec _ Captured.body_4 148 38 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 37 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 36 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 35 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 34 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 33 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 32 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 31 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 148 30 _ 26 ln_q16 b4S148 _ (by omega) hW rfl (fun hW => ?_)
    exact exec_b4_bb148 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max (Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) htmin htmax (Proof.F4.lnQ16_le_max _) rfl hW

private theorem exec_b4_bb143 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 m3 k3 : Nat) (hk3Le : k3 ≤ 14) :
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let envM3 := (((((((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1).setNat 33 m2).setNat 34 k2).setNat 35 m3).setNat 36 k3
    (k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) →
    SlotsWf envM3 b4S143 →
    Executes Captured.body_4 (mkState 143 0 (evalSlots envM3 b4S143))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m4 k4 envM3 ⟨hk4Le, hm4Lo, hm4Hi, hLnEq⟩ hWf143
  let envM4 := (envM3.setNat 37 m4).setNat 38 k4
  refine stepBranch envM3 Captured.body_4 143 b4S143 hWf143 rfl ⟨shlOk_lit1 (k := 17) (by omega), trivial⟩
    (fun hGe hWf144 => ?_) (fun hLt hWf145 => ?_)
  · have hGeN : m3 ≥ 131072 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM3 17 (by omega), Proof.F4.pow2_17] at hGe
      change decide (m3 ≥ 131072) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m3 1 = m4 := by simp [m4, hGeN]
    have hkEq : k3 + 1 = k4 := by simp [k4, hGeN]
    refine stepGoto envM3 Captured.body_4 144 _ hWf144 rfl
      ⟨by change 1 < 64; omega, by change k3 + 1 < 18446744073709551616; omega, trivial⟩
      (fun hWf146 => ?_)
    refine rebindScalar_exec envM3 Captured.body_4 146 304 37 .i64 _ _ _ _ hWf146 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 146 310 38 .i64 _ b4S146 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM3.setNat 37 (DScalar.evalN envM3 (.bin .shr (.var 35 .i64) (.lit (1#128).toNat .i32 true)))).setNat 38
        (DScalar.evalN (envM3.setNat 37 (DScalar.evalN envM3 (.bin .shr (.var 35 .i64) (.lit (1#128).toNat .i32 true))))
          (.bin .add (.var 36 .i64) (.lit (1#128).toNat .i64 false)))) = envM4 :=
      calc (envM3.setNat 37 (Nat.shiftRight m3 1)).setNat 38 (k3 + 1)
          = (envM3.setNat 37 m4).setNat 38 (k3 + 1) := by rw [hmEq]
        _ = envM4 := congrArg ((envM3.setNat 37 m4).setNat 38) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb146 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 m4 k4 hk4Le hm4Lo hm4Hi hLnEq hW2
  · have hLtN : ¬ (m3 ≥ 131072) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM3 17 (by omega), Proof.F4.pow2_17] at hLt
      change decide (m3 ≥ 131072) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m3 = m4 := by simp [m4, hLtN]
    have hkEq : k3 = k4 := by simp [k4, hLtN]
    refine stepGoto envM3 Captured.body_4 145 _ hWf145 rfl trivial (fun hWf146 => ?_)
    refine rebindScalar_exec envM3 Captured.body_4 146 304 37 .i64 _ _ _ _ hWf146 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 146 310 38 .i64 _ b4S146 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM3.setNat 37 (DScalar.evalN envM3 (.var 35 .i64))).setNat 38
        (DScalar.evalN (envM3.setNat 37 (DScalar.evalN envM3 (.var 35 .i64))) (.var 36 .i64))) = envM4 :=
      calc (envM3.setNat 37 m3).setNat 38 k3
          = (envM3.setNat 37 m4).setNat 38 k3 := by rw [hmEq]
        _ = envM4 := congrArg ((envM3.setNat 37 m4).setNat 38) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb146 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 m4 k4 hk4Le hm4Lo hm4Hi hLnEq hW2

private theorem exec_b4_bb140 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 : Nat) (hk2Le : k2 ≤ 12) :
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let envM2 := (((((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1).setNat 33 m2).setNat 34 k2
    (k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) →
    SlotsWf envM2 b4S140 →
    Executes Captured.body_4 (mkState 140 0 (evalSlots envM2 b4S140))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m3 k3 m4 k4 envM2 hTail hWf140
  have hk3Le : k3 ≤ 14 := by dsimp only [k3]; split <;> omega
  let envM3 := (envM2.setNat 35 m3).setNat 36 k3
  refine stepBranch envM2 Captured.body_4 140 b4S140 hWf140 rfl ⟨shlOk_lit1 (k := 18) (by omega), trivial⟩
    (fun hGe hWf141 => ?_) (fun hLt hWf142 => ?_)
  · have hGeN : m2 ≥ 262144 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM2 18 (by omega), Proof.F4.pow2_18] at hGe
      change decide (m2 ≥ 262144) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m2 2 = m3 := by simp [m3, hGeN]
    have hkEq : k2 + 2 = k3 := by simp [k3, hGeN]
    refine stepGoto envM2 Captured.body_4 141 _ hWf141 rfl
      ⟨by change 2 < 64; omega, by change k2 + 2 < 18446744073709551616; omega, trivial⟩
      (fun hWf143 => ?_)
    refine rebindScalar_exec envM2 Captured.body_4 143 304 35 .i64 _ _ _ _ hWf143 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 143 310 36 .i64 _ b4S143 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM2.setNat 35 (DScalar.evalN envM2 (.bin .shr (.var 33 .i64) (.lit (2#128).toNat .i32 true)))).setNat 36
        (DScalar.evalN (envM2.setNat 35 (DScalar.evalN envM2 (.bin .shr (.var 33 .i64) (.lit (2#128).toNat .i32 true))))
          (.bin .add (.var 34 .i64) (.lit (2#128).toNat .i64 false)))) = envM3 :=
      calc (envM2.setNat 35 (Nat.shiftRight m2 2)).setNat 36 (k2 + 2)
          = (envM2.setNat 35 m3).setNat 36 (k2 + 2) := by rw [hmEq]
        _ = envM3 := congrArg ((envM2.setNat 35 m3).setNat 36) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb143 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 hk3Le hTail hW2
  · have hLtN : ¬ (m2 ≥ 262144) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM2 18 (by omega), Proof.F4.pow2_18] at hLt
      change decide (m2 ≥ 262144) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m2 = m3 := by simp [m3, hLtN]
    have hkEq : k2 = k3 := by simp [k3, hLtN]
    refine stepGoto envM2 Captured.body_4 142 _ hWf142 rfl trivial (fun hWf143 => ?_)
    refine rebindScalar_exec envM2 Captured.body_4 143 304 35 .i64 _ _ _ _ hWf143 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 143 310 36 .i64 _ b4S143 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM2.setNat 35 (DScalar.evalN envM2 (.var 33 .i64))).setNat 36
        (DScalar.evalN (envM2.setNat 35 (DScalar.evalN envM2 (.var 33 .i64))) (.var 34 .i64))) = envM3 :=
      calc (envM2.setNat 35 m2).setNat 36 k2
          = (envM2.setNat 35 m3).setNat 36 k2 := by rw [hmEq]
        _ = envM3 := congrArg ((envM2.setNat 35 m3).setNat 36) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb143 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 hk3Le hTail hW2

private theorem exec_b4_bb137 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 : Nat) (hk1Le : k1 ≤ 8) :
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let envM1 := (((b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1
    (k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) →
    SlotsWf envM1 b4S137 →
    Executes Captured.body_4 (mkState 137 0 (evalSlots envM1 b4S137))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m2 k2 m3 k3 m4 k4 envM1 hTail hWf137
  have hk2Le : k2 ≤ 12 := by dsimp only [k2]; split <;> omega
  let envM2 := (envM1.setNat 33 m2).setNat 34 k2
  refine stepBranch envM1 Captured.body_4 137 b4S137 hWf137 rfl ⟨shlOk_lit1 (k := 20) (by omega), trivial⟩
    (fun hGe hWf138 => ?_) (fun hLt hWf139 => ?_)
  · have hGeN : m1 ≥ 1048576 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM1 20 (by omega), Proof.F4.pow2_20] at hGe
      change decide (m1 ≥ 1048576) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m1 4 = m2 := by simp [m2, hGeN]
    have hkEq : k1 + 4 = k2 := by simp [k2, hGeN]
    refine stepGoto envM1 Captured.body_4 138 _ hWf138 rfl
      ⟨by change 4 < 64; omega, by change k1 + 4 < 18446744073709551616; omega, trivial⟩
      (fun hWf140 => ?_)
    refine rebindScalar_exec envM1 Captured.body_4 140 304 33 .i64 _ _ _ _ hWf140 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 140 310 34 .i64 _ b4S140 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM1.setNat 33 (DScalar.evalN envM1 (.bin .shr (.var 31 .i64) (.lit (4#128).toNat .i32 true)))).setNat 34
        (DScalar.evalN (envM1.setNat 33 (DScalar.evalN envM1 (.bin .shr (.var 31 .i64) (.lit (4#128).toNat .i32 true))))
          (.bin .add (.var 32 .i64) (.lit (4#128).toNat .i64 false)))) = envM2 :=
      calc (envM1.setNat 33 (Nat.shiftRight m1 4)).setNat 34 (k1 + 4)
          = (envM1.setNat 33 m2).setNat 34 (k1 + 4) := by rw [hmEq]
        _ = envM2 := congrArg ((envM1.setNat 33 m2).setNat 34) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb140 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 hk2Le hTail hW2
  · have hLtN : ¬ (m1 ≥ 1048576) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM1 20 (by omega), Proof.F4.pow2_20] at hLt
      change decide (m1 ≥ 1048576) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m1 = m2 := by simp [m2, hLtN]
    have hkEq : k1 = k2 := by simp [k2, hLtN]
    refine stepGoto envM1 Captured.body_4 139 _ hWf139 rfl trivial (fun hWf140 => ?_)
    refine rebindScalar_exec envM1 Captured.body_4 140 304 33 .i64 _ _ _ _ hWf140 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 140 310 34 .i64 _ b4S140 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM1.setNat 33 (DScalar.evalN envM1 (.var 31 .i64))).setNat 34
        (DScalar.evalN (envM1.setNat 33 (DScalar.evalN envM1 (.var 31 .i64))) (.var 32 .i64))) = envM2 :=
      calc (envM1.setNat 33 m1).setNat 34 k1
          = (envM1.setNat 33 m2).setNat 34 k1 := by rw [hmEq]
        _ = envM2 := congrArg ((envM1.setNat 33 m2).setNat 34) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb140 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 hk2Le hTail hW2

private theorem exec_b4_bb134 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hGtN : ¬ (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ≤ 65536)) :
    let m0 := Spec.minNat (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) Spec.LN_X_MAX_Q16
    let envM0 := (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0
    SlotsWf envM0 b4S134 →
    Executes Captured.body_4 (mkState 134 0 (evalSlots envM0 b4S134))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m0 envM0 hWf134
  let arg_q16 := b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  have hm0Lo : 65536 < m0 := by dsimp only [m0, Spec.minNat, Spec.LN_X_MAX_Q16]; split <;> omega
  have hm0Hi : m0 ≤ 4294967295 := by dsimp only [m0, Spec.minNat, Spec.LN_X_MAX_Q16]; split <;> omega
  let m1 := if m0 ≥ 16777216 then Nat.shiftRight m0 8 else m0
  let k1 := if m0 ≥ 16777216 then 8 else 0
  have hNorm := Proof.F4.ln_norm_spec m0 hm0Lo hm0Hi
  have hk1Le : k1 ≤ 8 := by dsimp only [k1]; split <;> omega
  have hTail : let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
      let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
      let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
      let k3 := if m2 ≥ 262144 then k2 + 2 else k2
      let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
      let k4 := if m3 ≥ 131072 then k3 + 1 else k3
      k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) := by
    refine ⟨hNorm.1, hNorm.2.1, hNorm.2.2.1, ?_⟩
    unfold Spec.lnQ16Model
    simp only [Spec.Q16_ONE, Spec.LN2_Q16, show ¬ (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ≤ 65536) from hGtN, ↓reduceIte]; rfl
  let envM1 := (envM0.setNat 31 m1).setNat 32 k1
  refine stepBranch envM0 Captured.body_4 134 b4S134 hWf134 rfl ⟨shlOk_lit1 (k := 24) (by omega), trivial⟩
    (fun hGe hWf135 => ?_) (fun hLt hWf136 => ?_)
  · have hGeN : m0 ≥ 16777216 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM0 24 (by omega), Proof.F4.pow2_24] at hGe
      change decide (m0 ≥ 16777216) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m0 8 = m1 := by simp [m1, hGeN]
    have hkEq : 8 = k1 := by simp [k1, hGeN]
    refine stepGoto envM0 Captured.body_4 135 _ hWf135 rfl
      ⟨by change 8 < 64; omega, by change 0 + 8 < 18446744073709551616; omega, trivial⟩
      (fun hWf137 => ?_)
    refine rebindScalar_exec envM0 Captured.body_4 137 304 31 .i64 _ _ _ _ hWf137 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 137 310 32 .i64 _ b4S137 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM0.setNat 31 (DScalar.evalN envM0 (.bin .shr (.var 30 .i64) (.lit (8#128).toNat .i32 true)))).setNat 32
        (DScalar.evalN (envM0.setNat 31 (DScalar.evalN envM0 (.bin .shr (.var 30 .i64) (.lit (8#128).toNat .i32 true))))
          (.bin .add (.lit (0#128).toNat .i64 false) (.lit (8#128).toNat .i64 false)))) = envM1 :=
      calc (envM0.setNat 31 (Nat.shiftRight m0 8)).setNat 32 8
          = (envM0.setNat 31 m1).setNat 32 8 := by rw [hmEq]
        _ = envM1 := congrArg ((envM0.setNat 31 m1).setNat 32) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb137 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 hk1Le hTail hW2
  · have hLtN : ¬ (m0 ≥ 16777216) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM0 24 (by omega), Proof.F4.pow2_24] at hLt
      change decide (m0 ≥ 16777216) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m0 = m1 := by simp [m1, hLtN]
    have hkEq : 0 = k1 := by simp [k1, hLtN]
    refine stepGoto envM0 Captured.body_4 136 _ hWf136 rfl trivial (fun hWf137 => ?_)
    refine rebindScalar_exec envM0 Captured.body_4 137 304 31 .i64 _ _ _ _ hWf137 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 137 310 32 .i64 _ b4S137 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM0.setNat 31 (DScalar.evalN envM0 (.var 30 .i64))).setNat 32
        (DScalar.evalN (envM0.setNat 31 (DScalar.evalN envM0 (.var 30 .i64))) (.lit (0#128).toNat .i64 false))) = envM1 :=
      calc (envM0.setNat 31 m0).setNat 32 0
          = (envM0.setNat 31 m1).setNat 32 0 := by rw [hmEq]
        _ = envM1 := congrArg ((envM0.setNat 31 m1).setNat 32) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb137 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 hk1Le hTail hW2

private theorem exec_b4_bb131 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hGtN : ¬ (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ≤ 65536))
    (hWf131 : SlotsWf (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S131) :
    Executes Captured.body_4
      (mkState 131 0 (evalSlots (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S131))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env6 := b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let arg_q16 := b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let m0 := Spec.minNat arg_q16 Spec.LN_X_MAX_Q16
  let envM0 := env6.setNat 30 m0
  refine stepBranch env6 Captured.body_4 131 b4S131 hWf131 rfl trivial
    (fun hLt hWf132 => ?_) (fun hGe hWf133 => ?_)
  · have hLtN : arg_q16 < 4294967295 := by change decide (arg_q16 < 4294967295) = true at hLt; exact of_decide_eq_true hLt
    have hm0Eq : arg_q16 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hLtN]
    refine stepGoto env6 Captured.body_4 132 _ hWf132 rfl trivial (fun hWf134 => ?_)
    refine rebindScalar_exec env6 Captured.body_4 134 304 30 .i64 _ b4S134 _ _ hWf134 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env6.setNat 30 (DScalar.evalN env6 d2Arg) = envM0 := congrArg (env6.setNat 30) hm0Eq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb134 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hGtN hW
  · have hGeN : ¬ (arg_q16 < 4294967295) := by change decide (arg_q16 < 4294967295) = false at hGe; exact of_decide_eq_false hGe
    have hm0Eq : 4294967295 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hGeN]
    refine stepGoto env6 Captured.body_4 133 _ hWf133 rfl trivial (fun hWf134 => ?_)
    refine rebindScalar_exec env6 Captured.body_4 134 304 30 .i64 _ b4S134 _ _ hWf134 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env6.setNat 30 (DScalar.evalN env6 (.lit (4294967295#128).toNat .i64 false)) = envM0 :=
      congrArg (env6.setNat 30) hm0Eq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb134 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hGtN hW

private theorem b4_128_p1 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 128).take 19) b4S128 [] = some (b4S128_a, b4G128_a) := rfl
private theorem b4_128_p2 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 128).drop 19) b4S128_a b4G128_a = some (b4S128_b, b4G128_b) := rfl
private theorem b4_128_cond :
    dEvalPrim Captured.body_4.locals b4S128_b (.move { localId := 299, projection := [] }) = some (.bool b4B128, b4S129) := rfl
private theorem b4_128_run :
    runBlock Captured.body_4 128 b4S128 = some (.goto 129 b4S129 (b4G128_b ++ [.assertEq b4B128 false])) :=
  runBlock_assert_by_chunks2 Captured.body_4 128 19
    b4S128 b4S128_a b4S128_b b4S129 b4G128_a b4G128_b
    (.move { localId := 299, projection := [] }) false 129 b4B128
    ⟨rfl, rfl⟩ b4_128_p1 b4_128_p2 b4_128_cond

private theorem exec_b4_bb128 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf128 : SlotsWf (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S128) :
    Executes Captured.body_4
      (mkState 128 0 (evalSlots (b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S128))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env6 := b4S2Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let w_tbtt := Spec.wTbttModel t_rem bi_c
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * w_tbtt) 16
  let arg_q16 := (bpw_q16 * kappa_c) / sigma_c
  let ln_q16 := Spec.lnQ16Model arg_q16
  let envLn := b4S2EnvLn is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 := Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  have hWBounds : 16384 ≤ w_tbtt ∧ w_tbtt ≤ 65536 := Proof.F0.wTbtt_bounds t_rem bi_c
  have hBetBounds : 256 ≤ beta_c ∧ beta_c ≤ 4096 := Proof.F0.clampNat_bounds beta 256 4096 (by decide)
  have hKapLe : kappa_c ≤ 1000000 := by dsimp only [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US]; split <;> omega
  have hPLe : p_q10 ≤ 870 := by dsimp only [p_q10, Spec.P_UL_Q10, Spec.P_DL_Q10]; cases is_ul <;> decide
  have hBpMulLe : beta_c * p_q10 ≤ 4096 * 870 := Nat.mul_le_mul hBetBounds.2 hPLe
  have hBpLe : bp_q16 ≤ 222720 := by
    dsimp only [bp_q16]; rw [Proof.F4.shr_eq_div_pow]
    change (beta_c * p_q10) / 16 ≤ 222720; exact Nat.le_trans (Nat.div_le_div_right hBpMulLe) c_bp_div_le
  have hBpwMulLe : bp_q16 * w_tbtt ≤ 222720 * 65536 := Nat.mul_le_mul hBpLe hWBounds.2
  have hBpwLe : bpw_q16 ≤ 222720 := by
    dsimp only [bpw_q16]; rw [Proof.F4.shr_eq_div_pow]
    change (bp_q16 * w_tbtt) / 65536 ≤ 222720; exact Nat.le_trans (Nat.div_le_div_right hBpwMulLe) c_bpw_div_le
  have hNumLe : bpw_q16 * kappa_c ≤ 222720 * 1000000 := Nat.mul_le_mul hBpwLe hKapLe
  refine stepGoto env6 Captured.body_4 128 b4S128 hWf128 b4_128_run
    ⟨by change beta_c * p_q10 < 18446744073709551616; exact Nat.lt_of_le_of_lt hBpMulLe c_bp_lt,
     by change 4 < 64; omega,
     by change bp_q16 * w_tbtt < 18446744073709551616; exact Nat.lt_of_le_of_lt hBpwMulLe c_bpw_lt,
     by change 16 < 64; omega,
     by change bpw_q16 * kappa_c < 18446744073709551616; exact Nat.lt_of_le_of_lt hNumLe c_num_tw_lt,
     by change decide (sigma_c = 0) = false; exact decide_eq_false (by omega),
     trivial⟩
    (fun hWf129 => ?_)
  refine stepBranch env6 Captured.body_4 129 b4S129 hWf129 rfl
    ⟨by change 0 < sigma_c; omega, trivial⟩
    (fun hArgLe hWf130 => ?_) (fun hArgGt hWf131 => ?_)
  · have hLeN : arg_q16 ≤ 65536 := by change decide (arg_q16 ≤ 65536) = true at hArgLe; exact of_decide_eq_true hArgLe
    have hLnEq : 0 = ln_q16 := by simp [ln_q16, Spec.lnQ16Model, Spec.Q16_ONE, hLeN]
    refine stepGoto env6 Captured.body_4 130 _ hWf130 rfl trivial (fun hWf148 => ?_)
    refine rebindScalar_exec env6 Captured.body_4 148 300 26 .i64 _ b4S148 _ _ hWf148 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env6.setNat 26 (DScalar.evalN env6 (.lit (0#128).toNat .i64 false)) = envLn :=
      congrArg (env6.setNat 26) hLnEq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb148 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max (Spec.lnQ16Model (b4S2Arg is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) htmin htmax (Proof.F4.lnQ16_le_max _) rfl hW
  · have hGtN : ¬ (arg_q16 ≤ 65536) := by change decide (arg_q16 ≤ 65536) = false at hArgGt; exact of_decide_eq_false hArgGt
    exact exec_b4_bb131 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hGtN hWf131

private theorem exec_b4_bb125 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
    let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
    let env5 := ((b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c).setNat 24 p_q10
    SlotsWf env5 b4S125 →
    Executes Captured.body_4 (mkState 125 0 (evalSlots env5 b4S125))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro kappa_c p_q10 env5 hWf125
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  let env6 := env5.setNat 25 base_shift
  refine stepBranch env5 Captured.body_4 125 b4S125 hWf125 rfl trivial
    (fun h1sT hWf126 => ?_) (fun h1sF hWf127 => ?_)
  · have hT : is_1s = true := by change is_1s = true at h1sT; exact h1sT
    have hEq : sigma_c = base_shift := by simp [base_shift, hT]
    refine stepGoto env5 Captured.body_4 126 _ hWf126 rfl trivial (fun hWf128 => ?_)
    refine rebindScalar_exec env5 Captured.body_4 128 282 25 .i64 _ b4S128 _ _ hWf128 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env5.setNat 25 (DScalar.evalN env5 (.var 12 .i64)) = env6 := congrArg (env5.setNat 25) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb128 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hF : is_1s = false := by change is_1s = false at h1sF; exact h1sF
    have hEq : Nat.shiftRight sigma_c 1 = base_shift := by simp [base_shift, hF]
    refine stepGoto env5 Captured.body_4 127 _ hWf127 rfl ⟨by change 1 < 64; omega, trivial⟩ (fun hWf128 => ?_)
    refine rebindScalar_exec env5 Captured.body_4 128 282 25 .i64 _ b4S128 _ _ hWf128 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env5.setNat 25 (DScalar.evalN env5 (.bin .shr (.var 12 .i64) (.lit (1#128).toNat .i32 true))) = env6 :=
      congrArg (env5.setNat 25) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb128 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb122 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
    let env4 := (b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c
    SlotsWf env4 b4S122 →
    Executes Captured.body_4 (mkState 122 0 (evalSlots env4 b4S122))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro kappa_c env4 hWf122
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let env5 := env4.setNat 24 p_q10
  refine stepBranch env4 Captured.body_4 122 b4S122 hWf122 rfl trivial
    (fun hUlT hWf123 => ?_) (fun hUlF hWf124 => ?_)
  · have hT : is_ul = true := by change is_ul = true at hUlT; exact hUlT
    have hEq : 870 = p_q10 := by simp [p_q10, Spec.P_UL_Q10, hT]
    refine stepGoto env4 Captured.body_4 123 _ hWf123 rfl trivial (fun hWf125 => ?_)
    refine rebindScalar_exec env4 Captured.body_4 125 280 24 .i64 _ b4S125 _ _ hWf125 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env4.setNat 24 (DScalar.evalN env4 (.lit (870#128).toNat .i64 false)) = env5 :=
      congrArg (env4.setNat 24) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb125 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hF : is_ul = false := by change is_ul = false at hUlF; exact hUlF
    have hEq : 563 = p_q10 := by simp [p_q10, Spec.P_DL_Q10, hF]
    refine stepGoto env4 Captured.body_4 124 _ hWf124 rfl trivial (fun hWf125 => ?_)
    refine rebindScalar_exec env4 Captured.body_4 125 280 24 .i64 _ b4S125 _ _ hWf125 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env4.setNat 24 (DScalar.evalN env4 (.lit (563#128).toNat .i64 false)) = env5 :=
      congrArg (env4.setNat 24) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb125 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb116 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
    let env4 := (b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c
    SlotsWf env4 b4S116 →
    Executes Captured.body_4 (mkState 116 0 (evalSlots env4 b4S116))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro kappa_c env4 hWf116
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let w_tbtt := Spec.wTbttModel t_rem bi_c
  have hWBounds : 16384 ≤ w_tbtt ∧ w_tbtt ≤ 65536 := Proof.F0.wTbtt_bounds t_rem bi_c
  refine stepBranch env4 Captured.body_4 116 b4S116 hWf116 rfl trivial
    (fun hLt _ => by change decide (w_tbtt < 16384) = true at hLt; have := of_decide_eq_true hLt; omega)
    (fun _ hWf118 => ?_)
  refine stepBranch env4 Captured.body_4 118 _ hWf118 rfl trivial
    (fun hGt _ => by change decide (w_tbtt > 65536) = true at hGt; have := of_decide_eq_true hGt; omega)
    (fun _ hWf120 => ?_)
  refine stepGoto env4 Captured.body_4 120 _ hWf120 rfl trivial (fun hWf121 => ?_)
  refine stepGoto env4 Captured.body_4 121 _ hWf121 rfl trivial (fun hWf122 => ?_)
  exact exec_b4_bb122 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf122

private theorem exec_b4_bb113 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf113 : SlotsWf (b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S113) :
    Executes Captured.body_4
      (mkState 113 0 (evalSlots (b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S113))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env3 := b4S2Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let env4 := env3.setNat 23 kappa_c
  refine stepBranch env3 Captured.body_4 113 b4S113 hWf113 rfl trivial
    (fun hLt hWf114 => ?_) (fun hGe hWf115 => ?_)
  · have h1 : kappa < 1000000 := by change decide (kappa < 1000000) = true at hLt; exact of_decide_eq_true hLt
    have hEq : kappa = kappa_c := by simp [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US, h1]
    refine stepGoto env3 Captured.body_4 114 _ hWf114 rfl trivial (fun hWf116 => ?_)
    refine rebindScalar_exec env3 Captured.body_4 116 264 23 .i64 _ b4S116 _ _ hWf116 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env3.setNat 23 (DScalar.evalN env3 (.var 7 .i64)) = env4 := congrArg (env3.setNat 23) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb116 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h1 : ¬ (kappa < 1000000) := by change decide (kappa < 1000000) = false at hGe; exact of_decide_eq_false hGe
    have hEq : 1000000 = kappa_c := by simp [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US, h1]
    refine stepGoto env3 Captured.body_4 115 _ hWf115 rfl trivial (fun hWf116 => ?_)
    refine rebindScalar_exec env3 Captured.body_4 116 264 23 .i64 _ b4S116 _ _ hWf116 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env3.setNat 23 (DScalar.evalN env3 (.lit (1000000#128).toNat .i64 false)) = env4 :=
      congrArg (env3.setNat 23) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb116 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb109 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hNotLt : ¬ (beta < 256)) :
    let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let t_rem := Spec.tRemProjModel t_now t_nom bi_c
    let w_tbtt := Spec.wTbttModel t_rem bi_c
    let env2 := (((b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 15 w_tbtt).setNat 20 (Spec.minNat t_min t_max)).setNat 21 (Spec.maxNat t_min t_max)
    SlotsWf env2 b4S109 →
    Executes Captured.body_4 (mkState 109 0 (evalSlots env2 b4S109))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro bi_c sigma_c t_nom t_rem w_tbtt env2 hWf109
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let env3 := env2.setNat 22 beta_c
  refine stepBranch env2 Captured.body_4 109 b4S109 hWf109 rfl trivial
    (fun hGt hWf110 => ?_) (fun hLe hWf111 => ?_)
  · have h2 : beta > 4096 := by change decide (beta > 4096) = true at hGt; exact of_decide_eq_true hGt
    have hEq : 4096 = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, Spec.BETA_MAX_Q10_DEFAULT, hNotLt, h2]
    refine stepGoto env2 Captured.body_4 110 _ hWf110 rfl trivial (fun hWf112 => ?_)
    refine stepGoto env2 Captured.body_4 112 _ hWf112 rfl trivial (fun hWf113 => ?_)
    refine rebindScalar_exec env2 Captured.body_4 113 254 22 .i64 _ b4S113 _ _ hWf113 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env2.setNat 22 (DScalar.evalN env2 (.lit (4096#128).toNat .i64 false)) = env3 :=
      congrArg (env2.setNat 22) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb113 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h2 : ¬ (beta > 4096) := by change decide (beta > 4096) = false at hLe; exact of_decide_eq_false hLe
    have hEq : beta = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, Spec.BETA_MAX_Q10_DEFAULT, hNotLt, h2]
    refine stepGoto env2 Captured.body_4 111 _ hWf111 rfl trivial (fun hWf112 => ?_)
    refine stepGoto env2 Captured.body_4 112 _ hWf112 rfl trivial (fun hWf113 => ?_)
    refine rebindScalar_exec env2 Captured.body_4 113 254 22 .i64 _ b4S113 _ _ hWf113 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env2.setNat 22 (DScalar.evalN env2 (.var 6 .i64)) = env3 :=
      congrArg (env2.setNat 22) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb113 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb107 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let t_rem := Spec.tRemProjModel t_now t_nom bi_c
    let w_tbtt := Spec.wTbttModel t_rem bi_c
    let env2 := (((b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 15 w_tbtt).setNat 20 (Spec.minNat t_min t_max)).setNat 21 (Spec.maxNat t_min t_max)
    SlotsWf env2 b4S107 →
    Executes Captured.body_4 (mkState 107 0 (evalSlots env2 b4S107))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro bi_c sigma_c t_nom t_rem w_tbtt env2 hWf107
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let env3 := env2.setNat 22 beta_c
  refine stepBranch env2 Captured.body_4 107 b4S107 hWf107 rfl trivial
    (fun hLt hWf108 => ?_) (fun hGe hWf109 => ?_)
  · have h1 : beta < 256 := by change decide (beta < 256) = true at hLt; exact of_decide_eq_true hLt
    have hEq : 256 = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, h1]
    refine stepGoto env2 Captured.body_4 108 _ hWf108 rfl trivial (fun hWf113 => ?_)
    refine rebindScalar_exec env2 Captured.body_4 113 254 22 .i64 _ b4S113 _ _ hWf113 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env2.setNat 22 (DScalar.evalN env2 (.lit (256#128).toNat .i64 false)) = env3 :=
      congrArg (env2.setNat 22) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb113 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hNotLt : ¬ (beta < 256) := by change decide (beta < 256) = false at hGe; exact of_decide_eq_false hGe
    exact exec_b4_bb109 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hNotLt hWf109

private theorem exec_b4_bb101 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let t_rem := Spec.tRemProjModel t_now t_nom bi_c
    let w_tbtt := Spec.wTbttModel t_rem bi_c
    let env2 := (((b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 15 w_tbtt).setNat 20 (Spec.minNat t_min t_max)).setNat 21 (Spec.maxNat t_min t_max)
    SlotsWf env2 b4S101 →
    Executes Captured.body_4 (mkState 101 0 (evalSlots env2 b4S101))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro bi_c sigma_c t_nom t_rem w_tbtt env2 hWf101
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 := Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  refine stepBranch env2 Captured.body_4 101 b4S101 hWf101 rfl trivial
    (fun hLt _ => by change decide (sigma_c < 2000) = true at hLt; have := of_decide_eq_true hLt; omega)
    (fun _ hWf103 => ?_)
  refine stepBranch env2 Captured.body_4 103 _ hWf103 rfl trivial
    (fun hGt _ => by change decide (sigma_c > 40000) = true at hGt; have := of_decide_eq_true hGt; omega)
    (fun _ hWf105 => ?_)
  refine stepGoto env2 Captured.body_4 105 _ hWf105 rfl trivial (fun hWf106 => ?_)
  refine stepGoto env2 Captured.body_4 106 _ hWf106 rfl trivial (fun hWf107 => ?_)
  exact exec_b4_bb107 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf107

private theorem exec_b4_bb98 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let t_rem := Spec.tRemProjModel t_now t_nom bi_c
    let w_tbtt := Spec.wTbttModel t_rem bi_c
    let env1 := ((b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 15 w_tbtt).setNat 20 (Spec.minNat t_min t_max)
    SlotsWf env1 b4S98 →
    Executes Captured.body_4 (mkState 98 0 (evalSlots env1 b4S98))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro bi_c sigma_c t_nom t_rem w_tbtt env1 hWf98
  let hi := Spec.maxNat t_min t_max
  let env2 := env1.setNat 21 hi
  refine stepBranch env1 Captured.body_4 98 b4S98 hWf98 rfl trivial
    (fun hGt hWf99 => ?_) (fun hLe hWf100 => ?_)
  · have h1 : t_min > t_max := by change decide (t_min > t_max) = true at hGt; exact of_decide_eq_true hGt
    have hEq : t_min = hi := by simp [hi, Spec.maxNat, h1]
    refine stepGoto env1 Captured.body_4 99 _ hWf99 rfl trivial (fun hWf101 => ?_)
    refine rebindScalar_exec env1 Captured.body_4 101 238 21 .i64 _ b4S101 _ _ hWf101 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env1.setNat 21 (DScalar.evalN env1 (.var 9 .i64)) = env2 := congrArg (env1.setNat 21) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb101 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h1 : ¬ (t_min > t_max) := by change decide (t_min > t_max) = false at hLe; exact of_decide_eq_false hLe
    have hEq : t_max = hi := by simp [hi, Spec.maxNat, h1]
    refine stepGoto env1 Captured.body_4 100 _ hWf100 rfl trivial (fun hWf101 => ?_)
    refine rebindScalar_exec env1 Captured.body_4 101 238 21 .i64 _ b4S101 _ _ hWf101 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env1.setNat 21 (DScalar.evalN env1 (.var 10 .i64)) = env2 := congrArg (env1.setNat 21) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb101 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_step2 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf95 : SlotsWf (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S95) :
    Executes Captured.body_4
      (mkState 95 0 (evalSlots (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S95))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envBase := b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let w_tbtt := Spec.wTbttModel t_rem bi_c
  let lo := Spec.minNat t_min t_max
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  have hRemInv := Proof.F0.tRemProj_invariants t_now t_nom bi_c (by omega)
  have hRemBounds : 1 ≤ t_rem ∧ t_rem ≤ bi_c := ⟨hRemInv.1, hRemInv.2.1⟩
  have hWEq : 16384 + (49152 * t_rem) / bi_c = w_tbtt := by
    dsimp only [w_tbtt]; unfold Spec.wTbttModel; dsimp only [Spec.BI_US_MIN, Spec.BI_US_MAX]
    rw [clampNat_id hBiBounds.1 hBiBounds.2, clampNat_id hRemBounds.1 hRemBounds.2]; rfl
  let env1 := (envBase.setNat 15 w_tbtt).setNat 20 lo
  have hDivLe : 49152 * t_rem / bi_c ≤ 49152 := by
    calc 49152 * t_rem / bi_c ≤ (49152 * bi_c) / bi_c :=
          Nat.div_le_div_right (Nat.mul_le_mul_left 49152 hRemBounds.2)
      _ = 49152 := Nat.mul_div_cancel 49152 (by omega)
  refine stepBranch envBase Captured.body_4 95 b4S95 hWf95 rfl
    ⟨by change 0 < bi_c; omega,
     by change 16384 + (49152 * t_rem) / bi_c < 18446744073709551616; omega,
     trivial⟩
    (fun hLt hWf96 => ?_) (fun hGe hWf97 => ?_)
  · have h1 : t_min < t_max := by change decide (t_min < t_max) = true at hLt; exact of_decide_eq_true hLt
    have hLoEq : t_min = lo := by simp [lo, Spec.minNat, h1]
    refine stepGoto envBase Captured.body_4 96 _ hWf96 rfl trivial (fun hWf98 => ?_)
    refine rebindScalar_exec envBase Captured.body_4 98 206 15 .i64 _ _ _ _ hWf98 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 98 232 20 .i64 _ b4S98 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envBase.setNat 15 (DScalar.evalN envBase (.bin .add (.lit (16384#128).toNat .i64 false)
        (.bin .div (.bin .mul (.lit (49152#128).toNat .i64 false) (.var 14 .i64)) (.var 11 .i64))))).setNat 20
        (DScalar.evalN (envBase.setNat 15 (DScalar.evalN envBase (.bin .add (.lit (16384#128).toNat .i64 false)
          (.bin .div (.bin .mul (.lit (49152#128).toNat .i64 false) (.var 14 .i64)) (.var 11 .i64))))) (.var 9 .i64))) = env1 :=
      calc (envBase.setNat 15 (16384 + (49152 * t_rem) / bi_c)).setNat 20 t_min
          = (envBase.setNat 15 w_tbtt).setNat 20 t_min := by rw [hWEq]
        _ = env1 := congrArg ((envBase.setNat 15 w_tbtt).setNat 20) hLoEq
    rw [hEnv] at hW2 ⊢; exact exec_b4_bb98 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW2
  · have h1 : ¬ (t_min < t_max) := by change decide (t_min < t_max) = false at hGe; exact of_decide_eq_false hGe
    have hLoEq : t_max = lo := by simp [lo, Spec.minNat, h1]
    refine stepGoto envBase Captured.body_4 97 _ hWf97 rfl trivial (fun hWf98 => ?_)
    refine rebindScalar_exec envBase Captured.body_4 98 206 15 .i64 _ _ _ _ hWf98 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 98 232 20 .i64 _ b4S98 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envBase.setNat 15 (DScalar.evalN envBase (.bin .add (.lit (16384#128).toNat .i64 false)
        (.bin .div (.bin .mul (.lit (49152#128).toNat .i64 false) (.var 14 .i64)) (.var 11 .i64))))).setNat 20
        (DScalar.evalN (envBase.setNat 15 (DScalar.evalN envBase (.bin .add (.lit (16384#128).toNat .i64 false)
          (.bin .div (.bin .mul (.lit (49152#128).toNat .i64 false) (.var 14 .i64)) (.var 11 .i64))))) (.var 10 .i64))) = env1 :=
      calc (envBase.setNat 15 (16384 + (49152 * t_rem) / bi_c)).setNat 20 t_max
          = (envBase.setNat 15 w_tbtt).setNat 20 t_max := by rw [hWEq]
        _ = env1 := congrArg ((envBase.setNat 15 w_tbtt).setNat 20) hLoEq
    rw [hEnv] at hW2 ⊢; exact exec_b4_bb98 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW2

/-! ### Part 2: Mid-Section `t_rem_proj` + `w_tbtt` (`bb76 -> bb95`) -/

private theorem exec_b4_bb94 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf94 : SlotsWf (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S94) :
    Executes Captured.body_4
      (mkState 94 0 (evalSlots (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S94))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envR := b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  have hRemInv := Proof.F0.tRemProj_invariants t_now t_nom bi_c (by omega)
  have hRemBounds : 1 ≤ t_rem ∧ t_rem ≤ bi_c := ⟨hRemInv.1, hRemInv.2.1⟩
  refine stepGoto envR Captured.body_4 94 b4S94 hWf94 rfl
    ⟨by change 49152 * t_rem < 18446744073709551616; omega,
     by change decide (bi_c = 0) = false; exact decide_eq_false (by omega),
     trivial⟩
    (fun hWf95 => exec_b4_step2 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf95)

private theorem exec_b4_bb88 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf88 : SlotsWf (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S88) :
    Executes Captured.body_4
      (mkState 88 0 (evalSlots (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S88))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envR := b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  have hRemInv := Proof.F0.tRemProj_invariants t_now t_nom bi_c (by omega)
  have hRemBounds : 1 ≤ t_rem ∧ t_rem ≤ bi_c := ⟨hRemInv.1, hRemInv.2.1⟩
  refine stepBranch envR Captured.body_4 88 b4S88 hWf88 rfl trivial
    (fun hLt _ => by change decide (t_rem < 1) = true at hLt; have := of_decide_eq_true hLt; omega)
    (fun _ hWf90 => ?_)
  refine stepBranch envR Captured.body_4 90 _ hWf90 rfl trivial
    (fun hGt _ => by change decide (t_rem > bi_c) = true at hGt; have := of_decide_eq_true hGt; omega)
    (fun _ hWf92 => ?_)
  refine stepGoto envR Captured.body_4 92 _ hWf92 rfl trivial (fun hWf93 => ?_)
  refine stepGoto envR Captured.body_4 93 _ hWf93 rfl trivial (fun hWf94 => ?_)
  exact exec_b4_bb94 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf94

private theorem exec_b4_bb82 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf82 : SlotsWf (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S82) :
    Executes Captured.body_4
      (mkState 82 0 (evalSlots (b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S82))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envR := b4BaseEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  refine stepBranch envR Captured.body_4 82 b4S82 hWf82 rfl trivial
    (fun hLt _ => by change decide (bi_c < 1000) = true at hLt; have := of_decide_eq_true hLt; omega)
    (fun _ hWf84 => ?_)
  refine stepBranch envR Captured.body_4 84 _ hWf84 rfl trivial
    (fun hGt _ => by change decide (bi_c > 1024000) = true at hGt; have := of_decide_eq_true hGt; omega)
    (fun _ hWf86 => ?_)
  refine stepGoto envR Captured.body_4 86 _ hWf86 rfl trivial (fun hWf87 => ?_)
  refine stepGoto envR Captured.body_4 87 _ hWf87 rfl trivial (fun hWf88 => ?_)
  exact exec_b4_bb88 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf88

private theorem exec_b4_bb80 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    ¬ (bi_c - t_now % bi_c > t_nom % bi_c) →
    SlotsWf (b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S80 →
    Executes Captured.body_4
      (mkState 80 0 (evalSlots (b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S80))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro bi_c sigma_c t_nom hLeN hWf80
  let envMid := b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let envR := envMid.setNat 14 t_rem
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  have hBiNe : (bi_c == 0) = false := by cases h : bi_c with | zero => omega | succ _ => rfl
  have hMod1 : t_now % bi_c < bi_c := Nat.mod_lt t_now (by omega)
  have hMod2 : t_nom % bi_c < bi_c := Nat.mod_lt t_nom (by omega)
  have hEq : bi_c - (t_nom % bi_c - (bi_c - t_now % bi_c)) = t_rem := by
    dsimp only [t_rem]; unfold Spec.tRemProjModel; simp [hBiNe, hLeN]
  refine stepGoto envMid Captured.body_4 80 b4S80 hWf80 rfl
    ⟨by change bi_c - t_now % bi_c ≤ t_nom % bi_c; omega,
     by change t_nom % bi_c - (bi_c - t_now % bi_c) ≤ bi_c; omega,
     trivial⟩
    (fun hWf81 => ?_)
  refine stepGoto envMid Captured.body_4 81 _ hWf81 rfl trivial (fun hWf82 => ?_)
  refine rebindScalar_exec envMid Captured.body_4 82 181 14 .i64 _ b4S82 _ _ hWf82 rfl rfl rfl rfl rfl (fun hW => ?_)
  have hEnv : envMid.setNat 14 (DScalar.evalN envMid (.bin .sub (.var 11 .i64)
      (.bin .sub (.bin .rem (.var 13 .i64) (.var 11 .i64))
        (.bin .sub (.var 11 .i64) (.bin .rem (.var 3 .i64) (.var 11 .i64)))))) = envR :=
    congrArg (envMid.setNat 14) hEq
  rw [hEnv] at hW ⊢
  exact exec_b4_bb82 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb78 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf78 : SlotsWf (b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S78) :
    Executes Captured.body_4
      (mkState 78 0 (evalSlots (b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S78))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envMid := b4MidEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  let t_rem := Spec.tRemProjModel t_now t_nom bi_c
  let envR := envMid.setNat 14 t_rem
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  have hBiNe : (bi_c == 0) = false := by cases h : bi_c with | zero => omega | succ _ => rfl
  refine stepBranch envMid Captured.body_4 78 b4S78 hWf78 rfl
    ⟨by change 0 < bi_c; omega, trivial⟩
    (fun hGt hWf79 => ?_) (fun hLe hWf80 => ?_)
  · have hGtN : bi_c - t_now % bi_c > t_nom % bi_c := by
      change decide (bi_c - t_now % bi_c > t_nom % bi_c) = true at hGt; exact of_decide_eq_true hGt
    have hEq : bi_c - t_now % bi_c - t_nom % bi_c = t_rem := by
      dsimp only [t_rem]; unfold Spec.tRemProjModel; simp [hBiNe, hGtN]
    refine stepGoto envMid Captured.body_4 79 _ hWf79 rfl
      ⟨by change t_nom % bi_c ≤ bi_c - t_now % bi_c; omega, trivial⟩
      (fun hWf81 => ?_)
    refine stepGoto envMid Captured.body_4 81 _ hWf81 rfl trivial (fun hWf82 => ?_)
    refine rebindScalar_exec envMid Captured.body_4 82 181 14 .i64 _ b4S82 _ _ hWf82 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : envMid.setNat 14 (DScalar.evalN envMid (.bin .sub (.bin .sub (.var 11 .i64)
        (.bin .rem (.var 3 .i64) (.var 11 .i64))) (.bin .rem (.var 13 .i64) (.var 11 .i64)))) = envR :=
      congrArg (envMid.setNat 14) hEq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb82 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hLeN : ¬ (bi_c - t_now % bi_c > t_nom % bi_c) := by
      change decide (bi_c - t_now % bi_c > t_nom % bi_c) = false at hLe; exact of_decide_eq_false hLe
    exact exec_b4_bb80 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hLeN hWf80

theorem exec_b4_mid (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let envMid := (((ttEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 11 bi_c).setNat 12 sigma_c).setNat 13 t_nom
    SlotsWf envMid b4S76 →
    Executes Captured.body_4 (mkState 76 0 (evalSlots envMid b4S76))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro bi_c sigma_c t_nom envMid hWf76
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  have hMod1 : t_now % bi_c < bi_c := Nat.mod_lt t_now (by omega)
  refine stepGoto envMid Captured.body_4 76 b4S76 hWf76 rfl
    ⟨by change decide (bi_c = 0) = false; exact decide_eq_false (by omega), trivial⟩
    (fun hWf77 => ?_)
  refine stepGoto envMid Captured.body_4 77 _ hWf77 rfl
    ⟨by change 0 < bi_c; omega,
     by change t_now % bi_c ≤ bi_c; omega,
     by change decide (bi_c = 0) = false; exact decide_eq_false (by omega),
     trivial⟩
    (fun hWf78 => exec_b4_bb78 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf78)

end Proof.F6

end
end
