module
prelude
import Init.Omega
public import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.MarkerCrate
import Proof.MirExec
import Proof.F0_TRemProj
import Proof.F4_LnQ16

@[expose] public section
noncomputable section

set_option maxRecDepth 4096

namespace Proof.F5

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 3: `compute_tail_time_with_weight_us` (63 BBs, 159 locals) -/

private def twEnv (is_ul is_1s : Bool) (mu sigma beta kappa w t_min t_max : Nat) : DEnv :=
  { natVar := fun i => match i with
      | 3 => mu | 4 => sigma | 5 => beta | 6 => kappa | 7 => w | 8 => t_min | 9 => t_max | _ => 0
    boolVar := fun i => match i with | 1 => is_ul | 2 => is_1s | _ => false }

private def twArgs : List DVal :=
  [.bool (.var 1), .bool (.var 2), .scalar (.var 3 .i64), .scalar (.var 4 .i64),
   .scalar (.var 5 .i64), .scalar (.var 6 .i64), .scalar (.var 7 .i64),
   .scalar (.var 8 .i64), .scalar (.var 9 .i64)]

private def dBp : DScalar :=
  .bin .shr (.bin .mul (.var 13 .i64) (.var 16 .i64)) (.lit (4#128).toNat .i32 true)
private def dBpw : DScalar :=
  .bin .shr (.bin .mul dBp (.var 15 .i64)) (.lit (16#128).toNat .i32 true)
private def dNum : DScalar :=
  .bin .mul dBpw (.var 14 .i64)
private def dArg : DScalar :=
  .bin .div dNum (.var 12 .i64)

private def b3S0 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)), .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead
]
private def b3S3 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)), .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead
]
private def b3S6 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)),
  .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S12 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .val (.scalar (.var 4 .i64)),
  .val (.scalar (.lit (2000#128).toNat .i64 false)), .val (.scalar (.lit (40000#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S18 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .val (.scalar (.var 5 .i64)),
  .val (.scalar (.lit (256#128).toNat .i64 false)), .val (.scalar (.lit (4096#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S21 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.lit (1000000#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S27 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.lit (16384#128).toNat .i64 false)),
  .val (.scalar (.lit (65536#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead
]
private def b3S30 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead
]
private def b3S33 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S39 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .dead, .dead, .val (.scalar dBp), .dead, .dead, .dead, .val (.scalar dBpw),
  .dead, .dead, .dead, .val (.scalar dNum), .dead, .dead, .val (.scalar dArg), .dead, .dead, .uninit, .uninit,
  .val (.scalar dArg), .uninit, .dead, .val (.scalar (.var 19 .i64)), .val (.scalar dArg),
  .val (.scalar (.lit (4294967295#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead
]
private def b3S42 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .dead, .dead, .val (.scalar dBp), .dead, .dead, .dead, .val (.scalar dBpw),
  .dead, .dead, .dead, .val (.scalar dNum), .dead, .dead, .val (.scalar dArg), .dead, .dead, .uninit, .uninit,
  .val (.scalar dArg), .uninit, .dead, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .val (.unit), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S45 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .dead, .dead, .val (.scalar dBp), .dead, .dead, .dead, .val (.scalar dBpw),
  .dead, .dead, .dead, .val (.scalar dNum), .dead, .dead, .val (.scalar dArg), .dead, .dead, .uninit, .uninit,
  .val (.scalar dArg), .uninit, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S48 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .dead, .dead, .val (.scalar dBp), .dead, .dead, .dead, .val (.scalar dBpw),
  .dead, .dead, .dead, .val (.scalar dNum), .dead, .dead, .val (.scalar dArg), .dead, .dead, .uninit, .uninit,
  .val (.scalar dArg), .uninit, .dead, .val (.scalar (.var 24 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 25 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.unit), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S51 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .dead, .dead, .val (.scalar dBp), .dead, .dead, .dead, .val (.scalar dBpw),
  .dead, .dead, .dead, .val (.scalar dNum), .dead, .dead, .val (.scalar dArg), .dead, .dead, .uninit, .uninit,
  .val (.scalar dArg), .uninit, .dead, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 27 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.unit), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]
private def b3S53 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 11 .i64)), .dead, .dead,
  .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 13 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 14 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 15 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 16 .i64)), .dead,
  .val (.scalar (.var 17 .i64)), .dead, .dead, .val (.scalar dBp), .dead, .dead, .dead, .val (.scalar dBpw),
  .dead, .dead, .dead, .val (.scalar dNum), .dead, .dead, .val (.scalar dArg), .dead, .dead, .uninit,
  .val (.scalar (.var 28 .i64)), .val (.scalar dArg), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private theorem c_bp_div_le : (4096 * 870) / 16 ≤ 222720 := by decide
private theorem c_bpw_div_le : (222720 * 65536) / 65536 ≤ 222720 := by decide
private theorem c_mstar_div_le : (40000 * 726816) / 65536 ≤ 443613 := by decide
private theorem c_bp_lt : 4096 * 870 < 18446744073709551616 := by decide
private theorem c_bpw_lt : 222720 * 65536 < 18446744073709551616 := by decide
private theorem c_num_tw_lt : 222720 * 1000000 < 18446744073709551616 := by decide
private theorem c_mstar_mul_lt : 40000 * 726816 < 18446744073709551616 := by decide

private def twEnv4 (is_ul is_1s : Bool) (mu sigma beta kappa w t_min t_max : Nat) : DEnv :=
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  ((((twEnv is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 10 lo).setNat 11 hi).setNat 12 sigma_c).setNat 13 beta_c

private def twEnv8 (is_ul is_1s : Bool) (mu sigma beta kappa w t_min t_max : Nat) : DEnv :=
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let w_c := Spec.clampNat w Spec.W_MIN_Q16 Spec.Q16_ONE
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  ((((twEnv4 is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 14 kappa_c).setNat 15 w_c).setNat 16 p_q10).setNat 17 base_shift

private def twArg (is_ul : Bool) (sigma beta kappa w : Nat) : Nat :=
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let w_c := Spec.clampNat w Spec.W_MIN_Q16 Spec.Q16_ONE
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * w_c) 16
  (bpw_q16 * kappa_c) / sigma_c

private def twEnvLn (is_ul is_1s : Bool) (mu sigma beta kappa w t_min t_max : Nat) : DEnv :=
  (twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 28
    (Spec.lnQ16Model (twArg is_ul sigma beta kappa w))

private theorem exec_b3_bb53 (is_ul is_1s : Bool)
    (mu sigma beta kappa w t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hLnLe : ln_q16 ≤ 726816)
    (hLnEq : ln_q16 = Spec.lnQ16Model (twArg is_ul sigma beta kappa w))
    (hWf53 : SlotsWf ((twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 28 ln_q16) b3S53) :
    Executes Captured.body_3
      (mkState 53 0 (evalSlots ((twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 28 ln_q16) b3S53))
      (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
  let envLn := (twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 28 ln_q16
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
  let total_margin := base_shift + m_star
  have hHiLt : hi < 18446744073709551616 := by
    dsimp only [hi, Spec.maxNat]; dsimp only [Proof.MirExec.u64Mod] at htmin htmax; split <;> omega
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 :=
    Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  have hBaseLe : base_shift ≤ 40000 := by
    dsimp only [base_shift]
    cases is_1s
    · rw [Proof.F4.shr_eq_div_pow]; change sigma_c / 2 ≤ 40000; omega
    · exact hSigBounds.2
  have hMStarMulLe : sigma_c * ln_q16 ≤ 40000 * 726816 := Nat.mul_le_mul hSigBounds.2 hLnLe
  have hMStarLe : m_star ≤ 443613 := by
    dsimp only [m_star]
    rw [Proof.F4.shr_eq_div_pow]
    change (sigma_c * ln_q16) / 65536 ≤ 443613
    exact Nat.le_trans (Nat.div_le_div_right hMStarMulLe) c_mstar_div_le
  have hModelEq : Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin := by
    unfold Spec.tailTimeWithWeightModel; dsimp only
    change (if mu ≥ hi ∨ hi - mu ≤ base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (twArg is_ul sigma beta kappa w)) 16 then hi
      else if mu + (base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (twArg is_ul sigma beta kappa w)) 16) < lo then lo
      else mu + (base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (twArg is_ul sigma beta kappa w)) 16)) = _
    rw [← hLnEq]
  refine stepBranch envLn Captured.body_3 53 b3S53 hWf53 rfl
    ⟨by change sigma_c * ln_q16 < 18446744073709551616; exact Nat.lt_of_le_of_lt hMStarMulLe c_mstar_mul_lt,
     by change 16 < 64; omega,
     by change base_shift + m_star < 18446744073709551616; omega,
     trivial⟩
    (fun hMuGe hWf54 => ?_) (fun hMuLt hWf55 => ?_)
  · have hGeN : mu ≥ hi := by change decide (mu ≥ hi) = true at hMuGe; exact of_decide_eq_true hMuGe
    refine stepGoto envLn Captured.body_3 54 _ hWf54 rfl trivial (fun hWf57 => ?_)
    refine stepGoto envLn Captured.body_3 57 _ hWf57 rfl trivial (fun hWf62 => ?_)
    refine stepRet envLn Captured.body_3 62 _ hWf62 rfl trivial ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 hi⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)⟩
    rw [hModelEq]; simp only [hGeN, true_or, ↓reduceIte]
  · have hLtN : ¬ (mu ≥ hi) := by change decide (mu ≥ hi) = false at hMuLt; exact of_decide_eq_false hMuLt
    refine stepBranch envLn Captured.body_3 55 _ hWf55 rfl
      ⟨by change mu ≤ hi; omega, trivial⟩
      (fun hDiffLe hWf56 => ?_) (fun hDiffGt hWf58 => ?_)
    · have hLeN : hi - mu ≤ total_margin := by
        change decide (hi - mu ≤ total_margin) = true at hDiffLe; exact of_decide_eq_true hDiffLe
      refine stepGoto envLn Captured.body_3 56 _ hWf56 rfl trivial (fun hWf57 => ?_)
      refine stepGoto envLn Captured.body_3 57 _ hWf57 rfl trivial (fun hWf62 => ?_)
      refine stepRet envLn Captured.body_3 62 _ hWf62 rfl trivial ?_
      change Val.scalar ⟨.i64, false, BitVec.ofNat 128 hi⟩ =
        Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)⟩
      rw [hModelEq]; simp only [hLeN, or_true, ↓reduceIte]
    · have hGtN : ¬ (hi - mu ≤ total_margin) := by
        change decide (hi - mu ≤ total_margin) = false at hDiffGt; exact of_decide_eq_false hDiffGt
      refine stepBranch envLn Captured.body_3 58 _ hWf58 rfl
        ⟨by change mu + total_margin < 18446744073709551616; omega, trivial⟩
        (fun hTotLt hWf59 => ?_) (fun hTotGe hWf60 => ?_)
      · have hTLtN : mu + total_margin < lo := by
          change decide (mu + total_margin < lo) = true at hTotLt; exact of_decide_eq_true hTotLt
        refine stepGoto envLn Captured.body_3 59 _ hWf59 rfl trivial (fun hWf61 => ?_)
        refine stepGoto envLn Captured.body_3 61 _ hWf61 rfl trivial (fun hWf62 => ?_)
        refine stepRet envLn Captured.body_3 62 _ hWf62 rfl trivial ?_
        change Val.scalar ⟨.i64, false, BitVec.ofNat 128 lo⟩ =
          Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)⟩
        rw [hModelEq]; simp only [hLtN, hGtN, or_self, ↓reduceIte, hTLtN]
      · have hTGeN : ¬ (mu + total_margin < lo) := by
          change decide (mu + total_margin < lo) = false at hTotGe; exact of_decide_eq_false hTotGe
        refine stepGoto envLn Captured.body_3 60 _ hWf60 rfl trivial (fun hWf61 => ?_)
        refine stepGoto envLn Captured.body_3 61 _ hWf61 rfl trivial (fun hWf62 => ?_)
        refine stepRet envLn Captured.body_3 62 _ hWf62 rfl trivial ?_
        change Val.scalar ⟨.i64, false, BitVec.ofNat 128 (mu + total_margin)⟩ =
          Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)⟩
        rw [hModelEq]; simp only [hLtN, hGtN, or_self, ↓reduceIte, hTGeN]

private theorem exec_b3_bb51 (is_ul is_1s : Bool)
    (mu sigma beta kappa w t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 m3 k3 m4 k4 : Nat)
    (hk4Le : k4 ≤ 15) (hm4Lo : 65536 ≤ m4) (hm4Hi : m4 ≤ 131071)
    (hLnEq : k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (twArg is_ul sigma beta kappa w)) :
    let envM4 := (((((((((twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max).setNat 19 m0).setNat 20 m1).setNat 21 k1).setNat 22 m2).setNat 23 k2).setNat 24 m3).setNat 25 k3).setNat 26 m4).setNat 27 k4
    SlotsWf envM4 b3S51 →
    Executes Captured.body_3 (mkState 51 0 (evalSlots envM4 b3S51))
      (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
  intro envM4 hWf51
  let ln_q16 := Spec.lnQ16Model (twArg is_ul sigma beta kappa w)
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
  refine stepGoto envM4 Captured.body_3 51 b3S51 hWf51 rfl ?_ (fun hWf52 => ?_)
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
    refine stepGoto envM4 Captured.body_3 52 _ hWf52 rfl
      ⟨by change 0 < 6 * 65536 * 65536 + 6 * 65536 * f + f * f; rw [h6q2, h6q]; omega,
       by change k4 * 45426 < 18446744073709551616; exact Nat.lt_of_le_of_lt hkMul Proof.F4.c_k4_lt,
       by change k4 * 45426 + (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f) < 18446744073709551616
          exact Nat.lt_of_le_of_lt (Nat.add_le_add hkMul hFracLe) Proof.F4.c_ln_lt,
       trivial⟩
      (fun hWf53 => ?_)
    refine rebindScalar_exec envM4 Captured.body_3 53 78 28 .i64 _ b3S53 _ _ hWf53 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnvLn : envM4.setNat 28
        (DScalar.evalN envM4 (.bin .add (.bin .mul (.var 27 .i64) (.lit (45426#128).toNat .i64 false))
          (.bin .div (.bin .mul (.bin .mul (.bin .mul (.lit (3#128).toNat .i64 false)
            (.bin .sub (.var 26 .i64) (.lit (65536#128).toNat .i64 false)))
            (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))
              (.bin .sub (.var 26 .i64) (.lit (65536#128).toNat .i64 false))))
            (.lit (65536#128).toNat .i64 false))
            (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))
              (.lit (65536#128).toNat .i64 false))
              (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false))
                (.bin .sub (.var 26 .i64) (.lit (65536#128).toNat .i64 false))))
              (.bin .mul (.bin .sub (.var 26 .i64) (.lit (65536#128).toNat .i64 false))
                (.bin .sub (.var 26 .i64) (.lit (65536#128).toNat .i64 false))))))) =
        envM4.setNat 28 ln_q16 :=
      congrArg (envM4.setNat 28) hLnEq
    rw [hEnvLn] at hW ⊢
    refine dropNatVar_under_exec _ Captured.body_3 53 27 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 26 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 25 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 24 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 23 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 22 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 21 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 20 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_3 53 19 _ 28 ln_q16 b3S53 _ (by omega) hW rfl (fun hW => ?_)
    exact exec_b3_bb53 is_ul is_1s mu sigma beta kappa w t_min t_max (Spec.lnQ16Model (twArg is_ul sigma beta kappa w)) htmin htmax (Proof.F4.lnQ16_le_max _) rfl hW

private theorem exec_b3_bb33 (is_ul is_1s : Bool)
    (mu sigma beta kappa w t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf33 : SlotsWf (twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max) b3S33) :
    Executes Captured.body_3
      (mkState 33 0 (evalSlots (twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max) b3S33))
      (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
  let env8 := twEnv8 is_ul is_1s mu sigma beta kappa w t_min t_max
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let w_c := Spec.clampNat w Spec.W_MIN_Q16 Spec.Q16_ONE
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * w_c) 16
  let arg_q16 := (bpw_q16 * kappa_c) / sigma_c
  let ln_q16 := Spec.lnQ16Model arg_q16
  let envLn := twEnvLn is_ul is_1s mu sigma beta kappa w t_min t_max
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 :=
    Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  have hBetBounds : 256 ≤ beta_c ∧ beta_c ≤ 4096 :=
    Proof.F0.clampNat_bounds beta 256 4096 (by decide)
  have hKapLe : kappa_c ≤ 1000000 := by
    dsimp only [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US]; split <;> omega
  have hWBounds : 16384 ≤ w_c ∧ w_c ≤ 65536 :=
    Proof.F0.clampNat_bounds w 16384 65536 (by decide)
  have hPLe : p_q10 ≤ 870 := by
    dsimp only [p_q10, Spec.P_UL_Q10, Spec.P_DL_Q10]; cases is_ul <;> decide
  have hBpMulLe : beta_c * p_q10 ≤ 4096 * 870 := Nat.mul_le_mul hBetBounds.2 hPLe
  have hBpLe : bp_q16 ≤ 222720 := by
    dsimp only [bp_q16]; rw [Proof.F4.shr_eq_div_pow]
    change (beta_c * p_q10) / 16 ≤ 222720; exact Nat.le_trans (Nat.div_le_div_right hBpMulLe) c_bp_div_le
  have hBpwMulLe : bp_q16 * w_c ≤ 222720 * 65536 := Nat.mul_le_mul hBpLe hWBounds.2
  have hBpwLe : bpw_q16 ≤ 222720 := by
    dsimp only [bpw_q16]; rw [Proof.F4.shr_eq_div_pow]
    change (bp_q16 * w_c) / 65536 ≤ 222720; exact Nat.le_trans (Nat.div_le_div_right hBpwMulLe) c_bpw_div_le
  have hNumLe : bpw_q16 * kappa_c ≤ 222720 * 1000000 := Nat.mul_le_mul hBpwLe hKapLe
  refine stepGoto env8 Captured.body_3 33 b3S33 hWf33 rfl
    ⟨by change beta_c * p_q10 < 18446744073709551616; exact Nat.lt_of_le_of_lt hBpMulLe c_bp_lt,
     by change 4 < 64; omega,
     by change bp_q16 * w_c < 18446744073709551616; exact Nat.lt_of_le_of_lt hBpwMulLe c_bpw_lt,
     by change 16 < 64; omega,
     by change bpw_q16 * kappa_c < 18446744073709551616; exact Nat.lt_of_le_of_lt hNumLe c_num_tw_lt,
     by change decide (sigma_c = 0) = false; exact decide_eq_false (by omega),
     trivial⟩
    (fun hWf34 => ?_)
  refine stepBranch env8 Captured.body_3 34 _ hWf34 rfl
    ⟨by change 0 < sigma_c; omega, trivial⟩
    (fun hArgLe hWf35 => ?_) (fun hArgGt hWf36 => ?_)
  · have hLeN : arg_q16 ≤ 65536 := by
      change decide (arg_q16 ≤ 65536) = true at hArgLe; exact of_decide_eq_true hArgLe
    have hLnEq : 0 = ln_q16 := by simp [ln_q16, Spec.lnQ16Model, Spec.Q16_ONE, hLeN]
    refine stepGoto env8 Captured.body_3 35 _ hWf35 rfl trivial (fun hWf53 => ?_)
    refine rebindScalar_exec env8 Captured.body_3 53 78 28 .i64 _ b3S53 _ _ hWf53 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env8.setNat 28 (DScalar.evalN env8 (.lit (0#128).toNat .i64 false)) = envLn :=
      congrArg (env8.setNat 28) hLnEq
    rw [hEnv] at hW ⊢; exact exec_b3_bb53 is_ul is_1s mu sigma beta kappa w t_min t_max (Spec.lnQ16Model (twArg is_ul sigma beta kappa w)) htmin htmax (Proof.F4.lnQ16_le_max _) rfl hW
  · have hGtN : ¬ (arg_q16 ≤ 65536) := by
      change decide (arg_q16 ≤ 65536) = false at hArgGt; exact of_decide_eq_false hArgGt
    let m0 := Spec.minNat arg_q16 Spec.LN_X_MAX_Q16
    have hm0Lo : 65536 < m0 := by dsimp only [m0, Spec.minNat, Spec.LN_X_MAX_Q16]; split <;> omega
    have hm0Hi : m0 ≤ 4294967295 := by dsimp only [m0, Spec.minNat, Spec.LN_X_MAX_Q16]; split <;> omega
    let m1 := if m0 ≥ 16777216 then Nat.shiftRight m0 8 else m0
    let k1 := if m0 ≥ 16777216 then 8 else 0
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    have hNorm := Proof.F4.ln_norm_spec m0 hm0Lo hm0Hi
    have hk4Le : k4 ≤ 15 := hNorm.1
    have hk1Le : k1 ≤ 8 := by dsimp only [k1]; split <;> omega
    have hk2Le : k2 ≤ 12 := by dsimp only [k2]; split <;> omega
    have hk3Le : k3 ≤ 14 := by dsimp only [k3]; split <;> omega
    have hm4Lo : 65536 ≤ m4 := hNorm.2.1
    have hm4Hi : m4 ≤ 131071 := hNorm.2.2.1
    have hLnEq : k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (twArg is_ul sigma beta kappa w) := by
      unfold Spec.lnQ16Model
      simp only [Spec.Q16_ONE, Spec.LN2_Q16, show ¬ (twArg is_ul sigma beta kappa w ≤ 65536) from hGtN, ↓reduceIte]; rfl
    let envM0 := env8.setNat 19 m0
    let envM1 := (envM0.setNat 20 m1).setNat 21 k1
    let envM2 := (envM1.setNat 22 m2).setNat 23 k2
    let envM3 := (envM2.setNat 24 m3).setNat 25 k3
    let envM4 := (envM3.setNat 26 m4).setNat 27 k4
    have hBB48 : SlotsWf envM3 b3S48 →
        Executes Captured.body_3 (mkState 48 0 (evalSlots envM3 b3S48))
          (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
      intro hWf48
      refine stepBranch envM3 Captured.body_3 48 b3S48 hWf48 rfl ⟨shlOk_lit1 (k := 17) (by omega), trivial⟩
        (fun hGe hWf49 => ?_) (fun hLt hWf50 => ?_)
      · have hGeN : m3 ≥ 131072 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 envM3 17 (by omega), Proof.F4.pow2_17] at hGe
          change decide (m3 ≥ 131072) = true at hGe; exact of_decide_eq_true hGe
        have hmEq : Nat.shiftRight m3 1 = m4 := by simp [m4, hGeN]
        have hkEq : k3 + 1 = k4 := by simp [k4, hGeN]
        refine stepGoto envM3 Captured.body_3 49 _ hWf49 rfl
          ⟨by change 1 < 64; omega, by change k3 + 1 < 18446744073709551616; omega, trivial⟩
          (fun hWf51 => ?_)
        refine rebindScalar_exec envM3 Captured.body_3 51 82 26 .i64 _ _ _ _ hWf51 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 51 88 27 .i64 _ b3S51 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM3.setNat 26 (DScalar.evalN envM3 (.bin .shr (.var 24 .i64) (.lit (1#128).toNat .i32 true)))).setNat 27
            (DScalar.evalN (envM3.setNat 26 (DScalar.evalN envM3 (.bin .shr (.var 24 .i64) (.lit (1#128).toNat .i32 true))))
              (.bin .add (.var 25 .i64) (.lit (1#128).toNat .i64 false)))) = envM4 :=
          calc (envM3.setNat 26 (Nat.shiftRight m3 1)).setNat 27 (k3 + 1)
              = (envM3.setNat 26 m4).setNat 27 (k3 + 1) := by rw [hmEq]
            _ = envM4 := congrArg ((envM3.setNat 26 m4).setNat 27) hkEq
        rw [hEnv] at hW2 ⊢
        exact exec_b3_bb51 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 m4 k4 hk4Le hm4Lo hm4Hi hLnEq hW2
      · have hLtN : ¬ (m3 ≥ 131072) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 envM3 17 (by omega), Proof.F4.pow2_17] at hLt
          change decide (m3 ≥ 131072) = false at hLt; exact of_decide_eq_false hLt
        have hmEq : m3 = m4 := by simp [m4, hLtN]
        have hkEq : k3 = k4 := by simp [k4, hLtN]
        refine stepGoto envM3 Captured.body_3 50 _ hWf50 rfl trivial (fun hWf51 => ?_)
        refine rebindScalar_exec envM3 Captured.body_3 51 82 26 .i64 _ _ _ _ hWf51 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 51 88 27 .i64 _ b3S51 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM3.setNat 26 (DScalar.evalN envM3 (.var 24 .i64))).setNat 27
            (DScalar.evalN (envM3.setNat 26 (DScalar.evalN envM3 (.var 24 .i64))) (.var 25 .i64))) = envM4 :=
          calc (envM3.setNat 26 m3).setNat 27 k3
              = (envM3.setNat 26 m4).setNat 27 k3 := by rw [hmEq]
            _ = envM4 := congrArg ((envM3.setNat 26 m4).setNat 27) hkEq
        rw [hEnv] at hW2 ⊢
        exact exec_b3_bb51 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 m4 k4 hk4Le hm4Lo hm4Hi hLnEq hW2
    have hBB45 : SlotsWf envM2 b3S45 →
        Executes Captured.body_3 (mkState 45 0 (evalSlots envM2 b3S45))
          (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
      intro hWf45
      refine stepBranch envM2 Captured.body_3 45 b3S45 hWf45 rfl ⟨shlOk_lit1 (k := 18) (by omega), trivial⟩
        (fun hGe hWf46 => ?_) (fun hLt hWf47 => ?_)
      · have hGeN : m2 ≥ 262144 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 envM2 18 (by omega), Proof.F4.pow2_18] at hGe
          change decide (m2 ≥ 262144) = true at hGe; exact of_decide_eq_true hGe
        have hmEq : Nat.shiftRight m2 2 = m3 := by simp [m3, hGeN]
        have hkEq : k2 + 2 = k3 := by simp [k3, hGeN]
        refine stepGoto envM2 Captured.body_3 46 _ hWf46 rfl
          ⟨by change 2 < 64; omega, by change k2 + 2 < 18446744073709551616; omega, trivial⟩
          (fun hWf48 => ?_)
        refine rebindScalar_exec envM2 Captured.body_3 48 82 24 .i64 _ _ _ _ hWf48 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 48 88 25 .i64 _ b3S48 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM2.setNat 24 (DScalar.evalN envM2 (.bin .shr (.var 22 .i64) (.lit (2#128).toNat .i32 true)))).setNat 25
            (DScalar.evalN (envM2.setNat 24 (DScalar.evalN envM2 (.bin .shr (.var 22 .i64) (.lit (2#128).toNat .i32 true))))
              (.bin .add (.var 23 .i64) (.lit (2#128).toNat .i64 false)))) = envM3 :=
          calc (envM2.setNat 24 (Nat.shiftRight m2 2)).setNat 25 (k2 + 2)
              = (envM2.setNat 24 m3).setNat 25 (k2 + 2) := by rw [hmEq]
            _ = envM3 := congrArg ((envM2.setNat 24 m3).setNat 25) hkEq
        rw [hEnv] at hW2 ⊢; exact hBB48 hW2
      · have hLtN : ¬ (m2 ≥ 262144) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 envM2 18 (by omega), Proof.F4.pow2_18] at hLt
          change decide (m2 ≥ 262144) = false at hLt; exact of_decide_eq_false hLt
        have hmEq : m2 = m3 := by simp [m3, hLtN]
        have hkEq : k2 = k3 := by simp [k3, hLtN]
        refine stepGoto envM2 Captured.body_3 47 _ hWf47 rfl trivial (fun hWf48 => ?_)
        refine rebindScalar_exec envM2 Captured.body_3 48 82 24 .i64 _ _ _ _ hWf48 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 48 88 25 .i64 _ b3S48 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM2.setNat 24 (DScalar.evalN envM2 (.var 22 .i64))).setNat 25
            (DScalar.evalN (envM2.setNat 24 (DScalar.evalN envM2 (.var 22 .i64))) (.var 23 .i64))) = envM3 :=
          calc (envM2.setNat 24 m2).setNat 25 k2
              = (envM2.setNat 24 m3).setNat 25 k2 := by rw [hmEq]
            _ = envM3 := congrArg ((envM2.setNat 24 m3).setNat 25) hkEq
        rw [hEnv] at hW2 ⊢; exact hBB48 hW2
    have hBB42 : SlotsWf envM1 b3S42 →
        Executes Captured.body_3 (mkState 42 0 (evalSlots envM1 b3S42))
          (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
      intro hWf42
      refine stepBranch envM1 Captured.body_3 42 b3S42 hWf42 rfl ⟨shlOk_lit1 (k := 20) (by omega), trivial⟩
        (fun hGe hWf43 => ?_) (fun hLt hWf44 => ?_)
      · have hGeN : m1 ≥ 1048576 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 envM1 20 (by omega), Proof.F4.pow2_20] at hGe
          change decide (m1 ≥ 1048576) = true at hGe; exact of_decide_eq_true hGe
        have hmEq : Nat.shiftRight m1 4 = m2 := by simp [m2, hGeN]
        have hkEq : k1 + 4 = k2 := by simp [k2, hGeN]
        refine stepGoto envM1 Captured.body_3 43 _ hWf43 rfl
          ⟨by change 4 < 64; omega, by change k1 + 4 < 18446744073709551616; omega, trivial⟩
          (fun hWf45 => ?_)
        refine rebindScalar_exec envM1 Captured.body_3 45 82 22 .i64 _ _ _ _ hWf45 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 45 88 23 .i64 _ b3S45 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM1.setNat 22 (DScalar.evalN envM1 (.bin .shr (.var 20 .i64) (.lit (4#128).toNat .i32 true)))).setNat 23
            (DScalar.evalN (envM1.setNat 22 (DScalar.evalN envM1 (.bin .shr (.var 20 .i64) (.lit (4#128).toNat .i32 true))))
              (.bin .add (.var 21 .i64) (.lit (4#128).toNat .i64 false)))) = envM2 :=
          calc (envM1.setNat 22 (Nat.shiftRight m1 4)).setNat 23 (k1 + 4)
              = (envM1.setNat 22 m2).setNat 23 (k1 + 4) := by rw [hmEq]
            _ = envM2 := congrArg ((envM1.setNat 22 m2).setNat 23) hkEq
        rw [hEnv] at hW2 ⊢; exact hBB45 hW2
      · have hLtN : ¬ (m1 ≥ 1048576) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 envM1 20 (by omega), Proof.F4.pow2_20] at hLt
          change decide (m1 ≥ 1048576) = false at hLt; exact of_decide_eq_false hLt
        have hmEq : m1 = m2 := by simp [m2, hLtN]
        have hkEq : k1 = k2 := by simp [k2, hLtN]
        refine stepGoto envM1 Captured.body_3 44 _ hWf44 rfl trivial (fun hWf45 => ?_)
        refine rebindScalar_exec envM1 Captured.body_3 45 82 22 .i64 _ _ _ _ hWf45 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 45 88 23 .i64 _ b3S45 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM1.setNat 22 (DScalar.evalN envM1 (.var 20 .i64))).setNat 23
            (DScalar.evalN (envM1.setNat 22 (DScalar.evalN envM1 (.var 20 .i64))) (.var 21 .i64))) = envM2 :=
          calc (envM1.setNat 22 m1).setNat 23 k1
              = (envM1.setNat 22 m2).setNat 23 k1 := by rw [hmEq]
            _ = envM2 := congrArg ((envM1.setNat 22 m2).setNat 23) hkEq
        rw [hEnv] at hW2 ⊢; exact hBB45 hW2
    have hBB39 : SlotsWf envM0 b3S39 →
        Executes Captured.body_3 (mkState 39 0 (evalSlots envM0 b3S39))
          (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
      intro hWf39
      refine stepBranch envM0 Captured.body_3 39 b3S39 hWf39 rfl ⟨shlOk_lit1 (k := 24) (by omega), trivial⟩
        (fun hGe hWf40 => ?_) (fun hLt hWf41 => ?_)
      · have hGeN : m0 ≥ 16777216 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 envM0 24 (by omega), Proof.F4.pow2_24] at hGe
          change decide (m0 ≥ 16777216) = true at hGe; exact of_decide_eq_true hGe
        have hmEq : Nat.shiftRight m0 8 = m1 := by simp [m1, hGeN]
        have hkEq : 8 = k1 := by simp [k1, hGeN]
        refine stepGoto envM0 Captured.body_3 40 _ hWf40 rfl
          ⟨by change 8 < 64; omega, by change 0 + 8 < 18446744073709551616; omega, trivial⟩
          (fun hWf42 => ?_)
        refine rebindScalar_exec envM0 Captured.body_3 42 82 20 .i64 _ _ _ _ hWf42 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 42 88 21 .i64 _ b3S42 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM0.setNat 20 (DScalar.evalN envM0 (.bin .shr (.var 19 .i64) (.lit (8#128).toNat .i32 true)))).setNat 21
            (DScalar.evalN (envM0.setNat 20 (DScalar.evalN envM0 (.bin .shr (.var 19 .i64) (.lit (8#128).toNat .i32 true))))
              (.bin .add (.lit (0#128).toNat .i64 false) (.lit (8#128).toNat .i64 false)))) = envM1 :=
          calc (envM0.setNat 20 (Nat.shiftRight m0 8)).setNat 21 8
              = (envM0.setNat 20 m1).setNat 21 8 := by rw [hmEq]
            _ = envM1 := congrArg ((envM0.setNat 20 m1).setNat 21) hkEq
        rw [hEnv] at hW2 ⊢; exact hBB42 hW2
      · have hLtN : ¬ (m0 ≥ 16777216) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 envM0 24 (by omega), Proof.F4.pow2_24] at hLt
          change decide (m0 ≥ 16777216) = false at hLt; exact of_decide_eq_false hLt
        have hmEq : m0 = m1 := by simp [m1, hLtN]
        have hkEq : 0 = k1 := by simp [k1, hLtN]
        refine stepGoto envM0 Captured.body_3 41 _ hWf41 rfl trivial (fun hWf42 => ?_)
        refine rebindScalar_exec envM0 Captured.body_3 42 82 20 .i64 _ _ _ _ hWf42 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_3 42 88 21 .i64 _ b3S42 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((envM0.setNat 20 (DScalar.evalN envM0 (.var 19 .i64))).setNat 21
            (DScalar.evalN (envM0.setNat 20 (DScalar.evalN envM0 (.var 19 .i64))) (.lit (0#128).toNat .i64 false))) = envM1 :=
          calc (envM0.setNat 20 m0).setNat 21 0
              = (envM0.setNat 20 m1).setNat 21 0 := by rw [hmEq]
            _ = envM1 := congrArg ((envM0.setNat 20 m1).setNat 21) hkEq
        rw [hEnv] at hW2 ⊢; exact hBB42 hW2
    refine stepBranch env8 Captured.body_3 36 _ hWf36 rfl trivial
      (fun hLt hWf37 => ?_) (fun hGe hWf38 => ?_)
    · have hLtN : arg_q16 < 4294967295 := by
        change decide (arg_q16 < 4294967295) = true at hLt; exact of_decide_eq_true hLt
      have hm0Eq : arg_q16 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hLtN]
      refine stepGoto env8 Captured.body_3 37 _ hWf37 rfl trivial (fun hWf39 => ?_)
      refine rebindScalar_exec env8 Captured.body_3 39 82 19 .i64 _ b3S39 _ _ hWf39 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env8.setNat 19 (DScalar.evalN env8 dArg) = envM0 := congrArg (env8.setNat 19) hm0Eq
      dsimp only [dArg, dNum, dBpw, dBp] at hEnv
      rw [hEnv] at hW ⊢; exact hBB39 hW
    · have hGeN : ¬ (arg_q16 < 4294967295) := by
        change decide (arg_q16 < 4294967295) = false at hGe; exact of_decide_eq_false hGe
      have hm0Eq : 4294967295 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hGeN]
      refine stepGoto env8 Captured.body_3 38 _ hWf38 rfl trivial (fun hWf39 => ?_)
      refine rebindScalar_exec env8 Captured.body_3 39 82 19 .i64 _ b3S39 _ _ hWf39 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env8.setNat 19 (DScalar.evalN env8 (.lit (4294967295#128).toNat .i64 false)) = envM0 :=
        congrArg (env8.setNat 19) hm0Eq
      rw [hEnv] at hW ⊢; exact hBB39 hW

private theorem exec_b3_bb18 (is_ul is_1s : Bool)
    (mu sigma beta kappa w t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf18 : SlotsWf (twEnv4 is_ul is_1s mu sigma beta kappa w t_min t_max) b3S18) :
    Executes Captured.body_3
      (mkState 18 0 (evalSlots (twEnv4 is_ul is_1s mu sigma beta kappa w t_min t_max) b3S18))
      (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
  let env4 := twEnv4 is_ul is_1s mu sigma beta kappa w t_min t_max
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let w_c := Spec.clampNat w Spec.W_MIN_Q16 Spec.Q16_ONE
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  let env5 := env4.setNat 14 kappa_c
  let env6 := env5.setNat 15 w_c
  let env7 := env6.setNat 16 p_q10
  let env8 := env7.setNat 17 base_shift
  have hBB30 : SlotsWf env7 b3S30 →
      Executes Captured.body_3 (mkState 30 0 (evalSlots env7 b3S30))
        (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
    intro hWf30
    refine stepBranch env7 Captured.body_3 30 b3S30 hWf30 rfl trivial
      (fun h1sT hWf31 => ?_) (fun h1sF hWf32 => ?_)
    · have hT : is_1s = true := by change is_1s = true at h1sT; exact h1sT
      have hEq : sigma_c = base_shift := by simp [base_shift, hT]
      refine stepGoto env7 Captured.body_3 31 _ hWf31 rfl trivial (fun hWf33 => ?_)
      refine rebindScalar_exec env7 Captured.body_3 33 60 17 .i64 _ b3S33 _ _ hWf33 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env7.setNat 17 (DScalar.evalN env7 (.var 12 .i64)) = env8 := congrArg (env7.setNat 17) hEq
      rw [hEnv] at hW ⊢; exact exec_b3_bb33 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax hW
    · have hF : is_1s = false := by change is_1s = false at h1sF; exact h1sF
      have hEq : Nat.shiftRight sigma_c 1 = base_shift := by simp [base_shift, hF]
      refine stepGoto env7 Captured.body_3 32 _ hWf32 rfl ⟨by change 1 < 64; omega, trivial⟩ (fun hWf33 => ?_)
      refine rebindScalar_exec env7 Captured.body_3 33 60 17 .i64 _ b3S33 _ _ hWf33 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env7.setNat 17 (DScalar.evalN env7 (.bin .shr (.var 12 .i64) (.lit (1#128).toNat .i32 true))) = env8 :=
        congrArg (env7.setNat 17) hEq
      rw [hEnv] at hW ⊢; exact exec_b3_bb33 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax hW
  have hBB27 : SlotsWf env6 b3S27 →
      Executes Captured.body_3 (mkState 27 0 (evalSlots env6 b3S27))
        (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
    intro hWf27
    refine stepBranch env6 Captured.body_3 27 b3S27 hWf27 rfl trivial
      (fun hUlT hWf28 => ?_) (fun hUlF hWf29 => ?_)
    · have hT : is_ul = true := by change is_ul = true at hUlT; exact hUlT
      have hEq : 870 = p_q10 := by simp [p_q10, Spec.P_UL_Q10, hT]
      refine stepGoto env6 Captured.body_3 28 _ hWf28 rfl trivial (fun hWf30 => ?_)
      refine rebindScalar_exec env6 Captured.body_3 30 58 16 .i64 _ b3S30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env6.setNat 16 (DScalar.evalN env6 (.lit (870#128).toNat .i64 false)) = env7 :=
        congrArg (env6.setNat 16) hEq
      rw [hEnv] at hW ⊢; exact hBB30 hW
    · have hF : is_ul = false := by change is_ul = false at hUlF; exact hUlF
      have hEq : 563 = p_q10 := by simp [p_q10, Spec.P_DL_Q10, hF]
      refine stepGoto env6 Captured.body_3 29 _ hWf29 rfl trivial (fun hWf30 => ?_)
      refine rebindScalar_exec env6 Captured.body_3 30 58 16 .i64 _ b3S30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env6.setNat 16 (DScalar.evalN env6 (.lit (563#128).toNat .i64 false)) = env7 :=
        congrArg (env6.setNat 16) hEq
      rw [hEnv] at hW ⊢; exact hBB30 hW
  have hBB21 : SlotsWf env5 b3S21 →
      Executes Captured.body_3 (mkState 21 0 (evalSlots env5 b3S21))
        (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
    intro hWf21
    refine stepBranch env5 Captured.body_3 21 b3S21 hWf21 rfl trivial
      (fun hLt hWf22 => ?_) (fun hGe hWf23 => ?_)
    · have h1 : w < 16384 := by change decide (w < 16384) = true at hLt; exact of_decide_eq_true hLt
      have hEq : 16384 = w_c := by simp [w_c, Spec.clampNat, Spec.W_MIN_Q16, h1]
      refine stepGoto env5 Captured.body_3 22 _ hWf22 rfl trivial (fun hWf27 => ?_)
      refine rebindScalar_exec env5 Captured.body_3 27 48 15 .i64 _ b3S27 _ _ hWf27 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env5.setNat 15 (DScalar.evalN env5 (.lit (16384#128).toNat .i64 false)) = env6 :=
        congrArg (env5.setNat 15) hEq
      rw [hEnv] at hW ⊢; exact hBB27 hW
    · have hNotLt : ¬ (w < 16384) := by change decide (w < 16384) = false at hGe; exact of_decide_eq_false hGe
      refine stepBranch env5 Captured.body_3 23 _ hWf23 rfl trivial
        (fun hGt hWf24 => ?_) (fun hLe hWf25 => ?_)
      · have h2 : w > 65536 := by change decide (w > 65536) = true at hGt; exact of_decide_eq_true hGt
        have hEq : 65536 = w_c := by simp [w_c, Spec.clampNat, Spec.W_MIN_Q16, Spec.Q16_ONE, hNotLt, h2]
        refine stepGoto env5 Captured.body_3 24 _ hWf24 rfl trivial (fun hWf26 => ?_)
        refine stepGoto env5 Captured.body_3 26 _ hWf26 rfl trivial (fun hWf27 => ?_)
        refine rebindScalar_exec env5 Captured.body_3 27 48 15 .i64 _ b3S27 _ _ hWf27 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env5.setNat 15 (DScalar.evalN env5 (.lit (65536#128).toNat .i64 false)) = env6 :=
          congrArg (env5.setNat 15) hEq
        rw [hEnv] at hW ⊢; exact hBB27 hW
      · have h2 : ¬ (w > 65536) := by change decide (w > 65536) = false at hLe; exact of_decide_eq_false hLe
        have hEq : w = w_c := by simp [w_c, Spec.clampNat, Spec.W_MIN_Q16, Spec.Q16_ONE, hNotLt, h2]
        refine stepGoto env5 Captured.body_3 25 _ hWf25 rfl trivial (fun hWf26 => ?_)
        refine stepGoto env5 Captured.body_3 26 _ hWf26 rfl trivial (fun hWf27 => ?_)
        refine rebindScalar_exec env5 Captured.body_3 27 48 15 .i64 _ b3S27 _ _ hWf27 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env5.setNat 15 (DScalar.evalN env5 (.var 7 .i64)) = env6 :=
          congrArg (env5.setNat 15) hEq
        rw [hEnv] at hW ⊢; exact hBB27 hW
  refine stepBranch env4 Captured.body_3 18 b3S18 hWf18 rfl trivial
    (fun hLt hWf19 => ?_) (fun hGe hWf20 => ?_)
  · have h1 : kappa < 1000000 := by change decide (kappa < 1000000) = true at hLt; exact of_decide_eq_true hLt
    have hEq : kappa = kappa_c := by simp [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US, h1]
    refine stepGoto env4 Captured.body_3 19 _ hWf19 rfl trivial (fun hWf21 => ?_)
    refine rebindScalar_exec env4 Captured.body_3 21 42 14 .i64 _ b3S21 _ _ hWf21 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env4.setNat 14 (DScalar.evalN env4 (.var 6 .i64)) = env5 := congrArg (env4.setNat 14) hEq
    rw [hEnv] at hW ⊢; exact hBB21 hW
  · have h1 : ¬ (kappa < 1000000) := by change decide (kappa < 1000000) = false at hGe; exact of_decide_eq_false hGe
    have hEq : 1000000 = kappa_c := by simp [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US, h1]
    refine stepGoto env4 Captured.body_3 20 _ hWf20 rfl trivial (fun hWf21 => ?_)
    refine rebindScalar_exec env4 Captured.body_3 21 42 14 .i64 _ b3S21 _ _ hWf21 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env4.setNat 14 (DScalar.evalN env4 (.lit (1000000#128).toNat .i64 false)) = env5 :=
      congrArg (env4.setNat 14) hEq
    rw [hEnv] at hW ⊢; exact hBB21 hW

private theorem exec_tail_time_with_weight (is_ul is_1s : Bool)
    (mu sigma beta kappa w t_min t_max : Nat)
    (hmu : mu < Proof.MirExec.u64Mod) (hsig : sigma < Proof.MirExec.u64Mod)
    (hbet : beta < Proof.MirExec.u64Mod) (hkap : kappa < Proof.MirExec.u64Mod)
    (hw : w < Proof.MirExec.u64Mod) (htmin : t_min < Proof.MirExec.u64Mod)
    (htmax : t_max < Proof.MirExec.u64Mod) :
    Executes Captured.body_3
      (mkState 0 0 (initLocalsLoop Captured.body_3
        [.bool is_ul, .bool is_1s, Proof.MirExec.u64Val mu, Proof.MirExec.u64Val sigma,
         Proof.MirExec.u64Val beta, Proof.MirExec.u64Val kappa, Proof.MirExec.u64Val w,
         Proof.MirExec.u64Val t_min, Proof.MirExec.u64Val t_max]
        0 Captured.body_3.locals))
      (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
  let env0 := twEnv is_ul is_1s mu sigma beta kappa w t_min t_max
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  have hS0Eq : initDSlots Captured.body_3 twArgs = b3S0 := rfl
  have hInit : initLocalsLoop Captured.body_3
      [.bool is_ul, .bool is_1s, Proof.MirExec.u64Val mu, Proof.MirExec.u64Val sigma,
       Proof.MirExec.u64Val beta, Proof.MirExec.u64Val kappa, Proof.MirExec.u64Val w,
       Proof.MirExec.u64Val t_min, Proof.MirExec.u64Val t_max]
      0 Captured.body_3.locals = evalSlots env0 b3S0 := by
    rw [← hS0Eq, evalSlots_initDSlots env0 Captured.body_3 twArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env0 b3S0 := by
    rw [← hS0Eq]
    apply slotsWf_initDSlots
    intro v hv
    cases hv with | head => trivial | tail _ h2 =>
    cases h2 with | head => trivial | tail _ h3 =>
    cases h3 with | head => exact hmu | tail _ h4 =>
    cases h4 with | head => exact hsig | tail _ h5 =>
    cases h5 with | head => exact hbet | tail _ h6 =>
    cases h6 with | head => exact hkap | tail _ h7 =>
    cases h7 with | head => exact hw | tail _ h8 =>
    cases h8 with | head => exact htmin | tail _ h9 =>
    cases h9 with | head => exact htmax | tail _ h10 => cases h10
  let env1 := env0.setNat 10 lo
  let env2 := env1.setNat 11 hi
  let env3 := env2.setNat 12 sigma_c
  let env4 := env3.setNat 13 beta_c
  -- Stage bb12 (beta_c clamp) -> bb18
  have hBB12 : SlotsWf env3 b3S12 →
      Executes Captured.body_3 (mkState 12 0 (evalSlots env3 b3S12))
        (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
    intro hWf12
    refine stepBranch env3 Captured.body_3 12 b3S12 hWf12 rfl trivial
      (fun hLt hWf13 => ?_) (fun hGe hWf14 => ?_)
    · have h1 : beta < 256 := by change decide (beta < 256) = true at hLt; exact of_decide_eq_true hLt
      have hEq : 256 = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, h1]
      refine stepGoto env3 Captured.body_3 13 _ hWf13 rfl trivial (fun hWf18 => ?_)
      refine rebindScalar_exec env3 Captured.body_3 18 32 13 .i64 _ b3S18 _ _ hWf18 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env3.setNat 13 (DScalar.evalN env3 (.lit (256#128).toNat .i64 false)) = env4 :=
        congrArg (env3.setNat 13) hEq
      rw [hEnv] at hW ⊢; exact exec_b3_bb18 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax hW
    · have hNotLt : ¬ (beta < 256) := by change decide (beta < 256) = false at hGe; exact of_decide_eq_false hGe
      refine stepBranch env3 Captured.body_3 14 _ hWf14 rfl trivial
        (fun hGt hWf15 => ?_) (fun hLe hWf16 => ?_)
      · have h2 : beta > 4096 := by change decide (beta > 4096) = true at hGt; exact of_decide_eq_true hGt
        have hEq : 4096 = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, Spec.BETA_MAX_Q10_DEFAULT, hNotLt, h2]
        refine stepGoto env3 Captured.body_3 15 _ hWf15 rfl trivial (fun hWf17 => ?_)
        refine stepGoto env3 Captured.body_3 17 _ hWf17 rfl trivial (fun hWf18 => ?_)
        refine rebindScalar_exec env3 Captured.body_3 18 32 13 .i64 _ b3S18 _ _ hWf18 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env3.setNat 13 (DScalar.evalN env3 (.lit (4096#128).toNat .i64 false)) = env4 :=
          congrArg (env3.setNat 13) hEq
        rw [hEnv] at hW ⊢; exact exec_b3_bb18 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax hW
      · have h2 : ¬ (beta > 4096) := by change decide (beta > 4096) = false at hLe; exact of_decide_eq_false hLe
        have hEq : beta = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, Spec.BETA_MAX_Q10_DEFAULT, hNotLt, h2]
        refine stepGoto env3 Captured.body_3 16 _ hWf16 rfl trivial (fun hWf17 => ?_)
        refine stepGoto env3 Captured.body_3 17 _ hWf17 rfl trivial (fun hWf18 => ?_)
        refine rebindScalar_exec env3 Captured.body_3 18 32 13 .i64 _ b3S18 _ _ hWf18 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env3.setNat 13 (DScalar.evalN env3 (.var 5 .i64)) = env4 :=
          congrArg (env3.setNat 13) hEq
        rw [hEnv] at hW ⊢; exact exec_b3_bb18 is_ul is_1s mu sigma beta kappa w t_min t_max htmin htmax hW
  -- Stage bb6 (sigma_c clamp) -> bb12
  have hBB6 : SlotsWf env2 b3S6 →
      Executes Captured.body_3 (mkState 6 0 (evalSlots env2 b3S6))
        (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
    intro hWf6
    refine stepBranch env2 Captured.body_3 6 b3S6 hWf6 rfl trivial
      (fun hLt hWf7 => ?_) (fun hGe hWf8 => ?_)
    · have h1 : sigma < 2000 := by change decide (sigma < 2000) = true at hLt; exact of_decide_eq_true hLt
      have hEq : 2000 = sigma_c := by simp [sigma_c, Spec.clampNat, Spec.SIGMA_MIN_US, h1]
      refine stepGoto env2 Captured.body_3 7 _ hWf7 rfl trivial (fun hWf12 => ?_)
      refine rebindScalar_exec env2 Captured.body_3 12 22 12 .i64 _ b3S12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env2.setNat 12 (DScalar.evalN env2 (.lit (2000#128).toNat .i64 false)) = env3 :=
        congrArg (env2.setNat 12) hEq
      rw [hEnv] at hW ⊢; exact hBB12 hW
    · have hNotLt : ¬ (sigma < 2000) := by change decide (sigma < 2000) = false at hGe; exact of_decide_eq_false hGe
      refine stepBranch env2 Captured.body_3 8 _ hWf8 rfl trivial
        (fun hGt hWf9 => ?_) (fun hLe hWf10 => ?_)
      · have h2 : sigma > 40000 := by change decide (sigma > 40000) = true at hGt; exact of_decide_eq_true hGt
        have hEq : 40000 = sigma_c := by simp [sigma_c, Spec.clampNat, Spec.SIGMA_MIN_US, Spec.SIGMA_MAX_US, hNotLt, h2]
        refine stepGoto env2 Captured.body_3 9 _ hWf9 rfl trivial (fun hWf11 => ?_)
        refine stepGoto env2 Captured.body_3 11 _ hWf11 rfl trivial (fun hWf12 => ?_)
        refine rebindScalar_exec env2 Captured.body_3 12 22 12 .i64 _ b3S12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env2.setNat 12 (DScalar.evalN env2 (.lit (40000#128).toNat .i64 false)) = env3 :=
          congrArg (env2.setNat 12) hEq
        rw [hEnv] at hW ⊢; exact hBB12 hW
      · have h2 : ¬ (sigma > 40000) := by change decide (sigma > 40000) = false at hLe; exact of_decide_eq_false hLe
        have hEq : sigma = sigma_c := by simp [sigma_c, Spec.clampNat, Spec.SIGMA_MIN_US, Spec.SIGMA_MAX_US, hNotLt, h2]
        refine stepGoto env2 Captured.body_3 10 _ hWf10 rfl trivial (fun hWf11 => ?_)
        refine stepGoto env2 Captured.body_3 11 _ hWf11 rfl trivial (fun hWf12 => ?_)
        refine rebindScalar_exec env2 Captured.body_3 12 22 12 .i64 _ b3S12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env2.setNat 12 (DScalar.evalN env2 (.var 4 .i64)) = env3 :=
          congrArg (env2.setNat 12) hEq
        rw [hEnv] at hW ⊢; exact hBB12 hW
  -- Stage bb3 (hi max) -> bb6
  have hBB3 : SlotsWf env1 b3S3 →
      Executes Captured.body_3 (mkState 3 0 (evalSlots env1 b3S3))
        (Proof.MirExec.u64Val (Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max)) := by
    intro hWf3
    refine stepBranch env1 Captured.body_3 3 b3S3 hWf3 rfl trivial
      (fun hGt hWf4 => ?_) (fun hLe hWf5 => ?_)
    · have h1 : t_min > t_max := by change decide (t_min > t_max) = true at hGt; exact of_decide_eq_true hGt
      have hEq : t_min = hi := by simp [hi, Spec.maxNat, h1]
      refine stepGoto env1 Captured.body_3 4 _ hWf4 rfl trivial (fun hWf6 => ?_)
      refine rebindScalar_exec env1 Captured.body_3 6 16 11 .i64 _ b3S6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env1.setNat 11 (DScalar.evalN env1 (.var 8 .i64)) = env2 := congrArg (env1.setNat 11) hEq
      rw [hEnv] at hW ⊢; exact hBB6 hW
    · have h1 : ¬ (t_min > t_max) := by change decide (t_min > t_max) = false at hLe; exact of_decide_eq_false hLe
      have hEq : t_max = hi := by simp [hi, Spec.maxNat, h1]
      refine stepGoto env1 Captured.body_3 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
      refine rebindScalar_exec env1 Captured.body_3 6 16 11 .i64 _ b3S6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env1.setNat 11 (DScalar.evalN env1 (.var 9 .i64)) = env2 := congrArg (env1.setNat 11) hEq
      rw [hEnv] at hW ⊢; exact hBB6 hW
  -- Entry bb0 (lo min) -> bb3
  refine stepBranch env0 Captured.body_3 0 b3S0 hWf0 rfl trivial
    (fun hLt hWf1 => ?_) (fun hGe hWf2 => ?_)
  · have h1 : t_min < t_max := by change decide (t_min < t_max) = true at hLt; exact of_decide_eq_true hLt
    have hEq : t_min = lo := by simp [lo, Spec.minNat, h1]
    refine stepGoto env0 Captured.body_3 1 _ hWf1 rfl trivial (fun hWf3 => ?_)
    refine rebindScalar_exec env0 Captured.body_3 3 10 10 .i64 _ b3S3 _ _ hWf3 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 10 (DScalar.evalN env0 (.var 8 .i64)) = env1 := congrArg (env0.setNat 10) hEq
    rw [hEnv] at hW ⊢; exact hBB3 hW
  · have h1 : ¬ (t_min < t_max) := by change decide (t_min < t_max) = false at hGe; exact of_decide_eq_false hGe
    have hEq : t_max = lo := by simp [lo, Spec.minNat, h1]
    refine stepGoto env0 Captured.body_3 2 _ hWf2 rfl trivial (fun hWf3 => ?_)
    refine rebindScalar_exec env0 Captured.body_3 3 10 10 .i64 _ b3S3 _ _ hWf3 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 10 (DScalar.evalN env0 (.var 9 .i64)) = env1 := congrArg (env0.setNat 10) hEq
    rw [hEnv] at hW ⊢; exact hBB3 hW

theorem verified_body_3 :
    BodyVerified Captured.program 3 Captured.body_3 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 3) (body := Captured.body_3)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args
    [.bool, .bool, .int .i64 false, .int .i64 false, .int .i64 false,
     .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | nil => simp [checkArgsMatch] at valid | cons a2 r2 =>
  cases r2 with | nil => simp [checkArgsMatch] at valid | cons a3 r3 =>
  cases r3 with | nil => simp [checkArgsMatch] at valid | cons a4 r4 =>
  cases r4 with | nil => simp [checkArgsMatch] at valid | cons a5 r5 =>
  cases r5 with | nil => simp [checkArgsMatch] at valid | cons a6 r6 =>
  cases r6 with | nil => simp [checkArgsMatch] at valid | cons a7 r7 =>
  cases r7 with | nil => simp [checkArgsMatch] at valid | cons a8 r8 =>
  cases r8 with | nil => simp [checkArgsMatch] at valid | cons a9 r9 =>
  cases r9 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  have ⟨h1, s1⟩ := Bool.and_eq_true _ _ |>.mp valid
  have ⟨h2, s2⟩ := Bool.and_eq_true _ _ |>.mp s1
  have ⟨h3, s3⟩ := Bool.and_eq_true _ _ |>.mp s2
  have ⟨h4, s4⟩ := Bool.and_eq_true _ _ |>.mp s3
  have ⟨h5, s5⟩ := Bool.and_eq_true _ _ |>.mp s4
  have ⟨h6, s6⟩ := Bool.and_eq_true _ _ |>.mp s5
  have ⟨h7, s7⟩ := Bool.and_eq_true _ _ |>.mp s6
  have ⟨h8, h9⟩ := Bool.and_eq_true _ _ |>.mp s7
  rcases checkVal_bool_inv h1 with ⟨is_ul, rfl⟩
  rcases checkVal_bool_inv h2 with ⟨is_1s, rfl⟩
  rcases checkVal_u64_inv h3 with ⟨mu, hmu, rfl⟩
  rcases checkVal_u64_inv h4 with ⟨sigma, hsig, rfl⟩
  rcases checkVal_u64_inv h5 with ⟨beta, hbet, rfl⟩
  rcases checkVal_u64_inv h6 with ⟨kappa, hkap, rfl⟩
  rcases checkVal_u64_inv h7 with ⟨w, hw, rfl⟩
  rcases checkVal_u64_inv h8 with ⟨t_min, htmin, rfl⟩
  rcases checkVal_u64_inv h9 with ⟨t_max, htmax, rfl⟩
  exact executes_safe (exec_tail_time_with_weight is_ul is_1s mu sigma beta kappa w t_min t_max
    hmu hsig hbet hkap hw htmin htmax)

/-! ## Mathematical Invariants: Safety Envelope & Multi-Parameter Monotonicity -/

private theorem clampAdd_bounds (mu margin lo hi : Nat) (hLoHi : lo ≤ hi) :
    let res := if mu ≥ hi ∨ hi - mu ≤ margin then hi else if mu + margin < lo then lo else mu + margin
    lo ≤ res ∧ res ≤ hi := by
  dsimp only
  split
  · exact ⟨hLoHi, Nat.le_refl hi⟩
  · rename_i hNot
    have h1 : ¬ (mu ≥ hi) := fun h => hNot (Or.inl h)
    have h2 : ¬ (hi - mu ≤ margin) := fun h => hNot (Or.inr h)
    split <;> omega

private theorem clampAdd_mono (mu m1 m2 lo hi : Nat) (hLoHi : lo ≤ hi) (hm : m1 ≤ m2) :
    (if mu ≥ hi ∨ hi - mu ≤ m1 then hi else if mu + m1 < lo then lo else mu + m1) ≤
      (if mu ≥ hi ∨ hi - mu ≤ m2 then hi else if mu + m2 < lo then lo else mu + m2) := by
  cases h1 : decide (mu ≥ hi ∨ hi - mu ≤ m1) with
  | true =>
    have h1p : mu ≥ hi ∨ hi - mu ≤ m1 := of_decide_eq_true h1
    have h2p : mu ≥ hi ∨ hi - mu ≤ m2 := by
      rcases h1p with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    simp only [h1p, h2p, ↓reduceIte]; exact Nat.le_refl hi
  | false =>
    have h1n : ¬ (mu ≥ hi ∨ hi - mu ≤ m1) := of_decide_eq_false h1
    have h1a : ¬ (mu ≥ hi) := fun h => h1n (Or.inl h)
    have h1b : ¬ (hi - mu ≤ m1) := fun h => h1n (Or.inr h)
    simp only [h1n, ↓reduceIte]
    cases h2 : decide (mu ≥ hi ∨ hi - mu ≤ m2) with
    | true =>
      have h2p : mu ≥ hi ∨ hi - mu ≤ m2 := of_decide_eq_true h2
      simp only [h2p, ↓reduceIte]
      split <;> omega
    | false =>
      have h2n : ¬ (mu ≥ hi ∨ hi - mu ≤ m2) := of_decide_eq_false h2
      have h2a : ¬ (mu ≥ hi) := fun h => h2n (Or.inl h)
      have h2b : ¬ (hi - mu ≤ m2) := fun h => h2n (Or.inr h)
      simp only [h2n, ↓reduceIte]
      split <;> split <;> omega

theorem tailTimeWithWeight_bounds (is_ul is_1s : Bool)
    (mu sigma beta kappa w t_min t_max : Nat) :
    Spec.minNat t_min t_max ≤
        Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max ∧
      Spec.tailTimeWithWeightModel is_ul is_1s mu sigma beta kappa w t_min t_max ≤
        Spec.maxNat t_min t_max := by
  have hLoHi : Spec.minNat t_min t_max ≤ Spec.maxNat t_min t_max := by
    unfold Spec.minNat Spec.maxNat; split <;> split <;> omega
  exact clampAdd_bounds mu _ (Spec.minNat t_min t_max) (Spec.maxNat t_min t_max) hLoHi

private theorem shr_mono {a b : Nat} (h : a ≤ b) (k : Nat) :
    Nat.shiftRight a k ≤ Nat.shiftRight b k := by
  rw [Proof.F4.shr_eq_div_pow, Proof.F4.shr_eq_div_pow]
  exact Nat.div_le_div_right h

private theorem tailTimeWithWeight_mono_core (is_ul is_1s : Bool)
    (mu sigma b1 b2 k1 k2 w1 w2 t_min t_max : Nat)
    (hb : b1 ≤ b2) (hk : k1 ≤ k2) (hw : w1 ≤ w2) :
    Spec.tailTimeWithWeightModel is_ul is_1s mu sigma b1 k1 w1 t_min t_max ≤
      Spec.tailTimeWithWeightModel is_ul is_1s mu sigma b2 k2 w2 t_min t_max := by
  unfold Spec.tailTimeWithWeightModel
  dsimp only
  have hLoHi : Spec.minNat t_min t_max ≤ Spec.maxNat t_min t_max := by
    unfold Spec.minNat Spec.maxNat; split <;> split <;> omega
  have hBc : Spec.clampNat b1 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT ≤
      Spec.clampNat b2 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT :=
    Proof.F0.clampNat_mono b1 b2 _ _ hb (by decide)
  have hKc : Spec.minNat k1 Spec.KAPPA_MAX_US ≤ Spec.minNat k2 Spec.KAPPA_MAX_US := by
    unfold Spec.minNat; split <;> split <;> omega
  have hWc : Spec.clampNat w1 Spec.W_MIN_Q16 Spec.Q16_ONE ≤
      Spec.clampNat w2 Spec.W_MIN_Q16 Spec.Q16_ONE :=
    Proof.F0.clampNat_mono w1 w2 _ _ hw (by decide)
  have hBp : Nat.shiftRight (Spec.clampNat b1 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT *
        (if is_ul = true then Spec.P_UL_Q10 else Spec.P_DL_Q10)) 4 ≤
      Nat.shiftRight (Spec.clampNat b2 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT *
        (if is_ul = true then Spec.P_UL_Q10 else Spec.P_DL_Q10)) 4 :=
    shr_mono (Nat.mul_le_mul_right _ hBc) 4
  have hBpw : Nat.shiftRight (Nat.shiftRight (Spec.clampNat b1 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT *
        (if is_ul = true then Spec.P_UL_Q10 else Spec.P_DL_Q10)) 4 *
        Spec.clampNat w1 Spec.W_MIN_Q16 Spec.Q16_ONE) 16 ≤
      Nat.shiftRight (Nat.shiftRight (Spec.clampNat b2 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT *
        (if is_ul = true then Spec.P_UL_Q10 else Spec.P_DL_Q10)) 4 *
        Spec.clampNat w2 Spec.W_MIN_Q16 Spec.Q16_ONE) 16 :=
    shr_mono (Nat.mul_le_mul hBp hWc) 16
  have hArg : (Nat.shiftRight (Nat.shiftRight (Spec.clampNat b1 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT *
        (if is_ul = true then Spec.P_UL_Q10 else Spec.P_DL_Q10)) 4 *
        Spec.clampNat w1 Spec.W_MIN_Q16 Spec.Q16_ONE) 16 * Spec.minNat k1 Spec.KAPPA_MAX_US) /
        Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US ≤
      (Nat.shiftRight (Nat.shiftRight (Spec.clampNat b2 Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT *
        (if is_ul = true then Spec.P_UL_Q10 else Spec.P_DL_Q10)) 4 *
        Spec.clampNat w2 Spec.W_MIN_Q16 Spec.Q16_ONE) 16 * Spec.minNat k2 Spec.KAPPA_MAX_US) /
        Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US :=
    Nat.div_le_div_right (Nat.mul_le_mul hBpw hKc)
  have hLn := Proof.F4.lnQ16_mono _ _ hArg
  have hMStar := shr_mono (Nat.mul_le_mul_left (Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US) hLn) 16
  have hTot := Nat.add_le_add_left hMStar
    (if is_1s = true then Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
     else (Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US).shiftRight 1)
  exact clampAdd_mono mu _ _ (Spec.minNat t_min t_max) (Spec.maxNat t_min t_max) hLoHi hTot

theorem spec_tail_time_with_weight : Spec.specTailTimeWithWeight Captured.program := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro is_ul is_1s mu sigma beta kappa w t_min t_max hmu hsig hbet hkap hw htmin htmax
    have hValid : ValidEntryArgs Captured.body_3
        [.bool is_ul, .bool is_1s, Spec.u64Val mu, Spec.u64Val sigma, Spec.u64Val beta,
         Spec.u64Val kappa, Spec.u64Val w, Spec.u64Val t_min, Spec.u64Val t_max] := by
      unfold ValidEntryArgs
      change checkArgsMatch
        [.bool is_ul, .bool is_1s, Proof.MirExec.u64Val mu, Proof.MirExec.u64Val sigma,
         Proof.MirExec.u64Val beta, Proof.MirExec.u64Val kappa, Proof.MirExec.u64Val w,
         Proof.MirExec.u64Val t_min, Proof.MirExec.u64Val t_max]
        [.bool, .bool, .int .i64 false, .int .i64 false, .int .i64 false,
         .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true
      simp [checkArgsMatch, checkVal_bool, checkVal_u64 hmu, checkVal_u64 hsig,
        checkVal_u64 hbet, checkVal_u64 hkap, checkVal_u64 hw, checkVal_u64 htmin, checkVal_u64 htmax]
    have hTot := total_of_executes (p := Captured.program) (defId := 3) (body := Captured.body_3)
      rfl rfl hValid
      (exec_tail_time_with_weight is_ul is_1s mu sigma beta kappa w t_min t_max
        hmu hsig hbet hkap hw htmin htmax)
      rfl rfl
    exact ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, tailTimeWithWeight_bounds is_ul is_1s mu sigma beta kappa w t_min t_max⟩
  · intro is_ul is_1s mu sigma b1 b2 kappa w t_min t_max hb
    exact tailTimeWithWeight_mono_core is_ul is_1s mu sigma b1 b2 kappa kappa w w t_min t_max hb (Nat.le_refl _) (Nat.le_refl _)
  · intro is_ul is_1s mu sigma beta k1 k2 w t_min t_max hk
    exact tailTimeWithWeight_mono_core is_ul is_1s mu sigma beta beta k1 k2 w w t_min t_max (Nat.le_refl _) hk (Nat.le_refl _)
  · intro is_ul is_1s mu sigma beta kappa w1 w2 t_min t_max hw
    exact tailTimeWithWeight_mono_core is_ul is_1s mu sigma beta beta kappa kappa w1 w2 t_min t_max (Nat.le_refl _) (Nat.le_refl _) hw

end Proof.F5

end
end
