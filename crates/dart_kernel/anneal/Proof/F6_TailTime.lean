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
import Proof.F5_TailWeight
import Proof.F6a_Step2

@[expose] public section
noncomputable section

set_option maxRecDepth 8192

namespace Proof.F6

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 4 Part 1: Entry + Step 1 Nominal Tail Time (`bb0 -> bb76`) & Top-Level Proofs -/


private def b4S0 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S2 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .uninit, .val (.scalar (.var 8 .i64)),
  .val (.scalar (.lit (1000#128).toNat .i64 false)), .val (.scalar (.lit (1024000#128).toNat .i64 false)), .uninit,
  .uninit, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S6 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .val (.scalar (.var 8 .i64)),
  .val (.scalar (.lit (1000#128).toNat .i64 false)), .val (.scalar (.lit (1024000#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S8 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .val (.scalar (.var 5 .i64)), .val (.scalar (.lit (2000#128).toNat .i64 false)),
  .val (.scalar (.lit (40000#128).toNat .i64 false)), .uninit, .uninit, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S12 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .val (.scalar (.var 5 .i64)),
  .val (.scalar (.lit (2000#128).toNat .i64 false)), .val (.scalar (.lit (40000#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead
]

private def b4S15 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .val (.scalar (.var 9 .i64)), .val (.scalar (.var 10 .i64)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S18 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)),
  .val (.scalar (.var 9 .i64)), .val (.scalar (.var 10 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S24 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .val (.scalar (.var 12 .i64)),
  .val (.scalar (.lit (2000#128).toNat .i64 false)), .val (.scalar (.lit (40000#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S26 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .val (.scalar (.var 6 .i64)), .val (.scalar (.lit (256#128).toNat .i64 false)),
  .val (.scalar (.lit (4096#128).toNat .i64 false)), .uninit, .uninit, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S30 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.lit (256#128).toNat .i64 false)), .val (.scalar (.lit (4096#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S33 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .val (.scalar (.var 7 .i64)),
  .val (.scalar (.lit (1000000#128).toNat .i64 false)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S39 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .val (.scalar (.lit (38271#128).toNat .i64 false)),
  .val (.scalar (.lit (16384#128).toNat .i64 false)), .val (.scalar (.lit (65536#128).toNat .i64 false)), .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S42 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S45 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S45_a : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .uninit, .val (.scalar (.bin .mul d1Bp (.lit (38271#128).toNat .i64 false))), .uninit,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S45_b : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead, .uninit,
  .val (.scalar d1Num), .val (.scalar (.var 12 .i64)),
  .val (.bool (.cmp .eq (.var 12 .i64) (.lit (0#128).toNat .i64 false))), .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead
]

private def b4S46 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead, .uninit,
  .val (.scalar d1Num), .val (.scalar (.var 12 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S48 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead
]

private def b4S51 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
  .val (.scalar (.var 30 .i64)), .val (.scalar d1Arg), .val (.scalar (.lit (4294967295#128).toNat .i64 false)),
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S54 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
  .val (.scalar (.var 31 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 32 .i64)), .val (.unit),
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S57 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
  .val (.scalar (.var 33 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 34 .i64)), .dead, .dead,
  .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S60 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
  .val (.scalar (.var 35 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 36 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S63 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.unit), .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S63_a : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
  .val (.scalar (.var 37 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 38 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))), .dead,
  .val (.scalar (.lit (65536#128).toNat .i64 false)), .uninit, .uninit,
  .val (.scalar (.bin .mul (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))),
  .dead,
  .val (.scalar (.bin .add (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))),
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S63_b : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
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
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S63_c : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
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
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S64 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .uninit, .val (.scalar d1Arg), .uninit, .dead,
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
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S65 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .val (.scalar d1Arg), .uninit, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .uninit, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S67 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .uninit, .uninit, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S70 : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 21 .i64)), .dead,
  .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .dead, .dead, .uninit, .uninit, .dead, .dead, .uninit,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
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

private def b4S74a : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4S74b : List DSlot := [
  .uninit, .val (.bool (.var 1)), .val (.bool (.var 2)), .val (.scalar (.var 3 .i64)),
  .val (.scalar (.var 4 .i64)), .val (.scalar (.var 5 .i64)), .val (.scalar (.var 6 .i64)),
  .val (.scalar (.var 7 .i64)), .val (.scalar (.var 8 .i64)), .val (.scalar (.var 9 .i64)),
  .val (.scalar (.var 10 .i64)), .val (.scalar (.var 11 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 13 .i64)), .val (.scalar (.var 20 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.var 21 .i64)), .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 12 .i64)), .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 22 .i64)), .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .val (.scalar (.var 23 .i64)), .dead, .dead, .dead, .dead, .dead,
  .val (.scalar (.lit (38271#128).toNat .i64 false)), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .val (.scalar (.var 24 .i64)), .dead, .val (.scalar (.var 25 .i64)), .dead, .dead, .val (.scalar d1Bp),
  .dead, .dead, .dead, .val (.scalar d1Bpw), .dead, .dead, .dead, .val (.scalar d1Num), .dead, .dead,
  .val (.scalar d1Arg), .dead, .dead, .uninit, .val (.scalar (.var 26 .i64)), .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .uninit, .dead, .dead, .dead,
  .val (.scalar (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))), .dead,
  .dead, .dead,
  .val (.scalar (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true)))),
  .dead, .dead, .val (.scalar (.var 4 .i64)), .uninit, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .uninit, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .uninit, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
  .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
]

private def b4G45_a : List DGuard := [
  .mulOk (.var 22 .i64) (.var 24 .i64),
  .shrOk .i64 (.lit (4#128).toNat .i32 true),
  .mulOk d1Bp (.lit (38271#128).toNat .i64 false)
]

private def b4G45_b : List DGuard := [
  .mulOk (.var 22 .i64) (.var 24 .i64),
  .shrOk .i64 (.lit (4#128).toNat .i32 true),
  .mulOk d1Bp (.lit (38271#128).toNat .i64 false),
  .shrOk .i64 (.lit (16#128).toNat .i32 true),
  .mulOk d1Bpw (.var 23 .i64)
]

private def b4B45 : DBool := (.cmp .eq (.var 12 .i64) (.lit (0#128).toNat .i64 false))

private def b4G63_a : List DGuard := [
  .subOk (.var 37 .i64) (.lit (65536#128).toNat .i64 false),
  .mulOk (.lit (3#128).toNat .i64 false) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)),
  .mulOk (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false),
  .addOk (.bin .mul (.lit (2#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false))
]

private def b4G63_b : List DGuard := [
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

private def b4G63_c : List DGuard := [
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

private def b4B63 : DBool := (.cmp .eq (.bin .add (.bin .add (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.lit (65536#128).toNat .i64 false)) (.bin .mul (.bin .mul (.lit (6#128).toNat .i64 false) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.bin .mul (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)) (.bin .sub (.var 37 .i64) (.lit (65536#128).toNat .i64 false)))) (.lit (0#128).toNat .i64 false))


private theorem exec_b4_bb74a (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let env := ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16).setNat 13 t_nom
    SlotsWf env b4S74a →
    Executes Captured.body_4 (mkState 74 0 (evalSlots env b4S74a))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro sigma_c t_nom env hW1
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  refine stepBranch env Captured.body_4 74 b4S74a hW1 rfl trivial
    (fun hBi0 _ => by change decide (bi_c = 0) = true at hBi0; have := of_decide_eq_true hBi0; omega)
    (fun _ hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 26 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 25 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 24 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 23 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 22 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 21 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 20 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  exact exec_b4_mid is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb74b (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    let env := ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16).setNat 13 t_nom
    SlotsWf env b4S74b →
    Executes Captured.body_4 (mkState 74 0 (evalSlots env b4S74b))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro sigma_c t_nom env hW1
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  have hBiBounds : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := Proof.F0.clampNat_bounds bi 1000 1024000 (by decide)
  refine stepBranch env Captured.body_4 74 b4S74b hW1 rfl trivial
    (fun hBi0 _ => by change decide (bi_c = 0) = true at hBi0; have := of_decide_eq_true hBi0; omega)
    (fun _ hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 26 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 25 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 24 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 23 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 22 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 21 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  refine dropNatVar_under_exec _ Captured.body_4 76 20 _ 13 t_nom b4S76 _ (by omega) hW rfl (fun hW => ?_)
  exact exec_b4_mid is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb70 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let lo := Spec.minNat t_min t_max
    let hi := Spec.maxNat t_min t_max
    let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
    let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
    let total_margin := base_shift + m_star
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    hi < 18446744073709551616 →
    ¬ (mu ≥ hi) →
    ¬ (hi - mu ≤ total_margin) →
    (t_nom =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin) →
    SlotsWf ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S70 →
    Executes Captured.body_4
      (mkState 70 0 (evalSlots ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S70))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro sigma_c lo hi base_shift m_star total_margin t_nom hHiLt hLtN hGtN hTNomEq hWf70
  let envLn := (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16
  refine stepBranch envLn Captured.body_4 70 b4S70 hWf70 rfl
    ⟨by change mu + total_margin < 18446744073709551616; omega, trivial⟩
    (fun hTotLt hWf71 => ?_) (fun hTotGe hWf72 => ?_)
  · have hTLtN : mu + total_margin < lo := by
      change decide (mu + total_margin < lo) = true at hTotLt; exact of_decide_eq_true hTotLt
    have hEq : lo = t_nom := by rw [hTNomEq]; simp only [hLtN, hGtN, or_self, ↓reduceIte, hTLtN]
    refine stepGoto envLn Captured.body_4 71 _ hWf71 rfl trivial (fun hWf73 => ?_)
    refine stepGoto envLn Captured.body_4 73 _ hWf73 rfl trivial (fun hWf74 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 74 31 13 .i64 _ b4S74b _ _ hWf74 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    have hEnv : envLn.setNat 13 (DScalar.evalN envLn (.var 20 .i64)) = envLn.setNat 13 t_nom :=
      congrArg (envLn.setNat 13) hEq
    rw [hEnv] at hW1 ⊢
    exact exec_b4_bb74b is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 htmin htmax hW1
  · have hTGeN : ¬ (mu + total_margin < lo) := by
      change decide (mu + total_margin < lo) = false at hTotGe; exact of_decide_eq_false hTotGe
    have hEq : mu + total_margin = t_nom := by rw [hTNomEq]; simp only [hLtN, hGtN, or_self, ↓reduceIte, hTGeN]
    refine stepGoto envLn Captured.body_4 72 _ hWf72 rfl trivial (fun hWf73 => ?_)
    refine stepGoto envLn Captured.body_4 73 _ hWf73 rfl trivial (fun hWf74 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 74 31 13 .i64 _ b4S74b _ _ hWf74 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    have hEnv : envLn.setNat 13 (DScalar.evalN envLn (.bin .add (.var 4 .i64)
        (.bin .add (.var 25 .i64) (.bin .shr (.bin .mul (.var 12 .i64) (.var 26 .i64)) (.lit (16#128).toNat .i32 true))))) =
        envLn.setNat 13 t_nom :=
      congrArg (envLn.setNat 13) hEq
    rw [hEnv] at hW1 ⊢
    exact exec_b4_bb74b is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 htmin htmax hW1

private theorem exec_b4_bb67 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
    let lo := Spec.minNat t_min t_max
    let hi := Spec.maxNat t_min t_max
    let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
    let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
    let total_margin := base_shift + m_star
    let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
    hi < 18446744073709551616 →
    ¬ (mu ≥ hi) →
    (t_nom =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin) →
    SlotsWf ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S67 →
    Executes Captured.body_4
      (mkState 67 0 (evalSlots ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S67))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro sigma_c lo hi base_shift m_star total_margin t_nom hHiLt hLtN hTNomEq hWf67
  let envLn := (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16
  refine stepBranch envLn Captured.body_4 67 b4S67 hWf67 rfl
    ⟨by change mu ≤ hi; omega, trivial⟩
    (fun hDiffLe hWf68 => ?_) (fun hDiffGt hWf70 => ?_)
  · have hLeN : hi - mu ≤ total_margin := by
      change decide (hi - mu ≤ total_margin) = true at hDiffLe; exact of_decide_eq_true hDiffLe
    have hEq : hi = t_nom := by rw [hTNomEq]; simp only [hLeN, or_true, ↓reduceIte]
    refine stepGoto envLn Captured.body_4 68 _ hWf68 rfl trivial (fun hWf69 => ?_)
    refine stepGoto envLn Captured.body_4 69 _ hWf69 rfl trivial (fun hWf74 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 74 31 13 .i64 _ b4S74b _ _ hWf74 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    have hEnv : envLn.setNat 13 (DScalar.evalN envLn (.var 21 .i64)) = envLn.setNat 13 t_nom :=
      congrArg (envLn.setNat 13) hEq
    rw [hEnv] at hW1 ⊢
    exact exec_b4_bb74b is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 htmin htmax hW1
  · have hGtN : ¬ (hi - mu ≤ total_margin) := by
      change decide (hi - mu ≤ total_margin) = false at hDiffGt; exact of_decide_eq_false hDiffGt
    exact exec_b4_bb70 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 htmin htmax hHiLt hLtN hGtN hTNomEq hWf70

private theorem exec_b4_bb65 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max ln_q16 : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hLnLe : ln_q16 ≤ 726816)
    (hLnEq : ln_q16 = Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa))
    (hWf65 : SlotsWf ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S65) :
    Executes Captured.body_4
      (mkState 65 0 (evalSlots ((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16) b4S65))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envLn := (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 26 ln_q16
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let lo := Spec.minNat t_min t_max
  let hi := Spec.maxNat t_min t_max
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  let m_star := Nat.shiftRight (sigma_c * ln_q16) 16
  let total_margin := base_shift + m_star
  let t_nom := Spec.tailTimeWithWeightModel is_ul is_1s mu sigma_c beta kappa Spec.W_GEOM_Q16 t_min t_max
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 := Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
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
  have hTNomEq : t_nom =
      if mu ≥ hi ∨ hi - mu ≤ total_margin then hi
      else if mu + total_margin < lo then lo else mu + total_margin := by
    dsimp only [t_nom]; unfold Spec.tailTimeWithWeightModel; dsimp only [Spec.SIGMA_MIN_US, Spec.SIGMA_MAX_US]
    rw [clampNat_id hSigBounds.1 hSigBounds.2]
    have hWG : Spec.clampNat Spec.W_GEOM_Q16 Spec.W_MIN_Q16 Spec.Q16_ONE = Spec.W_GEOM_Q16 := rfl
    rw [hWG]
    change (if mu ≥ hi ∨ hi - mu ≤ base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) 16 then hi
      else if mu + (base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) 16) < lo then lo
      else mu + (base_shift + Nat.shiftRight (sigma_c * Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) 16)) = _
    rw [← hLnEq]
  refine stepBranch envLn Captured.body_4 65 b4S65 hWf65 rfl
    ⟨by change sigma_c * ln_q16 < 18446744073709551616; exact Nat.lt_of_le_of_lt hMStarMulLe c_mstar_mul_lt,
     by change 16 < 64; omega,
     by change base_shift + m_star < 18446744073709551616; omega,
     trivial⟩
    (fun hMuGe hWf66 => ?_) (fun hMuLt hWf67 => ?_)
  · have hGeN : mu ≥ hi := by change decide (mu ≥ hi) = true at hMuGe; exact of_decide_eq_true hMuGe
    have hEq : hi = t_nom := by rw [hTNomEq]; simp only [hGeN, true_or, ↓reduceIte]
    refine stepGoto envLn Captured.body_4 66 _ hWf66 rfl trivial (fun hWf69 => ?_)
    refine stepGoto envLn Captured.body_4 69 _ hWf69 rfl trivial (fun hWf74 => ?_)
    refine rebindScalar_exec envLn Captured.body_4 74 31 13 .i64 _ b4S74a _ _ hWf74 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    have hEnv : envLn.setNat 13 (DScalar.evalN envLn (.var 21 .i64)) = envLn.setNat 13 t_nom :=
      congrArg (envLn.setNat 13) hEq
    rw [hEnv] at hW1 ⊢
    exact exec_b4_bb74a is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 htmin htmax hW1
  · have hLtN : ¬ (mu ≥ hi) := by change decide (mu ≥ hi) = false at hMuLt; exact of_decide_eq_false hMuLt
    exact exec_b4_bb67 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max ln_q16 htmin htmax hHiLt hLtN hTNomEq hWf67

private theorem b4_63_p1 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 63).take 27) b4S63 [] = some (b4S63_a, b4G63_a) := rfl
private theorem b4_63_p2 :
    runStmts Captured.body_4.locals (((bbStmts Captured.body_4 63).drop 27).take 26) b4S63_a b4G63_a = some (b4S63_b, b4G63_b) := rfl
private theorem b4_63_p3 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 63).drop 53) b4S63_b b4G63_b = some (b4S63_c, b4G63_c) := rfl
private theorem b4_63_cond :
    dEvalPrim Captured.body_4.locals b4S63_c (.move { localId := 155, projection := [] }) = some (.bool b4B63, b4S64) := rfl
private theorem b4_63_run :
    runBlock Captured.body_4 63 b4S63 = some (.goto 64 b4S64 (b4G63_c ++ [.assertEq b4B63 false])) :=
  runBlock_assert_by_chunks3 Captured.body_4 63 27 26
    b4S63 b4S63_a b4S63_b b4S63_c b4S64 b4G63_a b4G63_b b4G63_c
    (.move { localId := 155, projection := [] }) false 64 b4B63
    ⟨rfl, rfl⟩ b4_63_p1 b4_63_p2 b4_63_p3 b4_63_cond

private theorem exec_b4_bb63 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 m3 k3 m4 k4 : Nat)
    (hk4Le : k4 ≤ 15) (hm4Lo : 65536 ≤ m4) (hm4Hi : m4 ≤ 131071)
    (hLnEq : k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) :
    let envM4 := (((((((((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1).setNat 33 m2).setNat 34 k2).setNat 35 m3).setNat 36 k3).setNat 37 m4).setNat 38 k4
    SlotsWf envM4 b4S63 →
    Executes Captured.body_4 (mkState 63 0 (evalSlots envM4 b4S63))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro envM4 hWf63
  let ln_q16 := Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)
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
  refine stepGoto envM4 Captured.body_4 63 b4S63 hWf63 b4_63_run ?_ (fun hWf64 => ?_)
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
    refine stepGoto envM4 Captured.body_4 64 b4S64 hWf64 rfl
      ⟨by change 0 < 6 * 65536 * 65536 + 6 * 65536 * f + f * f; rw [h6q2, h6q]; omega,
       by change k4 * 45426 < 18446744073709551616; exact Nat.lt_of_le_of_lt hkMul Proof.F4.c_k4_lt,
       by change k4 * 45426 + (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f) < 18446744073709551616
          exact Nat.lt_of_le_of_lt (Nat.add_le_add hkMul hFracLe) Proof.F4.c_ln_lt,
       trivial⟩
      (fun hWf65 => ?_)
    refine rebindScalar_exec envM4 Captured.body_4 65 100 26 .i64 _ b4S65 _ _ hWf65 rfl rfl rfl rfl rfl (fun hW => ?_)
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
    refine dropNatVar_under_exec _ Captured.body_4 65 38 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 37 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 36 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 35 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 34 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 33 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 32 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 31 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    refine dropNatVar_under_exec _ Captured.body_4 65 30 _ 26 ln_q16 b4S65 _ (by omega) hW rfl (fun hW => ?_)
    exact exec_b4_bb65 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max (Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) htmin htmax (Proof.F4.lnQ16_le_max _) rfl hW

private theorem exec_b4_bb60 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 m3 k3 : Nat) (hk3Le : k3 ≤ 14) :
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let envM3 := (((((((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1).setNat 33 m2).setNat 34 k2).setNat 35 m3).setNat 36 k3
    (k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) →
    SlotsWf envM3 b4S60 →
    Executes Captured.body_4 (mkState 60 0 (evalSlots envM3 b4S60))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m4 k4 envM3 ⟨hk4Le, hm4Lo, hm4Hi, hLnEq⟩ hWf60
  let envM4 := (envM3.setNat 37 m4).setNat 38 k4
  refine stepBranch envM3 Captured.body_4 60 b4S60 hWf60 rfl ⟨shlOk_lit1 (k := 17) (by omega), trivial⟩
    (fun hGe hWf61 => ?_) (fun hLt hWf62 => ?_)
  · have hGeN : m3 ≥ 131072 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM3 17 (by omega), Proof.F4.pow2_17] at hGe
      change decide (m3 ≥ 131072) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m3 1 = m4 := by simp [m4, hGeN]
    have hkEq : k3 + 1 = k4 := by simp [k4, hGeN]
    refine stepGoto envM3 Captured.body_4 61 _ hWf61 rfl
      ⟨by change 1 < 64; omega, by change k3 + 1 < 18446744073709551616; omega, trivial⟩
      (fun hWf63 => ?_)
    refine rebindScalar_exec envM3 Captured.body_4 63 104 37 .i64 _ _ _ _ hWf63 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 63 110 38 .i64 _ b4S63 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM3.setNat 37 (DScalar.evalN envM3 (.bin .shr (.var 35 .i64) (.lit (1#128).toNat .i32 true)))).setNat 38
        (DScalar.evalN (envM3.setNat 37 (DScalar.evalN envM3 (.bin .shr (.var 35 .i64) (.lit (1#128).toNat .i32 true))))
          (.bin .add (.var 36 .i64) (.lit (1#128).toNat .i64 false)))) = envM4 :=
      calc (envM3.setNat 37 (Nat.shiftRight m3 1)).setNat 38 (k3 + 1)
          = (envM3.setNat 37 m4).setNat 38 (k3 + 1) := by rw [hmEq]
        _ = envM4 := congrArg ((envM3.setNat 37 m4).setNat 38) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb63 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 m4 k4 hk4Le hm4Lo hm4Hi hLnEq hW2
  · have hLtN : ¬ (m3 ≥ 131072) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM3 17 (by omega), Proof.F4.pow2_17] at hLt
      change decide (m3 ≥ 131072) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m3 = m4 := by simp [m4, hLtN]
    have hkEq : k3 = k4 := by simp [k4, hLtN]
    refine stepGoto envM3 Captured.body_4 62 _ hWf62 rfl trivial (fun hWf63 => ?_)
    refine rebindScalar_exec envM3 Captured.body_4 63 104 37 .i64 _ _ _ _ hWf63 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 63 110 38 .i64 _ b4S63 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM3.setNat 37 (DScalar.evalN envM3 (.var 35 .i64))).setNat 38
        (DScalar.evalN (envM3.setNat 37 (DScalar.evalN envM3 (.var 35 .i64))) (.var 36 .i64))) = envM4 :=
      calc (envM3.setNat 37 m3).setNat 38 k3
          = (envM3.setNat 37 m4).setNat 38 k3 := by rw [hmEq]
        _ = envM4 := congrArg ((envM3.setNat 37 m4).setNat 38) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb63 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 m4 k4 hk4Le hm4Lo hm4Hi hLnEq hW2

private theorem exec_b4_bb57 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 m2 k2 : Nat) (hk2Le : k2 ≤ 12) :
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let envM2 := (((((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1).setNat 33 m2).setNat 34 k2
    (k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) →
    SlotsWf envM2 b4S57 →
    Executes Captured.body_4 (mkState 57 0 (evalSlots envM2 b4S57))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m3 k3 m4 k4 envM2 hTail hWf57
  have hk3Le : k3 ≤ 14 := by dsimp only [k3]; split <;> omega
  let envM3 := (envM2.setNat 35 m3).setNat 36 k3
  refine stepBranch envM2 Captured.body_4 57 b4S57 hWf57 rfl ⟨shlOk_lit1 (k := 18) (by omega), trivial⟩
    (fun hGe hWf58 => ?_) (fun hLt hWf59 => ?_)
  · have hGeN : m2 ≥ 262144 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM2 18 (by omega), Proof.F4.pow2_18] at hGe
      change decide (m2 ≥ 262144) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m2 2 = m3 := by simp [m3, hGeN]
    have hkEq : k2 + 2 = k3 := by simp [k3, hGeN]
    refine stepGoto envM2 Captured.body_4 58 _ hWf58 rfl
      ⟨by change 2 < 64; omega, by change k2 + 2 < 18446744073709551616; omega, trivial⟩
      (fun hWf60 => ?_)
    refine rebindScalar_exec envM2 Captured.body_4 60 104 35 .i64 _ _ _ _ hWf60 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 60 110 36 .i64 _ b4S60 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM2.setNat 35 (DScalar.evalN envM2 (.bin .shr (.var 33 .i64) (.lit (2#128).toNat .i32 true)))).setNat 36
        (DScalar.evalN (envM2.setNat 35 (DScalar.evalN envM2 (.bin .shr (.var 33 .i64) (.lit (2#128).toNat .i32 true))))
          (.bin .add (.var 34 .i64) (.lit (2#128).toNat .i64 false)))) = envM3 :=
      calc (envM2.setNat 35 (Nat.shiftRight m2 2)).setNat 36 (k2 + 2)
          = (envM2.setNat 35 m3).setNat 36 (k2 + 2) := by rw [hmEq]
        _ = envM3 := congrArg ((envM2.setNat 35 m3).setNat 36) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb60 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 hk3Le hTail hW2
  · have hLtN : ¬ (m2 ≥ 262144) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM2 18 (by omega), Proof.F4.pow2_18] at hLt
      change decide (m2 ≥ 262144) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m2 = m3 := by simp [m3, hLtN]
    have hkEq : k2 = k3 := by simp [k3, hLtN]
    refine stepGoto envM2 Captured.body_4 59 _ hWf59 rfl trivial (fun hWf60 => ?_)
    refine rebindScalar_exec envM2 Captured.body_4 60 104 35 .i64 _ _ _ _ hWf60 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 60 110 36 .i64 _ b4S60 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM2.setNat 35 (DScalar.evalN envM2 (.var 33 .i64))).setNat 36
        (DScalar.evalN (envM2.setNat 35 (DScalar.evalN envM2 (.var 33 .i64))) (.var 34 .i64))) = envM3 :=
      calc (envM2.setNat 35 m2).setNat 36 k2
          = (envM2.setNat 35 m3).setNat 36 k2 := by rw [hmEq]
        _ = envM3 := congrArg ((envM2.setNat 35 m3).setNat 36) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb60 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 m3 k3 hk3Le hTail hW2

private theorem exec_b4_bb54 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (m0 m1 k1 : Nat) (hk1Le : k1 ≤ 8) :
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let envM1 := (((b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0).setNat 31 m1).setNat 32 k1
    (k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      k4 * 45426 + (3 * (m4 - 65536) * (2 * 65536 + (m4 - 65536)) * 65536) /
        (6 * 65536 * 65536 + 6 * 65536 * (m4 - 65536) + (m4 - 65536) * (m4 - 65536)) =
        Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) →
    SlotsWf envM1 b4S54 →
    Executes Captured.body_4 (mkState 54 0 (evalSlots envM1 b4S54))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m2 k2 m3 k3 m4 k4 envM1 hTail hWf54
  have hk2Le : k2 ≤ 12 := by dsimp only [k2]; split <;> omega
  let envM2 := (envM1.setNat 33 m2).setNat 34 k2
  refine stepBranch envM1 Captured.body_4 54 b4S54 hWf54 rfl ⟨shlOk_lit1 (k := 20) (by omega), trivial⟩
    (fun hGe hWf55 => ?_) (fun hLt hWf56 => ?_)
  · have hGeN : m1 ≥ 1048576 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM1 20 (by omega), Proof.F4.pow2_20] at hGe
      change decide (m1 ≥ 1048576) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m1 4 = m2 := by simp [m2, hGeN]
    have hkEq : k1 + 4 = k2 := by simp [k2, hGeN]
    refine stepGoto envM1 Captured.body_4 55 _ hWf55 rfl
      ⟨by change 4 < 64; omega, by change k1 + 4 < 18446744073709551616; omega, trivial⟩
      (fun hWf57 => ?_)
    refine rebindScalar_exec envM1 Captured.body_4 57 104 33 .i64 _ _ _ _ hWf57 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 57 110 34 .i64 _ b4S57 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM1.setNat 33 (DScalar.evalN envM1 (.bin .shr (.var 31 .i64) (.lit (4#128).toNat .i32 true)))).setNat 34
        (DScalar.evalN (envM1.setNat 33 (DScalar.evalN envM1 (.bin .shr (.var 31 .i64) (.lit (4#128).toNat .i32 true))))
          (.bin .add (.var 32 .i64) (.lit (4#128).toNat .i64 false)))) = envM2 :=
      calc (envM1.setNat 33 (Nat.shiftRight m1 4)).setNat 34 (k1 + 4)
          = (envM1.setNat 33 m2).setNat 34 (k1 + 4) := by rw [hmEq]
        _ = envM2 := congrArg ((envM1.setNat 33 m2).setNat 34) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb57 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 hk2Le hTail hW2
  · have hLtN : ¬ (m1 ≥ 1048576) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM1 20 (by omega), Proof.F4.pow2_20] at hLt
      change decide (m1 ≥ 1048576) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m1 = m2 := by simp [m2, hLtN]
    have hkEq : k1 = k2 := by simp [k2, hLtN]
    refine stepGoto envM1 Captured.body_4 56 _ hWf56 rfl trivial (fun hWf57 => ?_)
    refine rebindScalar_exec envM1 Captured.body_4 57 104 33 .i64 _ _ _ _ hWf57 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 57 110 34 .i64 _ b4S57 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM1.setNat 33 (DScalar.evalN envM1 (.var 31 .i64))).setNat 34
        (DScalar.evalN (envM1.setNat 33 (DScalar.evalN envM1 (.var 31 .i64))) (.var 32 .i64))) = envM2 :=
      calc (envM1.setNat 33 m1).setNat 34 k1
          = (envM1.setNat 33 m2).setNat 34 k1 := by rw [hmEq]
        _ = envM2 := congrArg ((envM1.setNat 33 m2).setNat 34) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb57 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 m2 k2 hk2Le hTail hW2

private theorem exec_b4_bb51 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hGtN : ¬ (b4S1Arg is_ul sigma beta kappa ≤ 65536)) :
    let m0 := Spec.minNat (b4S1Arg is_ul sigma beta kappa) Spec.LN_X_MAX_Q16
    let envM0 := (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 30 m0
    SlotsWf envM0 b4S51 →
    Executes Captured.body_4 (mkState 51 0 (evalSlots envM0 b4S51))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro m0 envM0 hWf51
  let arg_q16 := b4S1Arg is_ul sigma beta kappa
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
        Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa) := by
    refine ⟨hNorm.1, hNorm.2.1, hNorm.2.2.1, ?_⟩
    unfold Spec.lnQ16Model
    simp only [Spec.Q16_ONE, Spec.LN2_Q16, show ¬ (b4S1Arg is_ul sigma beta kappa ≤ 65536) from hGtN, ↓reduceIte]; rfl
  let envM1 := (envM0.setNat 31 m1).setNat 32 k1
  refine stepBranch envM0 Captured.body_4 51 b4S51 hWf51 rfl ⟨shlOk_lit1 (k := 24) (by omega), trivial⟩
    (fun hGe hWf52 => ?_) (fun hLt hWf53 => ?_)
  · have hGeN : m0 ≥ 16777216 := by
      dsimp only [DBool.evalB, evalNatCmp] at hGe
      rw [eval_shl_lit1 envM0 24 (by omega), Proof.F4.pow2_24] at hGe
      change decide (m0 ≥ 16777216) = true at hGe; exact of_decide_eq_true hGe
    have hmEq : Nat.shiftRight m0 8 = m1 := by simp [m1, hGeN]
    have hkEq : 8 = k1 := by simp [k1, hGeN]
    refine stepGoto envM0 Captured.body_4 52 _ hWf52 rfl
      ⟨by change 8 < 64; omega, by change 0 + 8 < 18446744073709551616; omega, trivial⟩
      (fun hWf54 => ?_)
    refine rebindScalar_exec envM0 Captured.body_4 54 104 31 .i64 _ _ _ _ hWf54 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 54 110 32 .i64 _ b4S54 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM0.setNat 31 (DScalar.evalN envM0 (.bin .shr (.var 30 .i64) (.lit (8#128).toNat .i32 true)))).setNat 32
        (DScalar.evalN (envM0.setNat 31 (DScalar.evalN envM0 (.bin .shr (.var 30 .i64) (.lit (8#128).toNat .i32 true))))
          (.bin .add (.lit (0#128).toNat .i64 false) (.lit (8#128).toNat .i64 false)))) = envM1 :=
      calc (envM0.setNat 31 (Nat.shiftRight m0 8)).setNat 32 8
          = (envM0.setNat 31 m1).setNat 32 8 := by rw [hmEq]
        _ = envM1 := congrArg ((envM0.setNat 31 m1).setNat 32) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb54 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 hk1Le hTail hW2
  · have hLtN : ¬ (m0 ≥ 16777216) := by
      dsimp only [DBool.evalB, evalNatCmp] at hLt
      rw [eval_shl_lit1 envM0 24 (by omega), Proof.F4.pow2_24] at hLt
      change decide (m0 ≥ 16777216) = false at hLt; exact of_decide_eq_false hLt
    have hmEq : m0 = m1 := by simp [m1, hLtN]
    have hkEq : 0 = k1 := by simp [k1, hLtN]
    refine stepGoto envM0 Captured.body_4 53 _ hWf53 rfl trivial (fun hWf54 => ?_)
    refine rebindScalar_exec envM0 Captured.body_4 54 104 31 .i64 _ _ _ _ hWf54 rfl rfl rfl rfl rfl (fun hW1 => ?_)
    refine rebindScalar_exec _ Captured.body_4 54 110 32 .i64 _ b4S54 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
    have hEnv : ((envM0.setNat 31 (DScalar.evalN envM0 (.var 30 .i64))).setNat 32
        (DScalar.evalN (envM0.setNat 31 (DScalar.evalN envM0 (.var 30 .i64))) (.lit (0#128).toNat .i64 false))) = envM1 :=
      calc (envM0.setNat 31 m0).setNat 32 0
          = (envM0.setNat 31 m1).setNat 32 0 := by rw [hmEq]
        _ = envM1 := congrArg ((envM0.setNat 31 m1).setNat 32) hkEq
    rw [hEnv] at hW2 ⊢
    exact exec_b4_bb54 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax m0 m1 k1 hk1Le hTail hW2

private theorem exec_b4_bb48 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hGtN : ¬ (b4S1Arg is_ul sigma beta kappa ≤ 65536))
    (hWf48 : SlotsWf (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S48) :
    Executes Captured.body_4
      (mkState 48 0 (evalSlots (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S48))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env6 := b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let arg_q16 := b4S1Arg is_ul sigma beta kappa
  let m0 := Spec.minNat arg_q16 Spec.LN_X_MAX_Q16
  let envM0 := env6.setNat 30 m0
  refine stepBranch env6 Captured.body_4 48 b4S48 hWf48 rfl trivial
    (fun hLt hWf49 => ?_) (fun hGe hWf50 => ?_)
  · have hLtN : arg_q16 < 4294967295 := by change decide (arg_q16 < 4294967295) = true at hLt; exact of_decide_eq_true hLt
    have hm0Eq : arg_q16 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hLtN]
    refine stepGoto env6 Captured.body_4 49 _ hWf49 rfl trivial (fun hWf51 => ?_)
    refine rebindScalar_exec env6 Captured.body_4 51 104 30 .i64 _ b4S51 _ _ hWf51 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env6.setNat 30 (DScalar.evalN env6 d1Arg) = envM0 := congrArg (env6.setNat 30) hm0Eq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb51 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hGtN hW
  · have hGeN : ¬ (arg_q16 < 4294967295) := by change decide (arg_q16 < 4294967295) = false at hGe; exact of_decide_eq_false hGe
    have hm0Eq : 4294967295 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hGeN]
    refine stepGoto env6 Captured.body_4 50 _ hWf50 rfl trivial (fun hWf51 => ?_)
    refine rebindScalar_exec env6 Captured.body_4 51 104 30 .i64 _ b4S51 _ _ hWf51 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env6.setNat 30 (DScalar.evalN env6 (.lit (4294967295#128).toNat .i64 false)) = envM0 :=
      congrArg (env6.setNat 30) hm0Eq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb51 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hGtN hW

private theorem b4_45_p1 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 45).take 19) b4S45 [] = some (b4S45_a, b4G45_a) := rfl
private theorem b4_45_p2 :
    runStmts Captured.body_4.locals ((bbStmts Captured.body_4 45).drop 19) b4S45_a b4G45_a = some (b4S45_b, b4G45_b) := rfl
private theorem b4_45_cond :
    dEvalPrim Captured.body_4.locals b4S45_b (.move { localId := 99, projection := [] }) = some (.bool b4B45, b4S46) := rfl
private theorem b4_45_run :
    runBlock Captured.body_4 45 b4S45 = some (.goto 46 b4S46 (b4G45_b ++ [.assertEq b4B45 false])) :=
  runBlock_assert_by_chunks2 Captured.body_4 45 19
    b4S45 b4S45_a b4S45_b b4S46 b4G45_a b4G45_b
    (.move { localId := 99, projection := [] }) false 46 b4B45
    ⟨rfl, rfl⟩ b4_45_p1 b4_45_p2 b4_45_cond

private theorem exec_b4_bb45 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf45 : SlotsWf (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S45) :
    Executes Captured.body_4
      (mkState 45 0 (evalSlots (b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S45))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env6 := b4S1Env6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let bp_q16 := Nat.shiftRight (beta_c * p_q10) 4
  let bpw_q16 := Nat.shiftRight (bp_q16 * Spec.W_GEOM_Q16) 16
  let arg_q16 := (bpw_q16 * kappa_c) / sigma_c
  let ln_q16 := Spec.lnQ16Model arg_q16
  let envLn := b4S1EnvLn is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 := Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  have hBetBounds : 256 ≤ beta_c ∧ beta_c ≤ 4096 := Proof.F0.clampNat_bounds beta 256 4096 (by decide)
  have hKapLe : kappa_c ≤ 1000000 := by dsimp only [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US]; split <;> omega
  have hPLe : p_q10 ≤ 870 := by dsimp only [p_q10, Spec.P_UL_Q10, Spec.P_DL_Q10]; cases is_ul <;> decide
  have hBpMulLe : beta_c * p_q10 ≤ 4096 * 870 := Nat.mul_le_mul hBetBounds.2 hPLe
  have hBpLe : bp_q16 ≤ 222720 := by
    dsimp only [bp_q16]; rw [Proof.F4.shr_eq_div_pow]
    change (beta_c * p_q10) / 16 ≤ 222720; exact Nat.le_trans (Nat.div_le_div_right hBpMulLe) c_bp_div_le
  have hWGeomLe : Spec.W_GEOM_Q16 ≤ 65536 := by decide
  have hBpwMulLe : bp_q16 * Spec.W_GEOM_Q16 ≤ 222720 * 65536 := Nat.mul_le_mul hBpLe hWGeomLe
  have hBpwLe : bpw_q16 ≤ 222720 := by
    dsimp only [bpw_q16]; rw [Proof.F4.shr_eq_div_pow]
    change (bp_q16 * Spec.W_GEOM_Q16) / 65536 ≤ 222720; exact Nat.le_trans (Nat.div_le_div_right hBpwMulLe) c_bpw_div_le
  have hNumLe : bpw_q16 * kappa_c ≤ 222720 * 1000000 := Nat.mul_le_mul hBpwLe hKapLe
  refine stepGoto env6 Captured.body_4 45 b4S45 hWf45 b4_45_run
    ⟨by change beta_c * p_q10 < 18446744073709551616; exact Nat.lt_of_le_of_lt hBpMulLe c_bp_lt,
     by change 4 < 64; omega,
     by change bp_q16 * 38271 < 18446744073709551616; exact Nat.lt_of_le_of_lt hBpwMulLe c_bpw_lt,
     by change 16 < 64; omega,
     by change bpw_q16 * kappa_c < 18446744073709551616; exact Nat.lt_of_le_of_lt hNumLe c_num_tw_lt,
     by change decide (sigma_c = 0) = false; exact decide_eq_false (by omega),
     trivial⟩
    (fun hWf46 => ?_)
  refine stepBranch env6 Captured.body_4 46 b4S46 hWf46 rfl
    ⟨by change 0 < sigma_c; omega, trivial⟩
    (fun hArgLe hWf47 => ?_) (fun hArgGt hWf48 => ?_)
  · have hLeN : arg_q16 ≤ 65536 := by change decide (arg_q16 ≤ 65536) = true at hArgLe; exact of_decide_eq_true hArgLe
    have hLnEq : 0 = ln_q16 := by simp [ln_q16, Spec.lnQ16Model, Spec.Q16_ONE, hLeN]
    refine stepGoto env6 Captured.body_4 47 _ hWf47 rfl trivial (fun hWf65 => ?_)
    refine rebindScalar_exec env6 Captured.body_4 65 100 26 .i64 _ b4S65 _ _ hWf65 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env6.setNat 26 (DScalar.evalN env6 (.lit (0#128).toNat .i64 false)) = envLn :=
      congrArg (env6.setNat 26) hLnEq
    rw [hEnv] at hW ⊢
    exact exec_b4_bb65 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max (Spec.lnQ16Model (b4S1Arg is_ul sigma beta kappa)) htmin htmax (Proof.F4.lnQ16_le_max _) rfl hW
  · have hGtN : ¬ (arg_q16 ≤ 65536) := by change decide (arg_q16 ≤ 65536) = false at hArgGt; exact of_decide_eq_false hArgGt
    exact exec_b4_bb48 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hGtN hWf48

private theorem exec_b4_bb42 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
    let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
    let env5 := ((b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c).setNat 24 p_q10
    SlotsWf env5 b4S42 →
    Executes Captured.body_4 (mkState 42 0 (evalSlots env5 b4S42))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro kappa_c p_q10 env5 hWf42
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let base_shift := if is_1s then sigma_c else Nat.shiftRight sigma_c 1
  let env6 := env5.setNat 25 base_shift
  refine stepBranch env5 Captured.body_4 42 b4S42 hWf42 rfl trivial
    (fun h1sT hWf43 => ?_) (fun h1sF hWf44 => ?_)
  · have hT : is_1s = true := by change is_1s = true at h1sT; exact h1sT
    have hEq : sigma_c = base_shift := by simp [base_shift, hT]
    refine stepGoto env5 Captured.body_4 43 _ hWf43 rfl trivial (fun hWf45 => ?_)
    refine rebindScalar_exec env5 Captured.body_4 45 82 25 .i64 _ b4S45 _ _ hWf45 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env5.setNat 25 (DScalar.evalN env5 (.var 12 .i64)) = env6 := congrArg (env5.setNat 25) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb45 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hF : is_1s = false := by change is_1s = false at h1sF; exact h1sF
    have hEq : Nat.shiftRight sigma_c 1 = base_shift := by simp [base_shift, hF]
    refine stepGoto env5 Captured.body_4 44 _ hWf44 rfl ⟨by change 1 < 64; omega, trivial⟩ (fun hWf45 => ?_)
    refine rebindScalar_exec env5 Captured.body_4 45 82 25 .i64 _ b4S45 _ _ hWf45 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env5.setNat 25 (DScalar.evalN env5 (.bin .shr (.var 12 .i64) (.lit (1#128).toNat .i32 true))) = env6 :=
      congrArg (env5.setNat 25) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb45 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb39 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
    let env4 := (b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c
    SlotsWf env4 b4S39 →
    Executes Captured.body_4 (mkState 39 0 (evalSlots env4 b4S39))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro kappa_c env4 hWf39
  let p_q10 := if is_ul then Spec.P_UL_Q10 else Spec.P_DL_Q10
  let env5 := env4.setNat 24 p_q10
  refine stepBranch env4 Captured.body_4 39 b4S39 hWf39 rfl trivial
    (fun hUlT hWf40 => ?_) (fun hUlF hWf41 => ?_)
  · have hT : is_ul = true := by change is_ul = true at hUlT; exact hUlT
    have hEq : 870 = p_q10 := by simp [p_q10, Spec.P_UL_Q10, hT]
    refine stepGoto env4 Captured.body_4 40 _ hWf40 rfl trivial (fun hWf42 => ?_)
    refine rebindScalar_exec env4 Captured.body_4 42 80 24 .i64 _ b4S42 _ _ hWf42 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env4.setNat 24 (DScalar.evalN env4 (.lit (870#128).toNat .i64 false)) = env5 :=
      congrArg (env4.setNat 24) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb42 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hF : is_ul = false := by change is_ul = false at hUlF; exact hUlF
    have hEq : 563 = p_q10 := by simp [p_q10, Spec.P_DL_Q10, hF]
    refine stepGoto env4 Captured.body_4 41 _ hWf41 rfl trivial (fun hWf42 => ?_)
    refine rebindScalar_exec env4 Captured.body_4 42 80 24 .i64 _ b4S42 _ _ hWf42 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env4.setNat 24 (DScalar.evalN env4 (.lit (563#128).toNat .i64 false)) = env5 :=
      congrArg (env4.setNat 24) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb42 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb33 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
    let env4 := (b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 23 kappa_c
    SlotsWf env4 b4S33 →
    Executes Captured.body_4 (mkState 33 0 (evalSlots env4 b4S33))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro kappa_c env4 hWf33
  refine stepBranch env4 Captured.body_4 33 b4S33 hWf33 rfl trivial
    (fun hLt _ => by change decide (38271 < 16384) = true at hLt; have := of_decide_eq_true hLt; omega)
    (fun _ hWf35 => ?_)
  refine stepBranch env4 Captured.body_4 35 _ hWf35 rfl trivial
    (fun hGt _ => by change decide (38271 > 65536) = true at hGt; have := of_decide_eq_true hGt; omega)
    (fun _ hWf37 => ?_)
  refine stepGoto env4 Captured.body_4 37 _ hWf37 rfl trivial (fun hWf38 => ?_)
  refine stepGoto env4 Captured.body_4 38 _ hWf38 rfl trivial (fun hWf39 => ?_)
  exact exec_b4_bb39 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf39

private theorem exec_b4_bb30 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf30 : SlotsWf (b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S30) :
    Executes Captured.body_4
      (mkState 30 0 (evalSlots (b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S30))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env3 := b4S1Env3 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let kappa_c := Spec.minNat kappa Spec.KAPPA_MAX_US
  let env4 := env3.setNat 23 kappa_c
  refine stepBranch env3 Captured.body_4 30 b4S30 hWf30 rfl trivial
    (fun hLt hWf31 => ?_) (fun hGe hWf32 => ?_)
  · have h1 : kappa < 1000000 := by change decide (kappa < 1000000) = true at hLt; exact of_decide_eq_true hLt
    have hEq : kappa = kappa_c := by simp [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US, h1]
    refine stepGoto env3 Captured.body_4 31 _ hWf31 rfl trivial (fun hWf33 => ?_)
    refine rebindScalar_exec env3 Captured.body_4 33 64 23 .i64 _ b4S33 _ _ hWf33 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env3.setNat 23 (DScalar.evalN env3 (.var 7 .i64)) = env4 := congrArg (env3.setNat 23) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb33 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h1 : ¬ (kappa < 1000000) := by change decide (kappa < 1000000) = false at hGe; exact of_decide_eq_false hGe
    have hEq : 1000000 = kappa_c := by simp [kappa_c, Spec.minNat, Spec.KAPPA_MAX_US, h1]
    refine stepGoto env3 Captured.body_4 32 _ hWf32 rfl trivial (fun hWf33 => ?_)
    refine rebindScalar_exec env3 Captured.body_4 33 64 23 .i64 _ b4S33 _ _ hWf33 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env3.setNat 23 (DScalar.evalN env3 (.lit (1000000#128).toNat .i64 false)) = env4 :=
      congrArg (env3.setNat 23) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb33 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb26 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hNotLt : ¬ (beta < 256)) :
    let env2 := ((b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 20 (Spec.minNat t_min t_max)).setNat 21 (Spec.maxNat t_min t_max)
    SlotsWf env2 b4S26 →
    Executes Captured.body_4 (mkState 26 0 (evalSlots env2 b4S26))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro env2 hWf26
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let env3 := env2.setNat 22 beta_c
  refine stepBranch env2 Captured.body_4 26 b4S26 hWf26 rfl trivial
    (fun hGt hWf27 => ?_) (fun hLe hWf28 => ?_)
  · have h2 : beta > 4096 := by change decide (beta > 4096) = true at hGt; exact of_decide_eq_true hGt
    have hEq : 4096 = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, Spec.BETA_MAX_Q10_DEFAULT, hNotLt, h2]
    refine stepGoto env2 Captured.body_4 27 _ hWf27 rfl trivial (fun hWf29 => ?_)
    refine stepGoto env2 Captured.body_4 29 _ hWf29 rfl trivial (fun hWf30 => ?_)
    refine rebindScalar_exec env2 Captured.body_4 30 54 22 .i64 _ b4S30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env2.setNat 22 (DScalar.evalN env2 (.lit (4096#128).toNat .i64 false)) = env3 :=
      congrArg (env2.setNat 22) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb30 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h2 : ¬ (beta > 4096) := by change decide (beta > 4096) = false at hLe; exact of_decide_eq_false hLe
    have hEq : beta = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, Spec.BETA_MAX_Q10_DEFAULT, hNotLt, h2]
    refine stepGoto env2 Captured.body_4 28 _ hWf28 rfl trivial (fun hWf29 => ?_)
    refine stepGoto env2 Captured.body_4 29 _ hWf29 rfl trivial (fun hWf30 => ?_)
    refine rebindScalar_exec env2 Captured.body_4 30 54 22 .i64 _ b4S30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env2.setNat 22 (DScalar.evalN env2 (.var 6 .i64)) = env3 :=
      congrArg (env2.setNat 22) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb30 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb24 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let env2 := ((b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 20 (Spec.minNat t_min t_max)).setNat 21 (Spec.maxNat t_min t_max)
    SlotsWf env2 b4S24 →
    Executes Captured.body_4 (mkState 24 0 (evalSlots env2 b4S24))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro env2 hWf24
  let beta_c := Spec.clampNat beta Spec.BETA_MIN_Q10_DEFAULT Spec.BETA_MAX_Q10_DEFAULT
  let env3 := env2.setNat 22 beta_c
  refine stepBranch env2 Captured.body_4 24 b4S24 hWf24 rfl trivial
    (fun hLt hWf25 => ?_) (fun hGe hWf26 => ?_)
  · have h1 : beta < 256 := by change decide (beta < 256) = true at hLt; exact of_decide_eq_true hLt
    have hEq : 256 = beta_c := by simp [beta_c, Spec.clampNat, Spec.BETA_MIN_Q10_DEFAULT, h1]
    refine stepGoto env2 Captured.body_4 25 _ hWf25 rfl trivial (fun hWf30 => ?_)
    refine rebindScalar_exec env2 Captured.body_4 30 54 22 .i64 _ b4S30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env2.setNat 22 (DScalar.evalN env2 (.lit (256#128).toNat .i64 false)) = env3 :=
      congrArg (env2.setNat 22) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb30 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hNotLt : ¬ (beta < 256) := by change decide (beta < 256) = false at hGe; exact of_decide_eq_false hGe
    exact exec_b4_bb26 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hNotLt hWf26

private theorem exec_b4_bb18 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let env2 := ((b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 20 (Spec.minNat t_min t_max)).setNat 21 (Spec.maxNat t_min t_max)
    SlotsWf env2 b4S18 →
    Executes Captured.body_4 (mkState 18 0 (evalSlots env2 b4S18))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro env2 hWf18
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  have hSigBounds : 2000 ≤ sigma_c ∧ sigma_c ≤ 40000 := Proof.F0.clampNat_bounds sigma 2000 40000 (by decide)
  refine stepBranch env2 Captured.body_4 18 b4S18 hWf18 rfl trivial
    (fun hLt _ => by change decide (sigma_c < 2000) = true at hLt; have := of_decide_eq_true hLt; omega)
    (fun _ hWf20 => ?_)
  refine stepBranch env2 Captured.body_4 20 _ hWf20 rfl trivial
    (fun hGt _ => by change decide (sigma_c > 40000) = true at hGt; have := of_decide_eq_true hGt; omega)
    (fun _ hWf22 => ?_)
  refine stepGoto env2 Captured.body_4 22 _ hWf22 rfl trivial (fun hWf23 => ?_)
  refine stepGoto env2 Captured.body_4 23 _ hWf23 rfl trivial (fun hWf24 => ?_)
  exact exec_b4_bb24 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hWf24

private theorem exec_b4_bb15 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let env1 := (b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 20 (Spec.minNat t_min t_max)
    SlotsWf env1 b4S15 →
    Executes Captured.body_4 (mkState 15 0 (evalSlots env1 b4S15))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro env1 hWf15
  let hi := Spec.maxNat t_min t_max
  let env2 := env1.setNat 21 hi
  refine stepBranch env1 Captured.body_4 15 b4S15 hWf15 rfl trivial
    (fun hGt hWf16 => ?_) (fun hLe hWf17 => ?_)
  · have h1 : t_min > t_max := by change decide (t_min > t_max) = true at hGt; exact of_decide_eq_true hGt
    have hEq : t_min = hi := by simp [hi, Spec.maxNat, h1]
    refine stepGoto env1 Captured.body_4 16 _ hWf16 rfl trivial (fun hWf18 => ?_)
    refine rebindScalar_exec env1 Captured.body_4 18 38 21 .i64 _ b4S18 _ _ hWf18 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env1.setNat 21 (DScalar.evalN env1 (.var 9 .i64)) = env2 := congrArg (env1.setNat 21) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb18 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h1 : ¬ (t_min > t_max) := by change decide (t_min > t_max) = false at hLe; exact of_decide_eq_false hLe
    have hEq : t_max = hi := by simp [hi, Spec.maxNat, h1]
    refine stepGoto env1 Captured.body_4 17 _ hWf17 rfl trivial (fun hWf18 => ?_)
    refine rebindScalar_exec env1 Captured.body_4 18 38 21 .i64 _ b4S18 _ _ hWf18 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env1.setNat 21 (DScalar.evalN env1 (.var 10 .i64)) = env2 := congrArg (env1.setNat 21) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb18 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb12 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hWf12 : SlotsWf (b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S12) :
    Executes Captured.body_4
      (mkState 12 0 (evalSlots (b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max) b4S12))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let envTop := b4TopEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let lo := Spec.minNat t_min t_max
  let env1 := envTop.setNat 20 lo
  refine stepBranch envTop Captured.body_4 12 b4S12 hWf12 rfl trivial
    (fun hLt hWf13 => ?_) (fun hGe hWf14 => ?_)
  · have h1 : t_min < t_max := by change decide (t_min < t_max) = true at hLt; exact of_decide_eq_true hLt
    have hEq : t_min = lo := by simp [lo, Spec.minNat, h1]
    refine stepGoto envTop Captured.body_4 13 _ hWf13 rfl trivial (fun hWf15 => ?_)
    refine rebindScalar_exec envTop Captured.body_4 15 32 20 .i64 _ b4S15 _ _ hWf15 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : envTop.setNat 20 (DScalar.evalN envTop (.var 9 .i64)) = env1 := congrArg (envTop.setNat 20) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb15 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h1 : ¬ (t_min < t_max) := by change decide (t_min < t_max) = false at hGe; exact of_decide_eq_false hGe
    have hEq : t_max = lo := by simp [lo, Spec.minNat, h1]
    refine stepGoto envTop Captured.body_4 14 _ hWf14 rfl trivial (fun hWf15 => ?_)
    refine rebindScalar_exec envTop Captured.body_4 15 32 20 .i64 _ b4S15 _ _ hWf15 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : envTop.setNat 20 (DScalar.evalN envTop (.var 10 .i64)) = env1 := congrArg (envTop.setNat 20) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb15 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem b4_locs_len : Captured.body_4.locals.length = 381 := rfl
private theorem b4_s0_p0  : initDSlotsLoop Captured.body_4 ttArgs 0   ((Captured.body_4.locals.drop 0).take 20)   = (b4S0.drop 0).take 20   := rfl
private theorem b4_s0_p1  : initDSlotsLoop Captured.body_4 ttArgs 20  ((Captured.body_4.locals.drop 20).take 20)  = (b4S0.drop 20).take 20  := rfl
private theorem b4_s0_p2  : initDSlotsLoop Captured.body_4 ttArgs 40  ((Captured.body_4.locals.drop 40).take 20)  = (b4S0.drop 40).take 20  := rfl
private theorem b4_s0_p3  : initDSlotsLoop Captured.body_4 ttArgs 60  ((Captured.body_4.locals.drop 60).take 20)  = (b4S0.drop 60).take 20  := rfl
private theorem b4_s0_p4  : initDSlotsLoop Captured.body_4 ttArgs 80  ((Captured.body_4.locals.drop 80).take 20)  = (b4S0.drop 80).take 20  := rfl
private theorem b4_s0_p5  : initDSlotsLoop Captured.body_4 ttArgs 100 ((Captured.body_4.locals.drop 100).take 20) = (b4S0.drop 100).take 20 := rfl
private theorem b4_s0_p6  : initDSlotsLoop Captured.body_4 ttArgs 120 ((Captured.body_4.locals.drop 120).take 20) = (b4S0.drop 120).take 20 := rfl
private theorem b4_s0_p7  : initDSlotsLoop Captured.body_4 ttArgs 140 ((Captured.body_4.locals.drop 140).take 20) = (b4S0.drop 140).take 20 := rfl
private theorem b4_s0_p8  : initDSlotsLoop Captured.body_4 ttArgs 160 ((Captured.body_4.locals.drop 160).take 20) = (b4S0.drop 160).take 20 := rfl
private theorem b4_s0_p9  : initDSlotsLoop Captured.body_4 ttArgs 180 ((Captured.body_4.locals.drop 180).take 20) = (b4S0.drop 180).take 20 := rfl
private theorem b4_s0_p10 : initDSlotsLoop Captured.body_4 ttArgs 200 ((Captured.body_4.locals.drop 200).take 20) = (b4S0.drop 200).take 20 := rfl
private theorem b4_s0_p11 : initDSlotsLoop Captured.body_4 ttArgs 220 ((Captured.body_4.locals.drop 220).take 20) = (b4S0.drop 220).take 20 := rfl
private theorem b4_s0_p12 : initDSlotsLoop Captured.body_4 ttArgs 240 ((Captured.body_4.locals.drop 240).take 20) = (b4S0.drop 240).take 20 := rfl
private theorem b4_s0_p13 : initDSlotsLoop Captured.body_4 ttArgs 260 ((Captured.body_4.locals.drop 260).take 20) = (b4S0.drop 260).take 20 := rfl
private theorem b4_s0_p14 : initDSlotsLoop Captured.body_4 ttArgs 280 ((Captured.body_4.locals.drop 280).take 20) = (b4S0.drop 280).take 20 := rfl
private theorem b4_s0_p15 : initDSlotsLoop Captured.body_4 ttArgs 300 ((Captured.body_4.locals.drop 300).take 20) = (b4S0.drop 300).take 20 := rfl
private theorem b4_s0_p16 : initDSlotsLoop Captured.body_4 ttArgs 320 ((Captured.body_4.locals.drop 320).take 20) = (b4S0.drop 320).take 20 := rfl
private theorem b4_s0_p17 : initDSlotsLoop Captured.body_4 ttArgs 340 ((Captured.body_4.locals.drop 340).take 20) = (b4S0.drop 340).take 20 := rfl
private theorem b4_s0_p18 : initDSlotsLoop Captured.body_4 ttArgs 360 (Captured.body_4.locals.drop 360) = b4S0.drop 360 := rfl

private theorem b4_s0_eq : initDSlots Captured.body_4 ttArgs = b4S0 := by
  have h17 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 340 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p17 b4_s0_p18
  have h16 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 320 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p16 h17
  have h15 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 300 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p15 h16
  have h14 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 280 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p14 h15
  have h13 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 260 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p13 h14
  have h12 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 240 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p12 h13
  have h11 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 220 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p11 h12
  have h10 := initDSlotsLoop_drop_step Captured.body_4 ttArgs 200 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p10 h11
  have h9  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 180 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p9  h10
  have h8  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 160 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p8  h9
  have h7  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 140 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p7  h8
  have h6  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 120 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p6  h7
  have h5  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 100 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p5  h6
  have h4  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 80  20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p4  h5
  have h3  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 60  20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p3  h4
  have h2  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 40  20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p2  h3
  have h1  := initDSlotsLoop_drop_step Captured.body_4 ttArgs 20  20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p1  h2
  exact initDSlotsLoop_drop_step Captured.body_4 ttArgs 0 20 Captured.body_4.locals b4S0 (by rw [b4_locs_len]; omega) b4_s0_p0 h1

private theorem exec_b4_bb8 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hNotLt : ¬ (sigma < 2000)) :
    let envBi := (ttEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 11 (Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX)
    SlotsWf envBi b4S8 →
    Executes Captured.body_4 (mkState 8 0 (evalSlots envBi b4S8))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro envBi hWf8
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let envTop := envBi.setNat 12 sigma_c
  refine stepBranch envBi Captured.body_4 8 b4S8 hWf8 rfl trivial
    (fun hGt hWf9 => ?_) (fun hLe hWf10 => ?_)
  · have h2 : sigma > 40000 := by change decide (sigma > 40000) = true at hGt; exact of_decide_eq_true hGt
    have hEq : 40000 = sigma_c := by simp [sigma_c, Spec.clampNat, Spec.SIGMA_MIN_US, Spec.SIGMA_MAX_US, hNotLt, h2]
    refine stepGoto envBi Captured.body_4 9 _ hWf9 rfl trivial (fun hWf11 => ?_)
    refine stepGoto envBi Captured.body_4 11 _ hWf11 rfl trivial (fun hWf12 => ?_)
    refine rebindScalar_exec envBi Captured.body_4 12 21 12 .i64 _ b4S12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : envBi.setNat 12 (DScalar.evalN envBi (.lit (40000#128).toNat .i64 false)) = envTop :=
      congrArg (envBi.setNat 12) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb12 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h2 : ¬ (sigma > 40000) := by change decide (sigma > 40000) = false at hLe; exact of_decide_eq_false hLe
    have hEq : sigma = sigma_c := by simp [sigma_c, Spec.clampNat, Spec.SIGMA_MIN_US, Spec.SIGMA_MAX_US, hNotLt, h2]
    refine stepGoto envBi Captured.body_4 10 _ hWf10 rfl trivial (fun hWf11 => ?_)
    refine stepGoto envBi Captured.body_4 11 _ hWf11 rfl trivial (fun hWf12 => ?_)
    refine rebindScalar_exec envBi Captured.body_4 12 21 12 .i64 _ b4S12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : envBi.setNat 12 (DScalar.evalN envBi (.var 5 .i64)) = envTop :=
      congrArg (envBi.setNat 12) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb12 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_b4_bb6 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    let envBi := (ttEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max).setNat 11 (Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX)
    SlotsWf envBi b4S6 →
    Executes Captured.body_4 (mkState 6 0 (evalSlots envBi b4S6))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro envBi hWf6
  let sigma_c := Spec.clampNat sigma Spec.SIGMA_MIN_US Spec.SIGMA_MAX_US
  let envTop := envBi.setNat 12 sigma_c
  refine stepBranch envBi Captured.body_4 6 b4S6 hWf6 rfl trivial
    (fun hLt hWf7 => ?_) (fun hGe hWf8 => ?_)
  · have h1 : sigma < 2000 := by change decide (sigma < 2000) = true at hLt; exact of_decide_eq_true hLt
    have hEq : 2000 = sigma_c := by simp [sigma_c, Spec.clampNat, Spec.SIGMA_MIN_US, h1]
    refine stepGoto envBi Captured.body_4 7 _ hWf7 rfl trivial (fun hWf12 => ?_)
    refine rebindScalar_exec envBi Captured.body_4 12 21 12 .i64 _ b4S12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : envBi.setNat 12 (DScalar.evalN envBi (.lit (2000#128).toNat .i64 false)) = envTop :=
      congrArg (envBi.setNat 12) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb12 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hNotLt : ¬ (sigma < 2000) := by change decide (sigma < 2000) = false at hGe; exact of_decide_eq_false hGe
    exact exec_b4_bb8 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hNotLt hWf8

private theorem exec_b4_bb2 (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod)
    (hNotLt : ¬ (bi < 1000)) :
    let env0 := ttEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
    SlotsWf env0 b4S2 →
    Executes Captured.body_4 (mkState 2 0 (evalSlots env0 b4S2))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  intro env0 hWf2
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let envBi := env0.setNat 11 bi_c
  refine stepBranch env0 Captured.body_4 2 b4S2 hWf2 rfl trivial
    (fun hGt hWf3 => ?_) (fun hLe hWf4 => ?_)
  · have h2 : bi > 1024000 := by change decide (bi > 1024000) = true at hGt; exact of_decide_eq_true hGt
    have hEq : 1024000 = bi_c := by simp [bi_c, Spec.clampNat, Spec.BI_US_MIN, Spec.BI_US_MAX, hNotLt, h2]
    refine stepGoto env0 Captured.body_4 3 _ hWf3 rfl trivial (fun hWf5 => ?_)
    refine stepGoto env0 Captured.body_4 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
    refine rebindScalar_exec env0 Captured.body_4 6 11 11 .i64 _ b4S6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 11 (DScalar.evalN env0 (.lit (1024000#128).toNat .i64 false)) = envBi :=
      congrArg (env0.setNat 11) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have h2 : ¬ (bi > 1024000) := by change decide (bi > 1024000) = false at hLe; exact of_decide_eq_false hLe
    have hEq : bi = bi_c := by simp [bi_c, Spec.clampNat, Spec.BI_US_MIN, Spec.BI_US_MAX, hNotLt, h2]
    refine stepGoto env0 Captured.body_4 4 _ hWf4 rfl trivial (fun hWf5 => ?_)
    refine stepGoto env0 Captured.body_4 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
    refine rebindScalar_exec env0 Captured.body_4 6 11 11 .i64 _ b4S6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 11 (DScalar.evalN env0 (.var 8 .i64)) = envBi :=
      congrArg (env0.setNat 11) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW

private theorem exec_tail_time (is_ul is_1s : Bool)
    (t_now mu sigma beta kappa bi t_min t_max : Nat)
    (htnow : t_now < Proof.MirExec.u64Mod) (hmu : mu < Proof.MirExec.u64Mod)
    (hsig : sigma < Proof.MirExec.u64Mod) (hbet : beta < Proof.MirExec.u64Mod)
    (hkap : kappa < Proof.MirExec.u64Mod) (hbi : bi < Proof.MirExec.u64Mod)
    (htmin : t_min < Proof.MirExec.u64Mod) (htmax : t_max < Proof.MirExec.u64Mod) :
    Executes Captured.body_4
      (mkState 0 0 (initLocalsLoop Captured.body_4
        [.bool is_ul, .bool is_1s, Proof.MirExec.u64Val t_now, Proof.MirExec.u64Val mu,
         Proof.MirExec.u64Val sigma, Proof.MirExec.u64Val beta, Proof.MirExec.u64Val kappa,
         Proof.MirExec.u64Val bi, Proof.MirExec.u64Val t_min, Proof.MirExec.u64Val t_max]
        0 Captured.body_4.locals))
      (Proof.MirExec.u64Val (Spec.tailTimeModel is_ul is_1s t_now mu sigma beta kappa bi t_min t_max)) := by
  let env0 := ttEnv is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  have hInit : initLocalsLoop Captured.body_4
      [.bool is_ul, .bool is_1s, Proof.MirExec.u64Val t_now, Proof.MirExec.u64Val mu,
       Proof.MirExec.u64Val sigma, Proof.MirExec.u64Val beta, Proof.MirExec.u64Val kappa,
       Proof.MirExec.u64Val bi, Proof.MirExec.u64Val t_min, Proof.MirExec.u64Val t_max]
      0 Captured.body_4.locals = evalSlots env0 b4S0 := by
    rw [← b4_s0_eq, evalSlots_initDSlots env0 Captured.body_4 ttArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env0 b4S0 := by
    rw [← b4_s0_eq]
    apply slotsWf_initDSlots
    intro v hv
    cases hv with | head => trivial | tail _ h2 =>
    cases h2 with | head => trivial | tail _ h3 =>
    cases h3 with | head => exact htnow | tail _ h4 =>
    cases h4 with | head => exact hmu | tail _ h5 =>
    cases h5 with | head => exact hsig | tail _ h6 =>
    cases h6 with | head => exact hbet | tail _ h7 =>
    cases h7 with | head => exact hkap | tail _ h8 =>
    cases h8 with | head => exact hbi | tail _ h9 =>
    cases h9 with | head => exact htmin | tail _ h10 =>
    cases h10 with | head => exact htmax | tail _ h11 => cases h11
  let envBi := env0.setNat 11 bi_c
  refine stepBranch env0 Captured.body_4 0 b4S0 hWf0 rfl trivial
    (fun hLt hWf1 => ?_) (fun hGe hWf2 => ?_)
  · have h1 : bi < 1000 := by change decide (bi < 1000) = true at hLt; exact of_decide_eq_true hLt
    have hEq : 1000 = bi_c := by simp [bi_c, Spec.clampNat, Spec.BI_US_MIN, h1]
    refine stepGoto env0 Captured.body_4 1 _ hWf1 rfl trivial (fun hWf6 => ?_)
    refine rebindScalar_exec env0 Captured.body_4 6 11 11 .i64 _ b4S6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 11 (DScalar.evalN env0 (.lit (1000#128).toNat .i64 false)) = envBi :=
      congrArg (env0.setNat 11) hEq
    rw [hEnv] at hW ⊢; exact exec_b4_bb6 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hW
  · have hNotLt : ¬ (bi < 1000) := by change decide (bi < 1000) = false at hGe; exact of_decide_eq_false hGe
    exact exec_b4_bb2 is_ul is_1s t_now mu sigma beta kappa bi t_min t_max htmin htmax hNotLt hWf2

theorem verified_body_4 :
    BodyVerified Captured.program 4 Captured.body_4 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 4) (body := Captured.body_4)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args
    [.bool, .bool, .int .i64 false, .int .i64 false, .int .i64 false,
     .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | nil => simp [checkArgsMatch] at valid | cons a2 r2 =>
  cases r2 with | nil => simp [checkArgsMatch] at valid | cons a3 r3 =>
  cases r3 with | nil => simp [checkArgsMatch] at valid | cons a4 r4 =>
  cases r4 with | nil => simp [checkArgsMatch] at valid | cons a5 r5 =>
  cases r5 with | nil => simp [checkArgsMatch] at valid | cons a6 r6 =>
  cases r6 with | nil => simp [checkArgsMatch] at valid | cons a7 r7 =>
  cases r7 with | nil => simp [checkArgsMatch] at valid | cons a8 r8 =>
  cases r8 with | nil => simp [checkArgsMatch] at valid | cons a9 r9 =>
  cases r9 with | nil => simp [checkArgsMatch] at valid | cons a10 r10 =>
  cases r10 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  have ⟨h1, s1⟩ := Bool.and_eq_true _ _ |>.mp valid
  have ⟨h2, s2⟩ := Bool.and_eq_true _ _ |>.mp s1
  have ⟨h3, s3⟩ := Bool.and_eq_true _ _ |>.mp s2
  have ⟨h4, s4⟩ := Bool.and_eq_true _ _ |>.mp s3
  have ⟨h5, s5⟩ := Bool.and_eq_true _ _ |>.mp s4
  have ⟨h6, s6⟩ := Bool.and_eq_true _ _ |>.mp s5
  have ⟨h7, s7⟩ := Bool.and_eq_true _ _ |>.mp s6
  have ⟨h8, s8⟩ := Bool.and_eq_true _ _ |>.mp s7
  have ⟨h9, h10⟩ := Bool.and_eq_true _ _ |>.mp s8
  rcases checkVal_bool_inv h1 with ⟨is_ul, rfl⟩
  rcases checkVal_bool_inv h2 with ⟨is_1s, rfl⟩
  rcases checkVal_u64_inv h3 with ⟨t_now, htnow, rfl⟩
  rcases checkVal_u64_inv h4 with ⟨mu, hmu, rfl⟩
  rcases checkVal_u64_inv h5 with ⟨sigma, hsig, rfl⟩
  rcases checkVal_u64_inv h6 with ⟨beta, hbet, rfl⟩
  rcases checkVal_u64_inv h7 with ⟨kappa, hkap, rfl⟩
  rcases checkVal_u64_inv h8 with ⟨bi, hbi, rfl⟩
  rcases checkVal_u64_inv h9 with ⟨t_min, htmin, rfl⟩
  rcases checkVal_u64_inv h10 with ⟨t_max, htmax, rfl⟩
  exact executes_safe (exec_tail_time is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
    htnow hmu hsig hbet hkap hbi htmin htmax)

theorem spec_tail_time : Spec.specTailTime Captured.program := by
  intro is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
    htnow hmu hsig hbet hkap hbi htmin htmax
  have hValid : ValidEntryArgs Captured.body_4
      [.bool is_ul, .bool is_1s, Spec.u64Val t_now, Spec.u64Val mu, Spec.u64Val sigma,
       Spec.u64Val beta, Spec.u64Val kappa, Spec.u64Val bi, Spec.u64Val t_min, Spec.u64Val t_max] := by
    unfold ValidEntryArgs
    change checkArgsMatch
      [.bool is_ul, .bool is_1s, Proof.MirExec.u64Val t_now, Proof.MirExec.u64Val mu,
       Proof.MirExec.u64Val sigma, Proof.MirExec.u64Val beta, Proof.MirExec.u64Val kappa,
       Proof.MirExec.u64Val bi, Proof.MirExec.u64Val t_min, Proof.MirExec.u64Val t_max]
      [.bool, .bool, .int .i64 false, .int .i64 false, .int .i64 false,
       .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true
    simp [checkArgsMatch, checkVal_bool, checkVal_u64 htnow, checkVal_u64 hmu, checkVal_u64 hsig,
      checkVal_u64 hbet, checkVal_u64 hkap, checkVal_u64 hbi, checkVal_u64 htmin, checkVal_u64 htmax]
  have hTot := total_of_executes (p := Captured.program) (defId := 4) (body := Captured.body_4)
    rfl rfl hValid
    (exec_tail_time is_ul is_1s t_now mu sigma beta kappa bi t_min t_max
      htnow hmu hsig hbet hkap hbi htmin htmax)
    rfl rfl
  exact ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩,
    Proof.F5.tailTimeWithWeight_bounds is_ul is_1s mu _ beta kappa _ t_min t_max⟩

end Proof.F6

end
end
