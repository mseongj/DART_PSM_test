module
prelude
import Init.Omega
public import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.MarkerCrate
import Proof.MirExec

@[expose] public section
noncomputable section

namespace Proof.F2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 5: `update_beta_miad` -/

private def miadEnv (beta : Nat) (tim_set : Bool) (b_min b_max : Nat) : DEnv :=
  { natVar := fun i => match i with | 1 => beta | 3 => b_min | 4 => b_max | _ => 0
    boolVar := fun i => match i with | 2 => tim_set | _ => false }

private def miadArgs : List DVal :=
  [.scalar (.var 1 .i64), .bool (.var 2), .scalar (.var 3 .i64), .scalar (.var 4 .i64)]

private def mS0 : List DSlot := initDSlots Captured.body_5 miadArgs

private def setVar (s : List DSlot) (lid vid : Nat) : List DSlot :=
  match Trusted.MirSemantics.setElem? s lid (.val (.scalar (.var vid .i64))) with
  | some s' => s' | none => []

private def goGoto (bb : Nat) (s : List DSlot) : List DSlot :=
  match runBlock Captured.body_5 bb s with
  | some (.goto _ s' _) => s' | _ => []

private def goBr (bb : Nat) (s : List DSlot) : List DSlot :=
  match runBlock Captured.body_5 bb s with
  | some (.branch _ _ _ s' _) => s' | _ => []

private def mS3 : List DSlot := setVar (goGoto 1 (goBr 0 mS0)) 5 10
private def mS6 : List DSlot := setVar (goGoto 4 (goBr 3 mS3)) 11 11
private def mS9 : List DSlot := setVar (goGoto 7 (goBr 6 mS6)) 17 12
private def mS15 : List DSlot := setVar (goGoto 10 (goBr 9 mS9)) 23 13
private def mS17 : List DSlot := goGoto 16 (goBr 15 mS15)
private def mS23 : List DSlot := setVar (goGoto 18 (goBr 17 mS17)) 38 14
private def mS30 : List DSlot := setVar (goGoto 28 (goBr 27 (goBr 15 mS15))) 51 15

private theorem exec_update_beta (beta : Nat) (tim_set : Bool) (b_min b_max : Nat)
    (hb : beta < Proof.MirExec.u64Mod) (hmin : b_min < Proof.MirExec.u64Mod)
    (hmax : b_max < Proof.MirExec.u64Mod) :
    Executes Captured.body_5
      (mkState 0 0 (initLocalsLoop Captured.body_5
        [Proof.MirExec.u64Val beta, .bool tim_set, Proof.MirExec.u64Val b_min, Proof.MirExec.u64Val b_max]
        0 Captured.body_5.locals))
      (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
  let env0 := miadEnv beta tim_set b_min b_max
  let lo := Spec.minNat b_min Spec.BETA_HARD_MAX_Q10
  let hi_raw := Spec.minNat b_max Spec.BETA_HARD_MAX_Q10
  let hi := Spec.maxNat lo hi_raw
  let b := Spec.clampNat beta lo hi
  have hLoLe : lo ≤ 100000 := by
    dsimp only [lo, Spec.minNat, Spec.BETA_HARD_MAX_Q10]; split <;> omega
  have hHiRawLe : hi_raw ≤ 100000 := by
    dsimp only [hi_raw, Spec.minNat, Spec.BETA_HARD_MAX_Q10]; split <;> omega
  have hHiBounds : lo ≤ hi ∧ hi ≤ 100000 := by
    dsimp only [hi, Spec.maxNat]; split <;> omega
  have hBBounds : lo ≤ b ∧ b ≤ hi := by
    dsimp only [b, Spec.clampNat]; split <;> first | omega | (split <;> omega)
  have hInit : initLocalsLoop Captured.body_5
      [Proof.MirExec.u64Val beta, .bool tim_set, Proof.MirExec.u64Val b_min, Proof.MirExec.u64Val b_max]
      0 Captured.body_5.locals = evalSlots env0 mS0 := by
    dsimp only [mS0]
    rw [evalSlots_initDSlots env0 Captured.body_5 miadArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env0 mS0 := by
    apply slotsWf_initDSlots
    intro v hv
    cases hv with
    | head => exact hb
    | tail _ h2 => cases h2 with
      | head => trivial
      | tail _ h3 => cases h3 with
        | head => exact hmin
        | tail _ h4 => cases h4 with
          | head => exact hmax
          | tail _ h5 => cases h5
  let env1 := env0.setNat 10 lo
  let env2 := env1.setNat 11 hi_raw
  let env3 := env2.setNat 12 hi
  let env4 := env3.setNat 13 b
  have hBB15 : SlotsWf env4 mS15 →
      Executes Captured.body_5 (mkState 15 0 (evalSlots env4 mS15))
        (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
    intro hWf15
    refine stepBranch env4 Captured.body_5 15 mS15 hWf15 rfl trivial
      (fun hTimT hWf16 => ?_) (fun hTimF hWf27 => ?_)
    · have hTim : tim_set = true := by change tim_set = true at hTimT; exact hTimT
      let grown := (b * Spec.MIAD_UP_NUM) / Spec.MIAD_UP_DEN
      let inc := if grown > b then grown else if b < hi then b + 1 else hi
      let env5 := env4.setNat 14 inc
      have hBB23 : SlotsWf env5 mS23 →
          Executes Captured.body_5 (mkState 23 0 (evalSlots env5 mS23))
            (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
        intro hWf23
        refine stepBranch env5 Captured.body_5 23 mS23 hWf23 rfl trivial
          (fun hLt hWf24 => ?_) (fun hGe hWf25 => ?_)
        · have hLtN : inc < hi := by
            change decide (inc < hi) = true at hLt; exact of_decide_eq_true hLt
          refine stepGoto env5 Captured.body_5 24 _ hWf24 rfl trivial (fun hWf26 => ?_)
          refine stepGoto env5 Captured.body_5 26 _ hWf26 rfl trivial (fun hWf34 => ?_)
          refine stepRet env5 Captured.body_5 34 _ hWf34 rfl trivial ?_
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 inc⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.updateBetaModel beta tim_set b_min b_max)⟩
          unfold Spec.updateBetaModel; simp only [hTim, ↓reduceIte]
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 inc⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.minNat inc hi)⟩
          simp [Spec.minNat, hLtN]
        · have hGeN : ¬ (inc < hi) := by
            change decide (inc < hi) = false at hGe; exact of_decide_eq_false hGe
          refine stepGoto env5 Captured.body_5 25 _ hWf25 rfl trivial (fun hWf26 => ?_)
          refine stepGoto env5 Captured.body_5 26 _ hWf26 rfl trivial (fun hWf34 => ?_)
          refine stepRet env5 Captured.body_5 34 _ hWf34 rfl trivial ?_
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 hi⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.updateBetaModel beta tim_set b_min b_max)⟩
          unfold Spec.updateBetaModel; simp only [hTim, ↓reduceIte]
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 hi⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.minNat inc hi)⟩
          simp [Spec.minNat, hGeN]
      refine stepGoto env4 Captured.body_5 16 _ hWf16 rfl
        ⟨by change b * 6 < 18446744073709551616; omega,
         by change decide (5 = 0) = false; rfl,
         trivial⟩
        (fun hWf17 => ?_)
      refine stepBranch env4 Captured.body_5 17 mS17 hWf17 rfl
        ⟨by change 0 < 5; omega, trivial⟩
        (fun hGt hWf18 => ?_) (fun hLe hWf19 => ?_)
      · have hGtN : grown > b := by
          change decide (grown > b) = true at hGt; exact of_decide_eq_true hGt
        have hIncEq : grown = inc := by simp [inc, hGtN]
        refine stepGoto env4 Captured.body_5 18 _ hWf18 rfl trivial (fun hWf23 => ?_)
        refine rebindScalar_exec env4 Captured.body_5 23 38 14 .i64 _ mS23 _ _ hWf23 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env4.setNat 14
            (DScalar.evalN env4 (.bin .div (.bin .mul (.var 13 .i64) (.lit (6#128).toNat .i64 false))
              (.lit (5#128).toNat .i64 false))) = env5 :=
          congrArg (env4.setNat 14) hIncEq
        rw [hEnv] at hW ⊢
        exact hBB23 hW
      · have hLeN : ¬ (grown > b) := by
          change decide (grown > b) = false at hLe; exact of_decide_eq_false hLe
        refine stepBranch env4 Captured.body_5 19 _ hWf19 rfl trivial
          (fun hBLt hWf20 => ?_) (fun hBGe hWf21 => ?_)
        · have hBLtN : b < hi := by
            change decide (b < hi) = true at hBLt; exact of_decide_eq_true hBLt
          have hIncEq : b + 1 = inc := by simp [inc, hLeN, hBLtN]
          refine stepGoto env4 Captured.body_5 20 _ hWf20 rfl
            ⟨by change b + 1 < 18446744073709551616; omega, trivial⟩
            (fun hWf22 => ?_)
          refine stepGoto env4 Captured.body_5 22 _ hWf22 rfl trivial (fun hWf23 => ?_)
          refine rebindScalar_exec env4 Captured.body_5 23 38 14 .i64 _ mS23 _ _ hWf23 rfl rfl rfl rfl rfl (fun hW => ?_)
          have hEnv : env4.setNat 14
              (DScalar.evalN env4 (.bin .add (.var 13 .i64) (.lit (1#128).toNat .i64 false))) = env5 :=
            congrArg (env4.setNat 14) hIncEq
          rw [hEnv] at hW ⊢
          exact hBB23 hW
        · have hBGeN : ¬ (b < hi) := by
            change decide (b < hi) = false at hBGe; exact of_decide_eq_false hBGe
          have hIncEq : hi = inc := by simp [inc, hLeN, hBGeN]
          refine stepGoto env4 Captured.body_5 21 _ hWf21 rfl trivial (fun hWf22 => ?_)
          refine stepGoto env4 Captured.body_5 22 _ hWf22 rfl trivial (fun hWf23 => ?_)
          refine rebindScalar_exec env4 Captured.body_5 23 38 14 .i64 _ mS23 _ _ hWf23 rfl rfl rfl rfl rfl (fun hW => ?_)
          have hEnv : env4.setNat 14 (DScalar.evalN env4 (.var 12 .i64)) = env5 :=
            congrArg (env4.setNat 14) hIncEq
          rw [hEnv] at hW ⊢
          exact hBB23 hW
    · have hTim : tim_set = false := by change tim_set = false at hTimF; exact hTimF
      let dec := if b > Spec.MIAD_DOWN_STEP_Q10 then b - Spec.MIAD_DOWN_STEP_Q10 else 0
      let env5 := env4.setNat 15 dec
      have hBB30 : SlotsWf env5 mS30 →
          Executes Captured.body_5 (mkState 30 0 (evalSlots env5 mS30))
            (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
        intro hWf30
        refine stepBranch env5 Captured.body_5 30 mS30 hWf30 rfl trivial
          (fun hGt hWf31 => ?_) (fun hLe hWf32 => ?_)
        · have hGtN : dec > lo := by
            change decide (dec > lo) = true at hGt; exact of_decide_eq_true hGt
          refine stepGoto env5 Captured.body_5 31 _ hWf31 rfl trivial (fun hWf33 => ?_)
          refine stepGoto env5 Captured.body_5 33 _ hWf33 rfl trivial (fun hWf34 => ?_)
          refine stepRet env5 Captured.body_5 34 _ hWf34 rfl trivial ?_
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 dec⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.updateBetaModel beta tim_set b_min b_max)⟩
          unfold Spec.updateBetaModel; simp only [hTim, Bool.false_eq_true, ↓reduceIte]
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 dec⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.maxNat dec lo)⟩
          simp [Spec.maxNat, hGtN]
        · have hLeN : ¬ (dec > lo) := by
            change decide (dec > lo) = false at hLe; exact of_decide_eq_false hLe
          refine stepGoto env5 Captured.body_5 32 _ hWf32 rfl trivial (fun hWf33 => ?_)
          refine stepGoto env5 Captured.body_5 33 _ hWf33 rfl trivial (fun hWf34 => ?_)
          refine stepRet env5 Captured.body_5 34 _ hWf34 rfl trivial ?_
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 lo⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.updateBetaModel beta tim_set b_min b_max)⟩
          unfold Spec.updateBetaModel; simp only [hTim, Bool.false_eq_true, ↓reduceIte]
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128 lo⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.maxNat dec lo)⟩
          simp [Spec.maxNat, hLeN]
      refine stepBranch env4 Captured.body_5 27 _ hWf27 rfl trivial
        (fun hBGt hWf28 => ?_) (fun hBLe hWf29 => ?_)
      · have hBGtN : b > 20 := by
          change decide (b > 20) = true at hBGt; exact of_decide_eq_true hBGt
        have hDecEq : b - 20 = dec := by simp [dec, Spec.MIAD_DOWN_STEP_Q10, hBGtN]
        refine stepGoto env4 Captured.body_5 28 _ hWf28 rfl
          ⟨by change 20 ≤ b; omega, trivial⟩
          (fun hWf30 => ?_)
        refine rebindScalar_exec env4 Captured.body_5 30 51 15 .i64 _ mS30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env4.setNat 15
            (DScalar.evalN env4 (.bin .sub (.var 13 .i64) (.lit (20#128).toNat .i64 false))) = env5 :=
          congrArg (env4.setNat 15) hDecEq
        rw [hEnv] at hW ⊢
        exact hBB30 hW
      · have hBLeN : ¬ (b > 20) := by
          change decide (b > 20) = false at hBLe; exact of_decide_eq_false hBLe
        have hDecEq : 0 = dec := by simp [dec, Spec.MIAD_DOWN_STEP_Q10, hBLeN]
        refine stepGoto env4 Captured.body_5 29 _ hWf29 rfl trivial (fun hWf30 => ?_)
        refine rebindScalar_exec env4 Captured.body_5 30 51 15 .i64 _ mS30 _ _ hWf30 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env4.setNat 15 (DScalar.evalN env4 (.lit (0#128).toNat .i64 false)) = env5 :=
          congrArg (env4.setNat 15) hDecEq
        rw [hEnv] at hW ⊢
        exact hBB30 hW
  have hBB9 : SlotsWf env3 mS9 →
      Executes Captured.body_5 (mkState 9 0 (evalSlots env3 mS9))
        (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
    intro hWf9
    refine stepBranch env3 Captured.body_5 9 mS9 hWf9 rfl trivial
      (fun hLt hWf10 => ?_) (fun hGe hWf11 => ?_)
    · have hLtN : beta < lo := by
        change decide (beta < lo) = true at hLt; exact of_decide_eq_true hLt
      have hBEq : lo = b := by simp [b, Spec.clampNat, hLtN]
      refine stepGoto env3 Captured.body_5 10 _ hWf10 rfl trivial (fun hWf15 => ?_)
      refine rebindScalar_exec env3 Captured.body_5 15 23 13 .i64 _ mS15 _ _ hWf15 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env3.setNat 13 (DScalar.evalN env3 (.var 10 .i64)) = env4 :=
        congrArg (env3.setNat 13) hBEq
      rw [hEnv] at hW ⊢
      exact hBB15 hW
    · have hGeN : ¬ (beta < lo) := by
        change decide (beta < lo) = false at hGe; exact of_decide_eq_false hGe
      refine stepBranch env3 Captured.body_5 11 _ hWf11 rfl trivial
        (fun hGt hWf12 => ?_) (fun hLe hWf13 => ?_)
      · have hGtN : beta > hi := by
          change decide (beta > hi) = true at hGt; exact of_decide_eq_true hGt
        have hBEq : hi = b := by simp [b, Spec.clampNat, hGeN, hGtN]
        refine stepGoto env3 Captured.body_5 12 _ hWf12 rfl trivial (fun hWf14 => ?_)
        refine stepGoto env3 Captured.body_5 14 _ hWf14 rfl trivial (fun hWf15 => ?_)
        refine rebindScalar_exec env3 Captured.body_5 15 23 13 .i64 _ mS15 _ _ hWf15 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env3.setNat 13 (DScalar.evalN env3 (.var 12 .i64)) = env4 :=
          congrArg (env3.setNat 13) hBEq
        rw [hEnv] at hW ⊢
        exact hBB15 hW
      · have hLeN : ¬ (beta > hi) := by
          change decide (beta > hi) = false at hLe; exact of_decide_eq_false hLe
        have hBEq : beta = b := by simp [b, Spec.clampNat, hGeN, hLeN]
        refine stepGoto env3 Captured.body_5 13 _ hWf13 rfl trivial (fun hWf14 => ?_)
        refine stepGoto env3 Captured.body_5 14 _ hWf14 rfl trivial (fun hWf15 => ?_)
        refine rebindScalar_exec env3 Captured.body_5 15 23 13 .i64 _ mS15 _ _ hWf15 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env3.setNat 13 (DScalar.evalN env3 (.var 1 .i64)) = env4 :=
          congrArg (env3.setNat 13) hBEq
        rw [hEnv] at hW ⊢
        exact hBB15 hW
  have hBB6 : SlotsWf env2 mS6 →
      Executes Captured.body_5 (mkState 6 0 (evalSlots env2 mS6))
        (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
    intro hWf6
    refine stepBranch env2 Captured.body_5 6 mS6 hWf6 rfl trivial
      (fun hGt hWf7 => ?_) (fun hLe hWf8 => ?_)
    · have hGtN : lo > hi_raw := by
        change decide (lo > hi_raw) = true at hGt; exact of_decide_eq_true hGt
      have hHiEq : lo = hi := by simp [hi, Spec.maxNat, hGtN]
      refine stepGoto env2 Captured.body_5 7 _ hWf7 rfl trivial (fun hWf9 => ?_)
      refine rebindScalar_exec env2 Captured.body_5 9 17 12 .i64 _ mS9 _ _ hWf9 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env2.setNat 12 (DScalar.evalN env2 (.var 10 .i64)) = env3 :=
        congrArg (env2.setNat 12) hHiEq
      rw [hEnv] at hW ⊢
      exact hBB9 hW
    · have hLeN : ¬ (lo > hi_raw) := by
        change decide (lo > hi_raw) = false at hLe; exact of_decide_eq_false hLe
      have hHiEq : hi_raw = hi := by simp [hi, Spec.maxNat, hLeN]
      refine stepGoto env2 Captured.body_5 8 _ hWf8 rfl trivial (fun hWf9 => ?_)
      refine rebindScalar_exec env2 Captured.body_5 9 17 12 .i64 _ mS9 _ _ hWf9 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env2.setNat 12 (DScalar.evalN env2 (.var 11 .i64)) = env3 :=
        congrArg (env2.setNat 12) hHiEq
      rw [hEnv] at hW ⊢
      exact hBB9 hW
  have hBB3 : SlotsWf env1 mS3 →
      Executes Captured.body_5 (mkState 3 0 (evalSlots env1 mS3))
        (Proof.MirExec.u64Val (Spec.updateBetaModel beta tim_set b_min b_max)) := by
    intro hWf3
    refine stepBranch env1 Captured.body_5 3 mS3 hWf3 rfl trivial
      (fun hLt hWf4 => ?_) (fun hGe hWf5 => ?_)
    · have hLtN : b_max < 100000 := by
        change decide (b_max < 100000) = true at hLt; exact of_decide_eq_true hLt
      have hEq : b_max = hi_raw := by simp [hi_raw, Spec.minNat, Spec.BETA_HARD_MAX_Q10, hLtN]
      refine stepGoto env1 Captured.body_5 4 _ hWf4 rfl trivial (fun hWf6 => ?_)
      refine rebindScalar_exec env1 Captured.body_5 6 11 11 .i64 _ mS6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env1.setNat 11 (DScalar.evalN env1 (.var 4 .i64)) = env2 :=
        congrArg (env1.setNat 11) hEq
      rw [hEnv] at hW ⊢
      exact hBB6 hW
    · have hGeN : ¬ (b_max < 100000) := by
        change decide (b_max < 100000) = false at hGe; exact of_decide_eq_false hGe
      have hEq : 100000 = hi_raw := by simp [hi_raw, Spec.minNat, Spec.BETA_HARD_MAX_Q10, hGeN]
      refine stepGoto env1 Captured.body_5 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
      refine rebindScalar_exec env1 Captured.body_5 6 11 11 .i64 _ mS6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env1.setNat 11 (DScalar.evalN env1 (.lit (100000#128).toNat .i64 false)) = env2 :=
        congrArg (env1.setNat 11) hEq
      rw [hEnv] at hW ⊢
      exact hBB6 hW
  refine stepBranch env0 Captured.body_5 0 mS0 hWf0 rfl trivial
    (fun hLt hWf1 => ?_) (fun hGe hWf2 => ?_)
  · have hLtN : b_min < 100000 := by
      change decide (b_min < 100000) = true at hLt; exact of_decide_eq_true hLt
    have hEq : b_min = lo := by simp [lo, Spec.minNat, Spec.BETA_HARD_MAX_Q10, hLtN]
    refine stepGoto env0 Captured.body_5 1 _ hWf1 rfl trivial (fun hWf3 => ?_)
    refine rebindScalar_exec env0 Captured.body_5 3 5 10 .i64 _ mS3 _ _ hWf3 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 10 (DScalar.evalN env0 (.var 3 .i64)) = env1 :=
      congrArg (env0.setNat 10) hEq
    rw [hEnv] at hW ⊢
    exact hBB3 hW
  · have hGeN : ¬ (b_min < 100000) := by
      change decide (b_min < 100000) = false at hGe; exact of_decide_eq_false hGe
    have hEq : 100000 = lo := by simp [lo, Spec.minNat, Spec.BETA_HARD_MAX_Q10, hGeN]
    refine stepGoto env0 Captured.body_5 2 _ hWf2 rfl trivial (fun hWf3 => ?_)
    refine rebindScalar_exec env0 Captured.body_5 3 5 10 .i64 _ mS3 _ _ hWf3 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 10 (DScalar.evalN env0 (.lit (100000#128).toNat .i64 false)) = env1 :=
      congrArg (env0.setNat 10) hEq
    rw [hEnv] at hW ⊢
    exact hBB3 hW

theorem verified_body_5 :
    BodyVerified Captured.program 5 Captured.body_5 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 5) (body := Captured.body_5)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args [.int .i64 false, .bool, .int .i64 false, .int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | nil => simp [checkArgsMatch] at valid | cons a2 r2 =>
  cases r2 with | nil => simp [checkArgsMatch] at valid | cons a3 r3 =>
  cases r3 with | nil => simp [checkArgsMatch] at valid | cons a4 r4 =>
  cases r4 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  have ⟨h1, r12⟩ := Bool.and_eq_true _ _ |>.mp valid
  have ⟨h2, r23⟩ := Bool.and_eq_true _ _ |>.mp r12
  have ⟨h3, h4⟩ := Bool.and_eq_true _ _ |>.mp r23
  rcases checkVal_u64_inv h1 with ⟨beta, hb, rfl⟩
  rcases checkVal_bool_inv h2 with ⟨tim_set, rfl⟩
  rcases checkVal_u64_inv h3 with ⟨b_min, hmin, rfl⟩
  rcases checkVal_u64_inv h4 with ⟨b_max, hmax, rfl⟩
  exact executes_safe (exec_update_beta beta tim_set b_min b_max hb hmin hmax)

private theorem minNat_ge {a b c : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Spec.minNat a b := by
  unfold Spec.minNat; split <;> omega

private theorem minNat_lt {a b c : Nat} (ha : c < a) (hb : c < b) : c < Spec.minNat a b := by
  unfold Spec.minNat; split <;> omega

private theorem minNat_le_right (a b : Nat) : Spec.minNat a b ≤ b := by
  unfold Spec.minNat; split <;> omega

private theorem maxNat_ge_right (a b : Nat) : b ≤ Spec.maxNat a b := by
  unfold Spec.maxNat; split <;> omega

private theorem maxNat_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Spec.maxNat a b ≤ c := by
  unfold Spec.maxNat; split <;> omega

private theorem updateBeta_math_aux (beta : Nat) (tim_set : Bool) (lo hi : Nat) (hLoHi : lo ≤ hi) :
    let b := Spec.clampNat beta lo hi
    let ret := if tim_set then
      let grown := (b * 6) / 5
      let inc := if grown > b then grown else if b < hi then b + 1 else hi
      Spec.minNat inc hi
    else
      let dec := if b > 20 then b - 20 else 0
      Spec.maxNat dec lo
    lo ≤ ret ∧ ret ≤ hi ∧
      (lo ≤ beta → beta ≤ hi → tim_set = true → beta ≤ ret ∧ (beta < hi → beta < ret)) ∧
      (lo ≤ beta → beta ≤ hi → tim_set = false → ret ≤ beta) := by
  dsimp only
  have hB : lo ≤ Spec.clampNat beta lo hi ∧ Spec.clampNat beta lo hi ≤ hi := by
    unfold Spec.clampNat; split <;> first | omega | (split <;> omega)
  cases tim_set with
  | true =>
    simp only [↓reduceIte]
    have hInc : Spec.clampNat beta lo hi ≤
        (if (Spec.clampNat beta lo hi * 6) / 5 > Spec.clampNat beta lo hi
         then (Spec.clampNat beta lo hi * 6) / 5
         else if Spec.clampNat beta lo hi < hi then Spec.clampNat beta lo hi + 1 else hi) ∧
        (Spec.clampNat beta lo hi < hi → Spec.clampNat beta lo hi <
         (if (Spec.clampNat beta lo hi * 6) / 5 > Spec.clampNat beta lo hi
          then (Spec.clampNat beta lo hi * 6) / 5
          else if Spec.clampNat beta lo hi < hi then Spec.clampNat beta lo hi + 1 else hi)) := by
      split <;> first | omega | (split <;> omega)
    refine ⟨minNat_ge (by omega) hLoHi, minNat_le_right _ hi, ?_, ?_⟩
    · intro hGe hLe _
      have hbEq : Spec.clampNat beta lo hi = beta := by
        unfold Spec.clampNat; split <;> first | omega | (split <;> omega)
      rw [hbEq] at hInc ⊢
      exact ⟨minNat_ge hInc.1 hLe, fun hLt => minNat_lt (hInc.2 hLt) hLt⟩
    · intro _ _ hF; cases hF
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hDec : (if Spec.clampNat beta lo hi > 20 then Spec.clampNat beta lo hi - 20 else 0) ≤
        Spec.clampNat beta lo hi := by
      split <;> omega
    refine ⟨maxNat_ge_right _ lo, maxNat_le (by omega) hLoHi, ?_, ?_⟩
    · intro _ _ hT; cases hT
    · intro hGe hLe _
      have hbEq : Spec.clampNat beta lo hi = beta := by
        unfold Spec.clampNat; split <;> first | omega | (split <;> omega)
      rw [hbEq] at hDec ⊢
      exact maxNat_le hDec hGe

private theorem updateBeta_math (beta : Nat) (tim_set : Bool) (b_min b_max : Nat) :
    let ret := Spec.updateBetaModel beta tim_set b_min b_max
    let lo := Spec.minNat b_min Spec.BETA_HARD_MAX_Q10
    let hi := Spec.maxNat lo (Spec.minNat b_max Spec.BETA_HARD_MAX_Q10)
    lo ≤ ret ∧ ret ≤ hi ∧
      (lo ≤ beta → beta ≤ hi → tim_set = true → beta ≤ ret ∧ (beta < hi → beta < ret)) ∧
      (lo ≤ beta → beta ≤ hi → tim_set = false → ret ≤ beta) := by
  have hLoHi : Spec.minNat b_min Spec.BETA_HARD_MAX_Q10 ≤
      Spec.maxNat (Spec.minNat b_min Spec.BETA_HARD_MAX_Q10) (Spec.minNat b_max Spec.BETA_HARD_MAX_Q10) := by
    unfold Spec.maxNat; split <;> omega
  exact updateBeta_math_aux beta tim_set _ _ hLoHi

theorem spec_update_beta : Spec.specUpdateBeta Captured.program := by
  intro beta tim_set b_min b_max hb hmin hmax
  have hValid : ValidEntryArgs Captured.body_5
      [Spec.u64Val beta, .bool tim_set, Spec.u64Val b_min, Spec.u64Val b_max] := by
    unfold ValidEntryArgs
    change checkArgsMatch
      [Proof.MirExec.u64Val beta, .bool tim_set, Proof.MirExec.u64Val b_min, Proof.MirExec.u64Val b_max]
      [.int .i64 false, .bool, .int .i64 false, .int .i64 false] = true
    simp [checkArgsMatch, checkVal_u64 hb, checkVal_bool, checkVal_u64 hmin, checkVal_u64 hmax]
  have hTot := total_of_executes (p := Captured.program) (defId := 5) (body := Captured.body_5)
    rfl rfl hValid (exec_update_beta beta tim_set b_min b_max hb hmin hmax) rfl rfl
  have hM := updateBeta_math beta tim_set b_min b_max
  exact ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, hM⟩

end Proof.F2

end
end
