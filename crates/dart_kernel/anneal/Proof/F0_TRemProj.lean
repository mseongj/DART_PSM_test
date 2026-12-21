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

namespace Proof.F0

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 0: `compute_t_rem_proj` -/

private def tremEnv (t_now ref_off bi : Nat) : DEnv :=
  { natVar := fun i => match i with | 1 => t_now | 2 => ref_off | 3 => bi | _ => 0
    boolVar := fun _ => false }

private def tremArgs : List DVal :=
  [.scalar (.var 1 .i64), .scalar (.var 2 .i64), .scalar (.var 3 .i64)]

private theorem exec_t_rem_proj (t_now ref_off bi : Nat)
    (ht : t_now < Proof.MirExec.u64Mod) (hr : ref_off < Proof.MirExec.u64Mod)
    (hb : bi < Proof.MirExec.u64Mod) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [Proof.MirExec.u64Val t_now, Proof.MirExec.u64Val ref_off, Proof.MirExec.u64Val bi]
        0 Captured.body_0.locals))
      (Proof.MirExec.u64Val (Spec.tRemProjModel t_now ref_off bi)) := by
  let env := tremEnv t_now ref_off bi
  have hInit : initLocalsLoop Captured.body_0
      [Proof.MirExec.u64Val t_now, Proof.MirExec.u64Val ref_off, Proof.MirExec.u64Val bi]
      0 Captured.body_0.locals =
      evalSlots env (initDSlots Captured.body_0 tremArgs) := by
    rw [evalSlots_initDSlots env Captured.body_0 tremArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env (initDSlots Captured.body_0 tremArgs) := by
    apply slotsWf_initDSlots
    intro v hv
    cases hv with
    | head => exact ht
    | tail _ h2 =>
      cases h2 with
      | head => exact hr
      | tail _ h3 =>
        cases h3 with
        | head => exact hb
        | tail _ h4 => cases h4
  refine stepBranch env Captured.body_0 0 _ hWf0 rfl trivial (fun hT hWf1 => ?_) (fun hF hWf2 => ?_)
  · have hbi0 : bi = 0 := by
      simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, tremEnv] at hT
      exact of_decide_eq_true hT
    refine stepGoto env Captured.body_0 1 _ hWf1 rfl trivial (fun hWf8 => ?_)
    refine stepRet env Captured.body_0 8 _ hWf8 rfl trivial ?_
    simp [DVal.eval, DScalar.evalVal, DScalar.evalN, DScalar.width, DScalar.signed,
      bv128_ofNat_toNat, Spec.tRemProjModel, hbi0, Proof.MirExec.u64Val]
  · have hbiPos : 0 < bi := by
      simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, tremEnv] at hF
      have hne : bi ≠ 0 := of_decide_eq_false hF
      omega
    have hbiNe : (bi == 0) = false := by cases bi with | zero => omega | succ _ => rfl
    have hRemLt : t_now % bi < bi := Nat.mod_lt t_now hbiPos
    have hOffLt : ref_off % bi < bi := Nat.mod_lt ref_off hbiPos
    refine stepGoto env Captured.body_0 2 _ hWf2 rfl
      ⟨by simp only [DGuard.holds, DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, tremEnv]
          exact decide_eq_false (by omega), trivial⟩
      (fun hWf3 => ?_)
    refine stepGoto env Captured.body_0 3 _ hWf3 rfl
      ⟨by simpa [DGuard.holds, DScalar.evalN, env, tremEnv] using hbiPos,
       by change t_now % bi ≤ bi; omega,
       by change decide (bi = 0) = false; exact decide_eq_false (by omega),
       trivial⟩
      (fun hWf4 => ?_)
    refine stepBranch env Captured.body_0 4 _ hWf4 rfl
      ⟨by simpa [DGuard.holds, DScalar.evalN, env, tremEnv] using hbiPos, trivial⟩
      (fun hGt hWf5 => ?_) (fun hLe hWf6 => ?_)
    · have hGtN : bi - t_now % bi > ref_off % bi := by
        change decide (bi - t_now % bi > ref_off % bi) = true at hGt
        exact of_decide_eq_true hGt
      refine stepGoto env Captured.body_0 5 _ hWf5 rfl
        ⟨by change ref_off % bi ≤ bi - t_now % bi; omega, trivial⟩
        (fun hWf7 => ?_)
      refine stepGoto env Captured.body_0 7 _ hWf7 rfl trivial (fun hWf8 => ?_)
      refine stepRet env Captured.body_0 8 _ hWf8 rfl trivial ?_
      simp [DVal.eval, DScalar.evalVal, DScalar.evalN, DScalar.width, DScalar.signed,
        env, tremEnv, Spec.tRemProjModel, hbiNe, hGtN, Proof.MirExec.u64Val]
    · have hLeN : ¬ (bi - t_now % bi > ref_off % bi) := by
        change decide (bi - t_now % bi > ref_off % bi) = false at hLe
        exact of_decide_eq_false hLe
      refine stepGoto env Captured.body_0 6 _ hWf6 rfl
        ⟨by change bi - t_now % bi ≤ ref_off % bi; omega,
         by change ref_off % bi - (bi - t_now % bi) ≤ bi; omega, trivial⟩
        (fun hWf7 => ?_)
      refine stepGoto env Captured.body_0 7 _ hWf7 rfl trivial (fun hWf8 => ?_)
      refine stepRet env Captured.body_0 8 _ hWf8 rfl trivial ?_
      simp [DVal.eval, DScalar.evalVal, DScalar.evalN, DScalar.width, DScalar.signed,
        env, tremEnv, Spec.tRemProjModel, hbiNe, hLeN, Proof.MirExec.u64Val]

theorem verified_body_0 :
    BodyVerified Captured.program 0 Captured.body_0 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 0) (body := Captured.body_0)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args [.int .i64 false, .int .i64 false, .int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | nil => simp [checkArgsMatch] at valid | cons a2 r2 =>
  cases r2 with | nil => simp [checkArgsMatch] at valid | cons a3 r3 =>
  cases r3 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  have ⟨h1, h23⟩ := Bool.and_eq_true _ _ |>.mp valid
  have ⟨h2, h3⟩ := Bool.and_eq_true _ _ |>.mp h23
  rcases checkVal_u64_inv h1 with ⟨t_now, ht, rfl⟩
  rcases checkVal_u64_inv h2 with ⟨ref_off, hr, rfl⟩
  rcases checkVal_u64_inv h3 with ⟨bi, hb, rfl⟩
  exact executes_safe (exec_t_rem_proj t_now ref_off bi ht hr hb)

theorem tRemProj_invariants (t_now ref_off bi : Nat) (hbi : 0 < bi) :
    let ret := Spec.tRemProjModel t_now ref_off bi
    1 ≤ ret ∧ ret ≤ bi ∧ (t_now + ref_off + ret) % bi = 0 := by
  have hNe : (bi == 0) = false := by cases bi with | zero => omega | succ _ => rfl
  unfold Spec.tRemProjModel
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have h1 : t_now % bi < bi := Nat.mod_lt t_now hbi
  have h2 : ref_off % bi < bi := Nat.mod_lt ref_off hbi
  have hDiv1 : t_now = bi * (t_now / bi) + t_now % bi := (Nat.div_add_mod t_now bi).symm
  have hDiv2 : ref_off = bi * (ref_off / bi) + ref_off % bi := (Nat.div_add_mod ref_off bi).symm
  cases hCmp : decide (bi - t_now % bi > ref_off % bi) with
  | true =>
    have hGt : bi - t_now % bi > ref_off % bi := of_decide_eq_true hCmp
    simp only [hGt, ↓reduceIte]
    refine ⟨by omega, by omega, ?_⟩
    have hSum : t_now + ref_off + (bi - t_now % bi - ref_off % bi) =
        bi * (t_now / bi + ref_off / bi + 1) := by
      have : t_now + ref_off + (bi - t_now % bi - ref_off % bi) =
          bi * (t_now / bi) + bi * (ref_off / bi) + bi := by omega
      rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [hSum, Nat.mul_mod_right]
  | false =>
    have hLe : ¬ (bi - t_now % bi > ref_off % bi) := of_decide_eq_false hCmp
    simp only [hLe, ↓reduceIte]
    refine ⟨by omega, by omega, ?_⟩
    have hSum : t_now + ref_off + (bi - (ref_off % bi - (bi - t_now % bi))) =
        bi * (t_now / bi + ref_off / bi + 2) := by
      have : t_now + ref_off + (bi - (ref_off % bi - (bi - t_now % bi))) =
          bi * (t_now / bi) + bi * (ref_off / bi) + 2 * bi := by omega
      rw [this, Nat.mul_add, Nat.mul_add]; omega
    rw [hSum, Nat.mul_mod_right]

theorem spec_t_rem_proj : Spec.specTRemProj Captured.program := by
  intro t_now ref_off bi ht hr hb
  have hValid : ValidEntryArgs Captured.body_0
      [Spec.u64Val t_now, Spec.u64Val ref_off, Spec.u64Val bi] := by
    unfold ValidEntryArgs
    change checkArgsMatch [Proof.MirExec.u64Val t_now, Proof.MirExec.u64Val ref_off, Proof.MirExec.u64Val bi]
      [.int .i64 false, .int .i64 false, .int .i64 false] = true
    simp [checkArgsMatch, checkVal_u64 ht, checkVal_u64 hr, checkVal_u64 hb]
  have hTot := total_of_executes (p := Captured.program) (defId := 0) (body := Captured.body_0)
    rfl rfl hValid (exec_t_rem_proj t_now ref_off bi ht hr hb) rfl rfl
  refine ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, ?_, ?_⟩
  · intro h0; subst h0; rfl
  · intro hPos; exact tRemProj_invariants t_now ref_off bi hPos

/-! ## Body 1: `compute_w_tbtt_q16` -/

private def wtbttEnv (t_rem bi : Nat) : DEnv :=
  { natVar := fun i => match i with | 1 => t_rem | 2 => bi | _ => 0
    boolVar := fun _ => false }

private def wtbttArgs : List DVal :=
  [.scalar (.var 1 .i64), .scalar (.var 2 .i64)]

private def wSetVar (s : List DSlot) (lid vid : Nat) : List DSlot :=
  match Trusted.MirSemantics.setElem? s lid (.val (.scalar (.var vid .i64))) with
  | some s' => s' | none => []

private def wGoGoto (bb : Nat) (s : List DSlot) : List DSlot :=
  match runBlock Captured.body_1 bb s with
  | some (.goto _ s' _) => s' | _ => []

private def wGoBr (bb : Nat) (s : List DSlot) : List DSlot :=
  match runBlock Captured.body_1 bb s with
  | some (.branch _ _ _ s' _) => s' | _ => []

private def wS0 : List DSlot := initDSlots Captured.body_1 wtbttArgs
private def wS6 : List DSlot := wSetVar (wGoGoto 1 (wGoBr 0 wS0)) 3 10
private def wS12 : List DSlot := wSetVar (wGoGoto 7 (wGoBr 6 wS6)) 13 11

private theorem exec_w_tbtt (t_rem bi : Nat)
    (hr : t_rem < Proof.MirExec.u64Mod) (hb : bi < Proof.MirExec.u64Mod) :
    Executes Captured.body_1
      (mkState 0 0 (initLocalsLoop Captured.body_1
        [Proof.MirExec.u64Val t_rem, Proof.MirExec.u64Val bi] 0 Captured.body_1.locals))
      (Proof.MirExec.u64Val (Spec.wTbttModel t_rem bi)) := by
  let env0 := wtbttEnv t_rem bi
  have hInit : initLocalsLoop Captured.body_1
      [Proof.MirExec.u64Val t_rem, Proof.MirExec.u64Val bi] 0 Captured.body_1.locals =
      evalSlots env0 wS0 := by
    dsimp only [wS0]
    rw [evalSlots_initDSlots env0 Captured.body_1 wtbttArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env0 wS0 := by
    apply slotsWf_initDSlots
    intro v hv
    cases hv with
    | head => exact hr
    | tail _ h2 => cases h2 with | head => exact hb | tail _ h3 => cases h3
  let bi_c := Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX
  let rem_c := Spec.clampNat t_rem 1 bi_c
  have hBiRange : 1000 ≤ bi_c ∧ bi_c ≤ 1024000 := by
    dsimp only [bi_c, Spec.clampNat, Spec.BI_US_MIN, Spec.BI_US_MAX]
    split <;> first | omega | (split <;> omega)
  have hRemRange : 1 ≤ rem_c ∧ rem_c ≤ bi_c := by
    dsimp only [rem_c, Spec.clampNat]
    split <;> first | omega | (split <;> omega)
  let env1 := env0.setNat 10 bi_c
  let env2 := env1.setNat 11 rem_c
  -- Continuation from bb12
  have hBB12 : SlotsWf env2 wS12 →
      Executes Captured.body_1 (mkState 12 0 (evalSlots env2 wS12))
        (Proof.MirExec.u64Val (Spec.wTbttModel t_rem bi)) := by
    intro hWf12
    refine stepGoto env2 Captured.body_1 12 wS12 hWf12 rfl
      ⟨by change 49152 * rem_c < 18446744073709551616; omega,
       by change decide (bi_c = 0) = false; exact decide_eq_false (by omega),
       trivial⟩
      (fun hWf13 => ?_)
    refine stepRet env2 Captured.body_1 13 _ hWf13 rfl
      ⟨by change 0 < bi_c; omega,
       by
         change 16384 + (49152 * rem_c) / bi_c < 18446744073709551616
         have hDivLe : 49152 * rem_c / bi_c ≤ 49152 := by
           calc 49152 * rem_c / bi_c ≤ (49152 * bi_c) / bi_c :=
                 Nat.div_le_div_right (Nat.mul_le_mul_left 49152 hRemRange.2)
             _ = 49152 := Nat.mul_div_cancel 49152 (by omega)
         omega,
       trivial⟩
      ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 (16384 + (49152 * rem_c) / bi_c)⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.wTbttModel t_rem bi)⟩
    rfl
  -- Continuation from bb6
  have hBB6 : SlotsWf env1 wS6 →
      Executes Captured.body_1 (mkState 6 0 (evalSlots env1 wS6))
        (Proof.MirExec.u64Val (Spec.wTbttModel t_rem bi)) := by
    intro hWf6
    refine stepBranch env1 Captured.body_1 6 wS6 hWf6 rfl trivial
      (fun hRlt hWf7 => ?_) (fun hRge hWf8 => ?_)
    · have h1 : t_rem < 1 := by
        simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat,
          env1, env0, DEnv.setNat, wtbttEnv] at hRlt
        exact of_decide_eq_true hRlt
      have hRemEq : (1#128).toNat = rem_c := by simp [rem_c, Spec.clampNat, h1]
      refine stepGoto env1 Captured.body_1 7 _ hWf7 rfl trivial (fun hWf12 => ?_)
      refine rebindScalar_exec env1 Captured.body_1 12 13 11 .i64 _ wS12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env1.setNat 11 (DScalar.evalN env1 (.lit (1#128).toNat .i64 false)) = env2 := by
        dsimp only [DScalar.evalN, env2]; rw [hRemEq]
      rw [hEnv] at hW ⊢
      exact hBB12 hW
    · have hNotLt : ¬ (t_rem < 1) := by
        simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat,
          env1, env0, DEnv.setNat, wtbttEnv] at hRge
        exact of_decide_eq_false hRge
      refine stepBranch env1 Captured.body_1 8 _ hWf8 rfl trivial
        (fun hRgt hWf9 => ?_) (fun hRle hWf10 => ?_)
      · have h2 : t_rem > bi_c := by
          change decide (t_rem > bi_c) = true at hRgt
          exact of_decide_eq_true hRgt
        have hRemEq : bi_c = rem_c := by simp [rem_c, Spec.clampNat, hNotLt, h2]
        refine stepGoto env1 Captured.body_1 9 _ hWf9 rfl trivial (fun hWf11 => ?_)
        refine stepGoto env1 Captured.body_1 11 _ hWf11 rfl trivial (fun hWf12 => ?_)
        refine rebindScalar_exec env1 Captured.body_1 12 13 11 .i64 _ wS12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env1.setNat 11 (DScalar.evalN env1 (.var 10 .i64)) = env2 :=
          congrArg (env1.setNat 11) hRemEq
        rw [hEnv] at hW ⊢
        exact hBB12 hW
      · have h2 : ¬ (t_rem > bi_c) := by
          change decide (t_rem > bi_c) = false at hRle
          exact of_decide_eq_false hRle
        have hRemEq : t_rem = rem_c := by simp [rem_c, Spec.clampNat, hNotLt, h2]
        refine stepGoto env1 Captured.body_1 10 _ hWf10 rfl trivial (fun hWf11 => ?_)
        refine stepGoto env1 Captured.body_1 11 _ hWf11 rfl trivial (fun hWf12 => ?_)
        refine rebindScalar_exec env1 Captured.body_1 12 13 11 .i64 _ wS12 _ _ hWf12 rfl rfl rfl rfl rfl (fun hW => ?_)
        have hEnv : env1.setNat 11 (DScalar.evalN env1 (.var 1 .i64)) = env2 :=
          congrArg (env1.setNat 11) hRemEq
        rw [hEnv] at hW ⊢
        exact hBB12 hW
  -- Entry bb0
  refine stepBranch env0 Captured.body_1 0 wS0 hWf0 rfl trivial
    (fun hLt hWf1 => ?_) (fun hGe hWf2 => ?_)
  · have h1 : bi < 1000 := by
      simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env0, wtbttEnv] at hLt
      exact of_decide_eq_true hLt
    have hBiEq : (1000#128).toNat = bi_c := by simp [bi_c, Spec.clampNat, Spec.BI_US_MIN, h1]
    refine stepGoto env0 Captured.body_1 1 _ hWf1 rfl trivial (fun hWf6 => ?_)
    refine rebindScalar_exec env0 Captured.body_1 6 3 10 .i64 _ wS6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
    have hEnv : env0.setNat 10 (DScalar.evalN env0 (.lit (1000#128).toNat .i64 false)) = env1 := by
      dsimp only [DScalar.evalN, env1]; rw [hBiEq]
    rw [hEnv] at hW ⊢
    exact hBB6 hW
  · have hNotLt : ¬ (bi < 1000) := by
      simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env0, wtbttEnv] at hGe
      exact of_decide_eq_false hGe
    refine stepBranch env0 Captured.body_1 2 _ hWf2 rfl trivial
      (fun hGt hWf3 => ?_) (fun hLe hWf4 => ?_)
    · have h2 : bi > 1024000 := by
        simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env0, wtbttEnv] at hGt
        exact of_decide_eq_true hGt
      have hBiEq : (1024000#128).toNat = bi_c := by
        simp [bi_c, Spec.clampNat, Spec.BI_US_MIN, Spec.BI_US_MAX, hNotLt, h2]
      refine stepGoto env0 Captured.body_1 3 _ hWf3 rfl trivial (fun hWf5 => ?_)
      refine stepGoto env0 Captured.body_1 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
      refine rebindScalar_exec env0 Captured.body_1 6 3 10 .i64 _ wS6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env0.setNat 10 (DScalar.evalN env0 (.lit (1024000#128).toNat .i64 false)) = env1 := by
        dsimp only [DScalar.evalN, env1]; rw [hBiEq]
      rw [hEnv] at hW ⊢
      exact hBB6 hW
    · have h2 : ¬ (bi > 1024000) := by
        simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env0, wtbttEnv] at hLe
        exact of_decide_eq_false hLe
      have hBiEq : bi = bi_c := by
        simp [bi_c, Spec.clampNat, Spec.BI_US_MIN, Spec.BI_US_MAX, hNotLt, h2]
      refine stepGoto env0 Captured.body_1 4 _ hWf4 rfl trivial (fun hWf5 => ?_)
      refine stepGoto env0 Captured.body_1 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
      refine rebindScalar_exec env0 Captured.body_1 6 3 10 .i64 _ wS6 _ _ hWf6 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env0.setNat 10 (DScalar.evalN env0 (.var 2 .i64)) = env1 := by
        simp only [DScalar.evalN, env1, env0, wtbttEnv]; rw [hBiEq]
      rw [hEnv] at hW ⊢
      exact hBB6 hW

theorem verified_body_1 :
    BodyVerified Captured.program 1 Captured.body_1 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 1) (body := Captured.body_1)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args [.int .i64 false, .int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | nil => simp [checkArgsMatch] at valid | cons a2 r2 =>
  cases r2 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp valid
  rcases checkVal_u64_inv h1 with ⟨t_rem, hr, rfl⟩
  rcases checkVal_u64_inv h2 with ⟨bi, hb, rfl⟩
  exact executes_safe (exec_w_tbtt t_rem bi hr hb)

theorem clampNat_bounds (v lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ Spec.clampNat v lo hi ∧ Spec.clampNat v lo hi ≤ hi := by
  unfold Spec.clampNat
  split <;> first | omega | (split <;> omega)

theorem clampNat_mono (v1 v2 lo hi : Nat) (hv : v1 ≤ v2) (h : lo ≤ hi) :
    Spec.clampNat v1 lo hi ≤ Spec.clampNat v2 lo hi := by
  unfold Spec.clampNat
  split
  · split <;> first | omega | (split <;> omega)
  · split
    · split <;> first | omega | (split <;> omega)
    · split <;> first | omega | (split <;> omega)

private theorem wTbtt_bounds_aux (t_rem bi_c : Nat) (hBi : 1000 ≤ bi_c ∧ bi_c ≤ 1024000) :
    Spec.W_MIN_Q16 ≤ Spec.W_MIN_Q16 + (Spec.W_SPAN_Q16 * Spec.clampNat t_rem 1 bi_c) / bi_c ∧
      Spec.W_MIN_Q16 + (Spec.W_SPAN_Q16 * Spec.clampNat t_rem 1 bi_c) / bi_c ≤ Spec.Q16_ONE := by
  have hRem : 1 ≤ Spec.clampNat t_rem 1 bi_c ∧ Spec.clampNat t_rem 1 bi_c ≤ bi_c :=
    clampNat_bounds t_rem 1 bi_c (by omega)
  have hDiv : (Spec.W_SPAN_Q16 * Spec.clampNat t_rem 1 bi_c) / bi_c ≤ Spec.W_SPAN_Q16 := by
    calc _ ≤ (Spec.W_SPAN_Q16 * bi_c) / bi_c :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hRem.2)
      _ = Spec.W_SPAN_Q16 := Nat.mul_div_cancel _ (by omega)
  dsimp only [Spec.W_MIN_Q16, Spec.W_SPAN_Q16, Spec.Q16_ONE] at hDiv ⊢
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hDiv 16384⟩

theorem wTbtt_bounds (t_rem bi : Nat) :
    Spec.W_MIN_Q16 ≤ Spec.wTbttModel t_rem bi ∧ Spec.wTbttModel t_rem bi ≤ Spec.Q16_ONE :=
  wTbtt_bounds_aux t_rem (Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX)
    (clampNat_bounds bi 1000 1024000 (by decide))

private theorem wTbtt_mono_aux (r1 r2 bi_c : Nat) (h : r1 ≤ r2) (hBi : 1 ≤ bi_c) :
    Spec.W_MIN_Q16 + (Spec.W_SPAN_Q16 * Spec.clampNat r1 1 bi_c) / bi_c ≤
      Spec.W_MIN_Q16 + (Spec.W_SPAN_Q16 * Spec.clampNat r2 1 bi_c) / bi_c :=
  Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (clampNat_mono r1 r2 1 bi_c h hBi))) _

theorem wTbtt_mono (r1 r2 bi : Nat) (h : r1 ≤ r2) :
    Spec.wTbttModel r1 bi ≤ Spec.wTbttModel r2 bi := by
  have hBi : 1000 ≤ Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX ∧
      Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX ≤ 1024000 :=
    clampNat_bounds bi 1000 1024000 (by decide)
  exact wTbtt_mono_aux r1 r2 (Spec.clampNat bi Spec.BI_US_MIN Spec.BI_US_MAX) h (by omega)

theorem spec_w_tbtt : Spec.specWTbtt Captured.program := by
  refine ⟨?_, wTbtt_mono⟩
  intro t_rem bi hr hb
  have hValid : ValidEntryArgs Captured.body_1 [Spec.u64Val t_rem, Spec.u64Val bi] := by
    unfold ValidEntryArgs
    change checkArgsMatch [Proof.MirExec.u64Val t_rem, Proof.MirExec.u64Val bi]
      [.int .i64 false, .int .i64 false] = true
    simp [checkArgsMatch, checkVal_u64 hr, checkVal_u64 hb]
  have hTot := total_of_executes (p := Captured.program) (defId := 1) (body := Captured.body_1)
    rfl rfl hValid (exec_w_tbtt t_rem bi hr hb) rfl rfl
  exact ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, wTbtt_bounds t_rem bi⟩

end Proof.F0

end
end
