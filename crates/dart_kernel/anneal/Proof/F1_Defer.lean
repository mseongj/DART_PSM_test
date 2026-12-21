module
prelude
import Init.Omega
public import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.MarkerCrate
import Proof.MirExec

@[expose] public section

namespace Proof.F1

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 7: `should_defer_sleep_to_beacon` -/

private def deferEnv (t_exp bi t_be : Nat) : DEnv :=
  { natVar := fun i => match i with | 1 => t_exp | 2 => bi | 3 => t_be | _ => 0
    boolVar := fun _ => false }

private def deferArgs : List DVal :=
  [.scalar (.var 1 .i64), .scalar (.var 2 .i64), .scalar (.var 3 .i64)]

private theorem exec_should_defer (t_exp bi t_be : Nat)
    (ht : t_exp < Proof.MirExec.u64Mod) (hb : bi < Proof.MirExec.u64Mod)
    (hbe : t_be < Proof.MirExec.u64Mod) :
    Executes Captured.body_7
      (mkState 0 0 (initLocalsLoop Captured.body_7
        [Proof.MirExec.u64Val t_exp, Proof.MirExec.u64Val bi, Proof.MirExec.u64Val t_be]
        0 Captured.body_7.locals))
      (.bool (Spec.shouldDeferModel t_exp bi t_be)) := by
  let env := deferEnv t_exp bi t_be
  have hInit : initLocalsLoop Captured.body_7
      [Proof.MirExec.u64Val t_exp, Proof.MirExec.u64Val bi, Proof.MirExec.u64Val t_be]
      0 Captured.body_7.locals =
      evalSlots env (initDSlots Captured.body_7 deferArgs) := by
    rw [evalSlots_initDSlots env Captured.body_7 deferArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env (initDSlots Captured.body_7 deferArgs) := by
    apply slotsWf_initDSlots
    intro v hv
    cases hv with
    | head => exact ht
    | tail _ h2 =>
      cases h2 with
      | head => exact hb
      | tail _ h3 =>
        cases h3 with
        | head => exact hbe
        | tail _ h4 => cases h4
  refine stepBranch env Captured.body_7 0 _ hWf0 rfl trivial
    (fun hTrue hWf1 => ?_) (fun hFalse hWf2 => ?_)
  · have hbi0 : bi = 0 := by
      simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, deferEnv] at hTrue
      exact of_decide_eq_true hTrue
    refine stepGoto env Captured.body_7 1 _ hWf1 rfl trivial (fun hWf4 => ?_)
    refine stepRet env Captured.body_7 4 _ hWf4 rfl trivial ?_
    simp [DVal.eval, DBool.evalB, Spec.shouldDeferModel, hbi0]
  · have hbiPos : 0 < bi := by
      simp only [DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, deferEnv] at hFalse
      have hne : bi ≠ 0 := of_decide_eq_false hFalse
      omega
    refine stepGoto env Captured.body_7 2 _ hWf2 rfl
      ⟨by simp only [DGuard.holds, DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, deferEnv]
          exact decide_eq_false (by omega), trivial⟩
      (fun hWf3 => ?_)
    refine stepGoto env Captured.body_7 3 _ hWf3 rfl
      ⟨by simpa [DGuard.holds, DScalar.evalN, env, deferEnv] using hbiPos,
       by simp only [DGuard.holds, DScalar.evalN, bv128_ofNat_toNat, env, deferEnv]; exact Nat.le_of_lt (Nat.mod_lt t_exp hbiPos),
       trivial⟩
      (fun hWf4 => ?_)
    refine stepRet env Captured.body_7 4 _ hWf4 rfl trivial ?_
    have hbiNe : (bi == 0) = false := by cases bi with | zero => omega | succ _ => rfl
    simp [DVal.eval, DBool.evalB, evalNatCmp, DScalar.evalN, bv128_ofNat_toNat, env, deferEnv, Spec.shouldDeferModel, hbiNe]

theorem verified_body_7 :
    BodyVerified Captured.program 7 Captured.body_7 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 7) (body := Captured.body_7)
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
  rcases checkVal_u64_inv h1 with ⟨t_exp, ht, rfl⟩
  rcases checkVal_u64_inv h2 with ⟨bi, hb, rfl⟩
  rcases checkVal_u64_inv h3 with ⟨t_be, hbe, rfl⟩
  exact executes_safe (exec_should_defer t_exp bi t_be ht hb hbe)

theorem spec_should_defer : Spec.specShouldDefer Captured.program := by
  intro t_exp bi t_be ht hb hbe
  have hValid : ValidEntryArgs Captured.body_7
      [Spec.u64Val t_exp, Spec.u64Val bi, Spec.u64Val t_be] := by
    unfold ValidEntryArgs
    change checkArgsMatch [Proof.MirExec.u64Val t_exp, Proof.MirExec.u64Val bi, Proof.MirExec.u64Val t_be]
      [.int .i64 false, .int .i64 false, .int .i64 false] = true
    simp [checkArgsMatch, checkVal_u64 ht, checkVal_u64 hb, checkVal_u64 hbe]
  have hTot := total_of_executes (p := Captured.program) (defId := 7) (body := Captured.body_7)
    rfl rfl hValid (exec_should_defer t_exp bi t_be ht hb hbe) rfl rfl
  refine ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, ?_, ?_⟩
  · intro h0; subst h0; rfl
  · intro hPos
    have hNe : (bi == 0) = false := by cases bi with | zero => omega | succ _ => rfl
    simp [Spec.shouldDeferModel, hNe]

end Proof.F1

end
