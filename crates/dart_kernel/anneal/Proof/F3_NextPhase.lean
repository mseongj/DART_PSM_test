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

namespace Proof.F3

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 6: `next_phase_on_ul` -/

private def ulEnv (st pkt_len t_now : Nat) (has_dl : Bool) (t_last_dl l_th w_ack : Nat) : DEnv :=
  { natVar := fun i => match i with
      | 1 => st | 2 => pkt_len | 3 => t_now | 5 => t_last_dl | 6 => l_th | 7 => w_ack | _ => 0
    boolVar := fun i => match i with | 4 => has_dl | _ => false }

private def ulArgs : List DVal :=
  [.scalar (.var 1 .i8), .scalar (.var 2 .i64), .scalar (.var 3 .i64), .bool (.var 4),
   .scalar (.var 5 .i64), .scalar (.var 6 .i64), .scalar (.var 7 .i64)]

private def ulS0 : List DSlot := initDSlots Captured.body_6 ulArgs

private def ulS7Post : List DSlot :=
  match runBlock Captured.body_6 0 ulS0 with
  | some (.branch _ _ _ s0' _) =>
    match runBlock Captured.body_6 5 s0' with
    | some (.goto _ s5' _) =>
      match runBlock Captured.body_6 6 s5' with
      | some (.goto _ s6' _) =>
        match runBlock Captured.body_6 7 s6' with
        | some (.branch _ _ _ s7' _) =>
          match Trusted.MirSemantics.setElem? s7' 8 (.val (.bool (.var 10))) with
          | some s => s | none => []
        | _ => []
      | _ => []
    | _ => []
  | _ => []

private theorem exec_next_phase (st pkt_len t_now : Nat) (has_dl : Bool)
    (t_last_dl l_th w_ack : Nat)
    (hst : st < Proof.MirExec.u8Mod) (hpkt : pkt_len < Proof.MirExec.u64Mod)
    (htn : t_now < Proof.MirExec.u64Mod) (htl : t_last_dl < Proof.MirExec.u64Mod)
    (hlth : l_th < Proof.MirExec.u64Mod) (hw : w_ack < Proof.MirExec.u64Mod) :
    Executes Captured.body_6
      (mkState 0 0 (initLocalsLoop Captured.body_6
        [Proof.MirExec.u8Val st, Proof.MirExec.u64Val pkt_len, Proof.MirExec.u64Val t_now,
         .bool has_dl, Proof.MirExec.u64Val t_last_dl, Proof.MirExec.u64Val l_th,
         Proof.MirExec.u64Val w_ack]
        0 Captured.body_6.locals))
      (Proof.MirExec.u8Val (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)) := by
  let env0 := ulEnv st pkt_len t_now has_dl t_last_dl l_th w_ack
  let ackFlag : Bool :=
    decide (pkt_len ≤ l_th) && has_dl && decide (t_now ≥ t_last_dl) &&
      decide (t_now - t_last_dl ≤ w_ack)
  let env1 := env0.setBool 10 ackFlag
  have hInit : initLocalsLoop Captured.body_6
      [Proof.MirExec.u8Val st, Proof.MirExec.u64Val pkt_len, Proof.MirExec.u64Val t_now,
       .bool has_dl, Proof.MirExec.u64Val t_last_dl, Proof.MirExec.u64Val l_th,
       Proof.MirExec.u64Val w_ack]
      0 Captured.body_6.locals = evalSlots env0 ulS0 := by
    dsimp only [ulS0]
    rw [evalSlots_initDSlots env0 Captured.body_6 ulArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env0 ulS0 := by
    apply slotsWf_initDSlots
    intro v hv
    cases hv with
    | head => exact hst
    | tail _ h2 => cases h2 with
      | head => exact hpkt
      | tail _ h3 => cases h3 with
        | head => exact htn
        | tail _ h4 => cases h4 with
          | head => trivial
          | tail _ h5 => cases h5 with
            | head => exact htl
            | tail _ h6 => cases h6 with
              | head => exact hlth
              | tail _ h7 => cases h7 with
                | head => exact hw
                | tail _ h8 => cases h8
  -- Continuation from bb8 (st == 0) using canonical ulS7Post
  have hBB8 : st = 0 → SlotsWf env1 ulS7Post →
      Executes Captured.body_6 (mkState 8 0 (evalSlots env1 ulS7Post))
        (Proof.MirExec.u8Val (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)) := by
    intro h0 hWf8
    have hOr : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = true := by
      subst h0; rfl
    refine stepGoto env1 Captured.body_6 8 ulS7Post hWf8 rfl trivial (fun hWf11 => ?_)
    refine stepBranch env1 Captured.body_6 11 _ hWf11 rfl trivial
      (fun hAckT hWf12 => ?_) (fun hAckF hWf13 => ?_)
    · have hAF : ackFlag = true := by change ackFlag = true at hAckT; exact hAckT
      refine stepGoto env1 Captured.body_6 12 _ hWf12 rfl trivial (fun hWf14 => ?_)
      refine stepGoto env1 Captured.body_6 14 _ hWf14 rfl trivial (fun hWf19 => ?_)
      refine stepRet env1 Captured.body_6 19 _ hWf19 rfl trivial ?_
      change Val.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩ =
        Val.scalar ⟨.i8, false, BitVec.ofNat 128 (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)⟩
      unfold Spec.nextPhaseModel; simp only [hOr, ↓reduceIte]
      change Val.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩ =
        Val.scalar ⟨.i8, false, BitVec.ofNat 128 (if ackFlag = true then Spec.ACTION_STAY_DOZE_PM1 else Spec.ACTION_ENTER_CAM_UL_WAIT)⟩
      rw [hAF]; rfl
    · have hAF : ackFlag = false := by change ackFlag = false at hAckF; exact hAckF
      refine stepGoto env1 Captured.body_6 13 _ hWf13 rfl trivial (fun hWf14 => ?_)
      refine stepGoto env1 Captured.body_6 14 _ hWf14 rfl trivial (fun hWf19 => ?_)
      refine stepRet env1 Captured.body_6 19 _ hWf19 rfl trivial ?_
      change Val.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩ =
        Val.scalar ⟨.i8, false, BitVec.ofNat 128 (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)⟩
      unfold Spec.nextPhaseModel; simp only [hOr, ↓reduceIte]
      change Val.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩ =
        Val.scalar ⟨.i8, false, BitVec.ofNat 128 (if ackFlag = true then Spec.ACTION_STAY_DOZE_PM1 else Spec.ACTION_ENTER_CAM_UL_WAIT)⟩
      rw [hAF]; rfl
  -- Continuation from bb9 (st != 0) using canonical ulS7Post
  have hBB9 : st ≠ 0 → SlotsWf env1 ulS7Post →
      Executes Captured.body_6 (mkState 9 0 (evalSlots env1 ulS7Post))
        (Proof.MirExec.u8Val (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)) := by
    intro hNe0 hWf9
    refine stepBranch env1 Captured.body_6 9 ulS7Post hWf9 rfl trivial
      (fun hSt1 hWf10 => ?_) (fun hNot1 hWf15 => ?_)
    · have h1 : st = 1 := by change decide (st = 1) = true at hSt1; exact of_decide_eq_true hSt1
      have hOr : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = true := by
        subst h1; rfl
      refine stepGoto env1 Captured.body_6 10 _ hWf10 rfl trivial (fun hWf11 => ?_)
      refine stepBranch env1 Captured.body_6 11 _ hWf11 rfl trivial
        (fun hAckT hWf12 => ?_) (fun hAckF hWf13 => ?_)
      · have hAF : ackFlag = true := by change ackFlag = true at hAckT; exact hAckT
        refine stepGoto env1 Captured.body_6 12 _ hWf12 rfl trivial (fun hWf14 => ?_)
        refine stepGoto env1 Captured.body_6 14 _ hWf14 rfl trivial (fun hWf19 => ?_)
        refine stepRet env1 Captured.body_6 19 _ hWf19 rfl trivial ?_
        change Val.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩ =
          Val.scalar ⟨.i8, false, BitVec.ofNat 128 (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)⟩
        unfold Spec.nextPhaseModel; simp only [hOr, ↓reduceIte]
        change Val.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩ =
          Val.scalar ⟨.i8, false, BitVec.ofNat 128 (if ackFlag = true then Spec.ACTION_STAY_DOZE_PM1 else Spec.ACTION_ENTER_CAM_UL_WAIT)⟩
        rw [hAF]; rfl
      · have hAF : ackFlag = false := by change ackFlag = false at hAckF; exact hAckF
        refine stepGoto env1 Captured.body_6 13 _ hWf13 rfl trivial (fun hWf14 => ?_)
        refine stepGoto env1 Captured.body_6 14 _ hWf14 rfl trivial (fun hWf19 => ?_)
        refine stepRet env1 Captured.body_6 19 _ hWf19 rfl trivial ?_
        change Val.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩ =
          Val.scalar ⟨.i8, false, BitVec.ofNat 128 (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)⟩
        unfold Spec.nextPhaseModel; simp only [hOr, ↓reduceIte]
        change Val.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩ =
          Val.scalar ⟨.i8, false, BitVec.ofNat 128 (if ackFlag = true then Spec.ACTION_STAY_DOZE_PM1 else Spec.ACTION_ENTER_CAM_UL_WAIT)⟩
        rw [hAF]; rfl
    · have hNe1 : st ≠ 1 := by change decide (st = 1) = false at hNot1; exact of_decide_eq_false hNot1
      have hOrF : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = false := by
        have b0 : (st == 0) = false := beq_false_of_ne hNe0
        have b1 : (st == 1) = false := beq_false_of_ne hNe1
        change ((st == 0) || (st == 1)) = false
        rw [b0, b1]; rfl
      refine stepBranch env1 Captured.body_6 15 _ hWf15 rfl trivial
        (fun hGt hWf16 => ?_) (fun hLe hWf17 => ?_)
      · have hGtN : pkt_len > l_th := by
          change decide (pkt_len > l_th) = true at hGt; exact of_decide_eq_true hGt
        refine stepGoto env1 Captured.body_6 16 _ hWf16 rfl trivial (fun hWf18 => ?_)
        refine stepGoto env1 Captured.body_6 18 _ hWf18 rfl trivial (fun hWf19 => ?_)
        refine stepRet env1 Captured.body_6 19 _ hWf19 rfl trivial ?_
        change Val.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩ =
          Val.scalar ⟨.i8, false, BitVec.ofNat 128 (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)⟩
        simp [Spec.nextPhaseModel, hOrF, hGtN, Spec.ACTION_ENTER_CAM_UL_WAIT]
      · have hLeN : ¬ (pkt_len > l_th) := by
          change decide (pkt_len > l_th) = false at hLe; exact of_decide_eq_false hLe
        refine stepGoto env1 Captured.body_6 17 _ hWf17 rfl trivial (fun hWf18 => ?_)
        refine stepGoto env1 Captured.body_6 18 _ hWf18 rfl trivial (fun hWf19 => ?_)
        refine stepRet env1 Captured.body_6 19 _ hWf19 rfl trivial ?_
        change Val.scalar ⟨.i8, false, BitVec.ofNat 128 2⟩ =
          Val.scalar ⟨.i8, false, BitVec.ofNat 128 (Spec.nextPhaseModel st pkt_len t_now has_dl t_last_dl l_th w_ack)⟩
        simp [Spec.nextPhaseModel, hOrF, hLeN, Spec.ACTION_KEEP_CAM_STATE]
  -- Evaluate short-circuit `is_post_dl_ack` across bb0..bb6, then step bb7 and rebind local 8 -> ulS7Post
  refine stepBranch env0 Captured.body_6 0 ulS0 hWf0 rfl trivial
    (fun hLenT hWf1 => ?_) (fun hLenF hWf5 => ?_)
  · have hLen : decide (pkt_len ≤ l_th) = true := by
      change decide (pkt_len ≤ l_th) = true at hLenT; exact hLenT
    refine stepBranch env0 Captured.body_6 1 _ hWf1 rfl trivial
      (fun hDlT hWf2 => ?_) (fun hDlF hWf6 => ?_)
    · have hDl : has_dl = true := by change has_dl = true at hDlT; exact hDlT
      refine stepBranch env0 Captured.body_6 2 _ hWf2 rfl trivial
        (fun hGeT hWf3 => ?_) (fun hGeF hWf4 => ?_)
      · have hGe : decide (t_now ≥ t_last_dl) = true := by
          change decide (t_now ≥ t_last_dl) = true at hGeT; exact hGeT
        have hGeN : t_last_dl ≤ t_now := of_decide_eq_true hGe
        have hEqAF : decide (t_now - t_last_dl ≤ w_ack) = ackFlag := by
          simp [ackFlag, hLen, hDl, hGe]
        refine stepGoto env0 Captured.body_6 3 _ hWf3 rfl
          ⟨by change t_last_dl ≤ t_now; exact hGeN, trivial⟩
          (fun hWf7 => ?_)
        refine stepBranch env0 Captured.body_6 7 _ hWf7 rfl trivial
          (fun hSt0 hWf8 => ?_) (fun hNot0 hWf9 => ?_)
        · have h0 : st = 0 := by change decide (st = 0) = true at hSt0; exact of_decide_eq_true hSt0
          refine rebindBool_exec env0 Captured.body_6 8 8 10 _ ulS7Post _ _ hWf8 rfl rfl rfl (fun hW => ?_)
          have hEnv : env0.setBool 10
              (DBool.evalB env0 (.cmp .le (.bin .sub (.var 3 .i64) (.var 5 .i64)) (.var 7 .i64))) = env1 :=
            congrArg (env0.setBool 10) hEqAF
          rw [hEnv] at hW ⊢; exact hBB8 h0 hW
        · have hNe0 : st ≠ 0 := by change decide (st = 0) = false at hNot0; exact of_decide_eq_false hNot0
          refine rebindBool_exec env0 Captured.body_6 9 8 10 _ ulS7Post _ _ hWf9 rfl rfl rfl (fun hW => ?_)
          have hEnv : env0.setBool 10
              (DBool.evalB env0 (.cmp .le (.bin .sub (.var 3 .i64) (.var 5 .i64)) (.var 7 .i64))) = env1 :=
            congrArg (env0.setBool 10) hEqAF
          rw [hEnv] at hW ⊢; exact hBB9 hNe0 hW
      · have hGeF' : decide (t_now ≥ t_last_dl) = false := by
          change decide (t_now ≥ t_last_dl) = false at hGeF; exact hGeF
        have hAFF : false = ackFlag := by simp [ackFlag, hGeF']
        refine stepGoto env0 Captured.body_6 4 _ hWf4 rfl trivial (fun hWf6 => ?_)
        refine stepGoto env0 Captured.body_6 6 _ hWf6 rfl trivial (fun hWf7 => ?_)
        refine stepBranch env0 Captured.body_6 7 _ hWf7 rfl trivial
          (fun hSt0 hWf8 => ?_) (fun hNot0 hWf9 => ?_)
        · have h0 : st = 0 := by change decide (st = 0) = true at hSt0; exact of_decide_eq_true hSt0
          refine rebindBool_exec env0 Captured.body_6 8 8 10 _ ulS7Post _ _ hWf8 rfl rfl rfl (fun hW => ?_)
          have hEnv : env0.setBool 10 (DBool.evalB env0 (.lit false)) = env1 :=
            congrArg (env0.setBool 10) hAFF
          rw [hEnv] at hW ⊢; exact hBB8 h0 hW
        · have hNe0 : st ≠ 0 := by change decide (st = 0) = false at hNot0; exact of_decide_eq_false hNot0
          refine rebindBool_exec env0 Captured.body_6 9 8 10 _ ulS7Post _ _ hWf9 rfl rfl rfl (fun hW => ?_)
          have hEnv : env0.setBool 10 (DBool.evalB env0 (.lit false)) = env1 :=
            congrArg (env0.setBool 10) hAFF
          rw [hEnv] at hW ⊢; exact hBB9 hNe0 hW
    · have hDlF' : has_dl = false := by change has_dl = false at hDlF; exact hDlF
      have hAFF : false = ackFlag := by simp [ackFlag, hDlF']
      refine stepGoto env0 Captured.body_6 6 _ hWf6 rfl trivial (fun hWf7 => ?_)
      refine stepBranch env0 Captured.body_6 7 _ hWf7 rfl trivial
        (fun hSt0 hWf8 => ?_) (fun hNot0 hWf9 => ?_)
      · have h0 : st = 0 := by change decide (st = 0) = true at hSt0; exact of_decide_eq_true hSt0
        refine rebindBool_exec env0 Captured.body_6 8 8 10 _ ulS7Post _ _ hWf8 rfl rfl rfl (fun hW => ?_)
        have hEnv : env0.setBool 10 (DBool.evalB env0 (.lit false)) = env1 :=
          congrArg (env0.setBool 10) hAFF
        rw [hEnv] at hW ⊢; exact hBB8 h0 hW
      · have hNe0 : st ≠ 0 := by change decide (st = 0) = false at hNot0; exact of_decide_eq_false hNot0
        refine rebindBool_exec env0 Captured.body_6 9 8 10 _ ulS7Post _ _ hWf9 rfl rfl rfl (fun hW => ?_)
        have hEnv : env0.setBool 10 (DBool.evalB env0 (.lit false)) = env1 :=
          congrArg (env0.setBool 10) hAFF
        rw [hEnv] at hW ⊢; exact hBB9 hNe0 hW
  · have hLenF' : decide (pkt_len ≤ l_th) = false := by
      change decide (pkt_len ≤ l_th) = false at hLenF; exact hLenF
    have hAFF : false = ackFlag := by simp [ackFlag, hLenF']
    refine stepGoto env0 Captured.body_6 5 _ hWf5 rfl trivial (fun hWf6 => ?_)
    refine stepGoto env0 Captured.body_6 6 _ hWf6 rfl trivial (fun hWf7 => ?_)
    refine stepBranch env0 Captured.body_6 7 _ hWf7 rfl trivial
      (fun hSt0 hWf8 => ?_) (fun hNot0 hWf9 => ?_)
    · have h0 : st = 0 := by change decide (st = 0) = true at hSt0; exact of_decide_eq_true hSt0
      refine rebindBool_exec env0 Captured.body_6 8 8 10 _ ulS7Post _ _ hWf8 rfl rfl rfl (fun hW => ?_)
      have hEnv : env0.setBool 10 (DBool.evalB env0 (.lit false)) = env1 :=
        congrArg (env0.setBool 10) hAFF
      rw [hEnv] at hW ⊢; exact hBB8 h0 hW
    · have hNe0 : st ≠ 0 := by change decide (st = 0) = false at hNot0; exact of_decide_eq_false hNot0
      refine rebindBool_exec env0 Captured.body_6 9 8 10 _ ulS7Post _ _ hWf9 rfl rfl rfl (fun hW => ?_)
      have hEnv : env0.setBool 10 (DBool.evalB env0 (.lit false)) = env1 :=
        congrArg (env0.setBool 10) hAFF
      rw [hEnv] at hW ⊢; exact hBB9 hNe0 hW

theorem verified_body_6 :
    BodyVerified Captured.program 6 Captured.body_6 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 6) (body := Captured.body_6)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args
    [.int .i8 false, .int .i64 false, .int .i64 false, .bool,
     .int .i64 false, .int .i64 false, .int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | nil => simp [checkArgsMatch] at valid | cons a2 r2 =>
  cases r2 with | nil => simp [checkArgsMatch] at valid | cons a3 r3 =>
  cases r3 with | nil => simp [checkArgsMatch] at valid | cons a4 r4 =>
  cases r4 with | nil => simp [checkArgsMatch] at valid | cons a5 r5 =>
  cases r5 with | nil => simp [checkArgsMatch] at valid | cons a6 r6 =>
  cases r6 with | nil => simp [checkArgsMatch] at valid | cons a7 r7 =>
  cases r7 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  have ⟨h1, r12⟩ := Bool.and_eq_true _ _ |>.mp valid
  have ⟨h2, r23⟩ := Bool.and_eq_true _ _ |>.mp r12
  have ⟨h3, r34⟩ := Bool.and_eq_true _ _ |>.mp r23
  have ⟨h4, r45⟩ := Bool.and_eq_true _ _ |>.mp r34
  have ⟨h5, r56⟩ := Bool.and_eq_true _ _ |>.mp r45
  have ⟨h6, h7⟩ := Bool.and_eq_true _ _ |>.mp r56
  rcases checkVal_u8_inv h1 with ⟨st, hst, rfl⟩
  rcases checkVal_u64_inv h2 with ⟨pkt_len, hpkt, rfl⟩
  rcases checkVal_u64_inv h3 with ⟨t_now, htn, rfl⟩
  rcases checkVal_bool_inv h4 with ⟨has_dl, rfl⟩
  rcases checkVal_u64_inv h5 with ⟨t_last_dl, htl, rfl⟩
  rcases checkVal_u64_inv h6 with ⟨l_th, hlth, rfl⟩
  rcases checkVal_u64_inv h7 with ⟨w_ack, hw, rfl⟩
  exact executes_safe (exec_next_phase st pkt_len t_now has_dl t_last_dl l_th w_ack hst hpkt htn htl hlth hw)

theorem spec_next_phase : Spec.specNextPhase Captured.program := by
  intro st pkt_len t_now has_dl t_last_dl l_th w_ack hst hpkt htn htl hlth hw
  have hValid : ValidEntryArgs Captured.body_6
      [Spec.u8Val st, Spec.u64Val pkt_len, Spec.u64Val t_now, .bool has_dl,
       Spec.u64Val t_last_dl, Spec.u64Val l_th, Spec.u64Val w_ack] := by
    unfold ValidEntryArgs
    change checkArgsMatch
      [Proof.MirExec.u8Val st, Proof.MirExec.u64Val pkt_len, Proof.MirExec.u64Val t_now,
       .bool has_dl, Proof.MirExec.u64Val t_last_dl, Proof.MirExec.u64Val l_th,
       Proof.MirExec.u64Val w_ack]
      [.int .i8 false, .int .i64 false, .int .i64 false, .bool,
       .int .i64 false, .int .i64 false, .int .i64 false] = true
    simp [checkArgsMatch, checkVal_u8 hst, checkVal_u64 hpkt, checkVal_u64 htn,
      checkVal_bool, checkVal_u64 htl, checkVal_u64 hlth, checkVal_u64 hw]
  have hTot := total_of_executes (p := Captured.program) (defId := 6) (body := Captured.body_6)
    rfl rfl hValid
    (exec_next_phase st pkt_len t_now has_dl t_last_dl l_th w_ack hst hpkt htn htl hlth hw)
    rfl rfl
  refine ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro hSt hNotAck
    have hOr : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = true := by
      rcases hSt with rfl | rfl <;> rfl
    have hAF : (decide (pkt_len ≤ l_th) && has_dl && decide (t_now ≥ t_last_dl) &&
        decide (t_now - t_last_dl ≤ w_ack)) = false := by
      rcases hNotAck with rfl | hLt | hGt
      · simp
      · have h1 : decide (t_now ≥ t_last_dl) = false := decide_eq_false (by omega)
        rw [h1]; simp
      · have h1 : decide (t_now - t_last_dl ≤ w_ack) = false := decide_eq_false (by omega)
        rw [h1]; simp
    unfold Spec.nextPhaseModel
    dsimp only
    rw [hAF, hOr]
    rfl
  · intro hSt hLen hDl hGe hW
    have hOr : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = true := by
      rcases hSt with rfl | rfl <;> rfl
    unfold Spec.nextPhaseModel
    simp [hOr, hLen, hDl, hGe, hW]
  · intro hSt hLen
    have hOr : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = false := by
      rcases hSt with rfl | rfl <;> rfl
    have hNotGt : ¬ (pkt_len > l_th) := by omega
    unfold Spec.nextPhaseModel; simp [hOr, hNotGt]
  · intro hSt hGt
    have hOr : ((st == Spec.STATE_DOZE) || (st == Spec.STATE_BEACON_POLL)) = false := by
      rcases hSt with rfl | rfl <;> rfl
    unfold Spec.nextPhaseModel; simp [hOr, hGt]

end Proof.F3

end
end
