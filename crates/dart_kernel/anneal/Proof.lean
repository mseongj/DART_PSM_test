module
prelude
import Spec
public import Expected
import Proof.F0_TRemProj
import Proof.F1_Defer
import Proof.F2_Miad
import Proof.F3_NextPhase
import Proof.F4_LnQ16
import Proof.F5_TailWeight
import Proof.F6_TailTime

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    match id with
    | 0 => have h : Captured.body_0 = body := Option.some.inj found; subst h; exact Proof.F0.verified_body_0
    | 1 => have h : Captured.body_1 = body := Option.some.inj found; subst h; exact Proof.F0.verified_body_1
    | 2 => have h : Captured.body_2 = body := Option.some.inj found; subst h; exact Proof.F4.verified_body_2
    | 3 => have h : Captured.body_3 = body := Option.some.inj found; subst h; exact Proof.F5.verified_body_3
    | 4 => have h : Captured.body_4 = body := Option.some.inj found; subst h; exact Proof.F6.verified_body_4
    | 5 => have h : Captured.body_5 = body := Option.some.inj found; subst h; exact Proof.F2.verified_body_5
    | 6 => have h : Captured.body_6 = body := Option.some.inj found; subst h; exact Proof.F3.verified_body_6
    | 7 => have h : Captured.body_7 = body := Option.some.inj found; subst h; exact Proof.F1.verified_body_7
    | _ + 8 => cases found
  · exact ⟨Proof.F0.spec_t_rem_proj, Proof.F0.spec_w_tbtt, Proof.F4.spec_ln_q16,
      Proof.F5.spec_tail_time_with_weight, Proof.F6.spec_tail_time,
      Proof.F2.spec_update_beta, Proof.F3.spec_next_phase, Proof.F1.spec_should_defer⟩

end Proof
