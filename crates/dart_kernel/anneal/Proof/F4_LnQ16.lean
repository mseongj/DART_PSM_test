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

namespace Proof.F4

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate Proof.MirExec

/-! ## Body 2: `ln_q16_approx` (Loop-Free Q16 Pade [2/2]) -/

private def lnEnv (x : Nat) : DEnv :=
  { natVar := fun i => match i with | 1 => x | _ => 0
    boolVar := fun _ => false }

private def lnArgs : List DVal := [.scalar (.var 1 .i64)]

private def setVar (s : List DSlot) (lid vid : Nat) : List DSlot :=
  match Trusted.MirSemantics.setElem? s lid (.val (.scalar (.var vid .i64))) with
  | some s' => s' | none => []

private def goGoto (bb : Nat) (s : List DSlot) : List DSlot :=
  match runBlock Captured.body_2 bb s with
  | some (.goto _ s' _) => s' | _ => []

private def goBr (bb : Nat) (s : List DSlot) : List DSlot :=
  match runBlock Captured.body_2 bb s with
  | some (.branch _ _ _ s' _) => s' | _ => []

private def lS0 : List DSlot := initDSlots Captured.body_2 lnArgs
private def lS5 : List DSlot := setVar (goGoto 3 (goBr 2 (goBr 0 lS0))) 5 10
private def lS8 : List DSlot := setVar (setVar (goGoto 7 (goBr 5 lS5)) 5 11) 11 12
private def lS11 : List DSlot := setVar (setVar (goGoto 10 (goBr 8 lS8)) 5 13) 11 14
private def lS14 : List DSlot := setVar (setVar (goGoto 13 (goBr 11 lS11)) 5 15) 11 16
private def lS17 : List DSlot := setVar (setVar (goGoto 16 (goBr 14 lS14)) 5 17) 11 18

theorem shr_eq_div_pow (a k : Nat) : Nat.shiftRight a k = a / Nat.pow 2 k := by
  induction k with
  | zero => simp [Nat.shiftRight, Nat.pow]
  | succ k' ih =>
    have hStep : Nat.shiftRight a (k' + 1) = Nat.shiftRight a k' / 2 := rfl
    rw [hStep, ih, Nat.div_div_eq_div_mul]
    rfl

private theorem shr1_eq (a : Nat) : Nat.shiftRight a 1 = a / 2 := shr_eq_div_pow a 1
private theorem shr2_eq (a : Nat) : Nat.shiftRight a 2 = a / 4 := shr_eq_div_pow a 2
private theorem shr4_eq (a : Nat) : Nat.shiftRight a 4 = a / 16 := shr_eq_div_pow a 4
private theorem shr8_eq (a : Nat) : Nat.shiftRight a 8 = a / 256 := shr_eq_div_pow a 8

theorem pade_frac_le_45425 {f : Nat} (hf : f ≤ 65535) :
    let q := 65536
    (3 * f * (2 * q + f) * q) / (6 * q * q + 6 * q * f + f * f) ≤ 45425 := by
  dsimp only
  have h2q : 2 * 65536 = 131072 := rfl
  have h6q : 6 * 65536 = 393216 := rfl
  have h6q2 : 6 * 65536 * 65536 = 25769803776 := rfl
  rw [h2q, h6q2, h6q]
  have hDenPos : 0 < 25769803776 + 393216 * f + f * f := by omega
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hDenPos]
  have hF2 : f * f ≤ 4294836225 := by
    have : f * f ≤ 65535 * 65535 := Nat.mul_le_mul hf hf
    exact this
  have hL : 3 * f * (131072 + f) * 65536 = 196608 * (f * f) + 25769803776 * f := by
    rw [Nat.mul_add (3 * f) 131072 f, Nat.add_mul]
    have e1 : 3 * f * f * 65536 = 196608 * (f * f) := by
      rw [Nat.mul_assoc 3 f f, Nat.mul_comm (3 * (f * f)) 65536, ← Nat.mul_assoc 65536 3 (f * f)]
    have e2 : 3 * f * 131072 * 65536 = 25769803776 * f := by
      rw [Nat.mul_assoc 3 f 131072, Nat.mul_comm f 131072, ← Nat.mul_assoc 3 131072 f,
          Nat.mul_comm ((3 * 131072) * f) 65536, ← Nat.mul_assoc 65536 (3 * 131072) f]
    rw [e1, e2, Nat.add_comm]
  have hR : (45425 + 1) * (25769803776 + 393216 * f + f * f) =
      45426 * (f * f) + 17862230016 * f + 1170619106328576 := by
    have h45426 : 45425 + 1 = 45426 := rfl
    rw [h45426, Nat.mul_add 45426, Nat.mul_add 45426]
    have c1 : 45426 * 25769803776 = 1170619106328576 := rfl
    have c2 : 45426 * (393216 * f) = 17862230016 * f := by
      rw [← Nat.mul_assoc 45426 393216 f]
    rw [c1, c2]; omega
  rw [hL, hR]
  omega

private theorem pade_frac_mono_aux (A B : Nat) :
    (A * (131072 + A)) * (25769803776 + 393216 * (A + B) + (A + B) * (A + B)) ≤
      ((A + B) * (131072 + (A + B))) * (25769803776 + 393216 * A + A * A) := by
  let D0 := 25769803776 + 393216 * A + A * A
  let N0 := A * (131072 + A)
  have hD : 25769803776 + 393216 * (A + B) + (A + B) * (A + B) =
      D0 + B * (393216 + 2 * A + B) := by
    dsimp only [D0]
    have e1 : (A + B) * (A + B) = A * A + B * (2 * A + B) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hBA : A * B = B * A := Nat.mul_comm A B
      have h2 : B * (2 * A + B) = B * A + B * A + B * B := by
        rw [Nat.mul_add, Nat.mul_comm B (2 * A), Nat.mul_assoc 2 A B, Nat.two_mul, hBA]
      rw [hBA, h2]; omega
    have hBexp : B * (393216 + 2 * A + B) = 393216 * B + B * (2 * A + B) := by
      rw [Nat.mul_add B (393216 + 2 * A) B, Nat.mul_add B 393216 (2 * A),
          Nat.mul_add B (2 * A) B, Nat.mul_comm B 393216]
      omega
    rw [e1, Nat.mul_add 393216 A B, hBexp]
    omega
  have hN : (A + B) * (131072 + (A + B)) = N0 + B * (131072 + 2 * A + B) := by
    dsimp only [N0]
    rw [Nat.add_mul, Nat.mul_add A 131072 (A + B), Nat.mul_add A A B,
        Nat.mul_add B 131072 (A + B), Nat.mul_add B A B,
        Nat.mul_add A 131072 A, Nat.mul_add B (131072 + 2 * A) B,
        Nat.mul_add B 131072 (2 * A), Nat.mul_comm A B]
    have h2 : B * (2 * A) = B * A + B * A := by
      rw [Nat.mul_comm B (2 * A), Nat.mul_assoc 2 A B, Nat.two_mul, Nat.mul_comm A B]
    omega
  change N0 * (25769803776 + 393216 * (A + B) + (A + B) * (A + B)) ≤
    ((A + B) * (131072 + (A + B))) * D0
  rw [hD, hN, Nat.mul_add, Nat.add_mul]
  apply Nat.add_le_add_left
  have hReorderL : N0 * (B * (393216 + 2 * A + B)) = B * (N0 * (393216 + 2 * A + B)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm N0 B, Nat.mul_assoc]
  have hReorderR : B * (131072 + 2 * A + B) * D0 = B * ((131072 + 2 * A + B) * D0) := by
    rw [Nat.mul_assoc]
  rw [hReorderL, hReorderR]
  apply Nat.mul_le_mul_left B
  rw [Nat.mul_add N0 (393216 + 2 * A) B, Nat.add_mul (131072 + 2 * A) B D0]
  apply Nat.add_le_add
  · dsimp only [N0, D0]
    have hL1 : A * (131072 + A) * (393216 + 2 * A) =
        51539607552 * A + 655360 * (A * A) + 2 * (A * (A * A)) := by
      rw [Nat.mul_add A 131072 A, Nat.add_mul, Nat.mul_add (A * 131072), Nat.mul_add (A * A)]
      have p1 : A * 131072 * 393216 = 51539607552 * A := by
        rw [Nat.mul_assoc A 131072 393216, Nat.mul_comm A (131072 * 393216)]
      have p2 : A * 131072 * (2 * A) = 262144 * (A * A) := by
        rw [Nat.mul_assoc A 131072 (2 * A), Nat.mul_comm 131072 (2 * A),
            Nat.mul_assoc 2 A 131072, Nat.mul_comm A 131072, ← Nat.mul_assoc 2 131072 A,
            Nat.mul_comm A ((2 * 131072) * A), ← Nat.mul_assoc (2 * 131072) A A]
      have p3 : A * A * 393216 = 393216 * (A * A) := Nat.mul_comm _ _
      have p4 : A * A * (2 * A) = 2 * (A * (A * A)) := by
        rw [Nat.mul_comm (A * A) (2 * A), Nat.mul_assoc 2 A (A * A)]
      rw [p1, p2, p3, p4]; omega
    have hR1 : (131072 + 2 * A) * (25769803776 + 393216 * A + A * A) =
        3377699720527872 + 103079215104 * A + 917504 * (A * A) + 2 * (A * (A * A)) := by
      rw [Nat.add_mul, Nat.mul_add 131072, Nat.mul_add 131072,
          Nat.mul_add (2 * A), Nat.mul_add (2 * A)]
      have c0 : 131072 * 25769803776 = 3377699720527872 := rfl
      have c1 : 131072 * (393216 * A) = 51539607552 * A := by
        rw [← Nat.mul_assoc 131072 393216 A]
      have c2 : 2 * A * 25769803776 = 51539607552 * A := by
        rw [Nat.mul_comm (2 * A) 25769803776, ← Nat.mul_assoc 25769803776 2 A]
      have q1 : 2 * A * (393216 * A) = 786432 * (A * A) := by
        rw [← Nat.mul_assoc (2 * A) 393216 A, Nat.mul_comm (2 * A) 393216,
            ← Nat.mul_assoc 393216 2 A, Nat.mul_assoc (393216 * 2) A A]
      have q2 : 2 * A * (A * A) = 2 * (A * (A * A)) := Nat.mul_assoc 2 A (A * A)
      rw [c0, c1, c2, q1, q2]; omega
    rw [hL1, hR1]; omega
  · rw [Nat.mul_comm N0 B]
    apply Nat.mul_le_mul_left B
    dsimp only [N0, D0]
    rw [Nat.mul_add A 131072 A]
    have cA : A * 131072 = 131072 * A := Nat.mul_comm A 131072
    rw [cA]; omega

private theorem pade_frac_mono {f1 f2 : Nat} (h12 : f1 ≤ f2) :
    let q := 65536
    (3 * f1 * (2 * q + f1) * q) / (6 * q * q + 6 * q * f1 + f1 * f1) ≤
      (3 * f2 * (2 * q + f2) * q) / (6 * q * q + 6 * q * f2 + f2 * f2) := by
  dsimp only
  obtain ⟨δ, rfl⟩ : ∃ δ, f2 = f1 + δ := ⟨f2 - f1, by omega⟩
  have h2q : 2 * 65536 = 131072 := rfl
  have h6q : 6 * 65536 = 393216 := rfl
  have h6q2 : 6 * 65536 * 65536 = 25769803776 := rfl
  rw [h2q, h6q2, h6q]
  let n1 := 3 * f1 * (131072 + f1) * 65536
  let d1 := 25769803776 + 393216 * f1 + f1 * f1
  let n2 := 3 * (f1 + δ) * (131072 + (f1 + δ)) * 65536
  let d2 := 25769803776 + 393216 * (f1 + δ) + (f1 + δ) * (f1 + δ)
  have hd1 : 0 < d1 := by dsimp only [d1]; omega
  have hd2 : 0 < d2 := by dsimp only [d2]; omega
  have hCross : n1 * d2 ≤ n2 * d1 := by
    have hScaled := Nat.mul_le_mul_left 196608 (pade_frac_mono_aux f1 δ)
    have hL2 : n1 * d2 = 196608 * ((f1 * (131072 + f1)) * d2) := by
      dsimp only [n1]
      have e1 : 3 * f1 * (131072 + f1) * 65536 = 196608 * (f1 * (131072 + f1)) := by
        rw [Nat.mul_assoc 3 f1 (131072 + f1), Nat.mul_comm (3 * (f1 * (131072 + f1))) 65536,
          ← Nat.mul_assoc 65536 3]
      rw [e1, Nat.mul_assoc]
    have hR2 : n2 * d1 = 196608 * (((f1 + δ) * (131072 + (f1 + δ))) * d1) := by
      dsimp only [n2]
      have e1 : 3 * (f1 + δ) * (131072 + (f1 + δ)) * 65536 = 196608 * ((f1 + δ) * (131072 + (f1 + δ))) := by
        rw [Nat.mul_assoc 3 (f1 + δ) (131072 + (f1 + δ)),
          Nat.mul_comm (3 * ((f1 + δ) * (131072 + (f1 + δ)))) 65536, ← Nat.mul_assoc 65536 3]
      rw [e1, Nat.mul_assoc]
    rw [hL2, hR2]
    exact hScaled
  have h1 : (n1 / d1) * d1 ≤ n1 := Nat.div_mul_le_self n1 d1
  have h2 : (n1 / d1) * d2 * d1 ≤ n2 * d1 := by
    calc (n1 / d1) * d2 * d1 = ((n1 / d1) * d1) * d2 := by rw [Nat.mul_assoc, Nat.mul_comm d2 d1, ← Nat.mul_assoc]
      _ ≤ n1 * d2 := Nat.mul_le_mul_right d2 h1
      _ ≤ n2 * d1 := hCross
  have h3 : (n1 / d1) * d2 ≤ n2 := Nat.le_of_mul_le_mul_right h2 hd1
  exact (Nat.le_div_iff_mul_le hd2).mpr h3

private theorem pow2_add_16 (k : Nat) : 65536 * Nat.pow 2 k = Nat.pow 2 (16 + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 65536 * (Nat.pow 2 k * 2) = Nat.pow 2 (16 + k) * 2
    rw [← Nat.mul_assoc, ih]

private theorem pow2_add_17 (k : Nat) : 131072 * Nat.pow 2 k = Nat.pow 2 (17 + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 131072 * (Nat.pow 2 k * 2) = Nat.pow 2 (17 + k) * 2
    rw [← Nat.mul_assoc, ih]

private theorem ln_norm_basic (m0 : Nat) (hLo : 65536 < m0) (hHi : m0 ≤ 4294967295) :
    let m1 := if m0 ≥ 16777216 then Nat.shiftRight m0 8 else m0
    let k1 := if m0 ≥ 16777216 then 8 else 0
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧ m4 = m0 / Nat.pow 2 k4 := by
  dsimp only
  simp only [shr8_eq, shr4_eq, shr2_eq, shr1_eq]
  split <;> rename_i h1 <;>
  split <;> rename_i h2 <;>
  split <;> rename_i h3 <;>
  split <;> rename_i h4
  all_goals
    try simp only [Nat.div_div_eq_div_mul] at h2 h3 h4 ⊢
    refine ⟨by decide, by omega, by omega, ?_⟩
    first | trivial | rfl | exact (Nat.div_one m0).symm

/-- Exact binary-reduction invariant for the 4 unrolled shifts in `ln_q16_approx`. -/
theorem ln_norm_spec (m0 : Nat) (hLo : 65536 < m0) (hHi : m0 ≤ 4294967295) :
    let m1 := if m0 ≥ 16777216 then Nat.shiftRight m0 8 else m0
    let k1 := if m0 ≥ 16777216 then 8 else 0
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    k4 ≤ 15 ∧ 65536 ≤ m4 ∧ m4 ≤ 131071 ∧
      m4 = m0 / Nat.pow 2 k4 ∧
      Nat.pow 2 (16 + k4) ≤ m0 ∧ m0 < Nat.pow 2 (17 + k4) := by
  intro m1 k1 m2 k2 m3 k3 m4 k4
  have ⟨hk, hMLo, hMHi, hDiv⟩ := ln_norm_basic m0 hLo hHi
  change k4 ≤ 15 at hk
  change 65536 ≤ m4 at hMLo
  change m4 ≤ 131071 at hMHi
  change m4 = m0 / Nat.pow 2 k4 at hDiv
  have hPos : 0 < Nat.pow 2 k4 := Nat.pow_pos (by omega)
  have hGe : Nat.pow 2 (16 + k4) ≤ m0 := by
    rw [← pow2_add_16 k4]
    exact (Nat.le_div_iff_mul_le hPos).mp (by rw [← hDiv]; exact hMLo)
  have hLt : m0 < Nat.pow 2 (17 + k4) := by
    rw [← pow2_add_17 k4]
    exact (Nat.div_lt_iff_lt_mul hPos).mp (by rw [← hDiv]; omega)
  exact ⟨hk, hMLo, hMHi, hDiv, hGe, hLt⟩

theorem c_2q_lt : 2 * 65536 < 18446744073709551616 := by decide
theorem c_6q_lt : 6 * 65536 < 18446744073709551616 := by decide
theorem c_6q2_lt : 6 * 65536 * 65536 < 18446744073709551616 := by decide
theorem c_prod1_lt : 3 * 65535 * (2 * 65536 + 65535) < 18446744073709551616 := by decide
theorem c_num_lt : 3 * 65535 * (2 * 65536 + 65535) * 65536 < 18446744073709551616 := by decide
theorem c_k4_lt : 15 * 45426 < 18446744073709551616 := by decide
theorem c_ln_lt : 15 * 45426 + 45425 < 18446744073709551616 := by decide

theorem pow2_17 : Nat.pow 2 17 = 131072 := rfl
theorem pow2_18 : Nat.pow 2 18 = 262144 := rfl
theorem pow2_20 : Nat.pow 2 20 = 1048576 := rfl
theorem pow2_24 : Nat.pow 2 24 = 16777216 := rfl

private theorem exec_ln_q16 (x : Nat) (hx : x < Proof.MirExec.u64Mod) :
    Executes Captured.body_2
      (mkState 0 0 (initLocalsLoop Captured.body_2 [Proof.MirExec.u64Val x] 0 Captured.body_2.locals))
      (Proof.MirExec.u64Val (Spec.lnQ16Model x)) := by
  let env0 := lnEnv x
  have hInit : initLocalsLoop Captured.body_2 [Proof.MirExec.u64Val x] 0 Captured.body_2.locals =
      evalSlots env0 lS0 := by
    dsimp only [lS0]
    rw [evalSlots_initDSlots env0 Captured.body_2 lnArgs rfl]; rfl
  rw [hInit]
  have hWf0 : SlotsWf env0 lS0 := by
    apply slotsWf_initDSlots
    intro v hv; cases hv with | head => exact hx | tail _ h2 => cases h2
  refine stepBranch env0 Captured.body_2 0 lS0 hWf0 rfl trivial
    (fun hLe hWf1 => ?_) (fun hGt hWf2 => ?_)
  · have hLeN : x ≤ 65536 := by
      change decide (x ≤ 65536) = true at hLe; exact of_decide_eq_true hLe
    refine stepGoto env0 Captured.body_2 1 _ hWf1 rfl trivial (fun hWf19 => ?_)
    refine stepRet env0 Captured.body_2 19 _ hWf19 rfl trivial ?_
    change Val.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩ =
      Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.lnQ16Model x)⟩
    simp [Spec.lnQ16Model, Spec.Q16_ONE, hLeN]
  · have hGtN : ¬ (x ≤ 65536) := by
      change decide (x ≤ 65536) = false at hGt; exact of_decide_eq_false hGt
    let m0 := Spec.minNat x Spec.LN_X_MAX_Q16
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
    have hNorm := ln_norm_spec m0 hm0Lo hm0Hi
    have hk4Le : k4 ≤ 15 := hNorm.1
    have hk1Le : k1 ≤ 8 := by dsimp only [k1]; split <;> omega
    have hk2Le : k2 ≤ 12 := by dsimp only [k2]; split <;> omega
    have hk3Le : k3 ≤ 14 := by dsimp only [k3]; split <;> omega
    have hm4Lo : 65536 ≤ m4 := hNorm.2.1
    have hm4Hi : m4 ≤ 131071 := hNorm.2.2.1
    let env1 := env0.setNat 10 m0
    let env2 := (env1.setNat 11 m1).setNat 12 k1
    let env3 := (env2.setNat 13 m2).setNat 14 k2
    let env4 := (env3.setNat 15 m3).setNat 16 k3
    let env5 := (env4.setNat 17 m4).setNat 18 k4
    -- Stage bb17 -> bb18 -> bb19 -> ret (Pade [2/2] arithmetic)
    have hBB17 : SlotsWf env5 lS17 →
        Executes Captured.body_2 (mkState 17 0 (evalSlots env5 lS17))
          (Proof.MirExec.u64Val (Spec.lnQ16Model x)) := by
      intro hWf17
      have hfLe : m4 - 65536 ≤ 65535 := by omega
      let f := m4 - 65536
      have h2q : 2 * 65536 = 131072 := rfl
      have h6q : 6 * 65536 = 393216 := rfl
      have h6q2 : 6 * 65536 * 65536 = 25769803776 := rfl
      have hF2 : f * f ≤ 4294836225 := Nat.mul_le_mul hfLe hfLe
      have hProd1 : 3 * f * (2 * 65536 + f) ≤ 3 * 65535 * (2 * 65536 + 65535) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 hfLe) (by rw [h2q]; omega)
      have hNumLt : 3 * f * (2 * 65536 + f) * 65536 < 18446744073709551616 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 65536 hProd1) c_num_lt
      have hFracLe : (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f) ≤ 45425 :=
        pade_frac_le_45425 hfLe
      refine stepGoto env5 Captured.body_2 17 lS17 hWf17 rfl ?_ (fun hWf18 => ?_)
      · refine ⟨by change 65536 ≤ m4; omega,
          by change 3 * f < 18446744073709551616; omega,
          by change 2 * 65536 < 18446744073709551616; exact c_2q_lt,
          by change 2 * 65536 + f < 18446744073709551616; rw [h2q]; omega,
          by change 3 * f * (2 * 65536 + f) < 18446744073709551616; exact Nat.lt_of_le_of_lt hProd1 c_prod1_lt,
          by change 3 * f * (2 * 65536 + f) * 65536 < 18446744073709551616; exact hNumLt,
          by change 6 * 65536 < 18446744073709551616; exact c_6q_lt,
          by change 6 * 65536 * 65536 < 18446744073709551616; exact c_6q2_lt,
          by change 6 * 65536 < 18446744073709551616; exact c_6q_lt,
          by change 6 * 65536 * f < 18446744073709551616; rw [h6q]; omega,
          by change 6 * 65536 * 65536 + 6 * 65536 * f < 18446744073709551616; rw [h6q2, h6q]; omega,
          by change f * f < 18446744073709551616; omega,
          by change 6 * 65536 * 65536 + 6 * 65536 * f + f * f < 18446744073709551616; rw [h6q2, h6q]; omega,
          by change decide (6 * 65536 * 65536 + 6 * 65536 * f + f * f = 0) = false
             rw [h6q2, h6q]; exact decide_eq_false (by omega),
          trivial⟩
      · refine stepGoto env5 Captured.body_2 18 _ hWf18 rfl ?_ (fun hWf19 => ?_)
        · have hkMul : k4 * 45426 ≤ 15 * 45426 := Nat.mul_le_mul_right 45426 hk4Le
          refine ⟨by change 0 < 6 * 65536 * 65536 + 6 * 65536 * f + f * f; rw [h6q2, h6q]; omega,
            by change k4 * 45426 < 18446744073709551616; exact Nat.lt_of_le_of_lt hkMul c_k4_lt,
            by change k4 * 45426 + (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f) < 18446744073709551616
               exact Nat.lt_of_le_of_lt (Nat.add_le_add hkMul hFracLe) c_ln_lt,
            trivial⟩
        · refine stepRet env5 Captured.body_2 19 _ hWf19 rfl trivial ?_
          change Val.scalar ⟨.i64, false, BitVec.ofNat 128
            (k4 * 45426 + (3 * f * (2 * 65536 + f) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * f + f * f))⟩ =
            Val.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.lnQ16Model x)⟩
          unfold Spec.lnQ16Model
          simp only [Spec.Q16_ONE, Spec.LN2_Q16, hGtN, ↓reduceIte]
          rfl
    -- Stage bb14 (shift 1) -> bb17
    have hBB14 : SlotsWf env4 lS14 →
        Executes Captured.body_2 (mkState 14 0 (evalSlots env4 lS14))
          (Proof.MirExec.u64Val (Spec.lnQ16Model x)) := by
      intro hWf14
      refine stepBranch env4 Captured.body_2 14 lS14 hWf14 rfl ⟨shlOk_lit1 (k := 17) (by omega), trivial⟩
        (fun hGe hWf15 => ?_) (fun hLt hWf16 => ?_)
      · have hGeN : m3 ≥ 131072 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 env4 17 (by omega), pow2_17] at hGe
          change decide (m3 ≥ 131072) = true at hGe
          exact of_decide_eq_true hGe
        have hm4Eq : Nat.shiftRight m3 1 = m4 := by simp [m4, hGeN]
        have hk4Eq : k3 + 1 = k4 := by simp [k4, hGeN]
        refine stepGoto env4 Captured.body_2 15 _ hWf15 rfl
          ⟨by change 1 < 64; omega,
           by change k3 + 1 < 18446744073709551616; omega,
           trivial⟩
          (fun hWf17 => ?_)
        refine rebindScalar_exec env4 Captured.body_2 17 5 17 .i64 _ _ _ _ hWf17 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 17 11 18 .i64 _ lS17 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env4.setNat 17 (DScalar.evalN env4 (.bin .shr (.var 15 .i64) (.lit (1#128).toNat .i32 true)))).setNat 18
            (DScalar.evalN (env4.setNat 17 (DScalar.evalN env4 (.bin .shr (.var 15 .i64) (.lit (1#128).toNat .i32 true))))
              (.bin .add (.var 16 .i64) (.lit (1#128).toNat .i64 false)))) = env5 :=
          calc (env4.setNat 17 (Nat.shiftRight m3 1)).setNat 18 (k3 + 1)
              = (env4.setNat 17 m4).setNat 18 (k3 + 1) := by rw [hm4Eq]
            _ = env5 := congrArg ((env4.setNat 17 m4).setNat 18) hk4Eq
        rw [hEnv] at hW2 ⊢; exact hBB17 hW2
      · have hLtN : ¬ (m3 ≥ 131072) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 env4 17 (by omega), pow2_17] at hLt
          change decide (m3 ≥ 131072) = false at hLt
          exact of_decide_eq_false hLt
        have hm4Eq : m3 = m4 := by simp [m4, hLtN]
        have hk4Eq : k3 = k4 := by simp [k4, hLtN]
        refine stepGoto env4 Captured.body_2 16 _ hWf16 rfl trivial (fun hWf17 => ?_)
        refine rebindScalar_exec env4 Captured.body_2 17 5 17 .i64 _ _ _ _ hWf17 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 17 11 18 .i64 _ lS17 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env4.setNat 17 (DScalar.evalN env4 (.var 15 .i64))).setNat 18
            (DScalar.evalN (env4.setNat 17 (DScalar.evalN env4 (.var 15 .i64))) (.var 16 .i64))) = env5 :=
          calc (env4.setNat 17 m3).setNat 18 k3
              = (env4.setNat 17 m4).setNat 18 k3 := by rw [hm4Eq]
            _ = env5 := congrArg ((env4.setNat 17 m4).setNat 18) hk4Eq
        rw [hEnv] at hW2 ⊢; exact hBB17 hW2
    -- Stage bb11 (shift 2) -> bb14
    have hBB11 : SlotsWf env3 lS11 →
        Executes Captured.body_2 (mkState 11 0 (evalSlots env3 lS11))
          (Proof.MirExec.u64Val (Spec.lnQ16Model x)) := by
      intro hWf11
      refine stepBranch env3 Captured.body_2 11 lS11 hWf11 rfl ⟨shlOk_lit1 (k := 18) (by omega), trivial⟩
        (fun hGe hWf12 => ?_) (fun hLt hWf13 => ?_)
      · have hGeN : m2 ≥ 262144 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 env3 18 (by omega), pow2_18] at hGe
          change decide (m2 ≥ 262144) = true at hGe
          exact of_decide_eq_true hGe
        have hm3Eq : Nat.shiftRight m2 2 = m3 := by simp [m3, hGeN]
        have hk3Eq : k2 + 2 = k3 := by simp [k3, hGeN]
        refine stepGoto env3 Captured.body_2 12 _ hWf12 rfl
          ⟨by change 2 < 64; omega,
           by change k2 + 2 < 18446744073709551616; omega,
           trivial⟩
          (fun hWf14 => ?_)
        refine rebindScalar_exec env3 Captured.body_2 14 5 15 .i64 _ _ _ _ hWf14 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 14 11 16 .i64 _ lS14 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env3.setNat 15 (DScalar.evalN env3 (.bin .shr (.var 13 .i64) (.lit (2#128).toNat .i32 true)))).setNat 16
            (DScalar.evalN (env3.setNat 15 (DScalar.evalN env3 (.bin .shr (.var 13 .i64) (.lit (2#128).toNat .i32 true))))
              (.bin .add (.var 14 .i64) (.lit (2#128).toNat .i64 false)))) = env4 :=
          calc (env3.setNat 15 (Nat.shiftRight m2 2)).setNat 16 (k2 + 2)
              = (env3.setNat 15 m3).setNat 16 (k2 + 2) := by rw [hm3Eq]
            _ = env4 := congrArg ((env3.setNat 15 m3).setNat 16) hk3Eq
        rw [hEnv] at hW2 ⊢; exact hBB14 hW2
      · have hLtN : ¬ (m2 ≥ 262144) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 env3 18 (by omega), pow2_18] at hLt
          change decide (m2 ≥ 262144) = false at hLt
          exact of_decide_eq_false hLt
        have hm3Eq : m2 = m3 := by simp [m3, hLtN]
        have hk3Eq : k2 = k3 := by simp [k3, hLtN]
        refine stepGoto env3 Captured.body_2 13 _ hWf13 rfl trivial (fun hWf14 => ?_)
        refine rebindScalar_exec env3 Captured.body_2 14 5 15 .i64 _ _ _ _ hWf14 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 14 11 16 .i64 _ lS14 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env3.setNat 15 (DScalar.evalN env3 (.var 13 .i64))).setNat 16
            (DScalar.evalN (env3.setNat 15 (DScalar.evalN env3 (.var 13 .i64))) (.var 14 .i64))) = env4 :=
          calc (env3.setNat 15 m2).setNat 16 k2
              = (env3.setNat 15 m3).setNat 16 k2 := by rw [hm3Eq]
            _ = env4 := congrArg ((env3.setNat 15 m3).setNat 16) hk3Eq
        rw [hEnv] at hW2 ⊢; exact hBB14 hW2
    -- Stage bb8 (shift 4) -> bb11
    have hBB8 : SlotsWf env2 lS8 →
        Executes Captured.body_2 (mkState 8 0 (evalSlots env2 lS8))
          (Proof.MirExec.u64Val (Spec.lnQ16Model x)) := by
      intro hWf8
      refine stepBranch env2 Captured.body_2 8 lS8 hWf8 rfl ⟨shlOk_lit1 (k := 20) (by omega), trivial⟩
        (fun hGe hWf9 => ?_) (fun hLt hWf10 => ?_)
      · have hGeN : m1 ≥ 1048576 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 env2 20 (by omega), pow2_20] at hGe
          change decide (m1 ≥ 1048576) = true at hGe
          exact of_decide_eq_true hGe
        have hm2Eq : Nat.shiftRight m1 4 = m2 := by simp [m2, hGeN]
        have hk2Eq : k1 + 4 = k2 := by simp [k2, hGeN]
        refine stepGoto env2 Captured.body_2 9 _ hWf9 rfl
          ⟨by change 4 < 64; omega,
           by change k1 + 4 < 18446744073709551616; omega,
           trivial⟩
          (fun hWf11 => ?_)
        refine rebindScalar_exec env2 Captured.body_2 11 5 13 .i64 _ _ _ _ hWf11 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 11 11 14 .i64 _ lS11 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env2.setNat 13 (DScalar.evalN env2 (.bin .shr (.var 11 .i64) (.lit (4#128).toNat .i32 true)))).setNat 14
            (DScalar.evalN (env2.setNat 13 (DScalar.evalN env2 (.bin .shr (.var 11 .i64) (.lit (4#128).toNat .i32 true))))
              (.bin .add (.var 12 .i64) (.lit (4#128).toNat .i64 false)))) = env3 :=
          calc (env2.setNat 13 (Nat.shiftRight m1 4)).setNat 14 (k1 + 4)
              = (env2.setNat 13 m2).setNat 14 (k1 + 4) := by rw [hm2Eq]
            _ = env3 := congrArg ((env2.setNat 13 m2).setNat 14) hk2Eq
        rw [hEnv] at hW2 ⊢; exact hBB11 hW2
      · have hLtN : ¬ (m1 ≥ 1048576) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 env2 20 (by omega), pow2_20] at hLt
          change decide (m1 ≥ 1048576) = false at hLt
          exact of_decide_eq_false hLt
        have hm2Eq : m1 = m2 := by simp [m2, hLtN]
        have hk2Eq : k1 = k2 := by simp [k2, hLtN]
        refine stepGoto env2 Captured.body_2 10 _ hWf10 rfl trivial (fun hWf11 => ?_)
        refine rebindScalar_exec env2 Captured.body_2 11 5 13 .i64 _ _ _ _ hWf11 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 11 11 14 .i64 _ lS11 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env2.setNat 13 (DScalar.evalN env2 (.var 11 .i64))).setNat 14
            (DScalar.evalN (env2.setNat 13 (DScalar.evalN env2 (.var 11 .i64))) (.var 12 .i64))) = env3 :=
          calc (env2.setNat 13 m1).setNat 14 k1
              = (env2.setNat 13 m2).setNat 14 k1 := by rw [hm2Eq]
            _ = env3 := congrArg ((env2.setNat 13 m2).setNat 14) hk2Eq
        rw [hEnv] at hW2 ⊢; exact hBB11 hW2
    -- Stage bb5 (shift 8) -> bb8
    have hBB5 : SlotsWf env1 lS5 →
        Executes Captured.body_2 (mkState 5 0 (evalSlots env1 lS5))
          (Proof.MirExec.u64Val (Spec.lnQ16Model x)) := by
      intro hWf5
      refine stepBranch env1 Captured.body_2 5 lS5 hWf5 rfl ⟨shlOk_lit1 (k := 24) (by omega), trivial⟩
        (fun hGe hWf6 => ?_) (fun hLt hWf7 => ?_)
      · have hGeN : m0 ≥ 16777216 := by
          dsimp only [DBool.evalB, evalNatCmp] at hGe
          rw [eval_shl_lit1 env1 24 (by omega), pow2_24] at hGe
          change decide (m0 ≥ 16777216) = true at hGe
          exact of_decide_eq_true hGe
        have hm1Eq : Nat.shiftRight m0 8 = m1 := by simp [m1, hGeN]
        have hk1Eq : 8 = k1 := by simp [k1, hGeN]
        refine stepGoto env1 Captured.body_2 6 _ hWf6 rfl
          ⟨by change 8 < 64; omega,
           by change 0 + 8 < 18446744073709551616; omega,
           trivial⟩
          (fun hWf8 => ?_)
        refine rebindScalar_exec env1 Captured.body_2 8 5 11 .i64 _ _ _ _ hWf8 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 8 11 12 .i64 _ lS8 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env1.setNat 11 (DScalar.evalN env1 (.bin .shr (.var 10 .i64) (.lit (8#128).toNat .i32 true)))).setNat 12
            (DScalar.evalN (env1.setNat 11 (DScalar.evalN env1 (.bin .shr (.var 10 .i64) (.lit (8#128).toNat .i32 true))))
              (.bin .add (.lit (0#128).toNat .i64 false) (.lit (8#128).toNat .i64 false)))) = env2 :=
          calc (env1.setNat 11 (Nat.shiftRight m0 8)).setNat 12 8
              = (env1.setNat 11 m1).setNat 12 8 := by rw [hm1Eq]
            _ = env2 := congrArg ((env1.setNat 11 m1).setNat 12) hk1Eq
        rw [hEnv] at hW2 ⊢; exact hBB8 hW2
      · have hLtN : ¬ (m0 ≥ 16777216) := by
          dsimp only [DBool.evalB, evalNatCmp] at hLt
          rw [eval_shl_lit1 env1 24 (by omega), pow2_24] at hLt
          change decide (m0 ≥ 16777216) = false at hLt
          exact of_decide_eq_false hLt
        have hm1Eq : m0 = m1 := by simp [m1, hLtN]
        have hk1Eq : 0 = k1 := by simp [k1, hLtN]
        refine stepGoto env1 Captured.body_2 7 _ hWf7 rfl trivial (fun hWf8 => ?_)
        refine rebindScalar_exec env1 Captured.body_2 8 5 11 .i64 _ _ _ _ hWf8 rfl rfl rfl rfl rfl (fun hW1 => ?_)
        refine rebindScalar_exec _ Captured.body_2 8 11 12 .i64 _ lS8 _ _ hW1 rfl rfl rfl rfl rfl (fun hW2 => ?_)
        have hEnv : ((env1.setNat 11 (DScalar.evalN env1 (.var 10 .i64))).setNat 12
            (DScalar.evalN (env1.setNat 11 (DScalar.evalN env1 (.var 10 .i64))) (.lit (0#128).toNat .i64 false))) = env2 :=
          calc (env1.setNat 11 m0).setNat 12 0
              = (env1.setNat 11 m1).setNat 12 0 := by rw [hm1Eq]
            _ = env2 := congrArg ((env1.setNat 11 m1).setNat 12) hk1Eq
        rw [hEnv] at hW2 ⊢; exact hBB8 hW2
    -- Stage bb2 (min x LN_X_MAX_Q16 -> m0 -> bb5)
    refine stepBranch env0 Captured.body_2 2 _ hWf2 rfl trivial
      (fun hLt hWf3 => ?_) (fun hGe hWf4 => ?_)
    · have hLtN : x < 4294967295 := by
        change decide (x < 4294967295) = true at hLt; exact of_decide_eq_true hLt
      have hm0Eq : x = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hLtN]
      refine stepGoto env0 Captured.body_2 3 _ hWf3 rfl trivial (fun hWf5 => ?_)
      refine rebindScalar_exec env0 Captured.body_2 5 5 10 .i64 _ lS5 _ _ hWf5 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env0.setNat 10 (DScalar.evalN env0 (.var 1 .i64)) = env1 :=
        congrArg (env0.setNat 10) hm0Eq
      rw [hEnv] at hW ⊢; exact hBB5 hW
    · have hGeN : ¬ (x < 4294967295) := by
        change decide (x < 4294967295) = false at hGe; exact of_decide_eq_false hGe
      have hm0Eq : 4294967295 = m0 := by simp [m0, Spec.minNat, Spec.LN_X_MAX_Q16, hGeN]
      refine stepGoto env0 Captured.body_2 4 _ hWf4 rfl trivial (fun hWf5 => ?_)
      refine rebindScalar_exec env0 Captured.body_2 5 5 10 .i64 _ lS5 _ _ hWf5 rfl rfl rfl rfl rfl (fun hW => ?_)
      have hEnv : env0.setNat 10 (DScalar.evalN env0 (.lit (4294967295#128).toNat .i64 false)) = env1 :=
        congrArg (env0.setNat 10) hm0Eq
      rw [hEnv] at hW ⊢; exact hBB5 hW

theorem verified_body_2 :
    BodyVerified Captured.program 2 Captured.body_2 (fun _ => True) := by
  refine bodyVerified_of_safe (p := Captured.program) (defId := 2) (body := Captured.body_2)
    rfl rfl (fun args valid _ => ?_) rfl
  unfold ValidEntryArgs at valid
  change checkArgsMatch args [.int .i64 false] = true at valid
  cases args with | nil => cases valid | cons a1 r1 =>
  cases r1 with | cons _ _ => simp [checkArgsMatch] at valid | nil =>
  simp only [checkArgsMatch, Bool.and_true] at valid
  rcases checkVal_u64_inv valid with ⟨x, hx, rfl⟩
  exact executes_safe (exec_ln_q16 x hx)

private theorem c_15_le_16 : 15 * 45426 + 45425 ≤ 16 * 45426 := by decide

private theorem lnQ16_le_max_core (m0 : Nat) (hLo : 65536 < m0) (hHi : m0 ≤ 4294967295) :
    let m1 := if m0 ≥ 16777216 then Nat.shiftRight m0 8 else m0
    let k1 := if m0 ≥ 16777216 then 8 else 0
    let m2 := if m1 ≥ 1048576 then Nat.shiftRight m1 4 else m1
    let k2 := if m1 ≥ 1048576 then k1 + 4 else k1
    let m3 := if m2 ≥ 262144 then Nat.shiftRight m2 2 else m2
    let k3 := if m2 ≥ 262144 then k2 + 2 else k2
    let m4 := if m3 ≥ 131072 then Nat.shiftRight m3 1 else m3
    let k4 := if m3 ≥ 131072 then k3 + 1 else k3
    let f := m4 - Spec.Q16_ONE
    k4 * Spec.LN2_Q16 + (3 * f * (2 * Spec.Q16_ONE + f) * Spec.Q16_ONE) /
      (6 * Spec.Q16_ONE * Spec.Q16_ONE + 6 * Spec.Q16_ONE * f + f * f) ≤ 16 * Spec.LN2_Q16 := by
  intro m1 k1 m2 k2 m3 k3 m4 k4 f
  have ⟨hk, hmLo, hmHi, _, _, _⟩ := ln_norm_spec m0 hLo hHi
  change k4 ≤ 15 at hk
  change 65536 ≤ m4 at hmLo
  change m4 ≤ 131071 at hmHi
  have hfLe : f ≤ 65535 := by dsimp only [f, Spec.Q16_ONE]; omega
  have hFrac := pade_frac_le_45425 hfLe
  dsimp only [Spec.Q16_ONE, Spec.LN2_Q16] at hFrac ⊢
  have hK : k4 * 45426 ≤ 15 * 45426 := Nat.mul_le_mul_right 45426 hk
  exact Nat.le_trans (Nat.add_le_add hK hFrac) c_15_le_16

theorem lnQ16_le_max (x : Nat) : Spec.lnQ16Model x ≤ 16 * Spec.LN2_Q16 := by
  unfold Spec.lnQ16Model
  cases h : decide (x ≤ Spec.Q16_ONE) with
  | true =>
    have hle := of_decide_eq_true h
    simp only [hle, ↓reduceIte]; exact Nat.zero_le _
  | false =>
    have hgt : ¬ (x ≤ 65536) := of_decide_eq_false h
    simp only [Spec.Q16_ONE, hgt, ↓reduceIte]
    have hm0Lo : 65536 < Spec.minNat x Spec.LN_X_MAX_Q16 := by
      unfold Spec.minNat Spec.LN_X_MAX_Q16; split <;> omega
    have hm0Hi : Spec.minNat x Spec.LN_X_MAX_Q16 ≤ 4294967295 := by
      unfold Spec.minNat Spec.LN_X_MAX_Q16; split <;> omega
    exact lnQ16_le_max_core _ hm0Lo hm0Hi

private theorem lnQ16_mono_core (m0a m0b : Nat)
    (haLo : 65536 < m0a) (haHi : m0a ≤ 4294967295)
    (hbLo : 65536 < m0b) (hbHi : m0b ≤ 4294967295) (hmab : m0a ≤ m0b) :
    let m1a := if m0a ≥ 16777216 then Nat.shiftRight m0a 8 else m0a
    let k1a := if m0a ≥ 16777216 then 8 else 0
    let m2a := if m1a ≥ 1048576 then Nat.shiftRight m1a 4 else m1a
    let k2a := if m1a ≥ 1048576 then k1a + 4 else k1a
    let m3a := if m2a ≥ 262144 then Nat.shiftRight m2a 2 else m2a
    let k3a := if m2a ≥ 262144 then k2a + 2 else k2a
    let m4a := if m3a ≥ 131072 then Nat.shiftRight m3a 1 else m3a
    let k4a := if m3a ≥ 131072 then k3a + 1 else k3a
    let fa := m4a - Spec.Q16_ONE
    let m1b := if m0b ≥ 16777216 then Nat.shiftRight m0b 8 else m0b
    let k1b := if m0b ≥ 16777216 then 8 else 0
    let m2b := if m1b ≥ 1048576 then Nat.shiftRight m1b 4 else m1b
    let k2b := if m1b ≥ 1048576 then k1b + 4 else k1b
    let m3b := if m2b ≥ 262144 then Nat.shiftRight m2b 2 else m2b
    let k3b := if m2b ≥ 262144 then k2b + 2 else k2b
    let m4b := if m3b ≥ 131072 then Nat.shiftRight m3b 1 else m3b
    let k4b := if m3b ≥ 131072 then k3b + 1 else k3b
    let fb := m4b - Spec.Q16_ONE
    k4a * Spec.LN2_Q16 + (3 * fa * (2 * Spec.Q16_ONE + fa) * Spec.Q16_ONE) /
        (6 * Spec.Q16_ONE * Spec.Q16_ONE + 6 * Spec.Q16_ONE * fa + fa * fa) ≤
      k4b * Spec.LN2_Q16 + (3 * fb * (2 * Spec.Q16_ONE + fb) * Spec.Q16_ONE) /
        (6 * Spec.Q16_ONE * Spec.Q16_ONE + 6 * Spec.Q16_ONE * fb + fb * fb) := by
  intro m1a k1a m2a k2a m3a k3a m4a k4a fa m1b k1b m2b k2b m3b k3b m4b k4b fb
  have ⟨_, hm4aLo, hm4aHi, hm4aDiv, hm0aLo, _⟩ := ln_norm_spec m0a haLo haHi
  have ⟨_, hm4bLo, hm4bHi, hm4bDiv, _, hm0bHi⟩ := ln_norm_spec m0b hbLo hbHi
  change m4a = m0a / Nat.pow 2 k4a at hm4aDiv
  change m4b = m0b / Nat.pow 2 k4b at hm4bDiv
  change 65536 ≤ m4a at hm4aLo
  change m4a ≤ 131071 at hm4aHi
  change Nat.pow 2 (16 + k4a) ≤ m0a at hm0aLo
  change m0b < Nat.pow 2 (17 + k4b) at hm0bHi
  have hKle : k4a ≤ k4b := by
    cases hCmp : decide (k4a ≤ k4b) with
    | true => exact of_decide_eq_true hCmp
    | false =>
      have hGt : k4b + 1 ≤ k4a := by have := of_decide_eq_false hCmp; omega
      have hPow : Nat.pow 2 (17 + k4b) ≤ Nat.pow 2 (16 + k4a) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have : m0b < m0a := Nat.lt_of_lt_of_le hm0bHi (Nat.le_trans hPow hm0aLo)
      omega
  cases hKeq : decide (k4a = k4b) with
  | true =>
    have hEq : k4a = k4b := of_decide_eq_true hKeq
    have hMle : m4a ≤ m4b := by
      rw [hm4aDiv, hm4bDiv, hEq]
      exact Nat.div_le_div_right hmab
    have hFle : fa ≤ fb := by dsimp only [fa, fb, Spec.Q16_ONE]; omega
    have hFrac := pade_frac_mono hFle
    dsimp only [Spec.Q16_ONE, Spec.LN2_Q16]
    rw [hEq]
    exact Nat.add_le_add_left hFrac _
  | false =>
    have hKlt : k4a + 1 ≤ k4b := by have := of_decide_eq_false hKeq; omega
    have hFaLe : fa ≤ 65535 := by dsimp only [fa, Spec.Q16_ONE]; omega
    have hFracA := pade_frac_le_45425 hFaLe
    dsimp only [Spec.Q16_ONE, Spec.LN2_Q16] at hFracA ⊢
    have hStep : k4a * 45426 + 45426 ≤ k4b * 45426 := by
      have : (k4a + 1) * 45426 ≤ k4b * 45426 := Nat.mul_le_mul_right 45426 hKlt
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have h1 : k4a * 45426 + (3 * fa * (2 * 65536 + fa) * 65536) / (6 * 65536 * 65536 + 6 * 65536 * fa + fa * fa) ≤
        k4a * 45426 + 45426 := Nat.add_le_add_left (Nat.le_succ_of_le hFracA) _
    exact Nat.le_trans h1 (Nat.le_trans hStep (Nat.le_add_right _ _))

theorem lnQ16_mono (x1 x2 : Nat) (h12 : x1 ≤ x2) :
    Spec.lnQ16Model x1 ≤ Spec.lnQ16Model x2 := by
  cases h1 : decide (x1 ≤ Spec.Q16_ONE) with
  | true =>
    have hle1 := of_decide_eq_true h1
    unfold Spec.lnQ16Model; simp only [hle1, ↓reduceIte]; exact Nat.zero_le _
  | false =>
    have hgt1 : ¬ (x1 ≤ 65536) := of_decide_eq_false h1
    have hgt2 : ¬ (x2 ≤ 65536) := by omega
    unfold Spec.lnQ16Model
    simp only [Spec.Q16_ONE, hgt1, hgt2, ↓reduceIte]
    have hmab : Spec.minNat x1 Spec.LN_X_MAX_Q16 ≤ Spec.minNat x2 Spec.LN_X_MAX_Q16 := by
      unfold Spec.minNat Spec.LN_X_MAX_Q16; split <;> split <;> omega
    have haLo : 65536 < Spec.minNat x1 Spec.LN_X_MAX_Q16 := by
      unfold Spec.minNat Spec.LN_X_MAX_Q16; split <;> omega
    have haHi : Spec.minNat x1 Spec.LN_X_MAX_Q16 ≤ 4294967295 := by
      unfold Spec.minNat Spec.LN_X_MAX_Q16; split <;> omega
    have hbLo : 65536 < Spec.minNat x2 Spec.LN_X_MAX_Q16 := by omega
    have hbHi : Spec.minNat x2 Spec.LN_X_MAX_Q16 ≤ 4294967295 := by
      unfold Spec.minNat Spec.LN_X_MAX_Q16; split <;> omega
    exact lnQ16_mono_core _ _ haLo haHi hbLo hbHi hmab

theorem spec_ln_q16 : Spec.specLnQ16 Captured.program := by
  refine ⟨?_, lnQ16_mono⟩
  intro x hx
  have hValid : ValidEntryArgs Captured.body_2 [Spec.u64Val x] := by
    unfold ValidEntryArgs
    change checkArgsMatch [Proof.MirExec.u64Val x] [.int .i64 false] = true
    simp [checkArgsMatch, checkVal_u64 hx]
  have hTot := total_of_executes (p := Captured.program) (defId := 2) (body := Captured.body_2)
    rfl rfl hValid (exec_ln_q16 x hx) rfl rfl
  refine ⟨⟨hTot.1, hTot.2.1, hTot.2.2⟩, ?_, lnQ16_le_max x⟩
  intro hle
  unfold Spec.lnQ16Model; simp [hle]

end Proof.F4

end
end
