module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.BitVec.Basic
public import Init.Data.BitVec.Lemmas
public import Init.Data.List.Basic
public import Init.Control.Except
public import Init.Omega
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp
public import Anneal.MirWp.MarkerCrate

@[expose] public section
noncomputable section

namespace Proof.MirExec

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## 1. Unsigned Scalar Helpers and Exact Unbounded-Nat `evalBinOp` Lemmas -/

def u64Mod : Nat := 18446744073709551616
def u8Mod : Nat := 256

def u64Val (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩
def u8Val (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

theorem nat_mod_lt_eq {a b : Nat} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
theorem nat_add_mod_right_eq (a b : Nat) : Nat.mod (a + b) b = Nat.mod a b := Nat.add_mod_right a b

theorem bv128_ofNat_toNat (n : Nat) :
    (BitVec.ofNat 128 n).toNat = n % 340282366920938463463374607431768211456 := rfl

theorem bv_ofNat_toNat_lt {w : IntWidth} {n : Nat}
    (hn : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat = n := by
  have h128 : n < Nat.pow 2 128 := Nat.lt_of_lt_of_le hn (intWidthModulus_le_pow_128 w)
  change Nat.mod n (Nat.pow 2 128) = n
  exact Nat.mod_eq_of_lt h128

theorem truncateBits_ofNat_lt_mod {w : IntWidth} {n : Nat}
    (hn : n < intWidthModulus w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [bv_ofNat_toNat_lt hn]; exact hn)

theorem checkVal_scalar_lt {w : IntWidth} {s : Bool} {n : Nat}
    (hn : n < intWidthModulus w) :
    checkVal (.scalar ⟨w, s, BitVec.ofNat 128 n⟩) (.int w s) = true := by
  unfold checkVal Val.ty? ScalarVal.wf
  dsimp only
  rw [truncateBits_ofNat_lt_mod hn]
  simp [MirTy.beq, IntWidth.beq_iff.mpr rfl]

theorem checkVal_u64 {n : Nat} (hn : n < u64Mod) :
    checkVal (u64Val n) (.int .i64 false) = true :=
  checkVal_scalar_lt (w := .i64) (s := false) hn

theorem checkVal_u8 {n : Nat} (hn : n < u8Mod) :
    checkVal (u8Val n) (.int .i8 false) = true :=
  checkVal_scalar_lt (w := .i8) (s := false) hn

theorem checkVal_bool (b : Bool) : checkVal (.bool b) .bool = true := rfl

theorem decodeScalar_unsigned_ofNat {w : IntWidth} {n : Nat}
    (hn : n < intWidthModulus w) :
    decodeScalar ⟨w, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  rw [decodeScalar_unsigned_of_lt (by rw [bv_ofNat_toNat_lt hn]; exact hn), bv_ofNat_toNat_lt hn]

theorem evalBinOp_unsigned_add {w : IntWidth} {a b : Nat}
    (h : a + b < intWidthModulus w) :
    evalBinOp .add (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (a + b)⟩) := by
  have ha : a < intWidthModulus w := by omega
  have hb : b < intWidthModulus w := by omega
  rw [evalBinOp_add_unsigned_eq w (by rw [bv_ofNat_toNat_lt ha]; exact ha)
    (by rw [bv_ofNat_toNat_lt hb]; exact hb)]
  rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hb, nat_mod_lt_eq h]

theorem evalBinOp_unsigned_sub {w : IntWidth} {a b : Nat}
    (ha : a < intWidthModulus w) (hba : b ≤ a) :
    evalBinOp .sub (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (a - b)⟩) := by
  have hb : b < intWidthModulus w := by omega
  rw [evalBinOp_sub_unsigned_eq w (by rw [bv_ofNat_toNat_lt ha]; exact ha)
    (by rw [bv_ofNat_toNat_lt hb]; exact hb)]
  rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hb]
  have hEq : a + (intWidthModulus w - b) = (a - b) + intWidthModulus w := by omega
  rw [hEq, nat_add_mod_right_eq, nat_mod_lt_eq (by omega)]

theorem evalBinOp_unsigned_mul {w : IntWidth} {a b : Nat}
    (ha : a < intWidthModulus w) (hb : b < intWidthModulus w)
    (hmul : a * b < intWidthModulus w) :
    evalBinOp .mul (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (a * b)⟩) := by
  rw [evalBinOp_mul_unsigned_eq w (by rw [bv_ofNat_toNat_lt ha]; exact ha)
    (by rw [bv_ofNat_toNat_lt hb]; exact hb)]
  rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hb, nat_mod_lt_eq hmul]

theorem evalBinOp_unsigned_div {w : IntWidth} {a b : Nat}
    (ha : a < intWidthModulus w) (hb : b < intWidthModulus w) (hb0 : 0 < b) :
    evalBinOp .div (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (a / b)⟩) := by
  have hdiv : a / b < intWidthModulus w := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  unfold evalBinOp
  simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
  unfold evalArithOp
  dsimp only
  have hNe : (Int.ofNat b == 0) = false := by cases b with | zero => omega | succ _ => rfl
  rw [hNe]
  dsimp only [Bool.and_false, Bool.false_and, intTdiv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [truncateScalar_unsigned_eq]
  dsimp only [BinOp.isUnchecked, BinOp.isOverflowing]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  apply congrArg Except.ok
  apply congrArg (fun bv => Val.scalar ⟨w, false, bv⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_ofNat_toNat]
  change Nat.mod (a / b) (intWidthModulus w) = (BitVec.ofNat 128 (a / b)).toNat
  rw [nat_mod_lt_eq hdiv, bv_ofNat_toNat_lt hdiv]

theorem evalBinOp_unsigned_rem {w : IntWidth} {a b : Nat}
    (ha : a < intWidthModulus w) (hb : b < intWidthModulus w) (hb0 : 0 < b) :
    evalBinOp .rem (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (a % b)⟩) := by
  have hrem : a % b < intWidthModulus w := Nat.lt_trans (Nat.mod_lt a hb0) hb
  unfold evalBinOp
  simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
  unfold evalArithOp
  dsimp only
  have hNe : (Int.ofNat b == 0) = false := by cases b with | zero => omega | succ _ => rfl
  rw [hNe]
  dsimp only [Bool.and_false, Bool.false_and, intTmod]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [truncateScalar_unsigned_eq]
  dsimp only [BinOp.isUnchecked, BinOp.isOverflowing]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  apply congrArg Except.ok
  apply congrArg (fun bv => Val.scalar ⟨w, false, bv⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_ofNat_toNat]
  change Nat.mod (a % b) (intWidthModulus w) = (BitVec.ofNat 128 (a % b)).toNat
  rw [nat_mod_lt_eq hrem, bv_ofNat_toNat_lt hrem]

theorem evalBinOp_unsigned_shr {w rw_ : IntWidth} {rs : Bool} {a k : Nat}
    (ha : a < intWidthModulus w)
    (hkRange : if rs then k < intWidthHalfModulus rw_ else k < intWidthModulus rw_)
    (hk : k < w.bitWidth) :
    evalBinOp .shr (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨rw_, rs, BitVec.ofNat 128 k⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (Nat.shiftRight a k)⟩) := by
  have hkMod : k < intWidthModulus rw_ := by
    cases rs with
    | true => exact Nat.lt_trans hkRange (intWidthHalfModulus_lt_modulus rw_)
    | false => exact hkRange
  cases rs with
  | true =>
    rw [evalBinOp_shr_unsigned_signed_rhs_eq w rw_ (by rw [bv_ofNat_toNat_lt ha]; exact ha)
      (by rw [bv_ofNat_toNat_lt hkMod]; exact hkRange)]
    rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hkMod, nat_mod_lt_eq hk]
  | false =>
    rw [evalBinOp_shr_unsigned_eq w rw_ (by rw [bv_ofNat_toNat_lt ha]; exact ha)
      (by rw [bv_ofNat_toNat_lt hkMod]; exact hkRange)]
    rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hkMod, nat_mod_lt_eq hk]

theorem evalBinOp_unsigned_shl {w rw_ : IntWidth} {rs : Bool} {a k : Nat}
    (ha : a < intWidthModulus w)
    (hkRange : if rs then k < intWidthHalfModulus rw_ else k < intWidthModulus rw_)
    (hk : k < w.bitWidth)
    (hResLt : Nat.shiftLeft a k < intWidthModulus w) :
    evalBinOp .shl (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨rw_, rs, BitVec.ofNat 128 k⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 (Nat.shiftLeft a k)⟩) := by
  have hkMod : k < intWidthModulus rw_ := by
    cases rs with
    | true => exact Nat.lt_trans hkRange (intWidthHalfModulus_lt_modulus rw_)
    | false => exact hkRange
  cases rs with
  | true =>
    rw [evalBinOp_shl_unsigned_signed_rhs_eq w rw_ (by rw [bv_ofNat_toNat_lt ha]; exact ha)
      (by rw [bv_ofNat_toNat_lt hkMod]; exact hkRange)]
    rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hkMod, nat_mod_lt_eq hk, nat_mod_lt_eq hResLt]
  | false =>
    rw [evalBinOp_shl_unsigned_eq w rw_ (by rw [bv_ofNat_toNat_lt ha]; exact ha)
      (by rw [bv_ofNat_toNat_lt hkMod]; exact hkRange)]
    rw [bv_ofNat_toNat_lt ha, bv_ofNat_toNat_lt hkMod, nat_mod_lt_eq hk, nat_mod_lt_eq hResLt]

def evalNatCmp (op : BinOp) (a b : Nat) : Bool :=
  match op with
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)
  | _ => false

theorem evalBinOp_unsigned_cmp {w : IntWidth} {op : BinOp} {a b : Nat}
    (ha : a < intWidthModulus w) (hb : b < intWidthModulus w)
    (hOp : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    evalBinOp op (.scalar ⟨w, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.bool (evalNatCmp op a b)) := by
  rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold evalBinOp
    simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
    unfold evalNatCmp
    apply congrArg Except.ok; apply congrArg Val.bool
    cases h : decide (a = b) with
    | true => have := of_decide_eq_true h; subst this; exact decide_eq_true rfl
    | false =>
      have hne : a ≠ b := of_decide_eq_false h
      exact decide_eq_false (fun he => hne (Int.ofNat.inj he))
  · unfold evalBinOp
    simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
    unfold evalNatCmp
    apply congrArg Except.ok; apply congrArg Val.bool
    cases h : decide (a ≠ b) with
    | true =>
      have hne : a ≠ b := of_decide_eq_true h
      change !(Int.ofNat a == Int.ofNat b) = true
      have hf : (Int.ofNat a == Int.ofNat b) = false := decide_eq_false (fun he => hne (Int.ofNat.inj he))
      rw [hf]; rfl
    | false =>
      have heq : a = b := by
        cases Decidable.em (a = b) with
        | inl h1 => exact h1
        | inr h1 => exact absurd (decide_eq_true h1) (by rw [h]; decide)
      subst heq
      dsimp only [evalNatCmp]
      simp
  · unfold evalBinOp
    simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
    unfold evalNatCmp; apply congrArg Except.ok; apply congrArg Val.bool
    cases h : decide (a < b) with
    | true => exact decide_eq_true (Int.ofNat_lt.mpr (of_decide_eq_true h))
    | false => exact decide_eq_false (fun hlt => of_decide_eq_false h (Int.ofNat_lt.mp hlt))
  · unfold evalBinOp
    simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
    unfold evalNatCmp; apply congrArg Except.ok; apply congrArg Val.bool
    cases h : decide (a ≤ b) with
    | true => exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))
    | false => exact decide_eq_false (fun hle => of_decide_eq_false h (Int.ofNat_le.mp hle))
  · unfold evalBinOp
    simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
    unfold evalNatCmp; apply congrArg Except.ok; apply congrArg Val.bool
    cases h : decide (a > b) with
    | true => exact decide_eq_true (Int.ofNat_lt.mpr (of_decide_eq_true h))
    | false => exact decide_eq_false (fun hlt => of_decide_eq_false h (Int.ofNat_lt.mp hlt))
  · unfold evalBinOp
    simp only [BinOp.isShift, IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decodeScalar_unsigned_ofNat ha, decodeScalar_unsigned_ofNat hb]
    unfold evalNatCmp; apply congrArg Except.ok; apply congrArg Val.bool
    cases h : decide (a ≥ b) with
    | true => exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))
    | false => exact decide_eq_false (fun hle => of_decide_eq_false h (Int.ofNat_le.mp hle))

/-! ## 2. Computational Single-Block Symbolic Executor (`runBlock`) -/

inductive DScalar where
  | var (id : Nat) (w : IntWidth)
  | lit (n : Nat) (w : IntWidth) (signed : Bool)
  | bin (op : BinOp) (l r : DScalar)

inductive DBool where
  | var (id : Nat)
  | lit (b : Bool)
  | cmp (op : BinOp) (l r : DScalar)

inductive DVal where
  | scalar (s : DScalar)
  | bool (b : DBool)
  | unit

inductive DSlot where
  | dead
  | uninit
  | val (v : DVal)

structure DEnv where
  natVar : Nat → Nat
  boolVar : Nat → Bool

def DScalar.width : DScalar → IntWidth
  | .var _ w => w
  | .lit _ w _ => w
  | .bin _ l _ => l.width

def DScalar.signed : DScalar → Bool
  | .var _ _ => false
  | .lit _ _ s => s
  | .bin _ _ _ => false

def DScalar.evalN (env : DEnv) : DScalar → Nat
  | .var id _ => env.natVar id
  | .lit n _ _ => n
  | .bin op l r =>
    match op with
    | .add => l.evalN env + r.evalN env
    | .sub => l.evalN env - r.evalN env
    | .mul => l.evalN env * r.evalN env
    | .div => l.evalN env / r.evalN env
    | .rem => l.evalN env % r.evalN env
    | .shl => Nat.shiftLeft (l.evalN env) (r.evalN env)
    | .shr => Nat.shiftRight (l.evalN env) (r.evalN env)
    | _ => 0

def DScalar.evalVal (env : DEnv) (s : DScalar) : Val :=
  .scalar ⟨s.width, s.signed, BitVec.ofNat 128 (s.evalN env)⟩

def DBool.evalB (env : DEnv) : DBool → Bool
  | .var id => env.boolVar id
  | .lit b => b
  | .cmp op l r => evalNatCmp op (l.evalN env) (r.evalN env)

def DVal.eval (env : DEnv) : DVal → Val
  | .scalar s => s.evalVal env
  | .bool b => .bool (b.evalB env)
  | .unit => .unit

def DSlot.eval (env : DEnv) : DSlot → LocalSlot
  | .dead => .dead
  | .uninit => .immediate none
  | .val v => .immediate (some (v.eval env))

def evalSlots (env : DEnv) (slots : List DSlot) : List LocalSlot :=
  slots.map (DSlot.eval env)

inductive DGuard where
  | addOk (l r : DScalar)
  | subOk (l r : DScalar)
  | mulOk (l r : DScalar)
  | nz (r : DScalar)
  | shrOk (w : IntWidth) (r : DScalar)
  | shlOk (w : IntWidth) (l r : DScalar)
  | assertEq (cond : DBool) (expected : Bool)

def DGuard.holds (env : DEnv) : DGuard → Prop
  | .addOk l r => l.evalN env + r.evalN env < intWidthModulus l.width
  | .subOk l r => r.evalN env ≤ l.evalN env
  | .mulOk l r => l.evalN env * r.evalN env < intWidthModulus l.width
  | .nz r => 0 < r.evalN env
  | .shrOk w r => r.evalN env < w.bitWidth
  | .shlOk w l r => r.evalN env < w.bitWidth ∧ Nat.shiftLeft (l.evalN env) (r.evalN env) < intWidthModulus w
  | .assertEq cond exp => cond.evalB env = exp

def AllGuards (env : DEnv) : List DGuard → Prop
  | [] => True
  | g :: gs => g.holds env ∧ AllGuards env gs

def DScalar.wf (env : DEnv) (s : DScalar) : Prop :=
  if s.signed then s.evalN env < intWidthHalfModulus s.width
  else s.evalN env < intWidthModulus s.width

def DVal.wf (env : DEnv) : DVal → Prop
  | .scalar s => s.wf env
  | .bool _ => True
  | .unit => True

def DSlot.wf (env : DEnv) : DSlot → Prop
  | .dead => True
  | .uninit => True
  | .val v => v.wf env

def SlotsWf (env : DEnv) (slots : List DSlot) : Prop :=
  ∀ i sl, Trusted.MirSemantics.getElem? slots i = some sl → sl.wf env

def liveUninitDSlot : MirTy → DSlot
  | .unit => .val .unit
  | _ => .uninit

def isSimpleTy : MirTy → Bool
  | .bool | .int _ _ | .unit | .never => true
  | _ => false

theorem liveUninitDSlot_eval (env : DEnv) (ty : MirTy) (h : isSimpleTy ty = true) :
    (liveUninitDSlot ty).eval env = liveUninitSlot ty := by
  cases ty <;> first | rfl | cases h

theorem getElem?_evalSlots (env : DEnv) (slots : List DSlot) (i : Nat) :
    Trusted.MirSemantics.getElem? (evalSlots env slots) i =
      (Trusted.MirSemantics.getElem? slots i).map (DSlot.eval env) := by
  induction slots generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

theorem setElem?_evalSlots (env : DEnv) (slots : List DSlot) (i : Nat) (sl : DSlot) :
    Trusted.MirSemantics.setElem? (evalSlots env slots) i (sl.eval env) =
      (Trusted.MirSemantics.setElem? slots i sl).map (evalSlots env) := by
  induction slots generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      dsimp only [evalSlots, List.map, Trusted.MirSemantics.setElem?]
      rw [show Trusted.MirSemantics.setElem? (List.map (DSlot.eval env) xs) i' (sl.eval env) =
        (Trusted.MirSemantics.setElem? xs i' sl).map (evalSlots env) from ih i']
      cases Trusted.MirSemantics.setElem? xs i' sl <;> rfl

theorem slotsWf_set {env : DEnv} {slots slots' : List DSlot} {i : Nat} {sl : DSlot}
    (hWf : SlotsWf env slots) (hSl : sl.wf env)
    (hSet : Trusted.MirSemantics.setElem? slots i sl = some slots') :
    SlotsWf env slots' := by
  induction slots generalizing slots' i with
  | nil => cases i <;> cases hSet
  | cons x xs ih =>
    cases i with
    | zero =>
      cases hSet
      intro j s hGet
      cases j with
      | zero => cases hGet; exact hSl
      | succ j' => exact hWf (j' + 1) s hGet
    | succ i' =>
      dsimp only [Trusted.MirSemantics.setElem?] at hSet
      cases hRest : Trusted.MirSemantics.setElem? xs i' sl with
      | none => rw [hRest] at hSet; cases hSet
      | some rest =>
        rw [hRest] at hSet; cases hSet
        intro j s hGet
        cases j with
        | zero => cases hGet; exact hWf 0 x rfl
        | succ j' => exact ih (fun k s' hk => hWf (k + 1) s' hk) hRest j' s hGet

def dEvalConst (ty : MirTy) (lit : ConstLit) : Option DVal :=
  match ty, lit with
  | .int w s, .scalar bits =>
    if s then
      if Nat.blt bits.toNat (intWidthHalfModulus w) then
        some (.scalar (.lit bits.toNat w true))
      else none
    else
      if Nat.blt bits.toNat (intWidthModulus w) then
        some (.scalar (.lit bits.toNat w false))
      else none
  | .bool, .scalar bits =>
    if Nat.beq bits.toNat 0 then some (.bool (.lit false))
    else if Nat.beq bits.toNat 1 then some (.bool (.lit true))
    else none
  | .unit, .zeroSized => some .unit
  | _, _ => none

theorem dEvalConst_sound (env : DEnv) {ty : MirTy} {lit : ConstLit} {v : DVal}
    (h : dEvalConst ty lit = some v) :
    evalConstLit ty lit = .ok (v.eval env) ∧ v.wf env := by
  cases ty with
  | int w s =>
    cases lit with
    | scalar bits =>
      dsimp only [dEvalConst] at h
      cases s with
      | true =>
        cases hLt : Nat.blt bits.toNat (intWidthHalfModulus w) with
        | false => rw [hLt] at h; cases h
        | true =>
          rw [hLt] at h; cases h
          have hHalf : bits.toNat < intWidthHalfModulus w := Nat.blt_eq.mp hLt
          have hMod : bits.toNat < intWidthModulus w := Nat.lt_trans hHalf (intWidthHalfModulus_lt_modulus w)
          have hTrunc : truncateBits w bits = bits := truncateBits_of_toNat_lt hMod
          have hBitsEq : BitVec.ofNat 128 bits.toNat = bits :=
            bitVec_eq_of_toNat_eq (bv_ofNat_toNat_lt hMod)
          refine ⟨?_, hHalf⟩
          unfold evalConstLit
          simp [hTrunc, DVal.eval, DScalar.evalVal, DScalar.width, DScalar.signed, DScalar.evalN, hBitsEq]
      | false =>
        cases hLt : Nat.blt bits.toNat (intWidthModulus w) with
        | false => rw [hLt] at h; cases h
        | true =>
          rw [hLt] at h; cases h
          have hMod : bits.toNat < intWidthModulus w := Nat.blt_eq.mp hLt
          have hTrunc : truncateBits w bits = bits := truncateBits_of_toNat_lt hMod
          have hBitsEq : BitVec.ofNat 128 bits.toNat = bits :=
            bitVec_eq_of_toNat_eq (bv_ofNat_toNat_lt hMod)
          refine ⟨?_, hMod⟩
          unfold evalConstLit
          simp [hTrunc, DVal.eval, DScalar.evalVal, DScalar.width, DScalar.signed, DScalar.evalN, hBitsEq]
    | _ => dsimp only [dEvalConst] at h; cases h
  | bool =>
    cases lit with
    | scalar bits =>
      dsimp only [dEvalConst] at h
      cases h0 : Nat.beq bits.toNat 0 with
      | true =>
        rw [h0] at h; cases h
        have hb0 : bits.toNat = 0 := Nat.eq_of_beq_eq_true h0
        refine ⟨?_, trivial⟩
        unfold evalConstLit
        have hTr : truncateBits .i8 bits = bits := truncateBits_of_toNat_lt (by rw [hb0]; decide)
        simp [hTr, hb0, DVal.eval, DBool.evalB]
      | false =>
        rw [h0] at h
        cases h1 : Nat.beq bits.toNat 1 with
        | false => rw [h1] at h; cases h
        | true =>
          rw [h1] at h; cases h
          have hb1 : bits.toNat = 1 := Nat.eq_of_beq_eq_true h1
          refine ⟨?_, trivial⟩
          unfold evalConstLit
          have hTr : truncateBits .i8 bits = bits := truncateBits_of_toNat_lt (by rw [hb1]; decide)
          simp [hTr, hb1, DVal.eval, DBool.evalB]
    | _ => dsimp only [dEvalConst] at h; cases h
  | unit =>
    cases lit with
    | zeroSized => dsimp only [dEvalConst] at h; cases h; exact ⟨rfl, trivial⟩
    | _ => dsimp only [dEvalConst] at h; cases h
  | _ => dsimp only [dEvalConst] at h; cases h

def dEvalOperand (bodyLocals : List MirTy) (slots : List DSlot) :
    Operand → Option (MirTy × DVal × List DSlot)
  | .copy place =>
    if !place.projection.isEmpty then none
    else match Trusted.MirSemantics.getElem? bodyLocals place.localId,
               Trusted.MirSemantics.getElem? slots place.localId with
    | some ty, some (.val v) => some (ty, v, slots)
    | _, _ => none
  | .move place =>
    if !place.projection.isEmpty then none
    else match Trusted.MirSemantics.getElem? bodyLocals place.localId,
               Trusted.MirSemantics.getElem? slots place.localId with
    | some ty, some (.val v) =>
      if isSimpleTy ty then
        match Trusted.MirSemantics.setElem? slots place.localId (liveUninitDSlot ty) with
        | some slots' => some (ty, v, slots')
        | none => none
      else none
    | _, _ => none
  | .constant c =>
    match dEvalConst c.ty c.lit with
    | some v => some (c.ty, v, slots)
    | none => none

theorem dEvalOperand_sound (env : DEnv) (bodyLocals : List MirTy) (slots : List DSlot)
    (tyOk : MirTy → Bool) (opnd : Operand)
    {ty : MirTy} {v : DVal} {slots' : List DSlot}
    (hWf : SlotsWf env slots)
    (h : dEvalOperand bodyLocals slots opnd = some (ty, v, slots')) :
    evalOperandToSlot bodyLocals (evalSlots env slots) entryMemory tyOk opnd =
      .ok (ty, some (v.eval env), evalSlots env slots', entryMemory) ∧
    v.wf env ∧ SlotsWf env slots' := by
  cases opnd with
  | copy place =>
    dsimp only [dEvalOperand] at h
    cases hProj : place.projection.isEmpty with
    | false => rw [hProj] at h; cases h
    | true =>
      rw [hProj] at h
      cases hTy : Trusted.MirSemantics.getElem? bodyLocals place.localId with
      | none => rw [hTy] at h; cases h
      | some t =>
        rw [hTy] at h
        cases hSl : Trusted.MirSemantics.getElem? slots place.localId with
        | none => rw [hSl] at h; cases h
        | some sl =>
          rw [hSl] at h
          cases sl with
          | dead | uninit => cases h
          | val dv =>
            cases h
            refine ⟨?_, hWf place.localId (.val v) hSl, hWf⟩
            dsimp only [evalOperandToSlot]
            rw [hTy, getElem?_evalSlots, hSl]
            simp [DSlot.eval, hProj]
  | move place =>
    dsimp only [dEvalOperand] at h
    cases hProj : place.projection.isEmpty with
    | false => rw [hProj] at h; cases h
    | true =>
      rw [hProj] at h
      cases hTy : Trusted.MirSemantics.getElem? bodyLocals place.localId with
      | none => rw [hTy] at h; cases h
      | some t =>
        rw [hTy] at h
        cases hSl : Trusted.MirSemantics.getElem? slots place.localId with
        | none => rw [hSl] at h; cases h
        | some sl =>
          rw [hSl] at h
          cases sl with
          | dead | uninit => cases h
          | val dv =>
            dsimp only at h
            cases hSimp : isSimpleTy t with
            | false => rw [hSimp] at h; cases h
            | true =>
              rw [hSimp] at h
              cases hSet : Trusted.MirSemantics.setElem? slots place.localId (liveUninitDSlot t) with
              | none => rw [hSet] at h; cases h
              | some ss =>
                rw [hSet] at h; cases h
                have hLiveWf : (liveUninitDSlot ty).wf env := by cases ty <;> trivial
                refine ⟨?_, hWf place.localId (.val v) hSl, slotsWf_set hWf hLiveWf hSet⟩
                dsimp only [evalOperandToSlot]
                rw [hTy, getElem?_evalSlots, hSl]
                simp only [Option.map_some, DSlot.eval, hProj, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [← liveUninitDSlot_eval env ty hSimp, setElem?_evalSlots, hSet]
                rfl
  | constant c =>
    dsimp only [dEvalOperand] at h
    cases hC : dEvalConst c.ty c.lit with
    | none => rw [hC] at h; cases h
    | some dv =>
      rw [hC] at h; cases h
      have ⟨hEv, hVwf⟩ := dEvalConst_sound env hC
      refine ⟨?_, hVwf, hWf⟩
      dsimp only [evalOperandToSlot]
      rw [hEv]

def dEvalPrim (bodyLocals : List MirTy) (slots : List DSlot) (opnd : Operand) :
    Option (DVal × List DSlot) :=
  match dEvalOperand bodyLocals slots opnd with
  | some (ty, v, slots') =>
    if isPrimitiveReadableTy ty then some (v, slots') else none
  | none => none

theorem dEvalPrim_sound (env : DEnv) (bodyLocals : List MirTy) (slots : List DSlot)
    (opnd : Operand) {v : DVal} {slots' : List DSlot}
    (hWf : SlotsWf env slots)
    (h : dEvalPrim bodyLocals slots opnd = some (v, slots')) :
    evalPrimitiveOperand bodyLocals (evalSlots env slots) entryMemory opnd =
      .ok (v.eval env, evalSlots env slots', entryMemory) ∧
    v.wf env ∧ SlotsWf env slots' := by
  dsimp only [dEvalPrim] at h
  cases hOp : dEvalOperand bodyLocals slots opnd with
  | none => rw [hOp] at h; cases h
  | some r =>
    rcases r with ⟨ty, dv, ss⟩
    rw [hOp] at h; dsimp only at h
    cases hPr : isPrimitiveReadableTy ty with
    | false => rw [hPr] at h; cases h
    | true =>
      rw [hPr] at h; cases h
      have ⟨hEv, hVwf, hSwf⟩ := dEvalOperand_sound env bodyLocals slots isPrimitiveReadableTy opnd hWf hOp
      refine ⟨?_, hVwf, hSwf⟩
      dsimp only [evalPrimitiveOperand]
      rw [hEv]; simp [hPr]

def dEvalBinOp (op : BinOp) (l r : DVal) : Option (DVal × List DGuard) :=
  match l, r with
  | .scalar sl, .scalar sr =>
    if sl.signed then none
    else match op with
    | .add =>
      if !sr.signed && IntWidth.beq sl.width sr.width then
        some (.scalar (.bin .add sl sr), [.addOk sl sr])
      else none
    | .sub =>
      if !sr.signed && IntWidth.beq sl.width sr.width then
        some (.scalar (.bin .sub sl sr), [.subOk sl sr])
      else none
    | .mul =>
      if !sr.signed && IntWidth.beq sl.width sr.width then
        some (.scalar (.bin .mul sl sr), [.mulOk sl sr])
      else none
    | .div =>
      if !sr.signed && IntWidth.beq sl.width sr.width then
        some (.scalar (.bin .div sl sr), [.nz sr])
      else none
    | .rem =>
      if !sr.signed && IntWidth.beq sl.width sr.width then
        some (.scalar (.bin .rem sl sr), [.nz sr])
      else none
    | .shr =>
      some (.scalar (.bin .shr sl sr), [.shrOk sl.width sr])
    | .shl =>
      some (.scalar (.bin .shl sl sr), [.shlOk sl.width sl sr])
    | .eq | .ne | .lt | .le | .gt | .ge =>
      if !sr.signed && IntWidth.beq sl.width sr.width then
        some (.bool (.cmp op sl sr), [])
      else none
    | _ => none
  | _, _ => none

theorem dEvalBinOp_sound (env : DEnv) {op : BinOp} {l r res : DVal} {gs : List DGuard}
    (hl : l.wf env) (hr : r.wf env) (hG : AllGuards env gs)
    (h : dEvalBinOp op l r = some (res, gs)) :
    evalBinOp op (l.eval env) (r.eval env) = .ok (res.eval env) ∧ res.wf env := by
  cases l with
  | bool _ | unit => dsimp only [dEvalBinOp] at h; cases h
  | scalar sl =>
    cases r with
    | bool _ | unit => dsimp only [dEvalBinOp] at h; cases h
    | scalar sr =>
      dsimp only [dEvalBinOp] at h
      cases hSgn : sl.signed with
      | true => rw [hSgn] at h; cases h
      | false =>
        rw [hSgn] at h
        have hl' : sl.evalN env < intWidthModulus sl.width := by
          dsimp only [DVal.wf, DScalar.wf] at hl; rw [hSgn] at hl; exact hl
        have hValL : DVal.eval env (.scalar sl) =
            .scalar ⟨sl.width, false, BitVec.ofNat 128 (sl.evalN env)⟩ := by
          simp [DVal.eval, DScalar.evalVal, hSgn]
        cases op with
        | add =>
          cases hCond : (!sr.signed && IntWidth.beq sl.width sr.width) with
          | false => rw [hCond] at h; cases h
          | true =>
            rw [hCond] at h; cases h
            have ⟨hSrSgn, hW⟩ := Bool.and_eq_true _ _ |>.mp hCond
            have hSrF : sr.signed = false := Bool.not_eq_true' _ |>.mp hSrSgn
            have hWeq : sl.width = sr.width := IntWidth.beq_iff.mp hW
            have hOk : sl.evalN env + sr.evalN env < intWidthModulus sl.width := hG.1
            have hValR : DVal.eval env (.scalar sr) =
                .scalar ⟨sl.width, false, BitVec.ofNat 128 (sr.evalN env)⟩ := by
              simp [DVal.eval, DScalar.evalVal, hSrF, ← hWeq]
            rw [hValL, hValR, evalBinOp_unsigned_add hOk]
            exact ⟨rfl, hOk⟩
        | sub =>
          cases hCond : (!sr.signed && IntWidth.beq sl.width sr.width) with
          | false => rw [hCond] at h; cases h
          | true =>
            rw [hCond] at h; cases h
            have ⟨hSrSgn, hW⟩ := Bool.and_eq_true _ _ |>.mp hCond
            have hSrF : sr.signed = false := Bool.not_eq_true' _ |>.mp hSrSgn
            have hWeq : sl.width = sr.width := IntWidth.beq_iff.mp hW
            have hOk : sr.evalN env ≤ sl.evalN env := hG.1
            have hValR : DVal.eval env (.scalar sr) =
                .scalar ⟨sl.width, false, BitVec.ofNat 128 (sr.evalN env)⟩ := by
              simp [DVal.eval, DScalar.evalVal, hSrF, ← hWeq]
            rw [hValL, hValR, evalBinOp_unsigned_sub hl' hOk]
            refine ⟨rfl, ?_⟩
            dsimp only [DVal.wf, DScalar.wf, DScalar.signed, DScalar.width, DScalar.evalN]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl'
        | mul =>
          cases hCond : (!sr.signed && IntWidth.beq sl.width sr.width) with
          | false => rw [hCond] at h; cases h
          | true =>
            rw [hCond] at h; cases h
            have ⟨hSrSgn, hW⟩ := Bool.and_eq_true _ _ |>.mp hCond
            have hSrF : sr.signed = false := Bool.not_eq_true' _ |>.mp hSrSgn
            have hWeq : sl.width = sr.width := IntWidth.beq_iff.mp hW
            have hr' : sr.evalN env < intWidthModulus sl.width := by
              dsimp only [DVal.wf, DScalar.wf] at hr; rw [hSrF, ← hWeq] at hr; exact hr
            have hOk : sl.evalN env * sr.evalN env < intWidthModulus sl.width := hG.1
            have hValR : DVal.eval env (.scalar sr) =
                .scalar ⟨sl.width, false, BitVec.ofNat 128 (sr.evalN env)⟩ := by
              simp [DVal.eval, DScalar.evalVal, hSrF, ← hWeq]
            rw [hValL, hValR, evalBinOp_unsigned_mul hl' hr' hOk]
            exact ⟨rfl, hOk⟩
        | div =>
          cases hCond : (!sr.signed && IntWidth.beq sl.width sr.width) with
          | false => rw [hCond] at h; cases h
          | true =>
            rw [hCond] at h; cases h
            have ⟨hSrSgn, hW⟩ := Bool.and_eq_true _ _ |>.mp hCond
            have hSrF : sr.signed = false := Bool.not_eq_true' _ |>.mp hSrSgn
            have hWeq : sl.width = sr.width := IntWidth.beq_iff.mp hW
            have hr' : sr.evalN env < intWidthModulus sl.width := by
              dsimp only [DVal.wf, DScalar.wf] at hr; rw [hSrF, ← hWeq] at hr; exact hr
            have hNz : 0 < sr.evalN env := hG.1
            have hValR : DVal.eval env (.scalar sr) =
                .scalar ⟨sl.width, false, BitVec.ofNat 128 (sr.evalN env)⟩ := by
              simp [DVal.eval, DScalar.evalVal, hSrF, ← hWeq]
            rw [hValL, hValR, evalBinOp_unsigned_div hl' hr' hNz]
            exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hl'⟩
        | rem =>
          cases hCond : (!sr.signed && IntWidth.beq sl.width sr.width) with
          | false => rw [hCond] at h; cases h
          | true =>
            rw [hCond] at h; cases h
            have ⟨hSrSgn, hW⟩ := Bool.and_eq_true _ _ |>.mp hCond
            have hSrF : sr.signed = false := Bool.not_eq_true' _ |>.mp hSrSgn
            have hWeq : sl.width = sr.width := IntWidth.beq_iff.mp hW
            have hr' : sr.evalN env < intWidthModulus sl.width := by
              dsimp only [DVal.wf, DScalar.wf] at hr; rw [hSrF, ← hWeq] at hr; exact hr
            have hNz : 0 < sr.evalN env := hG.1
            have hValR : DVal.eval env (.scalar sr) =
                .scalar ⟨sl.width, false, BitVec.ofNat 128 (sr.evalN env)⟩ := by
              simp [DVal.eval, DScalar.evalVal, hSrF, ← hWeq]
            rw [hValL, hValR, evalBinOp_unsigned_rem hl' hr' hNz]
            exact ⟨rfl, Nat.lt_trans (Nat.mod_lt _ hNz) hr'⟩
        | shr =>
          cases h
          have hk : sr.evalN env < sl.width.bitWidth := hG.1
          rw [hValL]
          dsimp only [DVal.eval, DScalar.evalVal]
          rw [evalBinOp_unsigned_shr hl' hr hk]
          refine ⟨rfl, ?_⟩
          dsimp only [DVal.wf, DScalar.wf, DScalar.signed, DScalar.width, DScalar.evalN]
          exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hl'
        | shl =>
          cases h
          have ⟨hk, hResLt⟩ := hG.1
          rw [hValL]
          dsimp only [DVal.eval, DScalar.evalVal]
          rw [evalBinOp_unsigned_shl hl' hr hk hResLt]
          exact ⟨rfl, hResLt⟩
        | eq | ne | lt | le | gt | ge =>
          cases hCond : (!sr.signed && IntWidth.beq sl.width sr.width) with
          | false => rw [hCond] at h; cases h
          | true =>
            rw [hCond] at h; cases h
            have ⟨hSrSgn, hW⟩ := Bool.and_eq_true _ _ |>.mp hCond
            have hSrF : sr.signed = false := Bool.not_eq_true' _ |>.mp hSrSgn
            have hWeq : sl.width = sr.width := IntWidth.beq_iff.mp hW
            have hr' : sr.evalN env < intWidthModulus sl.width := by
              dsimp only [DVal.wf, DScalar.wf] at hr; rw [hSrF, ← hWeq] at hr; exact hr
            have hValR : DVal.eval env (.scalar sr) =
                .scalar ⟨sl.width, false, BitVec.ofNat 128 (sr.evalN env)⟩ := by
              simp [DVal.eval, DScalar.evalVal, hSrF, ← hWeq]
            rw [hValL, hValR, evalBinOp_unsigned_cmp hl' hr' (by simp)]
            exact ⟨rfl, trivial⟩
        | _ => dsimp only at h; cases h

def dValMatchesTy (v : DVal) (ty : MirTy) : Bool :=
  match v, ty with
  | .scalar s, .int w sgn => IntWidth.beq s.width w && (s.signed == sgn)
  | .bool _, .bool => true
  | .unit, .unit => true
  | _, _ => false

theorem checkVal_of_dValMatchesTy (env : DEnv) {v : DVal} {ty : MirTy}
    (hWf : v.wf env) (hM : dValMatchesTy v ty = true) :
    checkVal (v.eval env) ty = true := by
  cases v <;> cases ty <;> try (dsimp only [dValMatchesTy] at hM; cases hM)
  case scalar.int s w sgn =>
    dsimp only [dValMatchesTy] at hM
    have ⟨hW, hS⟩ := Bool.and_eq_true _ _ |>.mp hM
    have hWeq : s.width = w := IntWidth.beq_iff.mp hW
    have hSeq : s.signed = sgn := beq_iff_eq.mp hS
    have hLt : s.evalN env < intWidthModulus w := by
      dsimp only [DVal.wf, DScalar.wf] at hWf
      rw [hWeq] at hWf
      cases hSgn : s.signed with
      | true => rw [hSgn] at hWf; exact Nat.lt_trans hWf (intWidthHalfModulus_lt_modulus w)
      | false => rw [hSgn] at hWf; exact hWf
    dsimp only [DVal.eval, DScalar.evalVal]
    rw [hWeq, hSeq]
    exact checkVal_scalar_lt hLt
  case bool.bool => rfl
  case unit.unit => rfl

def dEvalStmt (bodyLocals : List MirTy) (slots : List DSlot) :
    StatementKind → Option (List DSlot × List DGuard)
  | .nop => some (slots, [])
  | .storageLive id =>
    match Trusted.MirSemantics.getElem? bodyLocals id,
          Trusted.MirSemantics.getElem? slots id with
    | some ty, some _ =>
      if isSimpleTy ty then
        match Trusted.MirSemantics.setElem? slots id (liveUninitDSlot ty) with
        | some slots' => some (slots', [])
        | none => none
      else none
    | _, _ => none
  | .storageDead id =>
    if Nat.beq id 0 then none
    else match Trusted.MirSemantics.getElem? slots id with
    | some _ =>
      match Trusted.MirSemantics.setElem? slots id .dead with
      | some slots' => some (slots', [])
      | none => none
    | none => none
  | .assign dst rval =>
    if !dst.projection.isEmpty then none
    else match Trusted.MirSemantics.getElem? bodyLocals dst.localId with
    | none => none
    | some dstTy =>
      let rRes : Option (DVal × List DSlot × List DGuard) :=
        match rval with
        | .use opnd =>
          match dEvalOperand bodyLocals slots opnd with
          | some (srcTy, v, ss) =>
            if MirTy.beq srcTy dstTy then some (v, ss, []) else none
          | none => none
        | .binaryOp op lhs rhs =>
          match dEvalPrim bodyLocals slots lhs with
          | none => none
          | some (lv, ss1) =>
            match dEvalPrim bodyLocals ss1 rhs with
            | none => none
            | some (rv, ss2) =>
              match dEvalBinOp op lv rv with
              | some (res, gs) => some (res, ss2, gs)
              | none => none
        | _ => none
      match rRes with
      | none => none
      | some (v, ss, gs) =>
        if !dValMatchesTy v dstTy then none
        else match Trusted.MirSemantics.getElem? ss dst.localId with
        | some .uninit | some (.val _) =>
          match Trusted.MirSemantics.setElem? ss dst.localId (.val v) with
          | some ss' => some (ss', gs)
          | none => none
        | _ => none
  | _ => none

theorem dEvalStmt_sound (env : DEnv) (body : Body) (bbIdx stmtIdx : Nat)
    (slots slots' : List DSlot) (stmt : StatementKind) (gs : List DGuard)
    (hWf : SlotsWf env slots) (hG : AllGuards env gs)
    (hBB : ∃ bb, Trusted.MirSemantics.getElem? body.basicBlocks bbIdx = some bb ∧
      Trusted.MirSemantics.getElem? bb.statements stmtIdx = some stmt)
    (h : dEvalStmt body.locals slots stmt = some (slots', gs)) :
    evalStep (bodyProg body) 0 (mkState bbIdx stmtIdx (evalSlots env slots)) =
      .step (mkState bbIdx (stmtIdx + 1) (evalSlots env slots')) ∧
    SlotsWf env slots' := by
  rcases hBB with ⟨bb, hGetBB, hGetStmt⟩
  have hStepEq : evalStep (bodyProg body) 0 (mkState bbIdx stmtIdx (evalSlots env slots)) =
      evalStatement body
        ⟨0, bbIdx, stmtIdx, evalSlots env slots, none, none, none⟩
        entryMemory ⟨[]⟩ stmt := by
    unfold evalStep bodyProg activeFrameBody mkState
    simp [Trusted.MirSemantics.getElem?, hGetBB, hGetStmt, attachCallers]
  rw [hStepEq]
  cases stmt with
  | nop =>
    dsimp only [dEvalStmt] at h; cases h
    exact ⟨rfl, hWf⟩
  | storageLive id =>
    dsimp only [dEvalStmt] at h
    cases hTy : Trusted.MirSemantics.getElem? body.locals id with
    | none => rw [hTy] at h; cases h
    | some ty =>
      rw [hTy] at h
      cases hOld : Trusted.MirSemantics.getElem? slots id with
      | none => rw [hOld] at h; cases h
      | some old =>
        rw [hOld] at h; dsimp only at h
        cases hSimp : isSimpleTy ty with
        | false => rw [hSimp] at h; cases h
        | true =>
          rw [hSimp] at h
          cases hSet : Trusted.MirSemantics.setElem? slots id (liveUninitDSlot ty) with
          | none => rw [hSet] at h; cases h
          | some ss =>
            rw [hSet] at h; cases h
            have hLiveWf : (liveUninitDSlot ty).wf env := by cases ty <;> trivial
            refine ⟨?_, slotsWf_set hWf hLiveWf hSet⟩
            dsimp only [evalStatement]
            rw [hTy, getElem?_evalSlots, hOld]
            simp only [Option.map_some, ← liveUninitDSlot_eval env ty hSimp, setElem?_evalSlots, hSet]
            have hDealloc : deallocateLocal entryMemory (old.eval env) = .ok entryMemory := by
              cases old <;> rfl
            rw [hDealloc]; rfl
  | storageDead id =>
    dsimp only [dEvalStmt] at h
    cases hZ : Nat.beq id 0 with
    | true => rw [hZ] at h; cases h
    | false =>
      rw [hZ] at h
      cases hOld : Trusted.MirSemantics.getElem? slots id with
      | none => rw [hOld] at h; cases h
      | some old =>
        rw [hOld] at h
        cases hSet : Trusted.MirSemantics.setElem? slots id .dead with
        | none => rw [hSet] at h; cases h
        | some ss =>
          rw [hSet] at h; cases h
          refine ⟨?_, slotsWf_set hWf (show DSlot.wf env .dead from trivial) hSet⟩
          dsimp only [evalStatement]
          rw [hZ, getElem?_evalSlots, hOld]
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
          have hDeadEval : DSlot.eval env .dead = .dead := rfl
          rw [← hDeadEval, setElem?_evalSlots, hSet]
          have hDealloc : deallocateLocal entryMemory (old.eval env) = .ok entryMemory := by
            cases old <;> rfl
          rw [hDealloc]; rfl
  | assign dst rval =>
    dsimp only [dEvalStmt] at h
    cases hProj : dst.projection.isEmpty with
    | false => rw [hProj] at h; cases h
    | true =>
      rw [hProj] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hTy : Trusted.MirSemantics.getElem? body.locals dst.localId with
      | none => rw [hTy] at h; cases h
      | some dstTy =>
        rw [hTy] at h; dsimp only at h
        suffices ∀ (v : DVal) (ss : List DSlot),
            evalRvalue body.locals (evalSlots env slots) entryMemory dstTy rval =
              .ok (v.eval env, evalSlots env ss, entryMemory) →
            v.wf env → SlotsWf env ss →
            (if !dValMatchesTy v dstTy then none
             else match Trusted.MirSemantics.getElem? ss dst.localId with
             | some .uninit | some (.val _) =>
               match Trusted.MirSemantics.setElem? ss dst.localId (.val v) with
               | some ss' => some (ss', gs)
               | none => none
             | _ => none) = some (slots', gs) →
            evalStatement body ⟨0, bbIdx, stmtIdx, evalSlots env slots, none, none, none⟩
              entryMemory ⟨[]⟩ (.assign dst rval) =
              .step (mkState bbIdx (stmtIdx + 1) (evalSlots env slots')) ∧
            SlotsWf env slots' by
          cases rval with
          | use opnd =>
            dsimp only at h
            cases hOp : dEvalOperand body.locals slots opnd with
            | none => rw [hOp] at h; cases h
            | some r =>
              rcases r with ⟨srcTy, v, ss⟩
              rw [hOp] at h; dsimp only at h
              cases hBeq : MirTy.beq srcTy dstTy with
              | false => rw [hBeq] at h; cases h
              | true =>
                rw [hBeq] at h; simp only [↓reduceIte] at h
                have ⟨hEv, hVwf, hSwf⟩ := dEvalOperand_sound env body.locals slots
                  (fun t => MirTy.beq t dstTy) opnd hWf hOp
                have hRval : evalRvalue body.locals (evalSlots env slots) entryMemory dstTy (.use opnd) =
                    .ok (v.eval env, evalSlots env ss, entryMemory) := by
                  dsimp only [evalRvalue]; rw [hEv]; simp [hBeq]
                have hGsNil : gs = [] := by
                  cases hM : dValMatchesTy v dstTy with
                  | false => rw [hM] at h; cases h
                  | true =>
                    rw [hM] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hG1 : Trusted.MirSemantics.getElem? ss dst.localId <;> rw [hG1] at h <;> try cases h
                    case some s1 =>
                      cases s1 <;> try cases h
                      case uninit | val =>
                        cases hS : Trusted.MirSemantics.setElem? ss dst.localId (.val v) with
                        | none => rw [hS] at h; cases h
                        | some ss' => rw [hS] at h; cases h; rfl
                subst hGsNil
                exact this v ss hRval hVwf hSwf h
          | binaryOp op lhs rhs =>
            dsimp only at h
            cases hL : dEvalPrim body.locals slots lhs with
            | none => rw [hL] at h; cases h
            | some r1 =>
              rcases r1 with ⟨lv, ss1⟩
              rw [hL] at h; dsimp only at h
              cases hR : dEvalPrim body.locals ss1 rhs with
              | none => rw [hR] at h; cases h
              | some r2 =>
                rcases r2 with ⟨rv, ss2⟩
                rw [hR] at h; dsimp only at h
                cases hB : dEvalBinOp op lv rv with
                | none => rw [hB] at h; cases h
                | some r3 =>
                  rcases r3 with ⟨res, gs'⟩
                  rw [hB] at h; dsimp only at h
                  have hGsEq : gs' = gs := by
                    cases hM : dValMatchesTy res dstTy with
                    | false => rw [hM] at h; cases h
                    | true =>
                      rw [hM] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases hG1 : Trusted.MirSemantics.getElem? ss2 dst.localId <;> rw [hG1] at h <;> try cases h
                      case some s1 =>
                        cases s1 <;> try cases h
                        case uninit | val =>
                          cases hS : Trusted.MirSemantics.setElem? ss2 dst.localId (.val res) with
                          | none => rw [hS] at h; cases h
                          | some ss' => rw [hS] at h; cases h; rfl
                  subst hGsEq
                  have ⟨hEvL, hLwf, hSwf1⟩ := dEvalPrim_sound env body.locals slots lhs hWf hL
                  have ⟨hEvR, hRwf, hSwf2⟩ := dEvalPrim_sound env body.locals ss1 rhs hSwf1 hR
                  have ⟨hEvB, hResWf⟩ := dEvalBinOp_sound env hLwf hRwf hG hB
                  have hRval : evalRvalue body.locals (evalSlots env slots) entryMemory dstTy
                      (.binaryOp op lhs rhs) = .ok (res.eval env, evalSlots env ss2, entryMemory) := by
                    dsimp only [evalRvalue]; rw [hEvL]; dsimp only; rw [hEvR]; dsimp only; rw [hEvB]
                  exact this res ss2 hRval hResWf hSwf2 h
          | _ => dsimp only at h; cases h
        intro v ss hRval hVwf hSwf hW
        cases hM : dValMatchesTy v dstTy with
        | false => rw [hM] at hW; cases hW
        | true =>
          rw [hM] at hW; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hW
          have hChk : checkVal (v.eval env) dstTy = true := checkVal_of_dValMatchesTy env hVwf hM
          cases hGet : Trusted.MirSemantics.getElem? ss dst.localId with
          | none => rw [hGet] at hW; cases hW
          | some old =>
            rw [hGet] at hW
            cases old with
            | dead => cases hW
            | uninit | val =>
              cases hSet : Trusted.MirSemantics.setElem? ss dst.localId (.val v) with
              | none => rw [hSet] at hW; cases hW
              | some ss' =>
                rw [hSet] at hW; cases hW
                refine ⟨?_, slotsWf_set hSwf (show DSlot.wf env (.val v) from hVwf) hSet⟩
                dsimp only [evalStatement]
                rw [hProj]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hTy]; dsimp only; rw [hRval]; dsimp only
                unfold writePlace
                rw [hChk, getElem?_evalSlots, hGet]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, DSlot.eval]
                have hValEval : DSlot.eval env (.val v) = .immediate (some (v.eval env)) := rfl
                rw [← hValEval, setElem?_evalSlots, hSet]
                rfl
  | _ => dsimp only [dEvalStmt] at h; cases h

theorem allGuards_append {env : DEnv} {g1 g2 : List DGuard} :
    AllGuards env (g1 ++ g2) ↔ AllGuards env g1 ∧ AllGuards env g2 := by
  induction g1 with
  | nil => simp [AllGuards]
  | cons x xs ih =>
    simp [AllGuards, ih, and_assoc]

inductive BlockOut where
  | goto (target : Nat) (slots : List DSlot) (guards : List DGuard)
  | branch (cond : DBool) (thenBb elseBb : Nat) (slots : List DSlot) (guards : List DGuard)
  | ret (val : DVal) (guards : List DGuard)

def runStmts (bodyLocals : List MirTy) (stmts : List StatementKind)
    (slots : List DSlot) (gs : List DGuard) : Option (List DSlot × List DGuard) :=
  match stmts with
  | [] => some (slots, gs)
  | stmt :: rest =>
    match dEvalStmt bodyLocals slots stmt with
    | none => none
    | some (slots', gs1) => runStmts bodyLocals rest slots' (gs ++ gs1)

def runBlock (body : Body) (bbIdx : Nat) (slots : List DSlot) : Option BlockOut :=
  match Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | none => none
  | some bb =>
    if bb.cleanup then none
    else match runStmts body.locals bb.statements slots [] with
    | none => none
    | some (slots1, gs) =>
      match bb.terminator with
      | .goto target => some (.goto target slots1 gs)
      | .assert cond expected _ target _ =>
        match dEvalPrim body.locals slots1 cond with
        | some (.bool b, slots2) =>
          some (.goto target slots2 (gs ++ [.assertEq b expected]))
        | _ => none
      | .switchInt discr targets =>
        match dEvalPrim body.locals slots1 discr with
        | some (.bool b, slots2) =>
          match targets.branches with
          | [(bits, elseBb)] =>
            if Nat.beq bits.toNat 0 then
              some (.branch b targets.otherwise elseBb slots2 gs)
            else none
          | _ => none
        | _ => none
      | .return_ =>
        match Trusted.MirSemantics.getElem? slots1 0 with
        | some (.val v) => some (.ret v gs)
        | _ => none
      | _ => none

theorem runStmts_sound (env : DEnv) (body : Body) (bbIdx : Nat) (bb : BasicBlock)
    (hGetBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx = some bb) :
    ∀ (stmts : List StatementKind) (k : Nat) (slots slots' : List DSlot) (gs acc : List DGuard)
      (ret : Val),
      bb.statements.drop k = stmts →
      SlotsWf env slots →
      AllGuards env gs →
      runStmts body.locals stmts slots acc = some (slots', gs) →
      (SlotsWf env slots' →
        Executes body (mkState bbIdx (k + stmts.length) (evalSlots env slots')) ret) →
      Executes body (mkState bbIdx k (evalSlots env slots)) ret := by
  intro stmts
  induction stmts with
  | nil =>
    intro k slots slots' gs acc ret _ hWf _ hRun hCont
    dsimp only [runStmts] at hRun
    cases hRun
    simpa using hCont hWf
  | cons stmt rest ih =>
    intro k slots slots' gs acc ret hDrop hWf hG hRun hCont
    dsimp only [runStmts] at hRun
    cases hSt : dEvalStmt body.locals slots stmt with
    | none => rw [hSt] at hRun; cases hRun
    | some r =>
      rcases r with ⟨slots1, gs1⟩
      rw [hSt] at hRun
      have hGetStmt : Trusted.MirSemantics.getElem? bb.statements k = some stmt := by
        have hDropHead : ∀ (xs : List StatementKind) (n : Nat),
            xs.drop n = stmt :: rest → Trusted.MirSemantics.getElem? xs n = some stmt := by
          intro xs n hd
          induction xs generalizing n with
          | nil => cases n <;> cases hd
          | cons x xs' ihx =>
            cases n with
            | zero => cases hd; rfl
            | succ n' => exact ihx n' hd
        exact hDropHead bb.statements k hDrop
      have hDropNext : bb.statements.drop (k + 1) = rest := by
        have hDropStep : ∀ (xs : List StatementKind) (n : Nat),
            xs.drop n = stmt :: rest → xs.drop (n + 1) = rest := by
          intro xs n hd
          induction xs generalizing n with
          | nil => cases n <;> cases hd
          | cons x xs' ihx =>
            cases n with
            | zero => cases hd; rfl
            | succ n' => exact ihx n' hd
        exact hDropStep bb.statements k hDrop
      have hSubG : ∀ (l : List StatementKind) (sl sl' : List DSlot) (a g : List DGuard),
          runStmts body.locals l sl a = some (sl', g) → AllGuards env g → AllGuards env a := by
        intro l
        induction l with
        | nil => intro _ _ a g hr hg; dsimp only [runStmts] at hr; cases hr; exact hg
        | cons s rs ihl =>
          intro sl sl' a g hr hg
          dsimp only [runStmts] at hr
          cases hs : dEvalStmt body.locals sl s with
          | none => rw [hs] at hr; cases hr
          | some r' =>
            rw [hs] at hr
            exact (allGuards_append.mp (ihl _ _ _ _ hr hg)).1
      have hAccGs1 : AllGuards env (acc ++ gs1) := hSubG rest slots1 slots' (acc ++ gs1) gs hRun hG
      have hGs1 : AllGuards env gs1 := (allGuards_append.mp hAccGs1).2
      have ⟨hStep, hWf1⟩ := dEvalStmt_sound env body bbIdx k slots slots1 stmt gs1 hWf hGs1
        ⟨bb, hGetBB, hGetStmt⟩ hSt
      refine Executes.next hStep ?_
      have hLen : k + 1 + rest.length = k + (stmt :: rest).length := by simp; omega
      exact ih (k + 1) slots1 slots' gs (acc ++ gs1) ret hDropNext hWf1 hG hRun (fun hw => by
        rw [hLen]; exact hCont hw)

theorem evalStep_at_term (body : Body) (bbIdx : Nat) (bb : BasicBlock) (locals : List LocalSlot)
    (hGetBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx = some bb)
    (hNotCall : match bb.terminator with
      | .goto _ | .return_ | .switchInt _ _ | .assert _ _ _ _ _ => True
      | _ => False) :
    evalStep (bodyProg body) 0 (mkState bbIdx bb.statements.length locals) =
      evalTerminator body bb ⟨0, bbIdx, bb.statements.length, locals, none, none, none⟩
        entryMemory ⟨[]⟩ .unwind true := by
  have hNone : Trusted.MirSemantics.getElem? bb.statements bb.statements.length = none := by
    induction bb.statements with
    | nil => rfl
    | cons _ xs ih => exact ih
  unfold evalStep bodyProg activeFrameBody mkState
  simp [Trusted.MirSemantics.getElem?, hGetBB, hNone, attachCallers]
  cases hT : bb.terminator <;> rw [hT] at hNotCall <;> try contradiction
  all_goals rfl

theorem runBlock_goto_sound (env : DEnv) (body : Body) (bbIdx target : Nat)
    (slots slots' : List DSlot) (gs : List DGuard) (ret : Val)
    (hWf : SlotsWf env slots) (hG : AllGuards env gs)
    (hRun : runBlock body bbIdx slots = some (.goto target slots' gs))
    (hCont : SlotsWf env slots' → Executes body (mkState target 0 (evalSlots env slots')) ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret := by
  dsimp only [runBlock] at hRun
  cases hGetBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | none => rw [hGetBB] at hRun; cases hRun
  | some bb =>
    rw [hGetBB] at hRun; dsimp only at hRun
    cases hCl : bb.cleanup with
    | true => rw [hCl] at hRun; cases hRun
    | false =>
      rw [hCl] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hStmts : runStmts body.locals bb.statements slots [] with
      | none => rw [hStmts] at hRun; cases hRun
      | some r =>
        rcases r with ⟨slots1, gs1⟩
        rw [hStmts] at hRun; dsimp only at hRun
        cases hTerm : bb.terminator with
        | goto tgt =>
          rw [hTerm] at hRun; cases hRun
          refine runStmts_sound env body bbIdx bb hGetBB bb.statements 0 slots slots' gs [] ret
            rfl hWf hG hStmts (fun hWf1 => ?_)
          have hStep : evalStep (bodyProg body) 0 (mkState bbIdx (0 + bb.statements.length) (evalSlots env slots')) =
              .step (mkState target 0 (evalSlots env slots')) := by
            rw [Nat.zero_add, evalStep_at_term body bbIdx bb _ hGetBB (by rw [hTerm]; trivial)]
            dsimp only [evalTerminator]; rw [hTerm]; rfl
          exact Executes.next hStep (hCont hWf1)
        | assert cond expected msg tgt uw =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases hP : dEvalPrim body.locals slots1 cond with
          | none => rw [hP] at hRun; cases hRun
          | some r2 =>
            rcases r2 with ⟨cv, slots2⟩
            rw [hP] at hRun
            cases cv with
            | scalar _ | unit => cases hRun
            | bool b =>
              cases hRun
              have ⟨hGs1, hAssert⟩ := allGuards_append.mp hG
              have hEqExp : b.evalB env = expected := hAssert.1
              refine runStmts_sound env body bbIdx bb hGetBB bb.statements 0 slots slots1 gs1 [] ret
                rfl hWf hGs1 hStmts (fun hWf1 => ?_)
              have ⟨hEvC, _, hWf2⟩ := dEvalPrim_sound env body.locals slots1 cond hWf1 hP
              have hStep : evalStep (bodyProg body) 0 (mkState bbIdx (0 + bb.statements.length) (evalSlots env slots1)) =
                  .step (mkState target 0 (evalSlots env slots')) := by
                rw [Nat.zero_add, evalStep_at_term body bbIdx bb _ hGetBB (by rw [hTerm]; trivial)]
                dsimp only [evalTerminator]; rw [hTerm]; dsimp only; rw [hEvC]
                simp [DVal.eval, hEqExp, jumpToBlock, mkState]
              exact Executes.next hStep (hCont hWf2)
        | switchInt discr targets =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases hP : dEvalPrim body.locals slots1 discr with
          | none => rw [hP] at hRun; cases hRun
          | some r2 =>
            rw [hP] at hRun; rcases r2 with ⟨cv, _⟩
            cases cv with
            | scalar _ | unit => cases hRun
            | bool _ =>
              cases hBr : targets.branches with
              | nil => rw [hBr] at hRun; cases hRun
              | cons p rs =>
                rcases p with ⟨bits, eBb⟩
                rw [hBr] at hRun
                cases rs with
                | cons _ _ => cases hRun
                | nil => dsimp only at hRun; cases hZ : Nat.beq bits.toNat 0 <;> rw [hZ] at hRun <;> cases hRun
        | return_ =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases h0 : Trusted.MirSemantics.getElem? slots1 0 with
          | none => rw [h0] at hRun; cases hRun
          | some sl0 => rw [h0] at hRun; cases sl0 <;> cases hRun
        | _ => rw [hTerm] at hRun; cases hRun

theorem runBlock_branch_sound (env : DEnv) (body : Body) (bbIdx thenBb elseBb : Nat)
    (cond : DBool) (slots slots' : List DSlot) (gs : List DGuard) (ret : Val)
    (hWf : SlotsWf env slots) (hG : AllGuards env gs)
    (hRun : runBlock body bbIdx slots = some (.branch cond thenBb elseBb slots' gs))
    (hThen : cond.evalB env = true → SlotsWf env slots' →
      Executes body (mkState thenBb 0 (evalSlots env slots')) ret)
    (hElse : cond.evalB env = false → SlotsWf env slots' →
      Executes body (mkState elseBb 0 (evalSlots env slots')) ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret := by
  dsimp only [runBlock] at hRun
  cases hGetBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | none => rw [hGetBB] at hRun; cases hRun
  | some bb =>
    rw [hGetBB] at hRun; dsimp only at hRun
    cases hCl : bb.cleanup with
    | true => rw [hCl] at hRun; cases hRun
    | false =>
      rw [hCl] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hStmts : runStmts body.locals bb.statements slots [] with
      | none => rw [hStmts] at hRun; cases hRun
      | some r =>
        rcases r with ⟨slots1, gs1⟩
        rw [hStmts] at hRun; dsimp only at hRun
        cases hTerm : bb.terminator with
        | switchInt discr targets =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases hP : dEvalPrim body.locals slots1 discr with
          | none => rw [hP] at hRun; cases hRun
          | some r2 =>
            rcases r2 with ⟨cv, slots2⟩
            rw [hP] at hRun
            cases cv with
            | scalar _ | unit => cases hRun
            | bool b =>
              cases hBr : targets.branches with
              | nil => rw [hBr] at hRun; cases hRun
              | cons pair rest =>
                cases rest with
                | cons _ _ => rw [hBr] at hRun; cases hRun
                | nil =>
                  rcases pair with ⟨bits, eBb⟩
                  rw [hBr] at hRun; dsimp only at hRun
                  cases hZ : Nat.beq bits.toNat 0 with
                  | false => rw [hZ] at hRun; cases hRun
                  | true =>
                    rw [hZ] at hRun; cases hRun
                    have hBits0 : bits.toNat = 0 := Nat.eq_of_beq_eq_true hZ
                    have hBitsEq : bits = BitVec.ofNat 128 0 := by
                      apply bitVec_eq_of_toNat_eq; rw [hBits0]; rfl
                    refine runStmts_sound env body bbIdx bb hGetBB bb.statements 0 slots slots1 gs [] ret
                      rfl hWf hG hStmts (fun hWf1 => ?_)
                    have ⟨hEvD, _, hWf2⟩ := dEvalPrim_sound env body.locals slots1 discr hWf1 hP
                    cases hCond : cond.evalB env with
                    | true =>
                      have hStep : evalStep (bodyProg body) 0
                          (mkState bbIdx (0 + bb.statements.length) (evalSlots env slots1)) =
                          .step (mkState targets.otherwise 0 (evalSlots env slots')) := by
                        rw [Nat.zero_add, evalStep_at_term body bbIdx bb _ hGetBB (by rw [hTerm]; trivial)]
                        dsimp only [evalTerminator]; rw [hTerm]; dsimp only; rw [hEvD]
                        simp [DVal.eval, hCond, hBr, hBitsEq, evalBoolSwitchBranches, jumpToBlock, mkState]
                        rw [show evalConstLit .bool (.scalar (BitVec.ofNat 128 0)) = .ok (.bool false) from rfl]
                      exact Executes.next hStep (hThen hCond hWf2)
                    | false =>
                      have hStep : evalStep (bodyProg body) 0
                          (mkState bbIdx (0 + bb.statements.length) (evalSlots env slots1)) =
                          .step (mkState elseBb 0 (evalSlots env slots')) := by
                        rw [Nat.zero_add, evalStep_at_term body bbIdx bb _ hGetBB (by rw [hTerm]; trivial)]
                        dsimp only [evalTerminator]; rw [hTerm]; dsimp only; rw [hEvD]
                        simp [DVal.eval, hCond, hBr, hBitsEq, evalBoolSwitchBranches, jumpToBlock, mkState]
                        rw [show evalConstLit .bool (.scalar (BitVec.ofNat 128 0)) = .ok (.bool false) from rfl]
                      exact Executes.next hStep (hElse hCond hWf2)
        | assert cond' _ _ _ _ =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases hP : dEvalPrim body.locals slots1 cond' with
          | none => rw [hP] at hRun; cases hRun
          | some r2 => rw [hP] at hRun; rcases r2 with ⟨cv, _⟩; cases cv <;> cases hRun
        | return_ =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases h0 : Trusted.MirSemantics.getElem? slots1 0 with
          | none => rw [h0] at hRun; cases hRun
          | some sl0 => rw [h0] at hRun; cases sl0 <;> cases hRun
        | _ => rw [hTerm] at hRun; cases hRun

theorem runBlock_ret_sound (env : DEnv) (body : Body) (bbIdx : Nat)
    (slots : List DSlot) (v : DVal) (gs : List DGuard) (ret : Val)
    (hWf : SlotsWf env slots) (hG : AllGuards env gs)
    (hRun : runBlock body bbIdx slots = some (.ret v gs))
    (hRet : v.eval env = ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret := by
  dsimp only [runBlock] at hRun
  cases hGetBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | none => rw [hGetBB] at hRun; cases hRun
  | some bb =>
    rw [hGetBB] at hRun; dsimp only at hRun
    cases hCl : bb.cleanup with
    | true => rw [hCl] at hRun; cases hRun
    | false =>
      rw [hCl] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hStmts : runStmts body.locals bb.statements slots [] with
      | none => rw [hStmts] at hRun; cases hRun
      | some r =>
        rcases r with ⟨slots1, gs1⟩
        rw [hStmts] at hRun; dsimp only at hRun
        cases hTerm : bb.terminator with
        | return_ =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases h0 : Trusted.MirSemantics.getElem? slots1 0 with
          | none => rw [h0] at hRun; cases hRun
          | some sl0 =>
            rw [h0] at hRun
            cases sl0 with
            | dead | uninit => cases hRun
            | val dv =>
              cases hRun
              refine runStmts_sound env body bbIdx bb hGetBB bb.statements 0 slots slots1 gs [] ret
                rfl hWf hG hStmts (fun _ => ?_)
              have hDone : evalStep (bodyProg body) 0
                  (mkState bbIdx (0 + bb.statements.length) (evalSlots env slots1)) =
                  .done (.returned ⟨ret, ⟨[]⟩⟩) := by
                rw [Nat.zero_add, evalStep_at_term body bbIdx bb _ hGetBB (by rw [hTerm]; trivial)]
                dsimp only [evalTerminator]; rw [hTerm]; dsimp only; rw [hCl, getElem?_evalSlots, h0]
                simp [DSlot.eval, hRet]
              exact Executes.ret hDone
        | assert cond' _ _ _ _ =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases hP : dEvalPrim body.locals slots1 cond' with
          | none => rw [hP] at hRun; cases hRun
          | some r2 => rw [hP] at hRun; rcases r2 with ⟨cv, _⟩; cases cv <;> cases hRun
        | switchInt discr targets =>
          rw [hTerm] at hRun; dsimp only at hRun
          cases hP : dEvalPrim body.locals slots1 discr with
          | none => rw [hP] at hRun; cases hRun
          | some r2 =>
            rw [hP] at hRun; rcases r2 with ⟨cv, _⟩
            cases cv with
            | scalar _ | unit => cases hRun
            | bool _ =>
              cases hBr : targets.branches with
              | nil => rw [hBr] at hRun; cases hRun
              | cons p rs =>
                rcases p with ⟨bits, eBb⟩
                rw [hBr] at hRun
                cases rs with
                | cons _ _ => cases hRun
                | nil => dsimp only at hRun; cases hZ : Nat.beq bits.toNat 0 <;> rw [hZ] at hRun <;> cases hRun
        | _ => rw [hTerm] at hRun; cases hRun

/-! ## 3. Entry-State Initialization Bridge (`initDSlots`) -/

def initDSlotsLoop (body : Body) (args : List DVal) (idx : Nat) (tys : List MirTy) : List DSlot :=
  match tys with
  | [] => []
  | ty :: rest =>
    let slot :=
      if Nat.beq idx 0 then liveUninitDSlot ty
      else if Nat.ble idx body.argumentCount then
        match Trusted.MirSemantics.getElem? args (idx - 1) with
        | some v => .val v
        | none => .dead
      else if hasStorageAnnotation body idx then .dead
      else liveUninitDSlot ty
    slot :: initDSlotsLoop body args (idx + 1) rest

def initDSlots (body : Body) (args : List DVal) : List DSlot :=
  initDSlotsLoop body args 0 body.locals

def allSimpleTys : List MirTy → Bool
  | [] => true
  | ty :: rest => isSimpleTy ty && allSimpleTys rest

theorem getElem?_map_dval (env : DEnv) (args : List DVal) (k : Nat) :
    Trusted.MirSemantics.getElem? (args.map (DVal.eval env)) k =
      (Trusted.MirSemantics.getElem? args k).map (DVal.eval env) := by
  induction args generalizing k with
  | nil => cases k <;> rfl
  | cons a as ih => cases k with | zero => rfl | succ k' => exact ih k'

theorem mem_of_getElem?_dval {args : List DVal} {k : Nat} {v : DVal}
    (h : Trusted.MirSemantics.getElem? args k = some v) : List.Mem v args := by
  induction args generalizing k with
  | nil => cases k <;> cases h
  | cons a as ih =>
    cases k with
    | zero => cases h; exact List.Mem.head _
    | succ k' => exact List.Mem.tail _ (ih h)

theorem evalSlots_initDSlots (env : DEnv) (body : Body) (args : List DVal)
    (hSimple : allSimpleTys body.locals = true) :
    evalSlots env (initDSlots body args) =
      initLocalsLoop body (args.map (DVal.eval env)) 0 body.locals := by
  unfold initDSlots evalSlots
  suffices ∀ (tys : List MirTy) (idx : Nat),
      allSimpleTys tys = true →
      (initDSlotsLoop body args idx tys).map (DSlot.eval env) =
      initLocalsLoop body (args.map (DVal.eval env)) idx tys from this body.locals 0 hSimple
  intro tys
  induction tys with
  | nil => intro _ _; rfl
  | cons ty rest ih =>
    intro idx hAll
    have ⟨hTy, hRest⟩ := Bool.and_eq_true _ _ |>.mp hAll
    dsimp only [initDSlotsLoop, initLocalsLoop, List.map]
    rw [ih (idx + 1) hRest]
    congr 1
    cases h0 : Nat.beq idx 0 with
    | true => exact liveUninitDSlot_eval env ty hTy
    | false =>
      cases hle : Nat.ble idx body.argumentCount with
      | true =>
        rw [getElem?_map_dval]
        cases Trusted.MirSemantics.getElem? args (idx - 1) <;> rfl
      | false =>
        cases hasStorageAnnotation body idx with
        | true => rfl
        | false => exact liveUninitDSlot_eval env ty hTy

theorem slotsWf_initDSlots (env : DEnv) (body : Body) (args : List DVal)
    (hArgs : ∀ v, List.Mem v args → v.wf env) :
    SlotsWf env (initDSlots body args) := by
  unfold initDSlots
  suffices ∀ (tys : List MirTy) (idx : Nat),
      SlotsWf env (initDSlotsLoop body args idx tys) from this body.locals 0
  intro tys
  induction tys with
  | nil => intro _ i sl h; cases i <;> cases h
  | cons ty rest ih =>
    intro idx i sl h
    cases i with
    | zero =>
      dsimp only [initDSlotsLoop, Trusted.MirSemantics.getElem?] at h
      cases h
      cases Nat.beq idx 0 with
      | true => cases ty <;> trivial
      | false =>
        cases Nat.ble idx body.argumentCount with
        | true =>
          cases hG : Trusted.MirSemantics.getElem? args (idx - 1) with
          | none => trivial
          | some v => exact hArgs v (mem_of_getElem?_dval hG)
        | false =>
          cases hasStorageAnnotation body idx with
          | true => trivial
          | false => cases ty <;> trivial
    | succ i' => exact ih (idx + 1) i' sl h

/-! ## 4. `ValidEntryArgs` Inversion Helpers for Scalar Arguments -/

theorem checkVal_u64_inv {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ n : Nat, n < u64Mod ∧ v = u64Val n := by
  rcases checkVal_int_iff.mp h with ⟨bits, rfl, hTr⟩
  have hLt : bits.toNat < u64Mod := by
    have hT := toNat_truncateBits .i64 bits
    rw [hTr] at hT
    rw [hT]
    exact Nat.mod_lt _ (intWidth_modulus_pos .i64)
  refine ⟨bits.toNat, hLt, ?_⟩
  unfold u64Val
  congr 1; congr 1
  exact bitVec_eq_of_toNat_eq (bv_ofNat_toNat_lt (w := .i64) hLt).symm

theorem checkVal_u8_inv {v : Val} (h : checkVal v (.int .i8 false) = true) :
    ∃ n : Nat, n < u8Mod ∧ v = u8Val n := by
  rcases checkVal_int_iff.mp h with ⟨bits, rfl, hTr⟩
  have hLt : bits.toNat < u8Mod := by
    have hT := toNat_truncateBits .i8 bits
    rw [hTr] at hT
    rw [hT]
    exact Nat.mod_lt _ (intWidth_modulus_pos .i8)
  refine ⟨bits.toNat, hLt, ?_⟩
  unfold u8Val
  congr 1; congr 1
  exact bitVec_eq_of_toNat_eq (bv_ofNat_toNat_lt (w := .i8) hLt).symm

theorem checkVal_bool_inv {v : Val} (h : checkVal v .bool = true) :
    ∃ b : Bool, v = .bool b :=
  checkVal_bool_iff.mp h

/-! ## 5. Ergonomic Stepping & Linear Diamond Rebinding Combinators -/

theorem stepGoto (env : DEnv) (body : Body) (bbIdx : Nat) (slots : List DSlot)
    {target : Nat} {slots' : List DSlot} {gs : List DGuard} {ret : Val}
    (hWf : SlotsWf env slots)
    (hRun : runBlock body bbIdx slots = some (.goto target slots' gs))
    (hG : AllGuards env gs)
    (hCont : SlotsWf env slots' → Executes body (mkState target 0 (evalSlots env slots')) ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret :=
  runBlock_goto_sound env body bbIdx target slots slots' gs ret hWf hG hRun hCont

theorem stepBranch (env : DEnv) (body : Body) (bbIdx : Nat) (slots : List DSlot)
    {cond : DBool} {thenBb elseBb : Nat} {slots' : List DSlot} {gs : List DGuard} {ret : Val}
    (hWf : SlotsWf env slots)
    (hRun : runBlock body bbIdx slots = some (.branch cond thenBb elseBb slots' gs))
    (hG : AllGuards env gs)
    (hThen : cond.evalB env = true → SlotsWf env slots' →
      Executes body (mkState thenBb 0 (evalSlots env slots')) ret)
    (hElse : cond.evalB env = false → SlotsWf env slots' →
      Executes body (mkState elseBb 0 (evalSlots env slots')) ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret :=
  runBlock_branch_sound env body bbIdx thenBb elseBb cond slots slots' gs ret hWf hG hRun hThen hElse

theorem stepRet (env : DEnv) (body : Body) (bbIdx : Nat) (slots : List DSlot)
    {v : DVal} {gs : List DGuard} {ret : Val}
    (hWf : SlotsWf env slots)
    (hRun : runBlock body bbIdx slots = some (.ret v gs))
    (hG : AllGuards env gs)
    (hRet : v.eval env = ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret :=
  runBlock_ret_sound env body bbIdx slots v gs ret hWf hG hRun hRet

def DEnv.setNat (env : DEnv) (vid val : Nat) : DEnv :=
  { env with natVar := fun i => if Nat.beq i vid then val else env.natVar i }

def DEnv.setBool (env : DEnv) (vid : Nat) (val : Bool) : DEnv :=
  { env with boolVar := fun i => if Nat.beq i vid then val else env.boolVar i }

def dScalarNoNatVar (vid : Nat) : DScalar → Bool
  | .var id _ => !Nat.beq id vid
  | .lit _ _ _ => true
  | .bin _ l r => dScalarNoNatVar vid l && dScalarNoNatVar vid r

def dBoolNoNatVar (vid : Nat) : DBool → Bool
  | .var _ => true
  | .lit _ => true
  | .cmp _ l r => dScalarNoNatVar vid l && dScalarNoNatVar vid r

def dValNoNatVar (vid : Nat) : DVal → Bool
  | .scalar s => dScalarNoNatVar vid s
  | .bool b => dBoolNoNatVar vid b
  | .unit => true

def dSlotNoNatVar (vid : Nat) : DSlot → Bool
  | .dead => true
  | .uninit => true
  | .val v => dValNoNatVar vid v

def slotsNoNatVar (vid : Nat) : List DSlot → Bool
  | [] => true
  | sl :: rest => dSlotNoNatVar vid sl && slotsNoNatVar vid rest

def dBoolNoBoolVar (vid : Nat) : DBool → Bool
  | .var id => !Nat.beq id vid
  | .lit _ => true
  | .cmp _ _ _ => true

def dValNoBoolVar (vid : Nat) : DVal → Bool
  | .scalar _ => true
  | .bool b => dBoolNoBoolVar vid b
  | .unit => true

def dSlotNoBoolVar (vid : Nat) : DSlot → Bool
  | .dead => true
  | .uninit => true
  | .val v => dValNoBoolVar vid v

def slotsNoBoolVar (vid : Nat) : List DSlot → Bool
  | [] => true
  | sl :: rest => dSlotNoBoolVar vid sl && slotsNoBoolVar vid rest

theorem dScalar_evalN_setNat (env : DEnv) (vid val : Nat) (s : DScalar)
    (h : dScalarNoNatVar vid s = true) :
    s.evalN (env.setNat vid val) = s.evalN env := by
  induction s with
  | var id w =>
    dsimp only [dScalarNoNatVar] at h
    have hNe : Nat.beq id vid = false := Bool.not_eq_true' _ |>.mp h
    dsimp only [DScalar.evalN, DEnv.setNat]
    rw [hNe]; rfl
  | lit _ _ _ => rfl
  | bin op l r ihl ihr =>
    dsimp only [dScalarNoNatVar] at h
    have ⟨hl, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    dsimp only [DScalar.evalN]
    rw [ihl hl, ihr hr]

theorem dBool_evalB_setNat (env : DEnv) (vid val : Nat) (b : DBool)
    (h : dBoolNoNatVar vid b = true) :
    b.evalB (env.setNat vid val) = b.evalB env := by
  cases b with
  | var _ | lit _ => rfl
  | cmp op l r =>
    dsimp only [dBoolNoNatVar] at h
    have ⟨hl, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    dsimp only [DBool.evalB]
    rw [dScalar_evalN_setNat env vid val l hl, dScalar_evalN_setNat env vid val r hr]

theorem dSlot_eval_setNat (env : DEnv) (vid val : Nat) (sl : DSlot)
    (h : dSlotNoNatVar vid sl = true) :
    sl.eval (env.setNat vid val) = sl.eval env := by
  cases sl with
  | dead | uninit => rfl
  | val v =>
    cases v with
    | unit => rfl
    | scalar s =>
      dsimp only [DSlot.eval, DVal.eval, DScalar.evalVal]
      rw [dScalar_evalN_setNat env vid val s h]
    | bool b =>
      dsimp only [DSlot.eval, DVal.eval]
      rw [dBool_evalB_setNat env vid val b h]

theorem dSlot_wf_setNat (env : DEnv) (vid val : Nat) (sl : DSlot)
    (h : dSlotNoNatVar vid sl = true) :
    sl.wf (env.setNat vid val) ↔ sl.wf env := by
  cases sl with
  | dead | uninit => exact Iff.rfl
  | val v =>
    cases v with
    | unit | bool _ => exact Iff.rfl
    | scalar s =>
      dsimp only [DSlot.wf, DVal.wf, DScalar.wf]
      rw [dScalar_evalN_setNat env vid val s h]

theorem dScalar_evalN_setBool (env : DEnv) (vid : Nat) (val : Bool) (s : DScalar) :
    s.evalN (env.setBool vid val) = s.evalN env := by
  induction s with
  | var _ _ | lit _ _ _ => rfl
  | bin op l r ihl ihr => dsimp only [DScalar.evalN]; rw [ihl, ihr]

theorem evalSlots_setNat_of_no (env : DEnv) (vid val : Nat) (slots : List DSlot)
    (h : slotsNoNatVar vid slots = true) :
    evalSlots (env.setNat vid val) slots = evalSlots env slots := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [slotsNoNatVar] at h
    have ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp h
    show DSlot.eval (env.setNat vid val) x :: evalSlots (env.setNat vid val) xs =
      DSlot.eval env x :: evalSlots env xs
    rw [dSlot_eval_setNat env vid val x hx, ih hxs]

theorem dSlot_eval_setBool (env : DEnv) (vid : Nat) (val : Bool) (sl : DSlot)
    (h : dSlotNoBoolVar vid sl = true) :
    sl.eval (env.setBool vid val) = sl.eval env := by
  cases sl with
  | dead | uninit => rfl
  | val v =>
    cases v with
    | unit => rfl
    | scalar s =>
      dsimp only [DSlot.eval, DVal.eval, DScalar.evalVal]
      rw [dScalar_evalN_setBool]
    | bool b =>
      cases b with
      | lit _ => rfl
      | cmp op l r =>
        dsimp only [DSlot.eval, DVal.eval, DBool.evalB]
        rw [dScalar_evalN_setBool, dScalar_evalN_setBool]
      | var id =>
        dsimp only [dSlotNoBoolVar, dValNoBoolVar, dBoolNoBoolVar] at h
        have hNe : Nat.beq id vid = false := Bool.not_eq_true' _ |>.mp h
        dsimp only [DSlot.eval, DVal.eval, DBool.evalB, DEnv.setBool]
        rw [hNe]; rfl

theorem evalSlots_setBool_of_no (env : DEnv) (vid : Nat) (val : Bool) (slots : List DSlot)
    (h : slotsNoBoolVar vid slots = true) :
    evalSlots (env.setBool vid val) slots = evalSlots env slots := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [slotsNoBoolVar] at h
    have ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp h
    show DSlot.eval (env.setBool vid val) x :: evalSlots (env.setBool vid val) xs =
      DSlot.eval env x :: evalSlots env xs
    rw [dSlot_eval_setBool env vid val x hx, ih hxs]

theorem slotsWf_setBool (env : DEnv) (vid : Nat) (val : Bool) (slots : List DSlot)
    (hWf : SlotsWf env slots) :
    SlotsWf (env.setBool vid val) slots := by
  intro i sl hGet
  have h0 := hWf i sl hGet
  cases sl with
  | dead | uninit => trivial
  | val v =>
    cases v with
    | unit | bool _ => trivial
    | scalar s =>
      dsimp only [DSlot.wf, DVal.wf, DScalar.wf] at h0 ⊢
      rw [dScalar_evalN_setBool]; exact h0

theorem slotsNoNatVar_getElem? {vid : Nat} {slots : List DSlot} {i : Nat} {sl : DSlot}
    (hNo : slotsNoNatVar vid slots = true)
    (hGet : Trusted.MirSemantics.getElem? slots i = some sl) :
    dSlotNoNatVar vid sl = true := by
  induction slots generalizing i with
  | nil => cases i <;> cases hGet
  | cons x xs ih =>
    dsimp only [slotsNoNatVar] at hNo
    have ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp hNo
    cases i with
    | zero => cases hGet; exact hx
    | succ i' => exact ih hxs hGet

theorem evalSlots_rebindScalar (env : DEnv) (lid vid : Nat) (w : IntWidth)
    (slots slots' : List DSlot) (e : DScalar)
    (hGet : Trusted.MirSemantics.getElem? slots lid = some (.val (.scalar e)))
    (hSet : Trusted.MirSemantics.setElem? slots lid (.val (.scalar (.var vid w))) = some slots')
    (hNo : slotsNoNatVar vid slots = true)
    (hW : e.width = w) (hS : e.signed = false) :
    evalSlots (env.setNat vid (e.evalN env)) slots' = evalSlots env slots := by
  induction slots generalizing lid slots' with
  | nil => cases lid <;> cases hGet
  | cons x xs ih =>
    dsimp only [slotsNoNatVar] at hNo
    have ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp hNo
    cases lid with
    | zero =>
      cases hGet; cases hSet
      show DSlot.eval (env.setNat vid (e.evalN env)) (.val (.scalar (.var vid w))) ::
          evalSlots (env.setNat vid (e.evalN env)) xs =
        DSlot.eval env (.val (.scalar e)) :: evalSlots env xs
      rw [evalSlots_setNat_of_no env vid (e.evalN env) xs hxs]
      congr 1
      dsimp only [DSlot.eval, DVal.eval, DScalar.evalVal]
      rw [hW, hS]
      dsimp only [DScalar.width, DScalar.signed, DScalar.evalN, DEnv.setNat]
      rw [Nat.beq_refl]; rfl
    | succ lid' =>
      dsimp only [Trusted.MirSemantics.setElem?] at hSet
      cases hRest : Trusted.MirSemantics.setElem? xs lid' (.val (.scalar (.var vid w))) with
      | none => rw [hRest] at hSet; cases hSet
      | some rest =>
        rw [hRest] at hSet; cases hSet
        show DSlot.eval (env.setNat vid (e.evalN env)) x ::
            evalSlots (env.setNat vid (e.evalN env)) rest =
          DSlot.eval env x :: evalSlots env xs
        rw [dSlot_eval_setNat env vid (e.evalN env) x hx, ih lid' rest hGet hRest hxs]

theorem slotsWf_rebindScalar (env : DEnv) (lid vid : Nat) (w : IntWidth)
    (slots slots' : List DSlot) (e : DScalar)
    (hWf : SlotsWf env slots)
    (hGet : Trusted.MirSemantics.getElem? slots lid = some (.val (.scalar e)))
    (hSet : Trusted.MirSemantics.setElem? slots lid (.val (.scalar (.var vid w))) = some slots')
    (hNo : slotsNoNatVar vid slots = true)
    (hW : e.width = w) (hS : e.signed = false) :
    SlotsWf (env.setNat vid (e.evalN env)) slots' := by
  have hWfNew : SlotsWf (env.setNat vid (e.evalN env)) slots := by
    intro i sl hg
    exact (dSlot_wf_setNat env vid (e.evalN env) sl (slotsNoNatVar_getElem? hNo hg)).mpr (hWf i sl hg)
  have hValWf : (DSlot.val (.scalar (.var vid w))).wf (env.setNat vid (e.evalN env)) := by
    have heWf := hWf lid (.val (.scalar e)) hGet
    dsimp only [DSlot.wf, DVal.wf, DScalar.wf] at heWf ⊢
    rw [hW, hS] at heWf
    dsimp only [DScalar.signed, DScalar.width, DScalar.evalN, DEnv.setNat]
    rw [Nat.beq_refl]
    exact heWf
  exact slotsWf_set hWfNew hValWf hSet

theorem rebindScalar_exec (env : DEnv) (body : Body) (bbIdx lid vid : Nat) (w : IntWidth)
    (slots slots' : List DSlot) (e : DScalar) (ret : Val)
    (hWf : SlotsWf env slots)
    (hGet : Trusted.MirSemantics.getElem? slots lid = some (.val (.scalar e)))
    (hSet : Trusted.MirSemantics.setElem? slots lid (.val (.scalar (.var vid w))) = some slots')
    (hNo : slotsNoNatVar vid slots = true)
    (hW : e.width = w) (hS : e.signed = false)
    (hCont : SlotsWf (env.setNat vid (e.evalN env)) slots' →
      Executes body (mkState bbIdx 0 (evalSlots (env.setNat vid (e.evalN env)) slots')) ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret := by
  rw [← evalSlots_rebindScalar env lid vid w slots slots' e hGet hSet hNo hW hS]
  exact hCont (slotsWf_rebindScalar env lid vid w slots slots' e hWf hGet hSet hNo hW hS)

theorem evalSlots_rebindBool (env : DEnv) (lid vid : Nat)
    (slots slots' : List DSlot) (b : DBool)
    (hGet : Trusted.MirSemantics.getElem? slots lid = some (.val (.bool b)))
    (hSet : Trusted.MirSemantics.setElem? slots lid (.val (.bool (.var vid))) = some slots')
    (hNo : slotsNoBoolVar vid slots = true) :
    evalSlots (env.setBool vid (b.evalB env)) slots' = evalSlots env slots := by
  induction slots generalizing lid slots' with
  | nil => cases lid <;> cases hGet
  | cons x xs ih =>
    dsimp only [slotsNoBoolVar] at hNo
    have ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp hNo
    cases lid with
    | zero =>
      cases hGet; cases hSet
      show DSlot.eval (env.setBool vid (b.evalB env)) (.val (.bool (.var vid))) ::
          evalSlots (env.setBool vid (b.evalB env)) xs =
        DSlot.eval env (.val (.bool b)) :: evalSlots env xs
      rw [evalSlots_setBool_of_no env vid (b.evalB env) xs hxs]
      congr 1
      dsimp only [DSlot.eval, DVal.eval, DBool.evalB, DEnv.setBool]
      rw [Nat.beq_refl]; rfl
    | succ lid' =>
      dsimp only [Trusted.MirSemantics.setElem?] at hSet
      cases hRest : Trusted.MirSemantics.setElem? xs lid' (.val (.bool (.var vid))) with
      | none => rw [hRest] at hSet; cases hSet
      | some rest =>
        rw [hRest] at hSet; cases hSet
        show DSlot.eval (env.setBool vid (b.evalB env)) x ::
            evalSlots (env.setBool vid (b.evalB env)) rest =
          DSlot.eval env x :: evalSlots env xs
        rw [dSlot_eval_setBool env vid (b.evalB env) x hx, ih lid' rest hGet hRest hxs]

theorem rebindBool_exec (env : DEnv) (body : Body) (bbIdx lid vid : Nat)
    (slots slots' : List DSlot) (b : DBool) (ret : Val)
    (hWf : SlotsWf env slots)
    (hGet : Trusted.MirSemantics.getElem? slots lid = some (.val (.bool b)))
    (hSet : Trusted.MirSemantics.setElem? slots lid (.val (.bool (.var vid))) = some slots')
    (hNo : slotsNoBoolVar vid slots = true)
    (hCont : SlotsWf (env.setBool vid (b.evalB env)) slots' →
      Executes body (mkState bbIdx 0 (evalSlots (env.setBool vid (b.evalB env)) slots')) ret) :
    Executes body (mkState bbIdx 0 (evalSlots env slots)) ret := by
  rw [← evalSlots_rebindBool env lid vid slots slots' b hGet hSet hNo]
  exact hCont (slotsWf_set (slotsWf_setBool env vid (b.evalB env) slots hWf)
    (show DSlot.wf _ (.val (.bool (.var vid))) from trivial) hSet)

theorem nat_shiftLeft_eq_mul_pow (a k : Nat) : Nat.shiftLeft a k = a * Nat.pow 2 k := by
  induction k generalizing a with
  | zero => simp [Nat.shiftLeft, Nat.pow]
  | succ k' ih =>
    change Nat.shiftLeft (2 * a) k' = a * (Nat.pow 2 k' * 2)
    rw [ih (2 * a), Nat.mul_comm 2 a, Nat.mul_assoc a 2, Nat.mul_comm 2 (Nat.pow 2 k')]

theorem shlOk_lit1 {env : DEnv} {k : Nat} (hk : k < 64) :
    DGuard.holds env (.shlOk .i64 (.lit (BitVec.ofNat 128 1).toNat .i64 false)
      (.lit (BitVec.ofNat 128 k).toNat .i32 true)) := by
  dsimp only [DGuard.holds, DScalar.evalN, DScalar.width, IntWidth.bitWidth, intWidthModulus]
  have h1 : (BitVec.ofNat 128 1).toNat = 1 := rfl
  have hK : (BitVec.ofNat 128 k).toNat = k := by
    rw [bv128_ofNat_toNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, hK, nat_shiftLeft_eq_mul_pow, Nat.one_mul]
  exact ⟨hk, Nat.pow_lt_pow_right (by omega) hk⟩

theorem eval_shl_lit1 (env : DEnv) (k : Nat) (hk : k < 64) :
    DScalar.evalN env (.bin .shl (.lit (BitVec.ofNat 128 1).toNat .i64 false)
      (.lit (BitVec.ofNat 128 k).toNat .i32 true)) = Nat.pow 2 k := by
  dsimp only [DScalar.evalN]
  have h1 : (BitVec.ofNat 128 1).toNat = 1 := rfl
  have hK : (BitVec.ofNat 128 k).toNat = k := by
    rw [bv128_ofNat_toNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, hK, nat_shiftLeft_eq_mul_pow, Nat.one_mul]

def lookupNatAssoc {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k', v) :: rest => if Nat.beq k k' then some v else lookupNatAssoc k rest

def containsNat (k : Nat) : List Nat → Bool
  | [] => false
  | x :: rest => if Nat.beq k x then true else containsNat k rest

def mkFlatSlotsLoop (live : List (Nat × DVal)) (uninit : List Nat)
    (idx : Nat) : List MirTy → List DSlot
  | [] => []
  | ty :: rest =>
    let sl : DSlot :=
      match lookupNatAssoc idx live with
      | some v => .val v
      | none => if containsNat idx uninit then liveUninitDSlot ty else .dead
    sl :: mkFlatSlotsLoop live uninit (idx + 1) rest

def mkFlatSlots (body : Body) (live : List (Nat × DVal)) (uninit : List Nat) : List DSlot :=
  mkFlatSlotsLoop live uninit 0 body.locals

theorem slotsWf_setNat_of_no (env : DEnv) (vid val : Nat) (slots : List DSlot)
    (hNo : slotsNoNatVar vid slots = true) :
    SlotsWf (env.setNat vid val) slots ↔ SlotsWf env slots :=
  ⟨fun hWf i sl hGet => (dSlot_wf_setNat env vid val sl (slotsNoNatVar_getElem? hNo hGet)).mp (hWf i sl hGet),
   fun hWf i sl hGet => (dSlot_wf_setNat env vid val sl (slotsNoNatVar_getElem? hNo hGet)).mpr (hWf i sl hGet)⟩

theorem env_setNat_comm (env : DEnv) (v1 v2 val1 val2 : Nat) (hne : v1 ≠ v2) :
    (env.setNat v1 val1).setNat v2 val2 = (env.setNat v2 val2).setNat v1 val1 := by
  cases env; simp only [DEnv.setNat]; congr 1; funext i
  cases h2 : i.beq v2 with
  | true =>
    have hi2 : i = v2 := Nat.eq_of_beq_eq_true h2
    subst hi2
    cases h1 : i.beq v1 with
    | true => exfalso; exact hne (Nat.eq_of_beq_eq_true h1).symm
    | false => rfl
  | false => simp

theorem dropNatVar_exec (env : DEnv) (body : Body) (bbIdx vid val : Nat)
    (slots : List DSlot) (ret : Val)
    (hWf : SlotsWf (env.setNat vid val) slots)
    (hNo : slotsNoNatVar vid slots = true)
    (hCont : SlotsWf env slots → Executes body (mkState bbIdx 0 (evalSlots env slots)) ret) :
    Executes body (mkState bbIdx 0 (evalSlots (env.setNat vid val) slots)) ret := by
  rw [evalSlots_setNat_of_no env vid val slots hNo]
  exact hCont ((slotsWf_setNat_of_no env vid val slots hNo).mp hWf)

theorem dropNatVar_under_exec (env : DEnv) (body : Body) (bbIdx vid val keepVid keepVal : Nat)
    (slots : List DSlot) (ret : Val)
    (hne : vid ≠ keepVid)
    (hWf : SlotsWf ((env.setNat vid val).setNat keepVid keepVal) slots)
    (hNo : slotsNoNatVar vid slots = true)
    (hCont : SlotsWf (env.setNat keepVid keepVal) slots →
      Executes body (mkState bbIdx 0 (evalSlots (env.setNat keepVid keepVal) slots)) ret) :
    Executes body (mkState bbIdx 0 (evalSlots ((env.setNat vid val).setNat keepVid keepVal) slots)) ret := by
  rw [env_setNat_comm env vid keepVid val keepVal hne] at hWf ⊢
  exact dropNatVar_exec (env.setNat keepVid keepVal) body bbIdx vid val slots ret hWf hNo hCont

private theorem list_drop_add {α : Type} (m n : Nat) (l : List α) :
    (l.drop m).drop n = l.drop (m + n) := by
  induction m generalizing l with
  | zero => simp [List.drop]
  | succ m' ih =>
    cases l with
    | nil => simp [List.drop]
    | cons _ xs =>
      have h : m' + 1 + n = (m' + n) + 1 := by omega
      rw [h]; exact ih xs

private theorem list_take_append_drop {α : Type} (n : Nat) (l : List α) :
    l.take n ++ l.drop n = l := by
  induction n generalizing l with
  | zero => simp [List.take, List.drop]
  | succ n' ih =>
    cases l with
    | nil => simp [List.take, List.drop]
    | cons _ xs =>
      dsimp only [List.take, List.drop, List.cons_append]
      rw [ih xs]

private theorem list_length_drop {α : Type} (n : Nat) (l : List α) :
    (l.drop n).length = l.length - n := by
  induction n generalizing l with
  | zero => simp [List.drop]
  | succ n' ih =>
    cases l with
    | nil => simp [List.drop]
    | cons _ xs =>
      dsimp only [List.drop, List.length_cons]
      rw [ih xs]; omega

private theorem list_length_take_of_le {α : Type} {n : Nat} {l : List α} (h : n ≤ l.length) :
    (l.take n).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n' ih =>
    cases l with
    | nil => simp at h
    | cons _ xs =>
      dsimp only [List.take, List.length_cons]
      have h' : n' ≤ xs.length := by dsimp only [List.length_cons] at h; omega
      rw [ih h']

theorem initDSlotsLoop_append (body : Body) (args : List DVal) (idx : Nat)
    (pre suf : List MirTy) (sPre sSuf : List DSlot)
    (h1 : initDSlotsLoop body args idx pre = sPre)
    (h2 : initDSlotsLoop body args (idx + pre.length) suf = sSuf) :
    initDSlotsLoop body args idx (pre ++ suf) = sPre ++ sSuf := by
  induction pre generalizing idx sPre with
  | nil =>
    dsimp only [initDSlotsLoop] at h1
    subst h1
    simpa using h2
  | cons ty rest ih =>
    dsimp only [initDSlotsLoop] at h1
    subst h1
    dsimp only [List.cons_append, initDSlotsLoop, List.length_cons]
    congr 1
    have hLen : idx + (rest.length + 1) = (idx + 1) + rest.length := by omega
    dsimp only [List.length_cons] at h2
    rw [hLen] at h2
    exact ih (idx + 1) _ rfl h2

theorem initDSlotsLoop_drop_step (body : Body) (args : List DVal) (idx n : Nat)
    (tys : List MirTy) (slots : List DSlot)
    (hLe : idx + n ≤ tys.length)
    (h1 : initDSlotsLoop body args idx ((tys.drop idx).take n) = (slots.drop idx).take n)
    (h2 : initDSlotsLoop body args (idx + n) (tys.drop (idx + n)) = slots.drop (idx + n)) :
    initDSlotsLoop body args idx (tys.drop idx) = slots.drop idx := by
  have hTakeLen : ((tys.drop idx).take n).length = n :=
    list_length_take_of_le (by rw [list_length_drop]; omega)
  have h2' : initDSlotsLoop body args (idx + ((tys.drop idx).take n).length) ((tys.drop idx).drop n) =
      (slots.drop idx).drop n := by
    rw [hTakeLen, list_drop_add, list_drop_add]; exact h2
  have hApp := initDSlotsLoop_append body args idx ((tys.drop idx).take n) ((tys.drop idx).drop n)
    ((slots.drop idx).take n) ((slots.drop idx).drop n) h1 h2'
  rw [list_take_append_drop, list_take_append_drop] at hApp
  exact hApp

theorem runStmts_append (bodyLocals : List MirTy) (s1 s2 : List StatementKind)
    (slots0 slots1 slots2 : List DSlot) (gs0 gs1 gs2 : List DGuard)
    (h1 : runStmts bodyLocals s1 slots0 gs0 = some (slots1, gs1))
    (h2 : runStmts bodyLocals s2 slots1 gs1 = some (slots2, gs2)) :
    runStmts bodyLocals (s1 ++ s2) slots0 gs0 = some (slots2, gs2) := by
  induction s1 generalizing slots0 gs0 with
  | nil =>
    dsimp only [runStmts] at h1; cases h1; exact h2
  | cons st rest ih =>
    dsimp only [List.cons_append, runStmts] at h1 ⊢
    cases hEv : dEvalStmt bodyLocals slots0 st with
    | none => rw [hEv] at h1; cases h1
    | some r =>
      rcases r with ⟨sl', g1⟩
      rw [hEv] at h1; dsimp only at h1 ⊢
      exact ih sl' (gs0 ++ g1) h1

theorem runStmts_split3 (bodyLocals : List MirTy) (stmts : List StatementKind)
    (n1 n2 : Nat) (s0 s1 s2 s3 : List DSlot) (g0 g1 g2 g3 : List DGuard)
    (h1 : runStmts bodyLocals (stmts.take n1) s0 g0 = some (s1, g1))
    (h2 : runStmts bodyLocals ((stmts.drop n1).take n2) s1 g1 = some (s2, g2))
    (h3 : runStmts bodyLocals (stmts.drop (n1 + n2)) s2 g2 = some (s3, g3)) :
    runStmts bodyLocals stmts s0 g0 = some (s3, g3) := by
  have hTail : runStmts bodyLocals (stmts.drop n1) s1 g1 = some (s3, g3) := by
    rw [← list_take_append_drop n2 (stmts.drop n1)]
    have h3' : runStmts bodyLocals ((stmts.drop n1).drop n2) s2 g2 = some (s3, g3) := by
      rw [list_drop_add]; exact h3
    exact runStmts_append bodyLocals _ _ s1 s2 s3 g1 g2 g3 h2 h3'
  rw [← list_take_append_drop n1 stmts]
  exact runStmts_append bodyLocals _ _ s0 s1 s3 g0 g1 g3 h1 hTail

theorem runBlock_assert_of_runStmts (body : Body) (bbIdx : Nat) (bb : BasicBlock)
    (slots slots1 slots2 : List DSlot) (gs : List DGuard)
    (cond : Operand) (expected : Bool) {msg unwind} (target : Nat)
    (b : DBool)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx = some bb)
    (hCl : bb.cleanup = false)
    (hStmts : runStmts body.locals bb.statements slots [] = some (slots1, gs))
    (hTerm : bb.terminator = .assert cond expected msg target unwind)
    (hCond : dEvalPrim body.locals slots1 cond = some (.bool b, slots2)) :
    runBlock body bbIdx slots = some (.goto target slots2 (gs ++ [.assertEq b expected])) := by
  unfold runBlock; rw [hBB]; dsimp only; rw [hCl]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hStmts]; dsimp only; rw [hTerm]; dsimp only; rw [hCond]

def bbStmts (body : Body) (bbIdx : Nat) : List StatementKind :=
  match Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | some bb => bb.statements
  | none => []

theorem runStmts_split2 (bodyLocals : List MirTy) (stmts : List StatementKind)
    (n1 : Nat) (s0 s1 s2 : List DSlot) (g0 g1 g2 : List DGuard)
    (h1 : runStmts bodyLocals (stmts.take n1) s0 g0 = some (s1, g1))
    (h2 : runStmts bodyLocals (stmts.drop n1) s1 g1 = some (s2, g2)) :
    runStmts bodyLocals stmts s0 g0 = some (s2, g2) := by
  rw [← list_take_append_drop n1 stmts]
  exact runStmts_append bodyLocals _ _ s0 s1 s2 g0 g1 g2 h1 h2

theorem runBlock_assert_by_chunks2 (body : Body) (bbIdx n1 : Nat)
    (s0 s1 s2 s3 : List DSlot) (g1 g2 : List DGuard)
    (cond : Operand) (expected : Bool) {msg unwind} (target : Nat) (b : DBool)
    (hMeta : match Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
      | some bb => bb.cleanup = false ∧ bb.terminator = .assert cond expected msg target unwind
      | none => False)
    (h1 : runStmts body.locals ((bbStmts body bbIdx).take n1) s0 [] = some (s1, g1))
    (h2 : runStmts body.locals ((bbStmts body bbIdx).drop n1) s1 g1 = some (s2, g2))
    (hCond : dEvalPrim body.locals s2 cond = some (.bool b, s3)) :
    runBlock body bbIdx s0 = some (.goto target s3 (g2 ++ [.assertEq b expected])) := by
  cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | none => rw [hBB] at hMeta; exact False.elim hMeta
  | some bb =>
    rw [hBB] at hMeta
    have hSt : bbStmts body bbIdx = bb.statements := by unfold bbStmts; rw [hBB]
    rw [hSt] at h1 h2
    exact runBlock_assert_of_runStmts body bbIdx bb s0 s2 s3 g2 cond expected target b
      hBB hMeta.1 (runStmts_split2 body.locals bb.statements n1 s0 s1 s2 [] g1 g2 h1 h2)
      hMeta.2 hCond

theorem runBlock_assert_by_chunks3 (body : Body) (bbIdx n1 n2 : Nat)
    (s0 s1 s2 s3 s4 : List DSlot) (g1 g2 g3 : List DGuard)
    (cond : Operand) (expected : Bool) {msg unwind} (target : Nat) (b : DBool)
    (hMeta : match Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
      | some bb => bb.cleanup = false ∧ bb.terminator = .assert cond expected msg target unwind
      | none => False)
    (h1 : runStmts body.locals ((bbStmts body bbIdx).take n1) s0 [] = some (s1, g1))
    (h2 : runStmts body.locals (((bbStmts body bbIdx).drop n1).take n2) s1 g1 = some (s2, g2))
    (h3 : runStmts body.locals ((bbStmts body bbIdx).drop (n1 + n2)) s2 g2 = some (s3, g3))
    (hCond : dEvalPrim body.locals s3 cond = some (.bool b, s4)) :
    runBlock body bbIdx s0 = some (.goto target s4 (g3 ++ [.assertEq b expected])) := by
  cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks bbIdx with
  | none => rw [hBB] at hMeta; exact False.elim hMeta
  | some bb =>
    rw [hBB] at hMeta
    have hSt : bbStmts body bbIdx = bb.statements := by unfold bbStmts; rw [hBB]
    rw [hSt] at h1 h2 h3
    exact runBlock_assert_of_runStmts body bbIdx bb s0 s3 s4 g3 cond expected target b
      hBB hMeta.1 (runStmts_split3 body.locals bb.statements n1 n2 s0 s1 s2 s3 [] g1 g2 g3 h1 h2 h3)
      hMeta.2 hCond

end Proof.MirExec

end
end
