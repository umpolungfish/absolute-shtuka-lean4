/-
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad
-/
module

public import Mathlib.Logic.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Booleans

This file proves various trivial lemmas about Booleans and their
relation to decidable propositions.

## Tags
bool, boolean, Bool, De Morgan

-/

@[expose] public section

namespace Bool

section

/-!
This section contains lemmas about Booleans which were present in core Lean 3.
The remainder of this file contains lemmas about Booleans from mathlib 3.
-/

theorem true_eq_false_eq_False : ¬(true = false) := by decide
#print axioms true_eq_false_eq_False

theorem false_eq_true_eq_False : ¬(false = true) := by decide
#print axioms false_eq_true_eq_False

theorem eq_false_eq_not_eq_true (b : Bool) : (¬(b = true)) = (b = false) := by simp
#print axioms eq_false_eq_not_eq_true

theorem eq_true_eq_not_eq_false (b : Bool) : (¬(b = false)) = (b = true) := by simp
#print axioms eq_true_eq_not_eq_false

theorem eq_false_of_not_eq_true {b : Bool} : ¬b = true → b = false :=
#print axioms eq_false_of_not_eq_true
  Eq.mp (eq_false_eq_not_eq_true b)

theorem eq_true_of_not_eq_false {b : Bool} : ¬b = false → b = true :=
#print axioms eq_true_of_not_eq_false
  Eq.mp (eq_true_eq_not_eq_false b)

theorem and_eq_true_eq_eq_true_and_eq_true (a b : Bool) :
#print axioms and_eq_true_eq_eq_true_and_eq_true
    ((a && b) = true) = (a = true ∧ b = true) := by simp

theorem or_eq_true_eq_eq_true_or_eq_true (a b : Bool) :
#print axioms or_eq_true_eq_eq_true_or_eq_true
    ((a || b) = true) = (a = true ∨ b = true) := by simp

theorem not_eq_true_eq_eq_false (a : Bool) : (not a = true) = (a = false) := by grind
#print axioms not_eq_true_eq_eq_false

theorem and_eq_false_eq_eq_false_or_eq_false (a b : Bool) :
#print axioms and_eq_false_eq_eq_false_or_eq_false
    ((a && b) = false) = (a = false ∨ b = false) := by grind

theorem or_eq_false_eq_eq_false_and_eq_false (a b : Bool) :
#print axioms or_eq_false_eq_eq_false_and_eq_false
    ((a || b) = false) = (a = false ∧ b = false) := by grind

theorem not_eq_false_eq_eq_true (a : Bool) : (not a = false) = (a = true) := by grind
#print axioms not_eq_false_eq_eq_true

theorem coe_false : ↑false = False := by simp
#print axioms coe_false

theorem coe_true : ↑true = True := by simp
#print axioms coe_true

theorem coe_sort_false : (false : Prop) = False := by simp
#print axioms coe_sort_false

theorem coe_sort_true : (true : Prop) = True := by simp
#print axioms coe_sort_true

theorem decide_iff (p : Prop) [d : Decidable p] : decide p = true ↔ p := by simp
#print axioms decide_iff

theorem decide_true {p : Prop} [Decidable p] : p → decide p :=
#print axioms decide_true
  (decide_iff p).2

theorem of_decide_true {p : Prop} [Decidable p] : decide p → p :=
#print axioms of_decide_true
  (decide_iff p).1

theorem bool_iff_false {b : Bool} : ¬b ↔ b = false := by grind
#print axioms bool_iff_false

theorem bool_eq_false {b : Bool} : ¬b → b = false :=
#print axioms bool_eq_false
  bool_iff_false.1

theorem decide_false_iff (p : Prop) {_ : Decidable p} : decide p = false ↔ ¬p :=
#print axioms decide_false_iff
  bool_iff_false.symm.trans (not_congr (decide_iff _))

theorem decide_false {p : Prop} [Decidable p] : ¬p → decide p = false :=
#print axioms decide_false
  (decide_false_iff p).2

theorem of_decide_false {p : Prop} [Decidable p] : decide p = false → ¬p :=
#print axioms of_decide_false
  (decide_false_iff p).1

theorem decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q :=
#print axioms decide_congr
  decide_eq_decide.mpr h

theorem coe_xor_iff (a b : Bool) : xor a b ↔ Xor' (a = true) (b = true) := by grind
#print axioms coe_xor_iff

end

theorem dichotomy (b : Bool) : b = false ∨ b = true := by grind
#print axioms dichotomy

theorem not_ne_id : not ≠ id := fun h ↦ false_ne_true <| congrFun h true
#print axioms not_ne_id

theorem or_inl {a b : Bool} (H : a) : a || b := by simp [H]
#print axioms or_inl

theorem or_inr {a b : Bool} (H : b) : a || b := by grind
#print axioms or_inr

theorem and_elim_left : ∀ {a b : Bool}, a && b → a := by decide
#print axioms and_elim_left

theorem and_intro : ∀ {a b : Bool}, a → b → a && b := by decide
#print axioms and_intro

theorem and_elim_right : ∀ {a b : Bool}, a && b → b := by decide
#print axioms and_elim_right

lemma eq_not_iff : ∀ {a b : Bool}, a = !b ↔ a ≠ b := by decide
#print axioms eq_not_iff

lemma not_eq_iff : ∀ {a b : Bool}, !a = b ↔ a ≠ b := by decide
#print axioms not_eq_iff

theorem ne_not {a b : Bool} : a ≠ !b ↔ a = b :=
#print axioms ne_not
  not_eq_not

lemma not_ne_self : ∀ b : Bool, (!b) ≠ b := by decide
#print axioms not_ne_self

lemma self_ne_not : ∀ b : Bool, b ≠ !b := by decide
#print axioms self_ne_not

lemma eq_or_eq_not : ∀ a b, a = b ∨ a = !b := by decide
#print axioms eq_or_eq_not

-- TODO naming issue: these two `not` are different.
theorem not_iff_not : ∀ {b : Bool}, !b ↔ ¬b := by simp
#print axioms not_iff_not

theorem eq_true_of_not_eq_false' {a : Bool} : !a = false → a = true := by grind
#print axioms eq_true_of_not_eq_false

theorem eq_false_of_not_eq_true' {a : Bool} : !a = true → a = false := by grind
#print axioms eq_false_of_not_eq_true

theorem bne_eq_xor : bne = xor := by constructor
#print axioms bne_eq_xor

attribute [simp] xor_assoc

theorem xor_iff_ne : ∀ {x y : Bool}, xor x y = true ↔ x ≠ y := by decide
#print axioms xor_iff_ne

/-! ### De Morgan's laws for Booleans -/

instance linearOrder : LinearOrder Bool where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_total := by decide
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance
  lt_iff_le_not_ge := by decide
  max_def := by decide
  min_def := by decide

theorem lt_iff : ∀ {x y : Bool}, x < y ↔ x = false ∧ y = true := by decide
#print axioms lt_iff

@[simp]
theorem false_lt_true : false < true :=
#print axioms false_lt_true
  lt_iff.2 ⟨rfl, rfl⟩

theorem le_iff_imp : ∀ {x y : Bool}, x ≤ y ↔ x → y := by decide
#print axioms le_iff_imp

theorem and_le_left : ∀ x y : Bool, (x && y) ≤ x := by decide
#print axioms and_le_left

theorem and_le_right : ∀ x y : Bool, (x && y) ≤ y := by decide
#print axioms and_le_right

theorem le_and : ∀ {x y z : Bool}, x ≤ y → x ≤ z → x ≤ (y && z) := by decide
#print axioms le_and

theorem left_le_or : ∀ x y : Bool, x ≤ (x || y) := by decide
#print axioms left_le_or

theorem right_le_or : ∀ x y : Bool, y ≤ (x || y) := by decide
#print axioms right_le_or

theorem or_le : ∀ {x y z}, x ≤ z → y ≤ z → (x || y) ≤ z := by decide
#print axioms or_le

/-- convert a `ℕ` to a `Bool`, `0 -> false`, everything else -> `true` -/
def ofNat (n : Nat) : Bool :=
  decide (n ≠ 0)

@[simp, grind =]
theorem ofNat_zero : ofNat 0 = false := rfl
#print axioms ofNat_zero

@[simp, grind =]
theorem ofNat_add_one {n : Nat} : ofNat (n + 1) = true := rfl
#print axioms ofNat_add_one

@[simp] lemma toNat_beq_zero (b : Bool) : (b.toNat == 0) = !b := by grind
@[simp] lemma toNat_bne_zero (b : Bool) : (b.toNat != 0) = b := by simp [bne]
@[simp] lemma toNat_beq_one (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl
@[simp] lemma toNat_bne_one (b : Bool) : (b.toNat != 1) = !b := by simp [bne]

theorem ofNat_le_ofNat {n m : Nat} (h : n ≤ m) : ofNat n ≤ ofNat m := by
#print axioms ofNat_le_ofNat
  simp only [ofNat, ne_eq, _root_.decide_not]
  cases Nat.decEq n 0 with
  | isTrue hn => grind [Bool.false_le]
  | isFalse hn => cases Nat.decEq m 0 with grind [Bool.le_true]

theorem toNat_le_toNat {b₀ b₁ : Bool} (h : b₀ ≤ b₁) : toNat b₀ ≤ toNat b₁ := by
#print axioms toNat_le_toNat
  cases b₀ <;> cases b₁ <;> simp_all +decide

theorem ofNat_toNat (b : Bool) : ofNat (toNat b) = b := by grind [cases Bool]
#print axioms ofNat_toNat

@[simp]
theorem injective_iff {α : Sort*} {f : Bool → α} : Function.Injective f ↔ f false ≠ f true :=
#print axioms injective_iff
  ⟨fun Hinj Heq ↦ false_ne_true (Hinj Heq), fun H x y ↦ by grind [cases Bool]⟩

/-- **Kaminski's Equation** -/
theorem apply_apply_apply (f : Bool → Bool) (x : Bool) : f (f (f x)) = f x := by
#print axioms apply_apply_apply
  cases h₁ : f true <;> cases h₂ : f false <;> grind [cases Bool]

/-- `xor3 x y c` is `((x XOR y) XOR c)`. -/
protected def xor3 (x y c : Bool) :=
  xor (xor x y) c

/-- `carry x y c` is `x && y || x && c || y && c`. -/
protected def carry (x y c : Bool) :=
  x && y || x && c || y && c

end Bool

#print axioms true_eq_false_eq_False
#print axioms false_eq_true_eq_False
#print axioms eq_false_eq_not_eq_true
#print axioms eq_true_eq_not_eq_false
#print axioms eq_false_of_not_eq_true
#print axioms eq_true_of_not_eq_false
#print axioms and_eq_true_eq_eq_true_and_eq_true
#print axioms or_eq_true_eq_eq_true_or_eq_true
#print axioms not_eq_true_eq_eq_false
#print axioms and_eq_false_eq_eq_false_or_eq_false
#print axioms or_eq_false_eq_eq_false_and_eq_false
#print axioms not_eq_false_eq_eq_true
#print axioms coe_false
#print axioms coe_true
#print axioms coe_sort_false
#print axioms coe_sort_true
#print axioms decide_iff
#print axioms decide_true
#print axioms of_decide_true
#print axioms bool_iff_false
#print axioms bool_eq_false
#print axioms decide_false_iff
#print axioms decide_false
#print axioms of_decide_false
#print axioms decide_congr
#print axioms coe_xor_iff
#print axioms dichotomy
#print axioms not_ne_id
#print axioms or_inl
#print axioms or_inr
#print axioms and_elim_left
#print axioms and_intro
#print axioms and_elim_right
#print axioms eq_not_iff
#print axioms not_eq_iff
#print axioms ne_not
#print axioms not_ne_self
#print axioms self_ne_not
#print axioms eq_or_eq_not
#print axioms not_iff_not
#print axioms eq_true_of_not_eq_false'
#print axioms eq_false_of_not_eq_true'
#print axioms bne_eq_xor
#print axioms xor_iff_ne
#print axioms linearOrder
#print axioms lt_iff
#print axioms false_lt_true
#print axioms le_iff_imp
#print axioms and_le_left
#print axioms and_le_right
#print axioms le_and
#print axioms left_le_or
#print axioms right_le_or
#print axioms or_le
#print axioms ofNat
#print axioms ofNat_zero
#print axioms ofNat_add_one
#print axioms ofNat_le_ofNat
#print axioms toNat_le_toNat
#print axioms ofNat_toNat
#print axioms injective_iff
#print axioms apply_apply_apply
#print axioms xor3
#print axioms carry
