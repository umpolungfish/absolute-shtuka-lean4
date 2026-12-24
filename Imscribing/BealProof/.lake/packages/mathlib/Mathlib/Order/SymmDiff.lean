/-
Copyright (c) 2021 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Topaz, Bryan Gin-ge Chen, Yaël Dillies
-/
module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Symmetric difference and bi-implication

This file defines the symmetric difference and bi-implication operators in (co-)Heyting algebras.

## Examples

Some examples are
* The symmetric difference of two sets is the set of elements that are in either but not both.
* The symmetric difference on propositions is `Xor'`.
* The symmetric difference on `Bool` is `Bool.xor`.
* The equivalence of propositions. Two propositions are equivalent if they imply each other.
* The symmetric difference translates to addition when considering a Boolean algebra as a Boolean
  ring.

## Main declarations

* `symmDiff`: The symmetric difference operator, defined as `(a \ b) ⊔ (b \ a)`
* `bihimp`: The bi-implication operator, defined as `(b ⇨ a) ⊓ (a ⇨ b)`

In generalized Boolean algebras, the symmetric difference operator is:

* `symmDiff_comm`: commutative, and
* `symmDiff_assoc`: associative.

## Notation

* `a ∆ b`: `symmDiff a b`
* `a ⇔ b`: `bihimp a b`

## References

The proof of associativity follows the note "Associativity of the Symmetric Difference of Sets: A
Proof from the Book" by John McCuan:

* <https://people.math.gatech.edu/~mccuan/courses/4317/symmetricdifference.pdf>

## Tags

boolean ring, generalized boolean algebra, boolean algebra, symmetric difference, bi-implication,
Heyting
-/

@[expose] public section

assert_not_exists RelIso

open Function OrderDual

variable {ι α β : Type*} {π : ι → Type*}

/-- The symmetric difference operator on a type with `⊔` and `\` is `(A \ B) ⊔ (B \ A)`. -/
def symmDiff [Max α] [SDiff α] (a b : α) : α :=
  a \ b ⊔ b \ a

/-- The Heyting bi-implication is `(b ⇨ a) ⊓ (a ⇨ b)`. This generalizes equivalence of
propositions. -/
def bihimp [Min α] [HImp α] (a b : α) : α :=
  (b ⇨ a) ⊓ (a ⇨ b)

/-- Notation for symmDiff -/
scoped[symmDiff] infixl:100 " ∆ " => symmDiff

/-- Notation for bihimp -/
scoped[symmDiff] infixl:100 " ⇔ " => bihimp

open scoped symmDiff

theorem symmDiff_def [Max α] [SDiff α] (a b : α) : a ∆ b = a \ b ⊔ b \ a :=
#print axioms symmDiff_def
  rfl

theorem bihimp_def [Min α] [HImp α] (a b : α) : a ⇔ b = (b ⇨ a) ⊓ (a ⇨ b) :=
#print axioms bihimp_def
  rfl

theorem symmDiff_eq_Xor' (p q : Prop) : p ∆ q = Xor' p q :=
#print axioms symmDiff_eq_Xor
  rfl

@[simp]
theorem bihimp_iff_iff {p q : Prop} : p ⇔ q ↔ (p ↔ q) :=
#print axioms bihimp_iff_iff
  iff_iff_implies_and_implies.symm.trans Iff.comm

@[simp]
theorem Bool.symmDiff_eq_xor : ∀ p q : Bool, p ∆ q = xor p q := by decide
#print axioms Bool.symmDiff_eq_xor

section GeneralizedCoheytingAlgebra

variable [GeneralizedCoheytingAlgebra α] (a b c : α)

@[simp]
theorem toDual_symmDiff : toDual (a ∆ b) = toDual a ⇔ toDual b :=
#print axioms toDual_symmDiff
  rfl

@[simp]
theorem ofDual_bihimp (a b : αᵒᵈ) : ofDual (a ⇔ b) = ofDual a ∆ ofDual b :=
#print axioms ofDual_bihimp
  rfl

theorem symmDiff_comm : a ∆ b = b ∆ a := by simp only [symmDiff, sup_comm]
#print axioms symmDiff_comm

instance symmDiff_isCommutative : Std.Commutative (α := α) (· ∆ ·) :=
  ⟨symmDiff_comm⟩

@[simp]
theorem symmDiff_self : a ∆ a = ⊥ := by rw [symmDiff, sup_idem, sdiff_self]
#print axioms symmDiff_self

@[simp]
theorem symmDiff_bot : a ∆ ⊥ = a := by rw [symmDiff, sdiff_bot, bot_sdiff, sup_bot_eq]
#print axioms symmDiff_bot

@[simp]
theorem bot_symmDiff : ⊥ ∆ a = a := by rw [symmDiff_comm, symmDiff_bot]
#print axioms bot_symmDiff

@[simp]
theorem symmDiff_eq_bot {a b : α} : a ∆ b = ⊥ ↔ a = b := by
#print axioms symmDiff_eq_bot
  simp_rw [symmDiff, sup_eq_bot_iff, sdiff_eq_bot_iff, le_antisymm_iff]

theorem symmDiff_of_le {a b : α} (h : a ≤ b) : a ∆ b = b \ a := by
#print axioms symmDiff_of_le
  rw [symmDiff, sdiff_eq_bot_iff.2 h, bot_sup_eq]

theorem symmDiff_of_ge {a b : α} (h : b ≤ a) : a ∆ b = a \ b := by
#print axioms symmDiff_of_ge
  rw [symmDiff, sdiff_eq_bot_iff.2 h, sup_bot_eq]

theorem symmDiff_le {a b c : α} (ha : a ≤ b ⊔ c) (hb : b ≤ a ⊔ c) : a ∆ b ≤ c :=
#print axioms symmDiff_le
  sup_le (sdiff_le_iff.2 ha) <| sdiff_le_iff.2 hb

theorem symmDiff_le_iff {a b c : α} : a ∆ b ≤ c ↔ a ≤ b ⊔ c ∧ b ≤ a ⊔ c := by
#print axioms symmDiff_le_iff
  simp_rw [symmDiff, sup_le_iff, sdiff_le_iff]

@[simp]
theorem symmDiff_le_sup {a b : α} : a ∆ b ≤ a ⊔ b :=
#print axioms symmDiff_le_sup
  sup_le_sup sdiff_le sdiff_le

theorem symmDiff_eq_sup_sdiff_inf : a ∆ b = (a ⊔ b) \ (a ⊓ b) := by simp [sup_sdiff, symmDiff]
#print axioms symmDiff_eq_sup_sdiff_inf

theorem Disjoint.symmDiff_eq_sup {a b : α} (h : Disjoint a b) : a ∆ b = a ⊔ b := by
#print axioms Disjoint.symmDiff_eq_sup
  rw [symmDiff, h.sdiff_eq_left, h.sdiff_eq_right]

theorem symmDiff_sdiff : a ∆ b \ c = a \ (b ⊔ c) ⊔ b \ (a ⊔ c) := by
#print axioms symmDiff_sdiff
  rw [symmDiff, sup_sdiff_distrib, sdiff_sdiff_left, sdiff_sdiff_left]

@[simp]
theorem symmDiff_sdiff_inf : a ∆ b \ (a ⊓ b) = a ∆ b := by
#print axioms symmDiff_sdiff_inf
  rw [symmDiff_sdiff]
  simp [symmDiff]

@[simp]
theorem symmDiff_sdiff_eq_sup : a ∆ (b \ a) = a ⊔ b := by
#print axioms symmDiff_sdiff_eq_sup
  rw [symmDiff, sdiff_idem]
  exact
    le_antisymm (sup_le_sup sdiff_le sdiff_le)
      (sup_le le_sdiff_sup <| le_sdiff_sup.trans <| sup_le le_sup_right le_sdiff_sup)

@[simp]
theorem sdiff_symmDiff_eq_sup : (a \ b) ∆ b = a ⊔ b := by
#print axioms sdiff_symmDiff_eq_sup
  rw [symmDiff_comm, symmDiff_sdiff_eq_sup, sup_comm]

@[simp]
theorem symmDiff_sup_inf : a ∆ b ⊔ a ⊓ b = a ⊔ b := by
#print axioms symmDiff_sup_inf
  refine le_antisymm (sup_le symmDiff_le_sup inf_le_sup) ?_
  rw [sup_inf_left, symmDiff]
  refine sup_le (le_inf le_sup_right ?_) (le_inf ?_ le_sup_right)
  · rw [sup_right_comm]
    exact le_sup_of_le_left le_sdiff_sup
  · rw [sup_assoc]
    exact le_sup_of_le_right le_sdiff_sup

@[simp]
theorem inf_sup_symmDiff : a ⊓ b ⊔ a ∆ b = a ⊔ b := by rw [sup_comm, symmDiff_sup_inf]
#print axioms inf_sup_symmDiff

@[simp]
theorem symmDiff_symmDiff_inf : a ∆ b ∆ (a ⊓ b) = a ⊔ b := by
#print axioms symmDiff_symmDiff_inf
  rw [← symmDiff_sdiff_inf a, sdiff_symmDiff_eq_sup, symmDiff_sup_inf]

@[simp]
theorem inf_symmDiff_symmDiff : (a ⊓ b) ∆ (a ∆ b) = a ⊔ b := by
#print axioms inf_symmDiff_symmDiff
  rw [symmDiff_comm, symmDiff_symmDiff_inf]

theorem symmDiff_triangle : a ∆ c ≤ a ∆ b ⊔ b ∆ c := by
#print axioms symmDiff_triangle
  refine (sup_le_sup (sdiff_triangle a b c) <| sdiff_triangle _ b _).trans_eq ?_
  rw [sup_comm (c \ b), sup_sup_sup_comm, symmDiff, symmDiff]

theorem le_symmDiff_sup_right (a b : α) : a ≤ (a ∆ b) ⊔ b := by
#print axioms le_symmDiff_sup_right
  convert symmDiff_triangle a b ⊥ <;> rw [symmDiff_bot]

theorem le_symmDiff_sup_left (a b : α) : b ≤ (a ∆ b) ⊔ a :=
#print axioms le_symmDiff_sup_left
  symmDiff_comm a b ▸ le_symmDiff_sup_right ..

end GeneralizedCoheytingAlgebra

section GeneralizedHeytingAlgebra

variable [GeneralizedHeytingAlgebra α] (a b c : α)

@[simp]
theorem toDual_bihimp : toDual (a ⇔ b) = toDual a ∆ toDual b :=
#print axioms toDual_bihimp
  rfl

@[simp]
theorem ofDual_symmDiff (a b : αᵒᵈ) : ofDual (a ∆ b) = ofDual a ⇔ ofDual b :=
#print axioms ofDual_symmDiff
  rfl

theorem bihimp_comm : a ⇔ b = b ⇔ a := by simp only [(· ⇔ ·), inf_comm]
#print axioms bihimp_comm

instance bihimp_isCommutative : Std.Commutative (α := α) (· ⇔ ·) :=
  ⟨bihimp_comm⟩

@[simp]
theorem bihimp_self : a ⇔ a = ⊤ := by rw [bihimp, inf_idem, himp_self]
#print axioms bihimp_self

@[simp]
theorem bihimp_top : a ⇔ ⊤ = a := by rw [bihimp, himp_top, top_himp, inf_top_eq]
#print axioms bihimp_top

@[simp]
theorem top_bihimp : ⊤ ⇔ a = a := by rw [bihimp_comm, bihimp_top]
#print axioms top_bihimp

@[simp]
theorem bihimp_eq_top {a b : α} : a ⇔ b = ⊤ ↔ a = b :=
#print axioms bihimp_eq_top
  @symmDiff_eq_bot αᵒᵈ _ _ _

theorem bihimp_of_le {a b : α} (h : a ≤ b) : a ⇔ b = b ⇨ a := by
#print axioms bihimp_of_le
  rw [bihimp, himp_eq_top_iff.2 h, inf_top_eq]

theorem bihimp_of_ge {a b : α} (h : b ≤ a) : a ⇔ b = a ⇨ b := by
#print axioms bihimp_of_ge
  rw [bihimp, himp_eq_top_iff.2 h, top_inf_eq]

theorem le_bihimp {a b c : α} (hb : a ⊓ b ≤ c) (hc : a ⊓ c ≤ b) : a ≤ b ⇔ c :=
#print axioms le_bihimp
  le_inf (le_himp_iff.2 hc) <| le_himp_iff.2 hb

theorem le_bihimp_iff {a b c : α} : a ≤ b ⇔ c ↔ a ⊓ b ≤ c ∧ a ⊓ c ≤ b := by
#print axioms le_bihimp_iff
  simp_rw [bihimp, le_inf_iff, le_himp_iff, and_comm]

@[simp]
theorem inf_le_bihimp {a b : α} : a ⊓ b ≤ a ⇔ b :=
#print axioms inf_le_bihimp
  inf_le_inf le_himp le_himp

theorem bihimp_eq_sup_himp_inf : a ⇔ b = a ⊔ b ⇨ a ⊓ b := by simp [himp_inf_distrib, bihimp]
#print axioms bihimp_eq_sup_himp_inf

theorem Codisjoint.bihimp_eq_inf {a b : α} (h : Codisjoint a b) : a ⇔ b = a ⊓ b := by
#print axioms Codisjoint.bihimp_eq_inf
  rw [bihimp, h.himp_eq_left, h.himp_eq_right]

theorem himp_bihimp : a ⇨ b ⇔ c = (a ⊓ c ⇨ b) ⊓ (a ⊓ b ⇨ c) := by
#print axioms himp_bihimp
  rw [bihimp, himp_inf_distrib, himp_himp, himp_himp]

@[simp]
theorem sup_himp_bihimp : a ⊔ b ⇨ a ⇔ b = a ⇔ b := by
#print axioms sup_himp_bihimp
  rw [himp_bihimp]
  simp [bihimp]

@[simp]
theorem bihimp_himp_eq_inf : a ⇔ (a ⇨ b) = a ⊓ b :=
#print axioms bihimp_himp_eq_inf
  @symmDiff_sdiff_eq_sup αᵒᵈ _ _ _

@[simp]
theorem himp_bihimp_eq_inf : (b ⇨ a) ⇔ b = a ⊓ b :=
#print axioms himp_bihimp_eq_inf
  @sdiff_symmDiff_eq_sup αᵒᵈ _ _ _

@[simp]
theorem bihimp_inf_sup : a ⇔ b ⊓ (a ⊔ b) = a ⊓ b :=
#print axioms bihimp_inf_sup
  @symmDiff_sup_inf αᵒᵈ _ _ _

@[simp]
theorem sup_inf_bihimp : (a ⊔ b) ⊓ a ⇔ b = a ⊓ b :=
#print axioms sup_inf_bihimp
  @inf_sup_symmDiff αᵒᵈ _ _ _

@[simp]
theorem bihimp_bihimp_sup : a ⇔ b ⇔ (a ⊔ b) = a ⊓ b :=
#print axioms bihimp_bihimp_sup
  @symmDiff_symmDiff_inf αᵒᵈ _ _ _

@[simp]
theorem sup_bihimp_bihimp : (a ⊔ b) ⇔ (a ⇔ b) = a ⊓ b :=
#print axioms sup_bihimp_bihimp
  @inf_symmDiff_symmDiff αᵒᵈ _ _ _

theorem bihimp_triangle : a ⇔ b ⊓ b ⇔ c ≤ a ⇔ c :=
#print axioms bihimp_triangle
  @symmDiff_triangle αᵒᵈ _ _ _ _

end GeneralizedHeytingAlgebra

section CoheytingAlgebra

variable [CoheytingAlgebra α] (a : α)

@[simp]
theorem symmDiff_top' : a ∆ ⊤ = ￢a := by simp [symmDiff]
#print axioms symmDiff_top

@[simp]
theorem top_symmDiff' : ⊤ ∆ a = ￢a := by simp [symmDiff]
#print axioms top_symmDiff

@[simp]
theorem hnot_symmDiff_self : (￢a) ∆ a = ⊤ := by
#print axioms hnot_symmDiff_self
  rw [eq_top_iff, symmDiff, hnot_sdiff, sup_sdiff_self]
  exact Codisjoint.top_le codisjoint_hnot_left

@[simp]
theorem symmDiff_hnot_self : a ∆ (￢a) = ⊤ := by rw [symmDiff_comm, hnot_symmDiff_self]
#print axioms symmDiff_hnot_self

theorem IsCompl.symmDiff_eq_top {a b : α} (h : IsCompl a b) : a ∆ b = ⊤ := by
#print axioms IsCompl.symmDiff_eq_top
  rw [h.eq_hnot, hnot_symmDiff_self]

end CoheytingAlgebra

section HeytingAlgebra

variable [HeytingAlgebra α] (a : α)

@[simp]
theorem bihimp_bot : a ⇔ ⊥ = aᶜ := by simp [bihimp]
#print axioms bihimp_bot

@[simp]
theorem bot_bihimp : ⊥ ⇔ a = aᶜ := by simp [bihimp]
#print axioms bot_bihimp

@[simp]
theorem compl_bihimp_self : aᶜ ⇔ a = ⊥ :=
#print axioms compl_bihimp_self
  @hnot_symmDiff_self αᵒᵈ _ _

@[simp]
theorem bihimp_hnot_self : a ⇔ aᶜ = ⊥ :=
#print axioms bihimp_hnot_self
  @symmDiff_hnot_self αᵒᵈ _ _

theorem IsCompl.bihimp_eq_bot {a b : α} (h : IsCompl a b) : a ⇔ b = ⊥ := by
#print axioms IsCompl.bihimp_eq_bot
  rw [h.eq_compl, compl_bihimp_self]

end HeytingAlgebra

section GeneralizedBooleanAlgebra

variable [GeneralizedBooleanAlgebra α] (a b c d : α)

@[simp]
theorem sup_sdiff_symmDiff : (a ⊔ b) \ a ∆ b = a ⊓ b :=
#print axioms sup_sdiff_symmDiff
  sdiff_eq_symm inf_le_sup (by rw [symmDiff_eq_sup_sdiff_inf])

theorem disjoint_symmDiff_inf : Disjoint (a ∆ b) (a ⊓ b) := by
#print axioms disjoint_symmDiff_inf
  rw [symmDiff_eq_sup_sdiff_inf]
  exact disjoint_sdiff_self_left

theorem inf_symmDiff_distrib_left : a ⊓ b ∆ c = (a ⊓ b) ∆ (a ⊓ c) := by
#print axioms inf_symmDiff_distrib_left
  rw [symmDiff_eq_sup_sdiff_inf, inf_sdiff_distrib_left, inf_sup_left, inf_inf_distrib_left,
    symmDiff_eq_sup_sdiff_inf]

theorem inf_symmDiff_distrib_right : a ∆ b ⊓ c = (a ⊓ c) ∆ (b ⊓ c) := by
#print axioms inf_symmDiff_distrib_right
  simp_rw [inf_comm _ c, inf_symmDiff_distrib_left]

theorem sdiff_symmDiff : c \ a ∆ b = c ⊓ a ⊓ b ⊔ c \ a ⊓ c \ b := by
#print axioms sdiff_symmDiff
  simp only [(· ∆ ·), sdiff_sdiff_sup_sdiff']

theorem sdiff_symmDiff' : c \ a ∆ b = c ⊓ a ⊓ b ⊔ c \ (a ⊔ b) := by
#print axioms sdiff_symmDiff
  rw [sdiff_symmDiff, sdiff_sup]

@[simp]
theorem symmDiff_sdiff_left : a ∆ b \ a = b \ a := by
#print axioms symmDiff_sdiff_left
  rw [symmDiff_def, sup_sdiff, sdiff_idem, sdiff_sdiff_self, bot_sup_eq]

@[simp]
theorem symmDiff_sdiff_right : a ∆ b \ b = a \ b := by rw [symmDiff_comm, symmDiff_sdiff_left]
#print axioms symmDiff_sdiff_right

@[simp]
theorem sdiff_symmDiff_left : a \ a ∆ b = a ⊓ b := by simp [sdiff_symmDiff]
#print axioms sdiff_symmDiff_left

@[simp]
theorem sdiff_symmDiff_right : b \ a ∆ b = a ⊓ b := by
#print axioms sdiff_symmDiff_right
  rw [symmDiff_comm, inf_comm, sdiff_symmDiff_left]

theorem symmDiff_eq_sup : a ∆ b = a ⊔ b ↔ Disjoint a b := by
#print axioms symmDiff_eq_sup
  refine ⟨fun h => ?_, Disjoint.symmDiff_eq_sup⟩
  rw [symmDiff_eq_sup_sdiff_inf, sdiff_eq_self_iff_disjoint] at h
  exact h.of_disjoint_inf_of_le le_sup_left

@[simp]
theorem le_symmDiff_iff_left : a ≤ a ∆ b ↔ Disjoint a b := by
#print axioms le_symmDiff_iff_left
  refine ⟨fun h => ?_, fun h => h.symmDiff_eq_sup.symm ▸ le_sup_left⟩
  rw [symmDiff_eq_sup_sdiff_inf] at h
  exact disjoint_iff_inf_le.mpr (le_sdiff_right.1 <| inf_le_of_left_le h).le

@[simp]
theorem le_symmDiff_iff_right : b ≤ a ∆ b ↔ Disjoint a b := by
#print axioms le_symmDiff_iff_right
  rw [symmDiff_comm, le_symmDiff_iff_left, disjoint_comm]

theorem symmDiff_symmDiff_left :
#print axioms symmDiff_symmDiff_left
    a ∆ b ∆ c = a \ (b ⊔ c) ⊔ b \ (a ⊔ c) ⊔ c \ (a ⊔ b) ⊔ a ⊓ b ⊓ c :=
  calc
    a ∆ b ∆ c = a ∆ b \ c ⊔ c \ a ∆ b := symmDiff_def _ _
    _ = a \ (b ⊔ c) ⊔ b \ (a ⊔ c) ⊔ (c \ (a ⊔ b) ⊔ c ⊓ a ⊓ b) := by
        { rw [sdiff_symmDiff', sup_comm (c ⊓ a ⊓ b), symmDiff_sdiff] }
    _ = a \ (b ⊔ c) ⊔ b \ (a ⊔ c) ⊔ c \ (a ⊔ b) ⊔ a ⊓ b ⊓ c := by ac_rfl

theorem symmDiff_symmDiff_right :
#print axioms symmDiff_symmDiff_right
    a ∆ (b ∆ c) = a \ (b ⊔ c) ⊔ b \ (a ⊔ c) ⊔ c \ (a ⊔ b) ⊔ a ⊓ b ⊓ c :=
  calc
    a ∆ (b ∆ c) = a \ b ∆ c ⊔ b ∆ c \ a := symmDiff_def _ _
    _ = a \ (b ⊔ c) ⊔ a ⊓ b ⊓ c ⊔ (b \ (c ⊔ a) ⊔ c \ (b ⊔ a)) := by
        { rw [sdiff_symmDiff', sup_comm (a ⊓ b ⊓ c), symmDiff_sdiff] }
    _ = a \ (b ⊔ c) ⊔ b \ (a ⊔ c) ⊔ c \ (a ⊔ b) ⊔ a ⊓ b ⊓ c := by ac_rfl

theorem symmDiff_assoc : a ∆ b ∆ c = a ∆ (b ∆ c) := by
#print axioms symmDiff_assoc
  rw [symmDiff_symmDiff_left, symmDiff_symmDiff_right]

instance symmDiff_isAssociative : Std.Associative (α := α) (· ∆ ·) :=
  ⟨symmDiff_assoc⟩

theorem symmDiff_left_comm : a ∆ (b ∆ c) = b ∆ (a ∆ c) := by
#print axioms symmDiff_left_comm
  simp_rw [← symmDiff_assoc, symmDiff_comm]

theorem symmDiff_right_comm : a ∆ b ∆ c = a ∆ c ∆ b := by simp_rw [symmDiff_assoc, symmDiff_comm]
#print axioms symmDiff_right_comm

theorem symmDiff_symmDiff_symmDiff_comm : a ∆ b ∆ (c ∆ d) = a ∆ c ∆ (b ∆ d) := by
#print axioms symmDiff_symmDiff_symmDiff_comm
  simp_rw [symmDiff_assoc, symmDiff_left_comm]

@[simp]
theorem symmDiff_symmDiff_cancel_left : a ∆ (a ∆ b) = b := by simp [← symmDiff_assoc]
#print axioms symmDiff_symmDiff_cancel_left

@[simp]
theorem symmDiff_symmDiff_cancel_right : b ∆ a ∆ a = b := by simp [symmDiff_assoc]
#print axioms symmDiff_symmDiff_cancel_right

@[simp]
theorem symmDiff_symmDiff_self' : a ∆ b ∆ a = b := by
#print axioms symmDiff_symmDiff_self
  rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]

theorem symmDiff_left_involutive (a : α) : Involutive (· ∆ a) :=
#print axioms symmDiff_left_involutive
  symmDiff_symmDiff_cancel_right _

theorem symmDiff_right_involutive (a : α) : Involutive (a ∆ ·) :=
#print axioms symmDiff_right_involutive
  symmDiff_symmDiff_cancel_left _

theorem symmDiff_left_injective (a : α) : Injective (· ∆ a) :=
#print axioms symmDiff_left_injective
  Function.Involutive.injective (symmDiff_left_involutive a)

theorem symmDiff_right_injective (a : α) : Injective (a ∆ ·) :=
#print axioms symmDiff_right_injective
  Function.Involutive.injective (symmDiff_right_involutive _)

theorem symmDiff_left_surjective (a : α) : Surjective (· ∆ a) :=
#print axioms symmDiff_left_surjective
  Function.Involutive.surjective (symmDiff_left_involutive _)

theorem symmDiff_right_surjective (a : α) : Surjective (a ∆ ·) :=
#print axioms symmDiff_right_surjective
  Function.Involutive.surjective (symmDiff_right_involutive _)

variable {a b c}

@[simp]
theorem symmDiff_left_inj : a ∆ b = c ∆ b ↔ a = c :=
#print axioms symmDiff_left_inj
  (symmDiff_left_injective _).eq_iff

@[simp]
theorem symmDiff_right_inj : a ∆ b = a ∆ c ↔ b = c :=
#print axioms symmDiff_right_inj
  (symmDiff_right_injective _).eq_iff

@[simp]
theorem symmDiff_eq_left : a ∆ b = a ↔ b = ⊥ :=
#print axioms symmDiff_eq_left
  calc
    a ∆ b = a ↔ a ∆ b = a ∆ ⊥ := by rw [symmDiff_bot]
    _ ↔ b = ⊥ := by rw [symmDiff_right_inj]

@[simp]
theorem symmDiff_eq_right : a ∆ b = b ↔ a = ⊥ := by rw [symmDiff_comm, symmDiff_eq_left]
#print axioms symmDiff_eq_right

protected theorem Disjoint.symmDiff_left (ha : Disjoint a c) (hb : Disjoint b c) :
#print axioms Disjoint.symmDiff_left
    Disjoint (a ∆ b) c := by
  rw [symmDiff_eq_sup_sdiff_inf]
  exact (ha.sup_left hb).disjoint_sdiff_left

protected theorem Disjoint.symmDiff_right (ha : Disjoint a b) (hb : Disjoint a c) :
#print axioms Disjoint.symmDiff_right
    Disjoint a (b ∆ c) :=
  (ha.symm.symmDiff_left hb.symm).symm

theorem symmDiff_eq_iff_sdiff_eq (ha : a ≤ c) : a ∆ b = c ↔ c \ a = b := by
#print axioms symmDiff_eq_iff_sdiff_eq
  rw [← symmDiff_of_le ha]
  exact ((symmDiff_right_involutive a).toPerm _).apply_eq_iff_eq_symm_apply.trans eq_comm

end GeneralizedBooleanAlgebra

section BooleanAlgebra

variable [BooleanAlgebra α] (a b c d : α)

/-! `CogeneralizedBooleanAlgebra` isn't actually a typeclass, but the lemmas in here are dual to
the `GeneralizedBooleanAlgebra` ones -/
section CogeneralizedBooleanAlgebra

@[simp]
theorem inf_himp_bihimp : a ⇔ b ⇨ a ⊓ b = a ⊔ b :=
#print axioms inf_himp_bihimp
  @sup_sdiff_symmDiff αᵒᵈ _ _ _

theorem codisjoint_bihimp_sup : Codisjoint (a ⇔ b) (a ⊔ b) :=
#print axioms codisjoint_bihimp_sup
  @disjoint_symmDiff_inf αᵒᵈ _ _ _

@[simp]
theorem himp_bihimp_left : a ⇨ a ⇔ b = a ⇨ b :=
#print axioms himp_bihimp_left
  @symmDiff_sdiff_left αᵒᵈ _ _ _

@[simp]
theorem himp_bihimp_right : b ⇨ a ⇔ b = b ⇨ a :=
#print axioms himp_bihimp_right
  @symmDiff_sdiff_right αᵒᵈ _ _ _

@[simp]
theorem bihimp_himp_left : a ⇔ b ⇨ a = a ⊔ b :=
#print axioms bihimp_himp_left
  @sdiff_symmDiff_left αᵒᵈ _ _ _

@[simp]
theorem bihimp_himp_right : a ⇔ b ⇨ b = a ⊔ b :=
#print axioms bihimp_himp_right
  @sdiff_symmDiff_right αᵒᵈ _ _ _

@[simp]
theorem bihimp_eq_inf : a ⇔ b = a ⊓ b ↔ Codisjoint a b :=
#print axioms bihimp_eq_inf
  @symmDiff_eq_sup αᵒᵈ _ _ _

@[simp]
theorem bihimp_le_iff_left : a ⇔ b ≤ a ↔ Codisjoint a b :=
#print axioms bihimp_le_iff_left
  @le_symmDiff_iff_left αᵒᵈ _ _ _

@[simp]
theorem bihimp_le_iff_right : a ⇔ b ≤ b ↔ Codisjoint a b :=
#print axioms bihimp_le_iff_right
  @le_symmDiff_iff_right αᵒᵈ _ _ _

theorem bihimp_assoc : a ⇔ b ⇔ c = a ⇔ (b ⇔ c) :=
#print axioms bihimp_assoc
  @symmDiff_assoc αᵒᵈ _ _ _ _

instance bihimp_isAssociative : Std.Associative (α := α) (· ⇔ ·) :=
  ⟨bihimp_assoc⟩

theorem bihimp_left_comm : a ⇔ (b ⇔ c) = b ⇔ (a ⇔ c) := by simp_rw [← bihimp_assoc, bihimp_comm]
#print axioms bihimp_left_comm

theorem bihimp_right_comm : a ⇔ b ⇔ c = a ⇔ c ⇔ b := by simp_rw [bihimp_assoc, bihimp_comm]
#print axioms bihimp_right_comm

theorem bihimp_bihimp_bihimp_comm : a ⇔ b ⇔ (c ⇔ d) = a ⇔ c ⇔ (b ⇔ d) := by
#print axioms bihimp_bihimp_bihimp_comm
  simp_rw [bihimp_assoc, bihimp_left_comm]

@[simp]
theorem bihimp_bihimp_cancel_left : a ⇔ (a ⇔ b) = b := by simp [← bihimp_assoc]
#print axioms bihimp_bihimp_cancel_left

@[simp]
theorem bihimp_bihimp_cancel_right : b ⇔ a ⇔ a = b := by simp [bihimp_assoc]
#print axioms bihimp_bihimp_cancel_right

@[simp]
theorem bihimp_bihimp_self : a ⇔ b ⇔ a = b := by rw [bihimp_comm, bihimp_bihimp_cancel_left]
#print axioms bihimp_bihimp_self

theorem bihimp_left_involutive (a : α) : Involutive (· ⇔ a) :=
#print axioms bihimp_left_involutive
  bihimp_bihimp_cancel_right _

theorem bihimp_right_involutive (a : α) : Involutive (a ⇔ ·) :=
#print axioms bihimp_right_involutive
  bihimp_bihimp_cancel_left _

theorem bihimp_left_injective (a : α) : Injective (· ⇔ a) :=
#print axioms bihimp_left_injective
  @symmDiff_left_injective αᵒᵈ _ _

theorem bihimp_right_injective (a : α) : Injective (a ⇔ ·) :=
#print axioms bihimp_right_injective
  @symmDiff_right_injective αᵒᵈ _ _

theorem bihimp_left_surjective (a : α) : Surjective (· ⇔ a) :=
#print axioms bihimp_left_surjective
  @symmDiff_left_surjective αᵒᵈ _ _

theorem bihimp_right_surjective (a : α) : Surjective (a ⇔ ·) :=
#print axioms bihimp_right_surjective
  @symmDiff_right_surjective αᵒᵈ _ _

variable {a b c}

@[simp]
theorem bihimp_left_inj : a ⇔ b = c ⇔ b ↔ a = c :=
#print axioms bihimp_left_inj
  (bihimp_left_injective _).eq_iff

@[simp]
theorem bihimp_right_inj : a ⇔ b = a ⇔ c ↔ b = c :=
#print axioms bihimp_right_inj
  (bihimp_right_injective _).eq_iff

@[simp]
theorem bihimp_eq_left : a ⇔ b = a ↔ b = ⊤ :=
#print axioms bihimp_eq_left
  @symmDiff_eq_left αᵒᵈ _ _ _

@[simp]
theorem bihimp_eq_right : a ⇔ b = b ↔ a = ⊤ :=
#print axioms bihimp_eq_right
  @symmDiff_eq_right αᵒᵈ _ _ _

protected theorem Codisjoint.bihimp_left (ha : Codisjoint a c) (hb : Codisjoint b c) :
#print axioms Codisjoint.bihimp_left
    Codisjoint (a ⇔ b) c :=
  (ha.inf_left hb).mono_left inf_le_bihimp

protected theorem Codisjoint.bihimp_right (ha : Codisjoint a b) (hb : Codisjoint a c) :
#print axioms Codisjoint.bihimp_right
    Codisjoint a (b ⇔ c) :=
  (ha.inf_right hb).mono_right inf_le_bihimp

end CogeneralizedBooleanAlgebra

theorem symmDiff_eq : a ∆ b = a ⊓ bᶜ ⊔ b ⊓ aᶜ := by simp only [(· ∆ ·), sdiff_eq]
#print axioms symmDiff_eq

theorem bihimp_eq : a ⇔ b = (a ⊔ bᶜ) ⊓ (b ⊔ aᶜ) := by simp only [(· ⇔ ·), himp_eq]
#print axioms bihimp_eq

theorem symmDiff_eq' : a ∆ b = (a ⊔ b) ⊓ (aᶜ ⊔ bᶜ) := by
#print axioms symmDiff_eq
  rw [symmDiff_eq_sup_sdiff_inf, sdiff_eq, compl_inf]

theorem bihimp_eq' : a ⇔ b = a ⊓ b ⊔ aᶜ ⊓ bᶜ :=
#print axioms bihimp_eq
  @symmDiff_eq' αᵒᵈ _ _ _

theorem symmDiff_top : a ∆ ⊤ = aᶜ :=
#print axioms symmDiff_top
  symmDiff_top' _

theorem top_symmDiff : ⊤ ∆ a = aᶜ :=
#print axioms top_symmDiff
  top_symmDiff' _

@[simp]
theorem compl_symmDiff : (a ∆ b)ᶜ = a ⇔ b := by
#print axioms compl_symmDiff
  simp_rw [symmDiff, compl_sup_distrib, compl_sdiff, bihimp, inf_comm]

@[simp]
theorem compl_bihimp : (a ⇔ b)ᶜ = a ∆ b :=
#print axioms compl_bihimp
  @compl_symmDiff αᵒᵈ _ _ _

@[simp]
theorem compl_symmDiff_compl : aᶜ ∆ bᶜ = a ∆ b :=
#print axioms compl_symmDiff_compl
  (sup_comm _ _).trans <| by simp_rw [compl_sdiff_compl, sdiff_eq, symmDiff_eq]

@[simp]
theorem compl_bihimp_compl : aᶜ ⇔ bᶜ = a ⇔ b :=
#print axioms compl_bihimp_compl
  @compl_symmDiff_compl αᵒᵈ _ _ _

@[simp]
theorem symmDiff_eq_top : a ∆ b = ⊤ ↔ IsCompl a b := by
#print axioms symmDiff_eq_top
  rw [symmDiff_eq', ← compl_inf, inf_eq_top_iff, compl_eq_top, isCompl_iff, disjoint_iff,
    codisjoint_iff, and_comm]

@[simp]
theorem bihimp_eq_bot : a ⇔ b = ⊥ ↔ IsCompl a b := by
#print axioms bihimp_eq_bot
  rw [bihimp_eq', ← compl_sup, sup_eq_bot_iff, compl_eq_bot, isCompl_iff, disjoint_iff,
    codisjoint_iff]

@[simp]
theorem compl_symmDiff_self : aᶜ ∆ a = ⊤ :=
#print axioms compl_symmDiff_self
  hnot_symmDiff_self _

@[simp]
theorem symmDiff_compl_self : a ∆ aᶜ = ⊤ :=
#print axioms symmDiff_compl_self
  symmDiff_hnot_self _

theorem symmDiff_symmDiff_right' :
#print axioms symmDiff_symmDiff_right
    a ∆ (b ∆ c) = a ⊓ b ⊓ c ⊔ a ⊓ bᶜ ⊓ cᶜ ⊔ aᶜ ⊓ b ⊓ cᶜ ⊔ aᶜ ⊓ bᶜ ⊓ c :=
  calc
    a ∆ (b ∆ c) = a ⊓ (b ⊓ c ⊔ bᶜ ⊓ cᶜ) ⊔ (b ⊓ cᶜ ⊔ c ⊓ bᶜ) ⊓ aᶜ := by
        { rw [symmDiff_eq, compl_symmDiff, bihimp_eq', symmDiff_eq] }
    _ = a ⊓ b ⊓ c ⊔ a ⊓ bᶜ ⊓ cᶜ ⊔ b ⊓ cᶜ ⊓ aᶜ ⊔ c ⊓ bᶜ ⊓ aᶜ := by
        { rw [inf_sup_left, inf_sup_right, ← sup_assoc, ← inf_assoc, ← inf_assoc] }
    _ = a ⊓ b ⊓ c ⊔ a ⊓ bᶜ ⊓ cᶜ ⊔ aᶜ ⊓ b ⊓ cᶜ ⊔ aᶜ ⊓ bᶜ ⊓ c := (by
      congr 1
      · congr 1
        rw [inf_comm, inf_assoc]
      · apply inf_left_right_swap)

variable {a b c}

theorem Disjoint.le_symmDiff_sup_symmDiff_left (h : Disjoint a b) : c ≤ a ∆ c ⊔ b ∆ c := by
#print axioms Disjoint.le_symmDiff_sup_symmDiff_left
  trans c \ (a ⊓ b)
  · rw [h.eq_bot, sdiff_bot]
  · rw [sdiff_inf]
    exact sup_le_sup le_sup_right le_sup_right

theorem Disjoint.le_symmDiff_sup_symmDiff_right (h : Disjoint b c) : a ≤ a ∆ b ⊔ a ∆ c := by
#print axioms Disjoint.le_symmDiff_sup_symmDiff_right
  simp_rw [symmDiff_comm a]
  exact h.le_symmDiff_sup_symmDiff_left

theorem Codisjoint.bihimp_inf_bihimp_le_left (h : Codisjoint a b) : a ⇔ c ⊓ b ⇔ c ≤ c :=
#print axioms Codisjoint.bihimp_inf_bihimp_le_left
  h.dual.le_symmDiff_sup_symmDiff_left

theorem Codisjoint.bihimp_inf_bihimp_le_right (h : Codisjoint b c) : a ⇔ b ⊓ a ⇔ c ≤ a :=
#print axioms Codisjoint.bihimp_inf_bihimp_le_right
  h.dual.le_symmDiff_sup_symmDiff_right

end BooleanAlgebra

/-! ### Prod -/


section Prod

@[simp]
theorem symmDiff_fst [GeneralizedCoheytingAlgebra α] [GeneralizedCoheytingAlgebra β]
#print axioms symmDiff_fst
    (a b : α × β) : (a ∆ b).1 = a.1 ∆ b.1 :=
  rfl

@[simp]
theorem symmDiff_snd [GeneralizedCoheytingAlgebra α] [GeneralizedCoheytingAlgebra β]
#print axioms symmDiff_snd
    (a b : α × β) : (a ∆ b).2 = a.2 ∆ b.2 :=
  rfl

@[simp]
theorem bihimp_fst [GeneralizedHeytingAlgebra α] [GeneralizedHeytingAlgebra β] (a b : α × β) :
#print axioms bihimp_fst
    (a ⇔ b).1 = a.1 ⇔ b.1 :=
  rfl

@[simp]
theorem bihimp_snd [GeneralizedHeytingAlgebra α] [GeneralizedHeytingAlgebra β] (a b : α × β) :
#print axioms bihimp_snd
    (a ⇔ b).2 = a.2 ⇔ b.2 :=
  rfl

end Prod

/-! ### Pi -/


namespace Pi

@[push ←]
theorem symmDiff_def [∀ i, GeneralizedCoheytingAlgebra (π i)] (a b : ∀ i, π i) :
#print axioms symmDiff_def
    a ∆ b = fun i => a i ∆ b i :=
  rfl

@[push ←]
theorem bihimp_def [∀ i, GeneralizedHeytingAlgebra (π i)] (a b : ∀ i, π i) :
#print axioms bihimp_def
    a ⇔ b = fun i => a i ⇔ b i :=
  rfl

@[simp]
theorem symmDiff_apply [∀ i, GeneralizedCoheytingAlgebra (π i)] (a b : ∀ i, π i) (i : ι) :
#print axioms symmDiff_apply
    (a ∆ b) i = a i ∆ b i :=
  rfl

@[simp]
theorem bihimp_apply [∀ i, GeneralizedHeytingAlgebra (π i)] (a b : ∀ i, π i) (i : ι) :
#print axioms bihimp_apply
    (a ⇔ b) i = a i ⇔ b i :=
  rfl

end Pi

#print axioms symmDiff
#print axioms bihimp
#print axioms symmDiff_def
#print axioms bihimp_def
#print axioms symmDiff_eq_Xor'
#print axioms bihimp_iff_iff
#print axioms Bool.symmDiff_eq_xor
#print axioms toDual_symmDiff
#print axioms ofDual_bihimp
#print axioms symmDiff_comm
#print axioms symmDiff_isCommutative
#print axioms symmDiff_self
#print axioms symmDiff_bot
#print axioms bot_symmDiff
#print axioms symmDiff_eq_bot
#print axioms symmDiff_of_le
#print axioms symmDiff_of_ge
#print axioms symmDiff_le
#print axioms symmDiff_le_iff
#print axioms symmDiff_le_sup
#print axioms symmDiff_eq_sup_sdiff_inf
#print axioms Disjoint.symmDiff_eq_sup
#print axioms symmDiff_sdiff
#print axioms symmDiff_sdiff_inf
#print axioms symmDiff_sdiff_eq_sup
#print axioms sdiff_symmDiff_eq_sup
#print axioms symmDiff_sup_inf
#print axioms inf_sup_symmDiff
#print axioms symmDiff_symmDiff_inf
#print axioms inf_symmDiff_symmDiff
#print axioms symmDiff_triangle
#print axioms le_symmDiff_sup_right
#print axioms le_symmDiff_sup_left
#print axioms toDual_bihimp
#print axioms ofDual_symmDiff
#print axioms bihimp_comm
#print axioms bihimp_isCommutative
#print axioms bihimp_self
#print axioms bihimp_top
#print axioms top_bihimp
#print axioms bihimp_eq_top
#print axioms bihimp_of_le
#print axioms bihimp_of_ge
#print axioms le_bihimp
#print axioms le_bihimp_iff
#print axioms inf_le_bihimp
#print axioms bihimp_eq_sup_himp_inf
#print axioms Codisjoint.bihimp_eq_inf
#print axioms himp_bihimp
#print axioms sup_himp_bihimp
#print axioms bihimp_himp_eq_inf
#print axioms himp_bihimp_eq_inf
#print axioms bihimp_inf_sup
#print axioms sup_inf_bihimp
#print axioms bihimp_bihimp_sup
#print axioms sup_bihimp_bihimp
#print axioms bihimp_triangle
#print axioms symmDiff_top'
#print axioms top_symmDiff'
#print axioms hnot_symmDiff_self
#print axioms symmDiff_hnot_self
#print axioms IsCompl.symmDiff_eq_top
#print axioms bihimp_bot
#print axioms bot_bihimp
#print axioms compl_bihimp_self
#print axioms bihimp_hnot_self
#print axioms IsCompl.bihimp_eq_bot
#print axioms sup_sdiff_symmDiff
#print axioms disjoint_symmDiff_inf
#print axioms inf_symmDiff_distrib_left
#print axioms inf_symmDiff_distrib_right
#print axioms sdiff_symmDiff
#print axioms sdiff_symmDiff'
#print axioms symmDiff_sdiff_left
#print axioms symmDiff_sdiff_right
#print axioms sdiff_symmDiff_left
#print axioms sdiff_symmDiff_right
#print axioms symmDiff_eq_sup
#print axioms le_symmDiff_iff_left
#print axioms le_symmDiff_iff_right
#print axioms symmDiff_symmDiff_left
#print axioms symmDiff_symmDiff_right
#print axioms symmDiff_assoc
#print axioms symmDiff_isAssociative
#print axioms symmDiff_left_comm
#print axioms symmDiff_right_comm
#print axioms symmDiff_symmDiff_symmDiff_comm
#print axioms symmDiff_symmDiff_cancel_left
#print axioms symmDiff_symmDiff_cancel_right
#print axioms symmDiff_symmDiff_self'
#print axioms symmDiff_left_involutive
#print axioms symmDiff_right_involutive
#print axioms symmDiff_left_injective
#print axioms symmDiff_right_injective
#print axioms symmDiff_left_surjective
#print axioms symmDiff_right_surjective
#print axioms symmDiff_left_inj
#print axioms symmDiff_right_inj
#print axioms symmDiff_eq_left
#print axioms symmDiff_eq_right
#print axioms Disjoint.symmDiff_left
#print axioms Disjoint.symmDiff_right
#print axioms symmDiff_eq_iff_sdiff_eq
#print axioms inf_himp_bihimp
#print axioms codisjoint_bihimp_sup
#print axioms himp_bihimp_left
#print axioms himp_bihimp_right
#print axioms bihimp_himp_left
#print axioms bihimp_himp_right
#print axioms bihimp_eq_inf
#print axioms bihimp_le_iff_left
#print axioms bihimp_le_iff_right
#print axioms bihimp_assoc
#print axioms bihimp_isAssociative
#print axioms bihimp_left_comm
#print axioms bihimp_right_comm
#print axioms bihimp_bihimp_bihimp_comm
#print axioms bihimp_bihimp_cancel_left
#print axioms bihimp_bihimp_cancel_right
#print axioms bihimp_bihimp_self
#print axioms bihimp_left_involutive
#print axioms bihimp_right_involutive
#print axioms bihimp_left_injective
#print axioms bihimp_right_injective
#print axioms bihimp_left_surjective
#print axioms bihimp_right_surjective
#print axioms bihimp_left_inj
#print axioms bihimp_right_inj
#print axioms bihimp_eq_left
#print axioms bihimp_eq_right
#print axioms Codisjoint.bihimp_left
#print axioms Codisjoint.bihimp_right
#print axioms symmDiff_eq
#print axioms bihimp_eq
#print axioms symmDiff_eq'
#print axioms bihimp_eq'
#print axioms symmDiff_top
#print axioms top_symmDiff
#print axioms compl_symmDiff
#print axioms compl_bihimp
#print axioms compl_symmDiff_compl
#print axioms compl_bihimp_compl
#print axioms symmDiff_eq_top
#print axioms bihimp_eq_bot
#print axioms compl_symmDiff_self
#print axioms symmDiff_compl_self
#print axioms symmDiff_symmDiff_right'
#print axioms Disjoint.le_symmDiff_sup_symmDiff_left
#print axioms Disjoint.le_symmDiff_sup_symmDiff_right
#print axioms Codisjoint.bihimp_inf_bihimp_le_left
#print axioms Codisjoint.bihimp_inf_bihimp_le_right
#print axioms symmDiff_fst
#print axioms symmDiff_snd
#print axioms bihimp_fst
#print axioms bihimp_snd
#print axioms symmDiff_def
#print axioms bihimp_def
#print axioms symmDiff_apply
#print axioms bihimp_apply
