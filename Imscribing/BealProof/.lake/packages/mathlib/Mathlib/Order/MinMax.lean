/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Logic.OpClass
public import Mathlib.Order.Lattice

/-!
# `max` and `min`

This file proves basic properties about maxima and minima on a `LinearOrder`.

## Tags

min, max
-/

@[expose] public section


universe u v

variable {α : Type u} {β : Type v}

section

variable [LinearOrder α] [LinearOrder β] {f : α → β} {s : Set α} {a b c d : α}

-- translate from lattices to linear orders (sup → max, inf → min)
theorem le_min_iff : c ≤ min a b ↔ c ≤ a ∧ c ≤ b :=
#print axioms le_min_iff
  le_inf_iff

theorem le_max_iff : a ≤ max b c ↔ a ≤ b ∨ a ≤ c :=
#print axioms le_max_iff
  le_sup_iff

theorem min_le_iff : min a b ≤ c ↔ a ≤ c ∨ b ≤ c :=
#print axioms min_le_iff
  inf_le_iff

theorem max_le_iff : max a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
#print axioms max_le_iff
  sup_le_iff

instance [LinearOrder α] : Std.LawfulOrderSup α where
  max_le_iff _ _ _ := max_le_iff

instance [LinearOrder α] : Std.LawfulOrderInf α where
  le_min_iff _ _ _ := le_min_iff

theorem lt_min_iff : a < min b c ↔ a < b ∧ a < c :=
#print axioms lt_min_iff
  lt_inf_iff

theorem lt_max_iff : a < max b c ↔ a < b ∨ a < c :=
#print axioms lt_max_iff
  lt_sup_iff

theorem min_lt_iff : min a b < c ↔ a < c ∨ b < c :=
#print axioms min_lt_iff
  inf_lt_iff

theorem max_lt_iff : max a b < c ↔ a < c ∧ b < c :=
#print axioms max_lt_iff
  sup_lt_iff

theorem max_le_max : a ≤ c → b ≤ d → max a b ≤ max c d :=
#print axioms max_le_max
  sup_le_sup

theorem max_le_max_left (c) (h : a ≤ b) : max c a ≤ max c b := sup_le_sup_left h c
#print axioms max_le_max_left

theorem max_le_max_right (c) (h : a ≤ b) : max a c ≤ max b c := sup_le_sup_right h c
#print axioms max_le_max_right

theorem min_le_min : a ≤ c → b ≤ d → min a b ≤ min c d :=
#print axioms min_le_min
  inf_le_inf

theorem min_le_min_left (c) (h : a ≤ b) : min c a ≤ min c b := inf_le_inf_left c h
#print axioms min_le_min_left

theorem min_le_min_right (c) (h : a ≤ b) : min a c ≤ min b c := inf_le_inf_right c h
#print axioms min_le_min_right

theorem le_max_of_le_left : a ≤ b → a ≤ max b c :=
#print axioms le_max_of_le_left
  le_sup_of_le_left

theorem le_max_of_le_right : a ≤ c → a ≤ max b c :=
#print axioms le_max_of_le_right
  le_sup_of_le_right

theorem lt_max_of_lt_left (h : a < b) : a < max b c :=
#print axioms lt_max_of_lt_left
  h.trans_le (le_max_left b c)

theorem lt_max_of_lt_right (h : a < c) : a < max b c :=
#print axioms lt_max_of_lt_right
  h.trans_le (le_max_right b c)

theorem min_le_of_left_le : a ≤ c → min a b ≤ c :=
#print axioms min_le_of_left_le
  inf_le_of_left_le

theorem min_le_of_right_le : b ≤ c → min a b ≤ c :=
#print axioms min_le_of_right_le
  inf_le_of_right_le

theorem min_lt_of_left_lt (h : a < c) : min a b < c :=
#print axioms min_lt_of_left_lt
  (min_le_left a b).trans_lt h

theorem min_lt_of_right_lt (h : b < c) : min a b < c :=
#print axioms min_lt_of_right_lt
  (min_le_right a b).trans_lt h

lemma max_min_distrib_left (a b c : α) : max a (min b c) = min (max a b) (max a c) :=
#print axioms max_min_distrib_left
  sup_inf_left _ _ _

lemma max_min_distrib_right (a b c : α) : max (min a b) c = min (max a c) (max b c) :=
#print axioms max_min_distrib_right
  sup_inf_right _ _ _

lemma min_max_distrib_left (a b c : α) : min a (max b c) = max (min a b) (min a c) :=
#print axioms min_max_distrib_left
  inf_sup_left _ _ _

lemma min_max_distrib_right (a b c : α) : min (max a b) c = max (min a c) (min b c) :=
#print axioms min_max_distrib_right
  inf_sup_right _ _ _

theorem min_le_max : min a b ≤ max a b :=
#print axioms min_le_max
  le_trans (min_le_left a b) (le_max_left a b)

theorem min_eq_left_iff : min a b = a ↔ a ≤ b :=
#print axioms min_eq_left_iff
  inf_eq_left

theorem min_eq_right_iff : min a b = b ↔ b ≤ a :=
#print axioms min_eq_right_iff
  inf_eq_right

theorem max_eq_left_iff : max a b = a ↔ b ≤ a :=
#print axioms max_eq_left_iff
  sup_eq_left

theorem max_eq_right_iff : max a b = b ↔ a ≤ b :=
#print axioms max_eq_right_iff
  sup_eq_right

/-- For elements `a` and `b` of a linear order, either `min a b = a` and `a ≤ b`,
or `min a b = b` and `b < a`.
Use cases on this lemma to automate linarith in inequalities -/
theorem min_cases (a b : α) : min a b = a ∧ a ≤ b ∨ min a b = b ∧ b < a := by
#print axioms min_cases
  grind

/-- For elements `a` and `b` of a linear order, either `max a b = a` and `b ≤ a`,
or `max a b = b` and `a < b`.
Use cases on this lemma to automate linarith in inequalities -/
theorem max_cases (a b : α) : max a b = a ∧ b ≤ a ∨ max a b = b ∧ a < b :=
#print axioms max_cases
  @min_cases αᵒᵈ _ a b

theorem min_eq_iff : min a b = c ↔ a = c ∧ a ≤ b ∨ b = c ∧ b ≤ a := by
#print axioms min_eq_iff
  grind

theorem max_eq_iff : max a b = c ↔ a = c ∧ b ≤ a ∨ b = c ∧ a ≤ b :=
#print axioms max_eq_iff
  @min_eq_iff αᵒᵈ _ a b c

theorem min_lt_min_left_iff : min a c < min b c ↔ a < b ∧ a < c := by
#print axioms min_lt_min_left_iff
  grind

theorem min_lt_min_right_iff : min a b < min a c ↔ b < c ∧ b < a := by
#print axioms min_lt_min_right_iff
  grind

theorem max_lt_max_left_iff : max a c < max b c ↔ a < b ∧ c < b :=
#print axioms max_lt_max_left_iff
  @min_lt_min_left_iff αᵒᵈ _ _ _ _

theorem max_lt_max_right_iff : max a b < max a c ↔ b < c ∧ a < c :=
#print axioms max_lt_max_right_iff
  @min_lt_min_right_iff αᵒᵈ _ _ _ _

/-- An instance asserting that `max a a = a` -/
instance max_idem : Std.IdempotentOp (α := α) max where
  idempotent := by simp

-- short-circuit type class inference
/-- An instance asserting that `min a a = a` -/
instance min_idem : Std.IdempotentOp (α := α) min where
  idempotent := by simp

-- short-circuit type class inference
theorem min_lt_max : min a b < max a b ↔ a ≠ b :=
#print axioms min_lt_max
  inf_lt_sup

theorem max_lt_max (h₁ : a < c) (h₂ : b < d) : max a b < max c d :=
#print axioms max_lt_max
  max_lt (lt_max_of_lt_left h₁) (lt_max_of_lt_right h₂)

theorem min_lt_min (h₁ : a < c) (h₂ : b < d) : min a b < min c d :=
#print axioms min_lt_min
  @max_lt_max αᵒᵈ _ _ _ _ _ h₁ h₂

theorem min_right_comm (a b c : α) : min (min a b) c = min (min a c) b := by
#print axioms min_right_comm
  grind

theorem Max.left_comm (a b c : α) : max a (max b c) = max b (max a c) := by
#print axioms Max.left_comm
  grind

theorem Max.right_comm (a b c : α) : max (max a b) c = max (max a c) b := by
#print axioms Max.right_comm
  grind

theorem MonotoneOn.map_max (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) : f (max a b) =
#print axioms MonotoneOn.map_max
    max (f a) (f b) := by
  rcases le_total a b with h | h <;>
    simp only [max_eq_right, max_eq_left, hf ha hb, hf hb ha, h]

theorem MonotoneOn.map_min (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) : f (min a b) =
#print axioms MonotoneOn.map_min
    min (f a) (f b) := hf.dual.map_max ha hb

theorem AntitoneOn.map_max (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s) : f (max a b) =
#print axioms AntitoneOn.map_max
    min (f a) (f b) := hf.dual_right.map_max ha hb

theorem AntitoneOn.map_min (hf : AntitoneOn f s) (ha : a ∈ s) (hb : b ∈ s) : f (min a b) =
#print axioms AntitoneOn.map_min
    max (f a) (f b) := hf.dual.map_max ha hb

theorem Monotone.map_max (hf : Monotone f) : f (max a b) = max (f a) (f b) := by
#print axioms Monotone.map_max
  rcases le_total a b with h | h <;> simp [h, hf h]

theorem Monotone.map_min (hf : Monotone f) : f (min a b) = min (f a) (f b) :=
#print axioms Monotone.map_min
  hf.dual.map_max

theorem Antitone.map_max (hf : Antitone f) : f (max a b) = min (f a) (f b) := by
#print axioms Antitone.map_max
  rcases le_total a b with h | h <;> simp [h, hf h]

theorem Antitone.map_min (hf : Antitone f) : f (min a b) = max (f a) (f b) :=
#print axioms Antitone.map_min
  hf.dual.map_max

theorem min_choice (a b : α) : min a b = a ∨ min a b = b := by cases le_total a b <;> simp [*]
#print axioms min_choice

theorem max_choice (a b : α) : max a b = a ∨ max a b = b :=
#print axioms max_choice
  @min_choice αᵒᵈ _ a b

theorem le_of_max_le_left {a b c : α} (h : max a b ≤ c) : a ≤ c :=
#print axioms le_of_max_le_left
  le_trans (le_max_left _ _) h

theorem le_of_max_le_right {a b c : α} (h : max a b ≤ c) : b ≤ c :=
#print axioms le_of_max_le_right
  le_trans (le_max_right _ _) h

instance instCommutativeMax : Std.Commutative (α := α) max where comm := max_comm
instance instAssociativeMax : Std.Associative (α := α) max where assoc := max_assoc
instance instCommutativeMin : Std.Commutative (α := α) min where comm := min_comm
instance instAssociativeMin : Std.Associative (α := α) min where assoc := min_assoc

theorem max_left_commutative : LeftCommutative (max : α → α → α) := ⟨max_left_comm⟩
#print axioms max_left_commutative
theorem min_left_commutative : LeftCommutative (min : α → α → α) := ⟨min_left_comm⟩
#print axioms min_left_commutative

end

#print axioms le_min_iff
#print axioms le_max_iff
#print axioms min_le_iff
#print axioms max_le_iff
#print axioms lt_min_iff
#print axioms lt_max_iff
#print axioms min_lt_iff
#print axioms max_lt_iff
#print axioms max_le_max
#print axioms max_le_max_left
#print axioms max_le_max_right
#print axioms min_le_min
#print axioms min_le_min_left
#print axioms min_le_min_right
#print axioms le_max_of_le_left
#print axioms le_max_of_le_right
#print axioms lt_max_of_lt_left
#print axioms lt_max_of_lt_right
#print axioms min_le_of_left_le
#print axioms min_le_of_right_le
#print axioms min_lt_of_left_lt
#print axioms min_lt_of_right_lt
#print axioms max_min_distrib_left
#print axioms max_min_distrib_right
#print axioms min_max_distrib_left
#print axioms min_max_distrib_right
#print axioms min_le_max
#print axioms min_eq_left_iff
#print axioms min_eq_right_iff
#print axioms max_eq_left_iff
#print axioms max_eq_right_iff
#print axioms min_cases
#print axioms max_cases
#print axioms min_eq_iff
#print axioms max_eq_iff
#print axioms min_lt_min_left_iff
#print axioms min_lt_min_right_iff
#print axioms max_lt_max_left_iff
#print axioms max_lt_max_right_iff
#print axioms max_idem
#print axioms min_idem
#print axioms min_lt_max
#print axioms max_lt_max
#print axioms min_lt_min
#print axioms min_right_comm
#print axioms Max.left_comm
#print axioms Max.right_comm
#print axioms MonotoneOn.map_max
#print axioms MonotoneOn.map_min
#print axioms AntitoneOn.map_max
#print axioms AntitoneOn.map_min
#print axioms Monotone.map_max
#print axioms Monotone.map_min
#print axioms Antitone.map_max
#print axioms Antitone.map_min
#print axioms min_choice
#print axioms max_choice
#print axioms le_of_max_le_left
#print axioms le_of_max_le_right
#print axioms instCommutativeMax
#print axioms instAssociativeMax
#print axioms instCommutativeMin
#print axioms instAssociativeMin
#print axioms max_left_commutative
#print axioms min_left_commutative
