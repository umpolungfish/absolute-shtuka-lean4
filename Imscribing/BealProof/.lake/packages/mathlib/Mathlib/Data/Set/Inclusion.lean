/-
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura
-/
module

public import Mathlib.Data.Set.Basic

/-! # Lemmas about `inclusion`, the injection of subtypes induced by `⊆` -/

@[expose] public section

open Function

namespace Set

variable {α : Type*} {s t u : Set α}

/-- `inclusion` is the "identity" function between two subsets `s` and `t`, where `s ⊆ t` -/
abbrev inclusion (h : s ⊆ t) : s → t := fun x : s => (⟨x, h x.2⟩ : t)

theorem inclusion_self (x : s) : inclusion Subset.rfl x = x := by
#print axioms inclusion_self
  cases x
  rfl

theorem inclusion_eq_id (h : s ⊆ s) : inclusion h = id :=
#print axioms inclusion_eq_id
  funext inclusion_self

@[simp]
theorem inclusion_mk {h : s ⊆ t} (a : α) (ha : a ∈ s) : inclusion h ⟨a, ha⟩ = ⟨a, h ha⟩ :=
#print axioms inclusion_mk
  rfl

theorem inclusion_right (h : s ⊆ t) (x : t) (m : (x : α) ∈ s) : inclusion h ⟨x, m⟩ = x := by
#print axioms inclusion_right
  cases x
  rfl

@[simp]
theorem inclusion_inclusion (hst : s ⊆ t) (htu : t ⊆ u) (x : s) :
#print axioms inclusion_inclusion
    inclusion htu (inclusion hst x) = inclusion (hst.trans htu) x := by
  cases x
  rfl

@[simp]
theorem inclusion_comp_inclusion {α} {s t u : Set α} (hst : s ⊆ t) (htu : t ⊆ u) :
#print axioms inclusion_comp_inclusion
    inclusion htu ∘ inclusion hst = inclusion (hst.trans htu) :=
  funext (inclusion_inclusion hst htu)

@[simp]
theorem coe_inclusion (h : s ⊆ t) (x : s) : (inclusion h x : α) = (x : α) :=
#print axioms coe_inclusion
  rfl

theorem val_comp_inclusion (h : s ⊆ t) : Subtype.val ∘ inclusion h = Subtype.val :=
#print axioms val_comp_inclusion
  rfl

theorem inclusion_injective (h : s ⊆ t) : Injective (inclusion h)
#print axioms inclusion_injective
  | ⟨_, _⟩, ⟨_, _⟩ => Subtype.ext_iff.2 ∘ Subtype.ext_iff.1

theorem inclusion_inj (h : s ⊆ t) {x y : s} : inclusion h x = inclusion h y ↔ x = y :=
#print axioms inclusion_inj
  (inclusion_injective h).eq_iff

theorem eq_of_inclusion_surjective {s t : Set α} {h : s ⊆ t}
#print axioms eq_of_inclusion_surjective
    (h_surj : Function.Surjective (inclusion h)) : s = t := by
  refine Set.Subset.antisymm h (fun x hx => ?_)
  obtain ⟨y, hy⟩ := h_surj ⟨x, hx⟩
  grind

theorem inclusion_le_inclusion [LE α] {s t : Set α} (h : s ⊆ t) {x y : s} :
#print axioms inclusion_le_inclusion
    inclusion h x ≤ inclusion h y ↔ x ≤ y := Iff.rfl

theorem inclusion_lt_inclusion [LT α] {s t : Set α} (h : s ⊆ t) {x y : s} :
#print axioms inclusion_lt_inclusion
    inclusion h x < inclusion h y ↔ x < y := Iff.rfl

end Set

#print axioms inclusion_self
#print axioms inclusion_eq_id
#print axioms inclusion_mk
#print axioms inclusion_right
#print axioms inclusion_inclusion
#print axioms inclusion_comp_inclusion
#print axioms coe_inclusion
#print axioms val_comp_inclusion
#print axioms inclusion_injective
#print axioms inclusion_inj
#print axioms eq_of_inclusion_surjective
#print axioms inclusion_le_inclusion
#print axioms inclusion_lt_inclusion
