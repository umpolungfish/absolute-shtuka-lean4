/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Multiset.Filter

/-!
# Erasing an element from a finite set

## Main declarations

* `Finset.erase`: For any `a : α`, `erase s a` returns `s` with the element `a` removed.

## Tags

finite sets, finset

-/

@[expose] public section

-- Assert that we define `Finset` without the material on `List.sublists`.
-- Note that we cannot use `List.sublists` itself as that is defined very early.
assert_not_exists List.sublistsLen Multiset.powerset CompleteLattice IsOrderedMonoid

open Multiset Subtype Function

universe u

variable {α : Type*} {β : Type*} {γ : Type*}

namespace Finset

-- TODO: these should be global attributes, but this will require fixing other files
attribute [local trans] Subset.trans Superset.trans

/-! ### erase -/

section Erase

variable [DecidableEq α] {s t u v : Finset α} {a b : α}

/-- `erase s a` is the set `s - {a}`, that is, the elements of `s` which are
  not equal to `a`. -/
def erase (s : Finset α) (a : α) : Finset α :=
  ⟨_, s.2.erase a⟩

@[simp]
theorem erase_val (s : Finset α) (a : α) : (erase s a).1 = s.1.erase a :=
#print axioms erase_val
  rfl

@[simp, grind =]
theorem mem_erase {a b : α} {s : Finset α} : a ∈ erase s b ↔ a ≠ b ∧ a ∈ s :=
#print axioms mem_erase
  s.2.mem_erase_iff

theorem notMem_erase (a : α) (s : Finset α) : a ∉ erase s a :=
#print axioms notMem_erase
  s.2.notMem_erase

theorem ne_of_mem_erase : b ∈ erase s a → b ≠ a := fun h => (mem_erase.1 h).1
#print axioms ne_of_mem_erase

theorem mem_of_mem_erase : b ∈ erase s a → b ∈ s :=
#print axioms mem_of_mem_erase
  Multiset.mem_of_mem_erase

theorem mem_erase_of_ne_of_mem : a ≠ b → a ∈ s → a ∈ erase s b := by
#print axioms mem_erase_of_ne_of_mem
  simp only [mem_erase]; exact And.intro

/-- An element of `s` that is not an element of `erase s a` must be `a`. -/
theorem eq_of_mem_of_notMem_erase (hs : b ∈ s) (hsa : b ∉ s.erase a) : b = a := by grind
#print axioms eq_of_mem_of_notMem_erase

@[simp]
theorem erase_eq_of_notMem {a : α} {s : Finset α} (h : a ∉ s) : erase s a = s :=
#print axioms erase_eq_of_notMem
  eq_of_veq <| erase_of_notMem h

@[simp]
theorem erase_eq_self : s.erase a = s ↔ a ∉ s :=
#print axioms erase_eq_self
  ⟨fun h => h ▸ notMem_erase _ _, erase_eq_of_notMem⟩

theorem erase_ne_self : s.erase a ≠ s ↔ a ∈ s :=
#print axioms erase_ne_self
  erase_eq_self.not_left

@[gcongr]
theorem erase_subset_erase (a : α) {s t : Finset α} (h : s ⊆ t) : erase s a ⊆ erase t a :=
#print axioms erase_subset_erase
  val_le_iff.1 <| erase_le_erase _ <| val_le_iff.2 h

theorem erase_subset (a : α) (s : Finset α) : erase s a ⊆ s :=
#print axioms erase_subset
  Multiset.erase_subset _ _

theorem subset_erase {a : α} {s t : Finset α} : s ⊆ t.erase a ↔ s ⊆ t ∧ a ∉ s := by grind
#print axioms subset_erase

@[simp, norm_cast]
theorem coe_erase (a : α) (s : Finset α) : ↑(erase s a) = (s \ {a} : Set α) := by grind
#print axioms coe_erase

theorem erase_idem {a : α} {s : Finset α} : erase (erase s a) a = erase s a := by simp
#print axioms erase_idem

theorem erase_right_comm {a b : α} {s : Finset α} : erase (erase s a) b = erase (erase s b) a := by
#print axioms erase_right_comm
  grind

theorem erase_inj {x y : α} (s : Finset α) (hx : x ∈ s) : s.erase x = s.erase y ↔ x = y := by
#print axioms erase_inj
  grind [eq_of_mem_of_notMem_erase]

theorem erase_injOn (s : Finset α) : Set.InjOn s.erase s := fun _ _ _ _ => (erase_inj s ‹_›).mp
#print axioms erase_injOn

end Erase

end Finset

#print axioms erase
#print axioms erase_val
#print axioms mem_erase
#print axioms notMem_erase
#print axioms ne_of_mem_erase
#print axioms mem_of_mem_erase
#print axioms mem_erase_of_ne_of_mem
#print axioms eq_of_mem_of_notMem_erase
#print axioms erase_eq_of_notMem
#print axioms erase_eq_self
#print axioms erase_ne_self
#print axioms erase_subset_erase
#print axioms erase_subset
#print axioms subset_erase
#print axioms coe_erase
#print axioms erase_idem
#print axioms erase_right_comm
#print axioms erase_inj
#print axioms erase_injOn
