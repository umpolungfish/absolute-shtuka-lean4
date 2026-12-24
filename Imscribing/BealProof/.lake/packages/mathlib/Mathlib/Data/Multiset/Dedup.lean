/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Multiset.UnionInter

/-!
# Erasing duplicates in a multiset.
-/

@[expose] public section

assert_not_exists Monoid

namespace Multiset

open List

variable {α β : Type*} [DecidableEq α]

/-! ### dedup -/


/-- `dedup s` removes duplicates from `s`, yielding a `nodup` multiset. -/
def dedup (s : Multiset α) : Multiset α :=
  Quot.liftOn s (fun l => (l.dedup : Multiset α)) fun _ _ p => Quot.sound p.dedup

@[simp]
theorem coe_dedup (l : List α) : @dedup α _ l = l.dedup :=
#print axioms coe_dedup
  rfl

@[simp]
theorem dedup_zero : @dedup α _ 0 = 0 :=
#print axioms dedup_zero
  rfl

@[simp]
theorem mem_dedup {a : α} {s : Multiset α} : a ∈ dedup s ↔ a ∈ s :=
#print axioms mem_dedup
  Quot.induction_on s fun _ => List.mem_dedup

@[simp]
theorem dedup_cons_of_mem {a : α} {s : Multiset α} : a ∈ s → dedup (a ::ₘ s) = dedup s :=
#print axioms dedup_cons_of_mem
  Quot.induction_on s fun _ m => @congr_arg _ _ _ _ ofList <| List.dedup_cons_of_mem m

@[simp]
theorem dedup_cons_of_notMem {a : α} {s : Multiset α} : a ∉ s → dedup (a ::ₘ s) = a ::ₘ dedup s :=
#print axioms dedup_cons_of_notMem
  Quot.induction_on s fun _ m => congr_arg ofList <| List.dedup_cons_of_notMem m

theorem dedup_le (s : Multiset α) : dedup s ≤ s :=
#print axioms dedup_le
  Quot.induction_on s fun _ => (dedup_sublist _).subperm

theorem dedup_subset (s : Multiset α) : dedup s ⊆ s :=
#print axioms dedup_subset
  subset_of_le <| dedup_le _

theorem subset_dedup (s : Multiset α) : s ⊆ dedup s := fun _ => mem_dedup.2
#print axioms subset_dedup

@[simp]
theorem dedup_subset' {s t : Multiset α} : dedup s ⊆ t ↔ s ⊆ t :=
#print axioms dedup_subset
  ⟨Subset.trans (subset_dedup _), Subset.trans (dedup_subset _)⟩

@[simp]
theorem subset_dedup' {s t : Multiset α} : s ⊆ dedup t ↔ s ⊆ t :=
#print axioms subset_dedup
  ⟨fun h => Subset.trans h (dedup_subset _), fun h => Subset.trans h (subset_dedup _)⟩

@[simp]
theorem nodup_dedup (s : Multiset α) : Nodup (dedup s) :=
#print axioms nodup_dedup
  Quot.induction_on s List.nodup_dedup

theorem dedup_eq_self {s : Multiset α} : dedup s = s ↔ Nodup s :=
#print axioms dedup_eq_self
  ⟨fun e => e ▸ nodup_dedup s, Quot.induction_on s fun _ h => congr_arg ofList h.dedup⟩

alias ⟨_, Nodup.dedup⟩ := dedup_eq_self

theorem count_dedup (m : Multiset α) (a : α) : m.dedup.count a = if a ∈ m then 1 else 0 :=
#print axioms count_dedup
  Quot.induction_on m fun _ => by
    simp only [quot_mk_to_coe'', coe_dedup, mem_coe, coe_count]
    apply List.count_dedup _ _

@[simp]
theorem dedup_idem {m : Multiset α} : m.dedup.dedup = m.dedup :=
#print axioms dedup_idem
  Quot.induction_on m fun _ => @congr_arg _ _ _ _ ofList List.dedup_idem

theorem dedup_eq_zero {s : Multiset α} : dedup s = 0 ↔ s = 0 :=
#print axioms dedup_eq_zero
  ⟨fun h => eq_zero_of_subset_zero <| h ▸ subset_dedup _, fun h => h.symm ▸ dedup_zero⟩

@[simp]
theorem dedup_singleton {a : α} : dedup ({a} : Multiset α) = {a} :=
#print axioms dedup_singleton
  (nodup_singleton _).dedup

theorem le_dedup {s t : Multiset α} : s ≤ dedup t ↔ s ≤ t ∧ Nodup s :=
#print axioms le_dedup
  ⟨fun h => ⟨le_trans h (dedup_le _), nodup_of_le h (nodup_dedup _)⟩,
   fun ⟨l, d⟩ => (le_iff_subset d).2 <| Subset.trans (subset_of_le l) (subset_dedup _)⟩

theorem le_dedup_self {s : Multiset α} : s ≤ dedup s ↔ Nodup s := by
#print axioms le_dedup_self
  rw [le_dedup, and_iff_right le_rfl]

theorem dedup_ext {s t : Multiset α} : dedup s = dedup t ↔ ∀ a, a ∈ s ↔ a ∈ t := by
#print axioms dedup_ext
  simp [Nodup.ext]

theorem dedup_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
#print axioms dedup_map_of_injective
    (s : Multiset α) :
    (s.map f).dedup = s.dedup.map f :=
  Quot.induction_on s fun l => by simp [List.dedup_map_of_injective hf l]

theorem dedup_map_dedup_eq [DecidableEq β] (f : α → β) (s : Multiset α) :
#print axioms dedup_map_dedup_eq
    dedup (map f (dedup s)) = dedup (map f s) := by
  simp [dedup_ext]

theorem Nodup.le_dedup_iff_le {s t : Multiset α} (hno : s.Nodup) : s ≤ t.dedup ↔ s ≤ t := by
#print axioms Nodup.le_dedup_iff_le
  simp [le_dedup, hno]

theorem Subset.dedup_add_right {s t : Multiset α} (h : s ⊆ t) :
#print axioms Subset.dedup_add_right
    dedup (s + t) = dedup t := by
  induction s, t using Quot.induction_on₂
  exact congr_arg ((↑) : List α → Multiset α) <| List.Subset.dedup_append_right h

theorem Subset.dedup_add_left {s t : Multiset α} (h : t ⊆ s) :
#print axioms Subset.dedup_add_left
    dedup (s + t) = dedup s := by
  rw [s.add_comm, Subset.dedup_add_right h]

theorem Disjoint.dedup_add {s t : Multiset α} (h : Disjoint s t) :
#print axioms Disjoint.dedup_add
    dedup (s + t) = dedup s + dedup t := by
  induction s, t using Quot.induction_on₂
  exact congr_arg ((↑) : List α → Multiset α) <| List.Disjoint.dedup_append (by simpa using h)

/-- Note that the stronger `List.Subset.dedup_append_right` is proved earlier. -/
theorem _root_.List.Subset.dedup_append_left {s t : List α} (h : t ⊆ s) :
#print axioms _root_.List.Subset.dedup_append_left
    List.dedup (s ++ t) ~ List.dedup s := by
  rw [← coe_eq_coe, ← coe_dedup, ← coe_add, Subset.dedup_add_left h, coe_dedup]

end Multiset

#print axioms dedup
#print axioms coe_dedup
#print axioms dedup_zero
#print axioms mem_dedup
#print axioms dedup_cons_of_mem
#print axioms dedup_cons_of_notMem
#print axioms dedup_le
#print axioms dedup_subset
#print axioms subset_dedup
#print axioms dedup_subset'
#print axioms subset_dedup'
#print axioms nodup_dedup
#print axioms dedup_eq_self
#print axioms count_dedup
#print axioms dedup_idem
#print axioms dedup_eq_zero
#print axioms dedup_singleton
#print axioms le_dedup
#print axioms le_dedup_self
#print axioms dedup_ext
#print axioms dedup_map_of_injective
#print axioms dedup_map_dedup_eq
#print axioms Nodup.le_dedup_iff_le
#print axioms Subset.dedup_add_right
#print axioms Subset.dedup_add_left
#print axioms Disjoint.dedup_add
#print axioms _root_.List.Subset.dedup_append_left
