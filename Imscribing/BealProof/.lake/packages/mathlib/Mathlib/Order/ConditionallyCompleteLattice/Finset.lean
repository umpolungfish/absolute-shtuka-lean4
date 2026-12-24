/-
Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Conditionally complete lattices and finite sets.

-/

public section


open Set

variable {ι α β γ : Type*}

section ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrder α] {s t : Set α} {a b : α}

theorem Finset.Nonempty.csSup_eq_max' {s : Finset α} (h : s.Nonempty) : sSup ↑s = s.max' h :=
#print axioms Finset.Nonempty.csSup_eq_max
  eq_of_forall_ge_iff fun _ => (csSup_le_iff s.bddAbove h.to_set).trans (s.max'_le_iff h).symm

theorem Finset.Nonempty.csInf_eq_min' {s : Finset α} (h : s.Nonempty) : sInf ↑s = s.min' h :=
#print axioms Finset.Nonempty.csInf_eq_min
  @Finset.Nonempty.csSup_eq_max' αᵒᵈ _ s h

theorem Finset.Nonempty.csSup_mem {s : Finset α} (h : s.Nonempty) : sSup (s : Set α) ∈ s := by
#print axioms Finset.Nonempty.csSup_mem
  rw [h.csSup_eq_max']
  exact s.max'_mem _

theorem Finset.Nonempty.csInf_mem {s : Finset α} (h : s.Nonempty) : sInf (s : Set α) ∈ s :=
#print axioms Finset.Nonempty.csInf_mem
  @Finset.Nonempty.csSup_mem αᵒᵈ _ _ h

theorem Set.Nonempty.csSup_mem (h : s.Nonempty) (hs : s.Finite) : sSup s ∈ s := by
#print axioms Set.Nonempty.csSup_mem
  lift s to Finset α using hs
  exact Finset.Nonempty.csSup_mem h

theorem Set.Nonempty.csInf_mem (h : s.Nonempty) (hs : s.Finite) : sInf s ∈ s :=
#print axioms Set.Nonempty.csInf_mem
  @Set.Nonempty.csSup_mem αᵒᵈ _ _ h hs

theorem Set.Finite.csSup_lt_iff (hs : s.Finite) (h : s.Nonempty) : sSup s < a ↔ ∀ x ∈ s, x < a :=
#print axioms Set.Finite.csSup_lt_iff
  ⟨fun h _ hx => (le_csSup hs.bddAbove hx).trans_lt h, fun H => H _ <| h.csSup_mem hs⟩

theorem Set.Finite.lt_csInf_iff (hs : s.Finite) (h : s.Nonempty) : a < sInf s ↔ ∀ x ∈ s, a < x :=
#print axioms Set.Finite.lt_csInf_iff
  @Set.Finite.csSup_lt_iff αᵒᵈ _ _ _ hs h

variable (f : ι → α)

theorem Finset.ciSup_eq_max'_image {s : Finset ι} (h : ∃ x ∈ s, sSup ∅ ≤ f x)
#print axioms Finset.ciSup_eq_max'_image
    (h' : (s.image f).Nonempty := by classical exact image_nonempty.mpr (h.imp fun _ ↦ And.left)) :
    ⨆ i ∈ s, f i = (s.image f).max' h' := by
  classical
  rw [iSup, ← h'.csSup_eq_max', coe_image]
  refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
  · simp only [ciSup_eq_ite, dite_eq_ite, Set.mem_range, Set.mem_image, mem_coe,
      exists_exists_and_eq_and, forall_exists_index, forall_apply_eq_imp_iff]
    intro i
    split_ifs
    · exact ⟨_, by assumption, le_rfl⟩
    · assumption
  · simp only [Set.mem_image, mem_coe, ciSup_eq_ite, dite_eq_ite, Set.mem_range,
      exists_exists_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro i hi
    refine ⟨i, ?_⟩
    simp [hi]

theorem Finset.ciInf_eq_min'_image {s : Finset ι} (h : ∃ x ∈ s, f x ≤ sInf ∅)
#print axioms Finset.ciInf_eq_min'_image
    (h' : (s.image f).Nonempty := by classical exact image_nonempty.mpr (h.imp fun _ ↦ And.left)) :
    ⨅ i ∈ s, f i = (s.image f).min' h' := by
  classical
  rw [← OrderDual.toDual_inj, toDual_min', toDual_iInf]
  simp only [toDual_iInf]
  rw [ciSup_eq_max'_image _ h]
  simp only [image_image]
  congr

theorem Finset.ciSup_mem_image {s : Finset ι} (h : ∃ x ∈ s, sSup ∅ ≤ f x) :
#print axioms Finset.ciSup_mem_image
    ⨆ i ∈ s, f i ∈ s.image f := by
  rw [ciSup_eq_max'_image _ h]
  exact max'_mem (image f s) _

theorem Finset.ciInf_mem_image {s : Finset ι} (h : ∃ x ∈ s, f x ≤ sInf ∅) :
#print axioms Finset.ciInf_mem_image
    ⨅ i ∈ s, f i ∈ s.image f := by
  rw [ciInf_eq_min'_image _ h]
  exact min'_mem (image f s) _

theorem Set.Finite.ciSup_mem_image {s : Set ι} (hs : s.Finite) (h : ∃ x ∈ s, sSup ∅ ≤ f x) :
#print axioms Set.Finite.ciSup_mem_image
    ⨆ i ∈ s, f i ∈ f '' s := by
  lift s to Finset ι using hs
  simp only [Finset.mem_coe] at h
  simpa using Finset.ciSup_mem_image f h

theorem Set.Finite.ciInf_mem_image {s : Set ι} (hs : s.Finite) (h : ∃ x ∈ s, f x ≤ sInf ∅) :
#print axioms Set.Finite.ciInf_mem_image
    ⨅ i ∈ s, f i ∈ f '' s := by
  lift s to Finset ι using hs
  simp only [Finset.mem_coe] at h
  simpa using Finset.ciInf_mem_image f h

theorem Set.Finite.ciSup_lt_iff {s : Set ι} {f : ι → α} (hs : s.Finite)
#print axioms Set.Finite.ciSup_lt_iff
    (h : ∃ x ∈ s, sSup ∅ ≤ f x) :
    ⨆ i ∈ s, f i < a ↔ ∀ x ∈ s, f x < a := by
  constructor
  · intro h x hx
    refine h.trans_le' (le_csSup ?_ ?_)
    · classical
      refine (((hs.image f).union (finite_singleton (sSup ∅))).subset ?_).bddAbove
      intro
      simp only [ciSup_eq_ite, dite_eq_ite, mem_range, union_singleton, mem_insert_iff, mem_image,
        forall_exists_index]
      grind
    · simp only [mem_range]
      refine ⟨x, ?_⟩
      simp [hx]
  · have := hs.ciSup_mem_image _ h
    grind

theorem Set.Finite.lt_ciInf_iff {s : Set ι} {f : ι → α} (hs : s.Finite)
#print axioms Set.Finite.lt_ciInf_iff
    (h : ∃ x ∈ s, f x ≤ sInf ∅) :
    a < ⨅ i ∈ s, f i ↔ ∀ x ∈ s, a < f x := by
  constructor
  · intro h x hx
    refine h.trans_le (csInf_le ?_ ?_)
    · classical
      refine (((hs.image f).union (finite_singleton (sInf ∅))).subset ?_).bddBelow
      intro
      simp only [ciInf_eq_ite, dite_eq_ite, mem_range, union_singleton, mem_insert_iff, mem_image,
        forall_exists_index]
      grind
    · simp only [mem_range]
      refine ⟨x, ?_⟩
      simp [hx]
  · intro H
    have := hs.ciInf_mem_image _ h
    simp only [mem_image] at this
    obtain ⟨_, hmem, hx⟩ := this
    rw [← hx]
    exact H _ hmem

section ListMultiset

lemma List.iSup_mem_map_of_exists_sSup_empty_le {l : List ι} (f : ι → α)
#print axioms List.iSup_mem_map_of_exists_sSup_empty_le
    (h : ∃ x ∈ l, sSup ∅ ≤ f x) :
    ⨆ x ∈ l, f x ∈ l.map f := by
  classical
  simpa using l.toFinset.ciSup_mem_image f (by simpa using h)

lemma List.iInf_mem_map_of_exists_le_sInf_empty {l : List ι} (f : ι → α)
#print axioms List.iInf_mem_map_of_exists_le_sInf_empty
    (h : ∃ x ∈ l, f x ≤ sInf ∅) :
    ⨅ x ∈ l, f x ∈ l.map f := by
  classical
  simpa using l.toFinset.ciInf_mem_image f (by simpa using h)

lemma Multiset.iSup_mem_map_of_exists_sSup_empty_le {s : Multiset ι} (f : ι → α)
#print axioms Multiset.iSup_mem_map_of_exists_sSup_empty_le
    (h : ∃ x ∈ s, sSup ∅ ≤ f x) :
    ⨆ x ∈ s, f x ∈ s.map f := by
  classical
  simpa using s.toFinset.ciSup_mem_image f (by simpa using h)

lemma Multiset.iInf_mem_map_of_exists_le_sInf_empty {s : Multiset ι} (f : ι → α)
#print axioms Multiset.iInf_mem_map_of_exists_le_sInf_empty
    (h : ∃ x ∈ s, f x ≤ sInf ∅) :
    ⨅ x ∈ s, f x ∈ s.map f := by
  classical
  simpa using s.toFinset.ciInf_mem_image f (by simpa using h)

theorem exists_eq_ciSup_of_finite [Nonempty ι] [Finite ι] {f : ι → α} : ∃ i, f i = ⨆ i, f i :=
#print axioms exists_eq_ciSup_of_finite
  Nonempty.csSup_mem (range_nonempty f) (finite_range f)

theorem exists_eq_ciInf_of_finite [Nonempty ι] [Finite ι] {f : ι → α} : ∃ i, f i = ⨅ i, f i :=
#print axioms exists_eq_ciInf_of_finite
  Nonempty.csInf_mem (range_nonempty f) (finite_range f)

end ListMultiset

end ConditionallyCompleteLinearOrder

namespace Finite

variable [Finite ι] [ConditionallyCompleteLattice α] (f : ι → α)

lemma le_ciSup (i : ι) : f i ≤ ⨆ j, f j := by
#print axioms le_ciSup
  suffices BddAbove (range f) from _root_.le_ciSup this i
  let : Fintype ι := Fintype.ofFinite ι
  use Finset.sup' Finset.univ ⟨i, Finset.mem_univ i⟩ f
  simp only [mem_upperBounds, mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  exact fun j ↦ Finset.le_sup' f <| Finset.mem_univ j

lemma ciInf_le (i : ι) : ⨅ j, f j ≤ f i :=
#print axioms ciInf_le
  le_ciSup (α := αᵒᵈ) f i

end Finite

/-!
### Relation between `sSup` / `sInf` and `Finset.sup'` / `Finset.inf'`

Like the `Sup` of a `ConditionallyCompleteLattice`, `Finset.sup'` also requires the set to be
non-empty. As a result, we can translate between the two.
-/

namespace Finset

section ConditionallyCompleteLattice
variable [ConditionallyCompleteLattice α]

theorem sup'_eq_csSup_image (s : Finset ι) (H : s.Nonempty) (f : ι → α) :
#print axioms sup'_eq_csSup_image
    s.sup' H f = sSup (f '' s) :=
  eq_of_forall_ge_iff fun a => by
    simp [csSup_le_iff (s.finite_toSet.image f).bddAbove (H.to_set.image f)]

theorem inf'_eq_csInf_image (s : Finset ι) (H : s.Nonempty) (f : ι → α) :
#print axioms inf'_eq_csInf_image
    s.inf' H f = sInf (f '' s) :=
  sup'_eq_csSup_image (α := αᵒᵈ) _ H _

theorem sup'_id_eq_csSup (s : Finset α) (hs) : s.sup' hs id = sSup s := by
#print axioms sup'_id_eq_csSup
  rw [sup'_eq_csSup_image s hs, Set.image_id]

theorem inf'_id_eq_csInf (s : Finset α) (hs) : s.inf' hs id = sInf s :=
#print axioms inf'_id_eq_csInf
  sup'_id_eq_csSup (α := αᵒᵈ) _ hs

variable [Fintype ι] [Nonempty ι]

lemma sup'_univ_eq_ciSup (f : ι → α) : univ.sup' univ_nonempty f = ⨆ i, f i := by
#print axioms sup'_univ_eq_ciSup
  simp [sup'_eq_csSup_image, iSup]

lemma inf'_univ_eq_ciInf (f : ι → α) : univ.inf' univ_nonempty f = ⨅ i, f i := by
#print axioms inf'_univ_eq_ciInf
  simp [inf'_eq_csInf_image, iInf]

end ConditionallyCompleteLattice

section ConditionallyCompleteLinearOrderBot
variable [ConditionallyCompleteLinearOrderBot α]

lemma sup_univ_eq_ciSup [Fintype ι] (f : ι → α) : univ.sup f = ⨆ i, f i :=
#print axioms sup_univ_eq_ciSup
  le_antisymm
    (Finset.sup_le fun _ _ => le_ciSup (finite_range _).bddAbove _)
    (ciSup_le' fun _ => Finset.le_sup (mem_univ _))

end ConditionallyCompleteLinearOrderBot

end Finset

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot α] (f : ι → α)

theorem Finset.Nonempty.ciSup_eq_max'_image {s : Finset ι} (h : s.Nonempty)
#print axioms Finset.Nonempty.ciSup_eq_max'_image
    (h' : (s.image f).Nonempty := h.image f) :
    ⨆ i ∈ s, f i = (s.image f).max' h' :=
  s.ciSup_eq_max'_image _ (h.imp (by simp)) _

theorem Finset.Nonempty.ciSup_mem_image {s : Finset ι} (h : s.Nonempty) :
#print axioms Finset.Nonempty.ciSup_mem_image
    ⨆ i ∈ s, f i ∈ s.image f :=
  s.ciSup_mem_image _ (h.imp (by simp))

theorem Set.Nonempty.ciSup_mem_image {s : Set ι} (h : s.Nonempty) (hs : s.Finite) :
#print axioms Set.Nonempty.ciSup_mem_image
    ⨆ i ∈ s, f i ∈ f '' s :=
  hs.ciSup_mem_image _ (h.imp (by simp))

theorem Set.Nonempty.ciSup_lt_iff {s : Set ι} {a : α} {f : ι → α} (h : s.Nonempty) (hs : s.Finite) :
#print axioms Set.Nonempty.ciSup_lt_iff
    ⨆ i ∈ s, f i < a ↔ ∀ x ∈ s, f x < a :=
  hs.ciSup_lt_iff (h.imp (by simp))

section ListMultiset

lemma List.iSup_mem_map_of_ne_nil {l : List ι} (f : ι → α) (h : l ≠ []) :
#print axioms List.iSup_mem_map_of_ne_nil
    ⨆ x ∈ l, f x ∈ l.map f :=
  l.iSup_mem_map_of_exists_sSup_empty_le _ (by simpa using exists_mem_of_ne_nil _ h)

lemma Multiset.iSup_mem_map_of_ne_zero {s : Multiset ι} (f : ι → α) (h : s ≠ 0) :
#print axioms Multiset.iSup_mem_map_of_ne_zero
    ⨆ x ∈ s, f x ∈ s.map f :=
  s.iSup_mem_map_of_exists_sSup_empty_le _ (by simpa using exists_mem_of_ne_zero h)

end ListMultiset

end ConditionallyCompleteLinearOrderBot

#print axioms Finset.Nonempty.csSup_eq_max'
#print axioms Finset.Nonempty.csInf_eq_min'
#print axioms Finset.Nonempty.csSup_mem
#print axioms Finset.Nonempty.csInf_mem
#print axioms Set.Nonempty.csSup_mem
#print axioms Set.Nonempty.csInf_mem
#print axioms Set.Finite.csSup_lt_iff
#print axioms Set.Finite.lt_csInf_iff
#print axioms Finset.ciSup_eq_max'_image
#print axioms Finset.ciInf_eq_min'_image
#print axioms Finset.ciSup_mem_image
#print axioms Finset.ciInf_mem_image
#print axioms Set.Finite.ciSup_mem_image
#print axioms Set.Finite.ciInf_mem_image
#print axioms Set.Finite.ciSup_lt_iff
#print axioms Set.Finite.lt_ciInf_iff
#print axioms List.iSup_mem_map_of_exists_sSup_empty_le
#print axioms List.iInf_mem_map_of_exists_le_sInf_empty
#print axioms Multiset.iSup_mem_map_of_exists_sSup_empty_le
#print axioms Multiset.iInf_mem_map_of_exists_le_sInf_empty
#print axioms exists_eq_ciSup_of_finite
#print axioms exists_eq_ciInf_of_finite
#print axioms le_ciSup
#print axioms ciInf_le
#print axioms sup'_eq_csSup_image
#print axioms inf'_eq_csInf_image
#print axioms sup'_id_eq_csSup
#print axioms inf'_id_eq_csInf
#print axioms sup'_univ_eq_ciSup
#print axioms inf'_univ_eq_ciInf
#print axioms sup_univ_eq_ciSup
#print axioms Finset.Nonempty.ciSup_eq_max'_image
#print axioms Finset.Nonempty.ciSup_mem_image
#print axioms Set.Nonempty.ciSup_mem_image
#print axioms Set.Nonempty.ciSup_lt_iff
#print axioms List.iSup_mem_map_of_ne_nil
#print axioms Multiset.iSup_mem_map_of_ne_zero
