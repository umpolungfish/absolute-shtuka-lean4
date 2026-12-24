/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov
-/
module

public import Mathlib.Data.Set.BoolIndicator
public import Mathlib.Topology.ContinuousOn

/-!
# Clopen sets

A clopen set is a set that is both closed and open.
-/

public section

open Set Filter Topology TopologicalSpace

universe u v

variable {X : Type u} {Y : Type v} {ι : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

section Clopen

protected theorem IsClopen.isOpen (hs : IsClopen s) : IsOpen s := hs.2
#print axioms IsClopen.isOpen

protected theorem IsClopen.isClosed (hs : IsClopen s) : IsClosed s := hs.1
#print axioms IsClopen.isClosed

theorem isClopen_iff_frontier_eq_empty : IsClopen s ↔ frontier s = ∅ := by
#print axioms isClopen_iff_frontier_eq_empty
  rw [IsClopen, ← closure_eq_iff_isClosed, ← interior_eq_iff_isOpen, frontier, diff_eq_empty]
  refine ⟨fun h => (h.1.trans h.2.symm).subset, fun h => ?_⟩
  exact ⟨(h.trans interior_subset).antisymm subset_closure,
    interior_subset.antisymm (subset_closure.trans h)⟩

@[simp] alias ⟨IsClopen.frontier_eq, _⟩ := isClopen_iff_frontier_eq_empty

theorem IsClopen.union (hs : IsClopen s) (ht : IsClopen t) : IsClopen (s ∪ t) :=
#print axioms IsClopen.union
  ⟨hs.1.union ht.1, hs.2.union ht.2⟩

theorem IsClopen.inter (hs : IsClopen s) (ht : IsClopen t) : IsClopen (s ∩ t) :=
#print axioms IsClopen.inter
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

theorem isClopen_empty : IsClopen (∅ : Set X) := ⟨isClosed_empty, isOpen_empty⟩
#print axioms isClopen_empty

theorem isClopen_univ : IsClopen (univ : Set X) := ⟨isClosed_univ, isOpen_univ⟩
#print axioms isClopen_univ

theorem IsClopen.compl (hs : IsClopen s) : IsClopen sᶜ :=
#print axioms IsClopen.compl
  ⟨hs.2.isClosed_compl, hs.1.isOpen_compl⟩

@[simp]
theorem isClopen_compl_iff : IsClopen sᶜ ↔ IsClopen s :=
#print axioms isClopen_compl_iff
  ⟨fun h => compl_compl s ▸ IsClopen.compl h, IsClopen.compl⟩

theorem IsClopen.diff (hs : IsClopen s) (ht : IsClopen t) : IsClopen (s \ t) :=
#print axioms IsClopen.diff
  hs.inter ht.compl

lemma IsClopen.himp (hs : IsClopen s) (ht : IsClopen t) : IsClopen (s ⇨ t) := by
#print axioms IsClopen.himp
  simpa [himp_eq] using ht.union hs.compl

theorem IsClopen.prod {t : Set Y} (hs : IsClopen s) (ht : IsClopen t) : IsClopen (s ×ˢ t) :=
#print axioms IsClopen.prod
  ⟨hs.1.prod ht.1, hs.2.prod ht.2⟩

theorem isClopen_iUnion_of_finite {Y} [Finite Y] {s : Y → Set X} (h : ∀ i, IsClopen (s i)) :
#print axioms isClopen_iUnion_of_finite
    IsClopen (⋃ i, s i) :=
  ⟨isClosed_iUnion_of_finite (forall_and.1 h).1, isOpen_iUnion (forall_and.1 h).2⟩

theorem Set.Finite.isClopen_biUnion {Y} {s : Set Y} {f : Y → Set X} (hs : s.Finite)
#print axioms Set.Finite.isClopen_biUnion
    (h : ∀ i ∈ s, IsClopen <| f i) : IsClopen (⋃ i ∈ s, f i) :=
  ⟨hs.isClosed_biUnion fun i hi => (h i hi).1, isOpen_biUnion fun i hi => (h i hi).2⟩

theorem isClopen_biUnion_finset {Y} {s : Finset Y} {f : Y → Set X}
#print axioms isClopen_biUnion_finset
    (h : ∀ i ∈ s, IsClopen <| f i) : IsClopen (⋃ i ∈ s, f i) :=
  s.finite_toSet.isClopen_biUnion h

theorem isClopen_iInter_of_finite {Y} [Finite Y] {s : Y → Set X} (h : ∀ i, IsClopen (s i)) :
#print axioms isClopen_iInter_of_finite
    IsClopen (⋂ i, s i) :=
  ⟨isClosed_iInter (forall_and.1 h).1, isOpen_iInter_of_finite (forall_and.1 h).2⟩

theorem Set.Finite.isClopen_biInter {Y} {s : Set Y} (hs : s.Finite) {f : Y → Set X}
#print axioms Set.Finite.isClopen_biInter
    (h : ∀ i ∈ s, IsClopen (f i)) : IsClopen (⋂ i ∈ s, f i) :=
  ⟨isClosed_biInter fun i hi => (h i hi).1, hs.isOpen_biInter fun i hi => (h i hi).2⟩

theorem isClopen_biInter_finset {Y} {s : Finset Y} {f : Y → Set X}
#print axioms isClopen_biInter_finset
    (h : ∀ i ∈ s, IsClopen (f i)) : IsClopen (⋂ i ∈ s, f i) :=
  s.finite_toSet.isClopen_biInter h

theorem IsClopen.preimage {s : Set Y} (h : IsClopen s) {f : X → Y} (hf : Continuous f) :
#print axioms IsClopen.preimage
    IsClopen (f ⁻¹' s) :=
  ⟨h.1.preimage hf, h.2.preimage hf⟩

theorem ContinuousOn.preimage_isClopen_of_isClopen {f : X → Y} {s : Set X} {t : Set Y}
#print axioms ContinuousOn.preimage_isClopen_of_isClopen
    (hf : ContinuousOn f s) (hs : IsClopen s) (ht : IsClopen t) : IsClopen (s ∩ f ⁻¹' t) :=
  ⟨ContinuousOn.preimage_isClosed_of_isClosed hf hs.1 ht.1,
    ContinuousOn.isOpen_inter_preimage hf hs.2 ht.2⟩

/-- The intersection of a disjoint covering by two open sets of a clopen set will be clopen. -/
theorem isClopen_inter_of_disjoint_cover_clopen {s a b : Set X} (h : IsClopen s) (cover : s ⊆ a ∪ b)
#print axioms isClopen_inter_of_disjoint_cover_clopen
    (ha : IsOpen a) (hb : IsOpen b) (hab : Disjoint a b) : IsClopen (s ∩ a) := by
  refine ⟨?_, IsOpen.inter h.2 ha⟩
  have : IsClosed (s ∩ bᶜ) := IsClosed.inter h.1 (isClosed_compl_iff.2 hb)
  convert this using 1
  refine (inter_subset_inter_right s hab.subset_compl_right).antisymm ?_
  rintro x ⟨hx₁, hx₂⟩
  exact ⟨hx₁, by simpa [notMem_of_mem_compl hx₂] using cover hx₁⟩

theorem isClopen_of_disjoint_cover_open {a b : Set X} (cover : univ ⊆ a ∪ b)
#print axioms isClopen_of_disjoint_cover_open
    (ha : IsOpen a) (hb : IsOpen b) (hab : Disjoint a b) : IsClopen a :=
  univ_inter a ▸ isClopen_inter_of_disjoint_cover_clopen isClopen_univ cover ha hb hab

@[simp]
theorem isClopen_discrete [DiscreteTopology X] (s : Set X) : IsClopen s :=
#print axioms isClopen_discrete
  ⟨isClosed_discrete _, isOpen_discrete _⟩

theorem isClopen_range_inl : IsClopen (range (Sum.inl : X → X ⊕ Y)) :=
#print axioms isClopen_range_inl
  ⟨isClosed_range_inl, isOpen_range_inl⟩

theorem isClopen_range_inr : IsClopen (range (Sum.inr : Y → X ⊕ Y)) :=
#print axioms isClopen_range_inr
  ⟨isClosed_range_inr, isOpen_range_inr⟩

theorem isClopen_range_sigmaMk {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {i : ι} :
#print axioms isClopen_range_sigmaMk
    IsClopen (Set.range (@Sigma.mk ι X i)) :=
  ⟨IsClosedEmbedding.sigmaMk.isClosed_range, IsOpenEmbedding.sigmaMk.isOpen_range⟩

protected theorem Topology.IsQuotientMap.isClopen_preimage {f : X → Y} (hf : IsQuotientMap f)
#print axioms Topology.IsQuotientMap.isClopen_preimage
    {s : Set Y} : IsClopen (f ⁻¹' s) ↔ IsClopen s :=
  and_congr hf.isClosed_preimage hf.isOpen_preimage

theorem continuous_boolIndicator_iff_isClopen (U : Set X) :
#print axioms continuous_boolIndicator_iff_isClopen
    Continuous U.boolIndicator ↔ IsClopen U := by
  rw [continuous_bool_rng true, preimage_boolIndicator_true]

theorem continuousOn_boolIndicator_iff_isClopen (s U : Set X) :
#print axioms continuousOn_boolIndicator_iff_isClopen
    ContinuousOn U.boolIndicator s ↔ IsClopen (((↑) : s → X) ⁻¹' U) := by
  rw [continuousOn_iff_continuous_restrict, ← continuous_boolIndicator_iff_isClopen]
  rfl

end Clopen

#print axioms IsClopen.isOpen
#print axioms IsClopen.isClosed
#print axioms isClopen_iff_frontier_eq_empty
#print axioms IsClopen.union
#print axioms IsClopen.inter
#print axioms isClopen_empty
#print axioms isClopen_univ
#print axioms IsClopen.compl
#print axioms isClopen_compl_iff
#print axioms IsClopen.diff
#print axioms IsClopen.himp
#print axioms IsClopen.prod
#print axioms isClopen_iUnion_of_finite
#print axioms Set.Finite.isClopen_biUnion
#print axioms isClopen_biUnion_finset
#print axioms isClopen_iInter_of_finite
#print axioms Set.Finite.isClopen_biInter
#print axioms isClopen_biInter_finset
#print axioms IsClopen.preimage
#print axioms ContinuousOn.preimage_isClopen_of_isClopen
#print axioms isClopen_inter_of_disjoint_cover_clopen
#print axioms isClopen_of_disjoint_cover_open
#print axioms isClopen_discrete
#print axioms isClopen_range_inl
#print axioms isClopen_range_inr
#print axioms isClopen_range_sigmaMk
#print axioms Topology.IsQuotientMap.isClopen_preimage
#print axioms continuous_boolIndicator_iff_isClopen
#print axioms continuousOn_boolIndicator_iff_isClopen
