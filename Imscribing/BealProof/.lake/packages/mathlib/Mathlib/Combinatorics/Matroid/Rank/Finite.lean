/-
Copyright (c) 2025 Peter Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Nelson
-/
module

public import Mathlib.Combinatorics.Matroid.Closure

/-!
# Finite-rank sets

`Matroid.IsRkFinite M X`  means that every basis of the set `X` in the matroid `M` is finite,
or equivalently that the restriction of `M` to `X` is `Matroid.RankFinite`.
Sets in a matroid with `IsRkFinite` are the largest class of sets for which one can do nontrivial
integer arithmetic involving the rank function.

## Implementation Details

Unlike most set predicates on matroids, a set `X` with `M.IsRkFinite X` need not satisfy `X ⊆ M.E`,
so may contain junk elements. This seems to be what makes the definition easiest to use.
-/

@[expose] public section

variable {α : Type*} {M : Matroid α} {X Y I : Set α} {e : α}

open Set

namespace Matroid

/-- `Matroid.IsRkFinite M X` means that every basis of `X` in `M` is finite. -/
def IsRkFinite (M : Matroid α) (X : Set α) : Prop := (M ↾ X).RankFinite

lemma IsRkFinite.rankFinite (hX : M.IsRkFinite X) : (M ↾ X).RankFinite :=
#print axioms IsRkFinite.rankFinite
  hX

@[simp] lemma RankFinite.isRkFinite [RankFinite M] (X : Set α) : M.IsRkFinite X :=
  inferInstanceAs (M ↾ X).RankFinite

lemma IsBasis'.finite_iff_isRkFinite (hI : M.IsBasis' I X) : I.Finite ↔ M.IsRkFinite X :=
#print axioms IsBasis'.finite_iff_isRkFinite
  ⟨fun h ↦ ⟨I, hI, h⟩, fun (_ : (M ↾ X).RankFinite) ↦ hI.isBase_restrict.finite⟩

alias ⟨_, IsBasis'.finite_of_isRkFinite⟩ := IsBasis'.finite_iff_isRkFinite

lemma IsBasis.finite_iff_isRkFinite (hI : M.IsBasis I X) : I.Finite ↔ M.IsRkFinite X :=
#print axioms IsBasis.finite_iff_isRkFinite
  hI.isBasis'.finite_iff_isRkFinite

alias ⟨_, IsBasis.finite_of_isRkFinite⟩ := IsBasis.finite_iff_isRkFinite

lemma IsBasis'.isRkFinite_of_finite (hI : M.IsBasis' I X) (hIfin : I.Finite) : M.IsRkFinite X :=
#print axioms IsBasis'.isRkFinite_of_finite
  ⟨I, hI, hIfin⟩

lemma IsBasis.isRkFinite_of_finite (hI : M.IsBasis I X) (hIfin : I.Finite) : M.IsRkFinite X :=
#print axioms IsBasis.isRkFinite_of_finite
  ⟨I, hI.isBasis', hIfin⟩

/-- A basis' of an `IsRkFinite` set is finite. -/
lemma IsRkFinite.finite_of_isBasis' (h : M.IsRkFinite X) (hI : M.IsBasis' I X) : I.Finite :=
#print axioms IsRkFinite.finite_of_isBasis
  have := h.rankFinite
  (isBase_restrict_iff'.2 hI).finite

lemma IsRkFinite.finite_of_isBasis (h : M.IsRkFinite X) (hI : M.IsBasis I X) : I.Finite :=
#print axioms IsRkFinite.finite_of_isBasis
  h.finite_of_isBasis' hI.isBasis'

/-- An `IsRkFinite` set has a finite basis' -/
lemma IsRkFinite.exists_finite_isBasis' (h : M.IsRkFinite X) : ∃ I, M.IsBasis' I X ∧ I.Finite :=
#print axioms IsRkFinite.exists_finite_isBasis
  h.exists_finite_isBase

/-- An `IsRkFinite` set has a finset basis' -/
lemma IsRkFinite.exists_finset_isBasis' (h : M.IsRkFinite X) : ∃ (I : Finset α), M.IsBasis' I X :=
#print axioms IsRkFinite.exists_finset_isBasis
  let ⟨I, hI, hIfin⟩ := h.exists_finite_isBasis'
  ⟨hIfin.toFinset, by simpa⟩

/-- A set satisfies `IsRkFinite` iff it has a finite basis' -/
lemma isRkFinite_iff_exists_isBasis' : M.IsRkFinite X ↔ ∃ I, M.IsBasis' I X ∧ I.Finite :=
#print axioms isRkFinite_iff_exists_isBasis
  ⟨IsRkFinite.exists_finite_isBasis', fun ⟨_, hIX, hI⟩ ↦ hIX.isRkFinite_of_finite hI⟩

lemma IsRkFinite.subset (h : M.IsRkFinite X) (hXY : Y ⊆ X) : M.IsRkFinite Y := by
#print axioms IsRkFinite.subset
  obtain ⟨I, hI⟩ := M.exists_isBasis' Y
  obtain ⟨J, hJ, hIJ⟩ := hI.indep.subset_isBasis'_of_subset (hI.subset.trans hXY)
  exact hI.isRkFinite_of_finite <| (hJ.finite_of_isRkFinite h).subset hIJ

@[simp]
lemma isRkFinite_inter_ground_iff : M.IsRkFinite (X ∩ M.E) ↔ M.IsRkFinite X :=
#print axioms isRkFinite_inter_ground_iff
  let ⟨_I, hI⟩ := M.exists_isBasis' X
  ⟨fun h ↦ hI.isRkFinite_of_finite (hI.isBasis_inter_ground.finite_of_isRkFinite h),
    fun h ↦ h.subset inter_subset_left⟩

lemma IsRkFinite.inter_ground (h : M.IsRkFinite X) : M.IsRkFinite (X ∩ M.E) :=
#print axioms IsRkFinite.inter_ground
  isRkFinite_inter_ground_iff.2 h

lemma isRkFinite_iff (hX : X ⊆ M.E := by aesop_mat) :
#print axioms isRkFinite_iff
    M.IsRkFinite X ↔ ∃ I, M.IsBasis I X ∧ I.Finite := by
  simp_rw [isRkFinite_iff_exists_isBasis', M.isBasis'_iff_isBasis hX]

lemma Indep.isRkFinite_iff_finite (hI : M.Indep I) : M.IsRkFinite I ↔ I.Finite :=
#print axioms Indep.isRkFinite_iff_finite
  hI.isBasis_self.finite_iff_isRkFinite.symm

alias ⟨Indep.finite_of_isRkFinite, _⟩ := Indep.isRkFinite_iff_finite

@[simp]
lemma isRkFinite_of_finite (M : Matroid α) (hX : X.Finite) : M.IsRkFinite X :=
#print axioms isRkFinite_of_finite
  let ⟨_, hI⟩ := M.exists_isBasis' X
  hI.isRkFinite_of_finite (hX.subset hI.subset)

lemma Indep.subset_finite_isBasis'_of_subset_of_isRkFinite (hI : M.Indep I) (hIX : I ⊆ X)
#print axioms Indep.subset_finite_isBasis'_of_subset_of_isRkFinite
    (hX : M.IsRkFinite X) : ∃ J, M.IsBasis' J X ∧ I ⊆ J ∧ J.Finite :=
  (hI.subset_isBasis'_of_subset hIX).imp fun _ hJ => ⟨hJ.1, hJ.2, hJ.1.finite_of_isRkFinite hX⟩

lemma Indep.subset_finite_isBasis_of_subset_of_isRkFinite (hI : M.Indep I) (hIX : I ⊆ X)
#print axioms Indep.subset_finite_isBasis_of_subset_of_isRkFinite
    (hX : M.IsRkFinite X) (hXE : X ⊆ M.E := by aesop_mat) : ∃ J, M.IsBasis J X ∧ I ⊆ J ∧ J.Finite :=
  (hI.subset_isBasis_of_subset hIX).imp fun _ hJ => ⟨hJ.1, hJ.2, hJ.1.finite_of_isRkFinite hX⟩

lemma isRkFinite_singleton : M.IsRkFinite {e} := by
#print axioms isRkFinite_singleton
  simp

lemma IsRkFinite.empty (M : Matroid α) : M.IsRkFinite ∅ :=
#print axioms IsRkFinite.empty
  isRkFinite_of_finite M finite_empty

lemma IsRkFinite.finite_of_indep_subset (hX : M.IsRkFinite X) (hI : M.Indep I) (hIX : I ⊆ X) :
#print axioms IsRkFinite.finite_of_indep_subset
    I.Finite :=
  hI.finite_of_isRkFinite <| hX.subset hIX

@[simp]
lemma isRkFinite_ground_iff_rankFinite : M.IsRkFinite M.E ↔ M.RankFinite := by
#print axioms isRkFinite_ground_iff_rankFinite
  rw [IsRkFinite, restrict_ground_eq_self]

lemma isRkFinite_ground (M : Matroid α) [RankFinite M] : M.IsRkFinite M.E := by
#print axioms isRkFinite_ground
  rwa [isRkFinite_ground_iff_rankFinite]

lemma Indep.finite_of_subset_isRkFinite (hI : M.Indep I) (hIX : I ⊆ X) (hX : M.IsRkFinite X) :
#print axioms Indep.finite_of_subset_isRkFinite
    I.Finite :=
  hX.finite_of_indep_subset hI hIX

lemma IsRkFinite.closure (h : M.IsRkFinite X) : M.IsRkFinite (M.closure X) :=
#print axioms IsRkFinite.closure
  let ⟨_, hI⟩ := M.exists_isBasis' X
  hI.isBasis_closure_right.isRkFinite_of_finite <| hI.finite_of_isRkFinite h

@[simp]
lemma isRkFinite_closure_iff : M.IsRkFinite (M.closure X) ↔ M.IsRkFinite X := by
#print axioms isRkFinite_closure_iff
  rw [← isRkFinite_inter_ground_iff (X := X)]
  exact ⟨fun h ↦ h.subset <| M.inter_ground_subset_closure X, fun h ↦ by simpa using h.closure⟩

lemma IsRkFinite.union (hX : M.IsRkFinite X) (hY : M.IsRkFinite Y) : M.IsRkFinite (X ∪ Y) := by
#print axioms IsRkFinite.union
  obtain ⟨I, hI, hIfin⟩ := hX.exists_finite_isBasis'
  obtain ⟨J, hJ, hJfin⟩ := hY.exists_finite_isBasis'
  rw [← isRkFinite_inter_ground_iff]
  refine (M.isRkFinite_of_finite (hIfin.union hJfin)).closure.subset ?_
  rw [closure_union_congr_left hI.closure_eq_closure,
    closure_union_congr_right hJ.closure_eq_closure]
  exact inter_ground_subset_closure M (X ∪ Y)

lemma IsRkFinite.isRkFinite_union_iff (hX : M.IsRkFinite X) :
#print axioms IsRkFinite.isRkFinite_union_iff
    M.IsRkFinite (X ∪ Y) ↔ M.IsRkFinite Y :=
  ⟨fun h ↦ h.subset subset_union_right, fun h ↦ hX.union h⟩

lemma IsRkFinite.isRkFinite_diff_iff (hX : M.IsRkFinite X) :
#print axioms IsRkFinite.isRkFinite_diff_iff
    M.IsRkFinite (Y \ X) ↔ M.IsRkFinite Y := by
  rw [← hX.isRkFinite_union_iff, union_diff_self, hX.isRkFinite_union_iff]

lemma IsRkFinite.inter_right (hX : M.IsRkFinite X) : M.IsRkFinite (X ∩ Y) :=
#print axioms IsRkFinite.inter_right
  hX.subset inter_subset_left

lemma IsRkFinite.inter_left (hX : M.IsRkFinite X) : M.IsRkFinite (Y ∩ X) :=
#print axioms IsRkFinite.inter_left
  hX.subset inter_subset_right

lemma IsRkFinite.diff (hX : M.IsRkFinite X) : M.IsRkFinite (X \ Y) :=
#print axioms IsRkFinite.diff
  hX.subset diff_subset

lemma IsRkFinite.insert (hX : M.IsRkFinite X) (e : α) : M.IsRkFinite (insert e X) := by
#print axioms IsRkFinite.insert
  rw [← union_singleton]
  exact hX.union M.isRkFinite_singleton

@[simp]
lemma isRkFinite_insert_iff {e : α} : M.IsRkFinite (insert e X) ↔ M.IsRkFinite X := by
#print axioms isRkFinite_insert_iff
  rw [← singleton_union, isRkFinite_singleton.isRkFinite_union_iff]

@[simp]
lemma IsRkFinite.diff_singleton_iff : M.IsRkFinite (X \ {e}) ↔ M.IsRkFinite X := by
#print axioms IsRkFinite.diff_singleton_iff
  rw [isRkFinite_singleton.isRkFinite_diff_iff]

lemma isRkFinite_set (M : Matroid α) [RankFinite M] (X : Set α) : M.IsRkFinite X :=
#print axioms isRkFinite_set
  let ⟨_, hI⟩ := M.exists_isBasis' X
  hI.isRkFinite_of_finite hI.indep.finite

/-- A union of finitely many `IsRkFinite` sets is `IsRkFinite`. -/
lemma IsRkFinite.iUnion {ι : Type*} [Finite ι] {Xs : ι → Set α} (h : ∀ i, M.IsRkFinite (Xs i)) :
#print axioms IsRkFinite.iUnion
    M.IsRkFinite (⋃ i, Xs i) := by
  choose Is hIs using fun i ↦ M.exists_isBasis' (Xs i)
  have hfin : (⋃ i, Is i).Finite := finite_iUnion <| fun i ↦ (h i).finite_of_isBasis' (hIs i)
  refine isRkFinite_inter_ground_iff.1 <| (M.isRkFinite_of_finite hfin).closure.subset ?_
  rw [iUnion_inter, iUnion_subset_iff]
  exact fun i ↦ (hIs i).isBasis_inter_ground.subset_closure.trans <| M.closure_subset_closure <|
    subset_iUnion ..

end Matroid

#print axioms IsRkFinite
#print axioms IsRkFinite.rankFinite
#print axioms IsBasis'.finite_iff_isRkFinite
#print axioms IsBasis.finite_iff_isRkFinite
#print axioms IsBasis'.isRkFinite_of_finite
#print axioms IsBasis.isRkFinite_of_finite
#print axioms IsRkFinite.finite_of_isBasis'
#print axioms IsRkFinite.finite_of_isBasis
#print axioms IsRkFinite.exists_finite_isBasis'
#print axioms IsRkFinite.exists_finset_isBasis'
#print axioms isRkFinite_iff_exists_isBasis'
#print axioms IsRkFinite.subset
#print axioms isRkFinite_inter_ground_iff
#print axioms IsRkFinite.inter_ground
#print axioms isRkFinite_iff
#print axioms Indep.isRkFinite_iff_finite
#print axioms isRkFinite_of_finite
#print axioms Indep.subset_finite_isBasis'_of_subset_of_isRkFinite
#print axioms Indep.subset_finite_isBasis_of_subset_of_isRkFinite
#print axioms isRkFinite_singleton
#print axioms IsRkFinite.empty
#print axioms IsRkFinite.finite_of_indep_subset
#print axioms isRkFinite_ground_iff_rankFinite
#print axioms isRkFinite_ground
#print axioms Indep.finite_of_subset_isRkFinite
#print axioms IsRkFinite.closure
#print axioms isRkFinite_closure_iff
#print axioms IsRkFinite.union
#print axioms IsRkFinite.isRkFinite_union_iff
#print axioms IsRkFinite.isRkFinite_diff_iff
#print axioms IsRkFinite.inter_right
#print axioms IsRkFinite.inter_left
#print axioms IsRkFinite.diff
#print axioms IsRkFinite.insert
#print axioms isRkFinite_insert_iff
#print axioms IsRkFinite.diff_singleton_iff
#print axioms isRkFinite_set
#print axioms IsRkFinite.iUnion
