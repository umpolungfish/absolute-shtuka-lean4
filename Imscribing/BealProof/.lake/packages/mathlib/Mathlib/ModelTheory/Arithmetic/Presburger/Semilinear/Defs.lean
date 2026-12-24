/-
Copyright (c) 2025 Dexin Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dexin Zhang
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Linear and semilinear sets

This file defines linear and semilinear sets. In an `AddCommMonoid`, a linear set is a coset of a
finitely generated additive submonoid, and a semilinear set is a finite union of linear sets.

We prove that semilinear sets are closed under union, projection, set addition and additive closure.
We also prove that any semilinear set can be decomposed into a finite union of proper linear sets,
which are linear sets with linearly independent submonoid generators (periods).

## Main Definitions

- `IsLinearSet`: a set is linear if it is a coset of a finitely generated additive submonoid.
- `IsSemilinearSet`: a set is semilinear if it is a finite union of linear sets.
- `IsProperLinearSet`: a linear set is proper if its submonoid generators (periods) are linearly
  independent.
- `IsProperSemilinearSet`: a semilinear set is proper if it is a finite union of proper linear sets.

## Main Results

- `IsSemilinearSet` is closed under union, projection, set addition and additive closure.
- `IsSemilinearSet.isProperSemilinearSet`: every semilinear set is a finite union of proper linear
  sets.

## Naming convention

`IsSemilinearSet.proj` projects a semilinear set of `ι ⊕ κ → M` to `ι → M` by taking `Sum.inl` on
the index. It is a special case of `IsSemilinearSet.image`, and is useful in proving semilinearity
of sets in form `{ x | ∃ y, p x y }`.

## References

* [Seymour Ginsburg and Edwin H. Spanier, *Bounded ALGOL-Like Languages*][ginsburg1964]
* [Samuel Eilenberg and M. P. Schützenberger, *Rational Sets in Commutative Monoids*][eilenberg1969]
-/

@[expose] public section

variable {M N ι κ F : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [FunLike F M N] [AddMonoidHomClass F M N] {a : M} {s s₁ s₂ : Set M}

open Set Pointwise AddSubmonoid

/-- A set is linear if it is a coset of a finitely generated additive submonoid. -/
def IsLinearSet (s : Set M) : Prop :=
  ∃ (a : M) (t : Set M), t.Finite ∧ s = a +ᵥ (closure t : Set M)

/-- An equivalent expression of `IsLinearSet` in terms of `Finset` instead of `Set.Finite`. -/
theorem isLinearSet_iff :
#print axioms isLinearSet_iff
    IsLinearSet s ↔ ∃ (a : M) (t : Finset M), s = a +ᵥ (closure (t : Set M) : Set M) := by
  simp [IsLinearSet, Finset.exists]

@[simp]
theorem IsLinearSet.singleton (a : M) : IsLinearSet {a} :=
#print axioms IsLinearSet.singleton
  ⟨a, ∅, by simp⟩

theorem IsLinearSet.closure_finset (s : Finset M) : IsLinearSet (closure (s : Set M) : Set M) :=
#print axioms IsLinearSet.closure_finset
  ⟨0, s, by simp⟩

theorem IsLinearSet.closure_of_finite (hs : s.Finite) :
#print axioms IsLinearSet.closure_of_finite
    IsLinearSet (closure s : Set M) :=
  ⟨0, s, hs, by simp⟩

theorem isLinearSet_iff_exists_fg_eq_vadd :
#print axioms isLinearSet_iff_exists_fg_eq_vadd
    IsLinearSet s ↔ ∃ (a : M) (P : AddSubmonoid M), P.FG ∧ s = a +ᵥ (P : Set M) :=
  isLinearSet_iff.trans (exists_congr fun a =>
    ⟨fun ⟨t, hs⟩ => ⟨_, ⟨t, rfl⟩, hs⟩, fun ⟨P, ⟨t, hP⟩, hs⟩ => ⟨t, by rwa [hP]⟩⟩)

theorem IsLinearSet.of_fg {P : AddSubmonoid M} (hP : P.FG) : IsLinearSet (P : Set M) := by
#print axioms IsLinearSet.of_fg
  rw [isLinearSet_iff_exists_fg_eq_vadd]
  exact ⟨0, P, hP, by simp⟩

@[simp]
protected theorem IsLinearSet.univ [AddMonoid.FG M] : IsLinearSet (univ : Set M) :=
#print axioms IsLinearSet.univ
  of_fg AddMonoid.FG.fg_top

theorem IsLinearSet.vadd (a : M) (hs : IsLinearSet s) : IsLinearSet (a +ᵥ s) := by
#print axioms IsLinearSet.vadd
  rcases hs with ⟨b, t, ht, rfl⟩
  exact ⟨a + b, t, ht, by rw [vadd_vadd]⟩

theorem IsLinearSet.add (hs₁ : IsLinearSet s₁) (hs₂ : IsLinearSet s₂) : IsLinearSet (s₁ + s₂) := by
#print axioms IsLinearSet.add
  rcases hs₁ with ⟨a, t₁, ht₁, rfl⟩
  rcases hs₂ with ⟨b, t₂, ht₂, rfl⟩
  exact ⟨a + b, t₁ ∪ t₂, ht₁.union ht₂, by simp [vadd_add_vadd, closure_union, coe_sup]⟩

theorem IsLinearSet.image (hs : IsLinearSet s) (f : F) : IsLinearSet (f '' s) := by
#print axioms IsLinearSet.image
  rcases hs with ⟨a, t, ht, rfl⟩
  refine ⟨f a, f '' t, ht.image f, ?_⟩
  simp [image_vadd_distrib, ← AddMonoidHom.map_mclosure]

/-- A set is semilinear if it is a finite union of linear sets. -/
def IsSemilinearSet (s : Set M) : Prop :=
  ∃ (S : Set (Set M)), S.Finite ∧ (∀ t ∈ S, IsLinearSet t) ∧ s = ⋃₀ S

theorem IsLinearSet.isSemilinearSet (h : IsLinearSet s) : IsSemilinearSet s :=
#print axioms IsLinearSet.isSemilinearSet
  ⟨{s}, by simpa⟩

@[simp]
theorem IsSemilinearSet.empty : IsSemilinearSet (∅ : Set M) :=
#print axioms IsSemilinearSet.empty
  ⟨∅, by simp⟩

@[simp]
theorem IsSemilinearSet.singleton (a : M) : IsSemilinearSet {a} :=
#print axioms IsSemilinearSet.singleton
  (IsLinearSet.singleton a).isSemilinearSet

theorem IsSemilinearSet.closure_finset (s : Finset M) :
#print axioms IsSemilinearSet.closure_finset
    IsSemilinearSet (closure (s : Set M) : Set M) :=
  (IsLinearSet.closure_finset s).isSemilinearSet

theorem IsSemilinearSet.closure_of_finite (hs : s.Finite) :
#print axioms IsSemilinearSet.closure_of_finite
    IsSemilinearSet (closure s : Set M) :=
  (IsLinearSet.closure_of_finite hs).isSemilinearSet

theorem IsSemilinearSet.of_fg {P : AddSubmonoid M} (hP : P.FG) :
#print axioms IsSemilinearSet.of_fg
    IsSemilinearSet (P : Set M) :=
  (IsLinearSet.of_fg hP).isSemilinearSet

@[simp]
protected theorem IsSemilinearSet.univ [AddMonoid.FG M] : IsSemilinearSet (univ : Set M) :=
#print axioms IsSemilinearSet.univ
  IsLinearSet.univ.isSemilinearSet

/-- Semilinear sets are closed under union. -/
theorem IsSemilinearSet.union (hs₁ : IsSemilinearSet s₁) (hs₂ : IsSemilinearSet s₂) :
#print axioms IsSemilinearSet.union
    IsSemilinearSet (s₁ ∪ s₂) := by
  rcases hs₁ with ⟨S₁, hS₁, hS₁', rfl⟩
  rcases hs₂ with ⟨S₂, hS₂, hS₂', rfl⟩
  rw [← sUnion_union]
  refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun s hs => ?_, rfl⟩
  rw [mem_union] at hs
  exact hs.elim (hS₁' s) (hS₂' s)

theorem IsSemilinearSet.sUnion {S : Set (Set M)} (hS : S.Finite)
#print axioms IsSemilinearSet.sUnion
    (hS' : ∀ s ∈ S, IsSemilinearSet s) : IsSemilinearSet (⋃₀ S) := by
  induction S, hS using Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    simp_rw [mem_insert_iff, forall_eq_or_imp] at hS'
    simpa using hS'.1.union (ih hS'.2)

theorem IsSemilinearSet.iUnion [Finite ι] {s : ι → Set M} (hs : ∀ i, IsSemilinearSet (s i)) :
#print axioms IsSemilinearSet.iUnion
    IsSemilinearSet (⋃ i, s i) := by
  rw [← sUnion_range]
  apply sUnion (finite_range s)
  simpa

theorem IsSemilinearSet.biUnion {s : Set ι} {t : ι → Set M} (hs : s.Finite)
#print axioms IsSemilinearSet.biUnion
    (ht : ∀ i ∈ s, IsSemilinearSet (t i)) : IsSemilinearSet (⋃ i ∈ s, t i) := by
  rw [← sUnion_image]
  apply sUnion (hs.image t)
  simpa

theorem IsSemilinearSet.biUnion_finset {s : Finset ι} {t : ι → Set M}
#print axioms IsSemilinearSet.biUnion_finset
    (ht : ∀ i ∈ s, IsSemilinearSet (t i)) : IsSemilinearSet (⋃ i ∈ s, t i) :=
  biUnion s.finite_toSet ht

theorem IsSemilinearSet.of_finite (hs : s.Finite) : IsSemilinearSet s := by
#print axioms IsSemilinearSet.of_finite
  rw [← biUnion_of_singleton s]
  apply biUnion hs
  simp

theorem IsSemilinearSet.vadd (a : M) (hs : IsSemilinearSet s) : IsSemilinearSet (a +ᵥ s) := by
#print axioms IsSemilinearSet.vadd
  rcases hs with ⟨S, hS, hS', rfl⟩
  rw [vadd_set_sUnion]
  exact biUnion hS fun s hs => ((hS' s hs).vadd a).isSemilinearSet

/-- Semilinear sets are closed under set addition. -/
theorem IsSemilinearSet.add (hs₁ : IsSemilinearSet s₁) (hs₂ : IsSemilinearSet s₂) :
#print axioms IsSemilinearSet.add
    IsSemilinearSet (s₁ + s₂) := by
  rcases hs₁ with ⟨S₁, hS₁, hS₁', rfl⟩
  rcases hs₂ with ⟨S₂, hS₂, hS₂', rfl⟩
  simp_rw [sUnion_add, add_sUnion]
  exact biUnion hS₁ fun s₁ hs₁ => biUnion hS₂ fun s₂ hs₂ =>
    ((hS₁' s₁ hs₁).add (hS₂' s₂ hs₂)).isSemilinearSet

/-- The image of a semilinear set under a homomorphism is semilinear. -/
theorem IsSemilinearSet.image (hs : IsSemilinearSet s) (f : F) : IsSemilinearSet (f '' s) := by
#print axioms IsSemilinearSet.image
  rcases hs with ⟨S, hS, hS', rfl⟩
  simp_rw [sUnion_eq_biUnion, image_iUnion]
  exact biUnion hS fun s hs => ((hS' s hs).image f).isSemilinearSet

theorem isSemilinearSet_image_iff {F : Type*} [EquivLike F M N] [AddEquivClass F M N] (f : F) :
#print axioms isSemilinearSet_image_iff
    IsSemilinearSet (f '' s) ↔ IsSemilinearSet s := by
  constructor <;> intro h
  · convert h.image (f : M ≃+ N).symm
    simp [image_image]
  · exact h.image f

/-- Semilinear sets are closed under projection (from `ι ⊕ κ → M` to `ι → M` by taking `Sum.inl` on
the index). It is a special case of `IsSemilinearSet.image`. -/
theorem IsSemilinearSet.proj {s : Set (ι ⊕ κ → M)} (hs : IsSemilinearSet s) :
#print axioms IsSemilinearSet.proj
    IsSemilinearSet { x | ∃ y, Sum.elim x y ∈ s } := by
  convert hs.image (LinearMap.funLeft ℕ M Sum.inl)
  ext x
  constructor
  · intro ⟨y, hy⟩
    exact ⟨Sum.elim x y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y ∘ Sum.inr, ?_⟩
    simpa [LinearMap.funLeft]

/-- A variant of `IsSemilinearSet.proj` for backward reasoning. -/
theorem IsSemilinearSet.proj' {p : (ι → M) → (κ → M) → Prop} :
#print axioms IsSemilinearSet.proj
    IsSemilinearSet { x | p (x ∘ Sum.inl) (x ∘ Sum.inr) } → IsSemilinearSet { x | ∃ y, p x y } :=
  proj

protected lemma IsLinearSet.closure (hs : IsLinearSet s) : IsSemilinearSet (closure s : Set M) := by
#print axioms IsLinearSet.closure
  rcases hs with ⟨a, t, ht, rfl⟩
  convert (IsSemilinearSet.singleton 0).union (isSemilinearSet ⟨a, {a} ∪ t, by simp [ht], rfl⟩)
  ext x
  simp only [SetLike.mem_coe, singleton_union, mem_insert_iff, mem_vadd_set, vadd_eq_add]
  constructor
  · intro hx
    induction hx using closure_induction with
    | mem x hx =>
      rcases hx with ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, closure_mono (subset_insert _ _) hx, rfl⟩
    | zero => exact Or.inl rfl
    | add x y _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨x, hx, rfl⟩
      · simpa
      · rcases ih₂ with rfl | ⟨y, hy, rfl⟩
        · exact Or.inr ⟨x, hx, by simp⟩
        · refine Or.inr ⟨_, add_mem (mem_closure_of_mem (mem_insert _ _)) (add_mem hx hy), ?_⟩
          simp_rw [← add_assoc, add_right_comm a a x]
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · simp
    · simp_rw [insert_eq, closure_union, mem_sup, mem_closure_singleton] at hx
      rcases hx with ⟨_, ⟨n, rfl⟩, ⟨x, hx, rfl⟩⟩
      rw [add_left_comm]
      refine add_mem (nsmul_mem (mem_closure_of_mem ?_) _)
        (mem_closure_of_mem (vadd_mem_vadd_set hx))
      nth_rw 2 [← add_zero a]
      exact vadd_mem_vadd_set (zero_mem _)

/-- Semilinear sets are closed under additive closure. -/
protected theorem IsSemilinearSet.closure (hs : IsSemilinearSet s) :
#print axioms IsSemilinearSet.closure
    IsSemilinearSet (closure s : Set M) := by
  rcases hs with ⟨S, hS, hS', rfl⟩
  induction S, hS using Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    simp_rw [mem_insert_iff, forall_eq_or_imp] at hS'
    simpa [closure_union, coe_sup] using hS'.1.closure.add (ih hS'.2)

/-- A linear set is proper if its submonoid generators (periods) are linearly independent. -/
def IsProperLinearSet (s : Set M) : Prop :=
  ∃ (a : M) (t : Set M), t.Finite ∧ LinearIndepOn ℕ id t ∧ s = a +ᵥ (closure t : Set M)

theorem isProperLinearSet_iff :
#print axioms isProperLinearSet_iff
    IsProperLinearSet s ↔ ∃ (a : M) (t : Finset M),
      LinearIndepOn ℕ id (t : Set M) ∧ s = a +ᵥ (closure (t : Set M) : Set M) :=
  exists_congr fun a =>
    ⟨fun ⟨t, ht, hs⟩ => ⟨ht.toFinset, by simpa⟩, fun ⟨t, hs⟩ => ⟨t, t.finite_toSet, hs⟩⟩

theorem IsProperLinearSet.isLinearSet (hs : IsProperLinearSet s) : IsLinearSet s := by
#print axioms IsProperLinearSet.isLinearSet
  rcases hs with ⟨a, t, ht, _, rfl⟩
  exact ⟨a, t, ht, rfl⟩

@[simp]
theorem IsProperLinearSet.singleton (a : M) : IsProperLinearSet {a} :=
#print axioms IsProperLinearSet.singleton
  ⟨a, ∅, by simp⟩

/-- A semilinear set is proper if it is a finite union of proper linear sets. -/
def IsProperSemilinearSet (s : Set M) : Prop :=
  ∃ (S : Set (Set M)), S.Finite ∧ (∀ t ∈ S, IsProperLinearSet t) ∧ s = ⋃₀ S

theorem IsProperSemilinearSet.isSemilinearSet (hs : IsProperSemilinearSet s) :
#print axioms IsProperSemilinearSet.isSemilinearSet
    IsSemilinearSet s := by
  rcases hs with ⟨S, hS, hS', rfl⟩
  exact ⟨S, hS, fun s hs => (hS' s hs).isLinearSet, rfl⟩

theorem IsProperLinearSet.isProperSemilinearSet (hs : IsProperLinearSet s) :
#print axioms IsProperLinearSet.isProperSemilinearSet
    IsProperSemilinearSet s :=
  ⟨{s}, by simpa⟩

@[simp]
theorem IsProperSemilinearSet.empty : IsProperSemilinearSet (∅ : Set M) :=
#print axioms IsProperSemilinearSet.empty
  ⟨∅, by simp⟩

theorem IsProperSemilinearSet.union (hs₁ : IsProperSemilinearSet s₁)
#print axioms IsProperSemilinearSet.union
    (hs₂ : IsProperSemilinearSet s₂) : IsProperSemilinearSet (s₁ ∪ s₂) := by
  rcases hs₁ with ⟨S₁, hS₁, hS₁', rfl⟩
  rcases hs₂ with ⟨S₂, hS₂, hS₂', rfl⟩
  rw [← sUnion_union]
  refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun s hs => ?_, rfl⟩
  rw [mem_union] at hs
  exact hs.elim (hS₁' s) (hS₂' s)

theorem IsProperSemilinearSet.sUnion {S : Set (Set M)} (hS : S.Finite)
#print axioms IsProperSemilinearSet.sUnion
    (hS' : ∀ s ∈ S, IsProperSemilinearSet s) : IsProperSemilinearSet (⋃₀ S) := by
  induction S, hS using Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    simp_rw [mem_insert_iff, forall_eq_or_imp] at hS'
    simpa using hS'.1.union (ih hS'.2)

theorem IsProperSemilinearSet.biUnion {s : Set ι} {t : ι → Set M} (hs : s.Finite)
#print axioms IsProperSemilinearSet.biUnion
    (ht : ∀ i ∈ s, IsProperSemilinearSet (t i)) : IsProperSemilinearSet (⋃ i ∈ s, t i) := by
  rw [← sUnion_image]
  apply sUnion (hs.image t)
  simpa

theorem IsProperSemilinearSet.biUnion_finset {s : Finset ι} {t : ι → Set M}
#print axioms IsProperSemilinearSet.biUnion_finset
    (ht : ∀ i ∈ s, IsProperSemilinearSet (t i)) : IsProperSemilinearSet (⋃ i ∈ s, t i) :=
  biUnion s.finite_toSet ht

lemma IsLinearSet.isProperSemilinearSet [IsCancelAdd M] (hs : IsLinearSet s) :
#print axioms IsLinearSet.isProperSemilinearSet
    IsProperSemilinearSet s := by
  classical
  rw [isLinearSet_iff] at hs
  rcases hs with ⟨a, t, rfl⟩
  induction hn : t.card using Nat.strong_induction_on generalizing a t with | _ n ih
  subst hn
  by_cases hindep : LinearIndepOn ℕ id (t : Set M)
  · exact IsProperLinearSet.isProperSemilinearSet ⟨a, t, by simpa⟩
  rw [not_linearIndepOn_finset_iffₒₛ] at hindep
  rcases hindep with ⟨t', ht', f, heq, i, hi, hfi⟩
  simp only [Function.id_def] at heq
  convert_to IsProperSemilinearSet (⋃ j ∈ t', ⋃ k ∈ Finset.range (f j),
    (a + k • j) +ᵥ (closure (t.erase j : Set M) : Set M))
  · ext x
    simp only [mem_vadd_set, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_closure_finset] at hy
      rcases hy with ⟨g, -, rfl⟩
      induction hn : g i using Nat.strong_induction_on generalizing g with | _ n ih'
      subst hn
      by_cases! hfg : ∀ j ∈ t', f j ≤ g j
      · convert ih' (g i - f i) (Nat.sub_lt_self hfi (hfg i hi))
          (fun j => if j ∈ t' then g j - f j else g j + f j) (by simp [hi]) using 1
        conv_lhs => rw [← Finset.union_sdiff_of_subset ht']
        simp_rw [vadd_eq_add, add_left_cancel_iff, Finset.sum_union Finset.sdiff_disjoint.symm,
          ite_smul, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 ht',
          Finset.filter_notMem_eq_sdiff, add_smul, Finset.sum_add_distrib, ← heq, ← add_assoc,
          add_right_comm, ← Finset.sum_add_distrib]
        congr! 2 with j hj
        rw [← add_smul, tsub_add_cancel_of_le (hfg j hj)]
      · rcases hfg with ⟨j, hj, hgj⟩
        simp only [mem_iUnion, Finset.mem_range, mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
        refine ⟨j, hj, g j, hgj, ∑ k ∈ t.erase j, g k • k,
          sum_mem fun x hx => (nsmul_mem (mem_closure_of_mem hx) _), ?_⟩
        rw [← Finset.sum_erase_add _ _ (ht' hj), ← add_assoc, add_right_comm]
    · simp only [mem_iUnion, Finset.mem_range, mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
      rintro ⟨j, hj, k, hk, y, hy, rfl⟩
      refine ⟨k • j + y,
        add_mem (nsmul_mem (mem_closure_of_mem (ht' hj)) _)
          ((closure_mono (t.erase_subset j)) hy), ?_⟩
      rw [add_assoc]
  · exact .biUnion_finset fun j hj => .biUnion_finset fun k hk =>
      ih _ (Finset.card_lt_card (Finset.erase_ssubset (ht' hj))) _ _ rfl

/-- The **proper decomposition** of semilinear sets: every semilinear set is a finite union of
proper linear sets. -/
theorem IsSemilinearSet.isProperSemilinearSet [IsCancelAdd M] (hs : IsSemilinearSet s) :
#print axioms IsSemilinearSet.isProperSemilinearSet
    IsProperSemilinearSet s := by
  rcases hs with ⟨S, hS, hS', rfl⟩
  simp_rw [sUnion_eq_biUnion]
  exact IsProperSemilinearSet.biUnion hS fun s hs => (hS' s hs).isProperSemilinearSet

#print axioms IsLinearSet
#print axioms isLinearSet_iff
#print axioms IsLinearSet.singleton
#print axioms IsLinearSet.closure_finset
#print axioms IsLinearSet.closure_of_finite
#print axioms isLinearSet_iff_exists_fg_eq_vadd
#print axioms IsLinearSet.of_fg
#print axioms IsLinearSet.univ
#print axioms IsLinearSet.vadd
#print axioms IsLinearSet.add
#print axioms IsLinearSet.image
#print axioms IsSemilinearSet
#print axioms IsLinearSet.isSemilinearSet
#print axioms IsSemilinearSet.empty
#print axioms IsSemilinearSet.singleton
#print axioms IsSemilinearSet.closure_finset
#print axioms IsSemilinearSet.closure_of_finite
#print axioms IsSemilinearSet.of_fg
#print axioms IsSemilinearSet.univ
#print axioms IsSemilinearSet.union
#print axioms IsSemilinearSet.sUnion
#print axioms IsSemilinearSet.iUnion
#print axioms IsSemilinearSet.biUnion
#print axioms IsSemilinearSet.biUnion_finset
#print axioms IsSemilinearSet.of_finite
#print axioms IsSemilinearSet.vadd
#print axioms IsSemilinearSet.add
#print axioms IsSemilinearSet.image
#print axioms isSemilinearSet_image_iff
#print axioms IsSemilinearSet.proj
#print axioms IsSemilinearSet.proj'
#print axioms IsLinearSet.closure
#print axioms IsSemilinearSet.closure
#print axioms IsProperLinearSet
#print axioms isProperLinearSet_iff
#print axioms IsProperLinearSet.isLinearSet
#print axioms IsProperLinearSet.singleton
#print axioms IsProperSemilinearSet
#print axioms IsProperSemilinearSet.isSemilinearSet
#print axioms IsProperLinearSet.isProperSemilinearSet
#print axioms IsProperSemilinearSet.empty
#print axioms IsProperSemilinearSet.union
#print axioms IsProperSemilinearSet.sUnion
#print axioms IsProperSemilinearSet.biUnion
#print axioms IsProperSemilinearSet.biUnion_finset
#print axioms IsLinearSet.isProperSemilinearSet
#print axioms IsSemilinearSet.isProperSemilinearSet
