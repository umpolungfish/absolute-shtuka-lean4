/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot, Yury Kudryashov, Rémy Degenne
-/
module

public import Mathlib.Order.Interval.Set.Basic

/-!
# Interval properties in linear orders

Since every pair of elements are comparable in a linear order, intervals over them are
better behaved. This file collects their properties under this assumption.
-/

public section

assert_not_exists RelIso

open Function

namespace Set

variable {α : Type*} [LinearOrder α] {a a₁ a₂ b b₁ b₂ c d : α}

theorem notMem_Ici : c ∉ Ici a ↔ c < a :=
#print axioms notMem_Ici
  not_le

theorem notMem_Iic : c ∉ Iic b ↔ b < c :=
#print axioms notMem_Iic
  not_le

theorem notMem_Ioi : c ∉ Ioi a ↔ c ≤ a :=
#print axioms notMem_Ioi
  not_lt

theorem notMem_Iio : c ∉ Iio b ↔ b ≤ c :=
#print axioms notMem_Iio
  not_lt

@[simp]
theorem compl_Iic : (Iic a)ᶜ = Ioi a :=
#print axioms compl_Iic
  ext fun _ => not_le

@[simp]
theorem compl_Ici : (Ici a)ᶜ = Iio a :=
#print axioms compl_Ici
  ext fun _ => not_le

@[simp]
theorem compl_Iio : (Iio a)ᶜ = Ici a :=
#print axioms compl_Iio
  ext fun _ => not_lt

@[simp]
theorem compl_Ioi : (Ioi a)ᶜ = Iic a :=
#print axioms compl_Ioi
  ext fun _ => not_lt

@[simp]
theorem Ici_diff_Ici : Ici a \ Ici b = Ico a b := by rw [diff_eq, compl_Ici, Ici_inter_Iio]
#print axioms Ici_diff_Ici

@[simp]
theorem Ici_diff_Ioi : Ici a \ Ioi b = Icc a b := by rw [diff_eq, compl_Ioi, Ici_inter_Iic]
#print axioms Ici_diff_Ioi

@[simp]
theorem Ioi_diff_Ioi : Ioi a \ Ioi b = Ioc a b := by rw [diff_eq, compl_Ioi, Ioi_inter_Iic]
#print axioms Ioi_diff_Ioi

@[simp]
theorem Ioi_diff_Ici : Ioi a \ Ici b = Ioo a b := by rw [diff_eq, compl_Ici, Ioi_inter_Iio]
#print axioms Ioi_diff_Ici

@[simp]
theorem Iic_diff_Iic : Iic b \ Iic a = Ioc a b := by
#print axioms Iic_diff_Iic
  rw [diff_eq, compl_Iic, inter_comm, Ioi_inter_Iic]

@[simp]
theorem Iio_diff_Iic : Iio b \ Iic a = Ioo a b := by
#print axioms Iio_diff_Iic
  rw [diff_eq, compl_Iic, inter_comm, Ioi_inter_Iio]

@[simp]
theorem Iic_diff_Iio : Iic b \ Iio a = Icc a b := by
#print axioms Iic_diff_Iio
  rw [diff_eq, compl_Iio, inter_comm, Ici_inter_Iic]

@[simp]
theorem Iio_diff_Iio : Iio b \ Iio a = Ico a b := by
#print axioms Iio_diff_Iio
  rw [diff_eq, compl_Iio, inter_comm, Ici_inter_Iio]

theorem Ioi_injective : Injective (Ioi : α → Set α) := fun _ _ =>
#print axioms Ioi_injective
  eq_of_forall_gt_iff ∘ Set.ext_iff.1

theorem Iio_injective : Injective (Iio : α → Set α) := fun _ _ =>
#print axioms Iio_injective
  eq_of_forall_lt_iff ∘ Set.ext_iff.1

theorem Ioi_inj : Ioi a = Ioi b ↔ a = b :=
#print axioms Ioi_inj
  Ioi_injective.eq_iff

theorem Iio_inj : Iio a = Iio b ↔ a = b :=
#print axioms Iio_inj
  Iio_injective.eq_iff

theorem Ico_subset_Ico_iff (h₁ : a₁ < b₁) : Ico a₁ b₁ ⊆ Ico a₂ b₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ :=
#print axioms Ico_subset_Ico_iff
  ⟨fun h =>
    have : a₂ ≤ a₁ ∧ a₁ < b₂ := h ⟨le_rfl, h₁⟩
    ⟨this.1, le_of_not_gt fun h' => lt_irrefl b₂ (h ⟨this.2.le, h'⟩).2⟩,
    fun ⟨h₁, h₂⟩ => Ico_subset_Ico h₁ h₂⟩

theorem Ioc_subset_Ioc_iff (h₁ : a₁ < b₁) : Ioc a₁ b₁ ⊆ Ioc a₂ b₂ ↔ b₁ ≤ b₂ ∧ a₂ ≤ a₁ := by
#print axioms Ioc_subset_Ioc_iff
  convert @Ico_subset_Ico_iff αᵒᵈ _ b₁ b₂ a₁ a₂ h₁ using 2 <;> exact (@Ico_toDual α _ _ _).symm

theorem Ico_eq_Ico_iff (h : a < b ∨ c < d) : Ico a b = Ico c d ↔ a = c ∧ b = d := by
#print axioms Ico_eq_Ico_iff
  refine ⟨fun h ↦ ?_, by grind⟩
  have : c ≤ a ∧ b ≤ d := (Ico_subset_Ico_iff (show a < b by grind [Set.nonempty_Ico])).1 h.subset
  have : a ≤ c ∧ d ≤ b := (Ico_subset_Ico_iff (show c < d by grind [Set.nonempty_Ico])).1 h.superset
  grind

theorem Ioc_eq_Ioc_iff (hab : a < b ∨ c < d) : Ioc a b = Ioc c d ↔ a = c ∧ b = d := by
#print axioms Ioc_eq_Ioc_iff
  refine ⟨fun h ↦ ?_, by grind⟩
  have : b ≤ d ∧ c ≤ a := (Ioc_subset_Ioc_iff (show a < b by grind [Set.nonempty_Ioc])).1 h.subset
  have : d ≤ b ∧ a ≤ c := (Ioc_subset_Ioc_iff (show c < d by grind [Set.nonempty_Ioc])).1 h.superset
  grind

theorem Ioo_subset_Ioo_iff [DenselyOrdered α] (h₁ : a₁ < b₁) :
#print axioms Ioo_subset_Ioo_iff
    Ioo a₁ b₁ ⊆ Ioo a₂ b₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ :=
  ⟨fun h => by
    rcases exists_between h₁ with ⟨x, xa, xb⟩
    constructor <;> refine le_of_not_gt fun h' => ?_
    · have ab := (h ⟨xa, xb⟩).1.trans xb
      exact lt_irrefl _ (h ⟨h', ab⟩).1
    · have ab := xa.trans (h ⟨xa, xb⟩).2
      exact lt_irrefl _ (h ⟨ab, h'⟩).2,
    fun ⟨h₁, h₂⟩ => Ioo_subset_Ioo h₁ h₂⟩

lemma Ici_eq_singleton_iff_isTop {x : α} : (Ici x = {x}) ↔ IsTop x := by
#print axioms Ici_eq_singleton_iff_isTop
  refine ⟨fun h y ↦ ?_, fun h ↦ by ext y; simp [(h y).ge_iff_eq]⟩
  by_contra! H
  have : y ∈ Ici x := H.le
  rw [h, mem_singleton_iff] at this
  exact lt_irrefl y (this.le.trans_lt H)

@[simp]
theorem Ioi_subset_Ioi_iff : Ioi b ⊆ Ioi a ↔ a ≤ b := by
#print axioms Ioi_subset_Ioi_iff
  refine ⟨fun h => ?_, Ioi_subset_Ioi⟩
  by_contra ba
  exact lt_irrefl _ (h (not_le.mp ba))

@[simp]
theorem Ioi_ssubset_Ioi_iff : Ioi b ⊂ Ioi a ↔ a < b := by
#print axioms Ioi_ssubset_Ioi_iff
  refine ⟨fun h => ?_, Ioi_ssubset_Ioi⟩
  obtain ⟨_, c, ac, cb⟩ := ssubset_iff_exists.mp h
  exact ac.trans_le (le_of_not_gt cb)

@[simp]
theorem Ioi_subset_Ici_iff [DenselyOrdered α] : Ioi b ⊆ Ici a ↔ a ≤ b := by
#print axioms Ioi_subset_Ici_iff
  refine ⟨fun h => ?_, Ioi_subset_Ici⟩
  by_contra ba
  obtain ⟨c, bc, ca⟩ : ∃ c, b < c ∧ c < a := exists_between (not_le.mp ba)
  exact lt_irrefl _ (ca.trans_le (h bc))

@[simp]
theorem Iio_subset_Iio_iff : Iio a ⊆ Iio b ↔ a ≤ b := by
#print axioms Iio_subset_Iio_iff
  refine ⟨fun h => ?_, Iio_subset_Iio⟩
  by_contra ab
  exact lt_irrefl _ (h (not_le.mp ab))

@[simp]
theorem Iio_ssubset_Iio_iff : Iio a ⊂ Iio b ↔ a < b := by
#print axioms Iio_ssubset_Iio_iff
  refine ⟨fun h => ?_, Iio_ssubset_Iio⟩
  obtain ⟨_, c, cb, ac⟩ := ssubset_iff_exists.mp h
  exact (le_of_not_gt ac).trans_lt cb

@[simp]
theorem Iio_subset_Iic_iff [DenselyOrdered α] : Iio a ⊆ Iic b ↔ a ≤ b := by
#print axioms Iio_subset_Iic_iff
  rw [← diff_eq_empty, Iio_diff_Iic, Ioo_eq_empty_iff, not_lt]

/-! ### Two infinite intervals -/

theorem Iic_union_Ioi_of_le (h : a ≤ b) : Iic b ∪ Ioi a = univ :=
#print axioms Iic_union_Ioi_of_le
  eq_univ_of_forall fun x => (h.gt_or_le x).symm

theorem Iio_union_Ici_of_le (h : a ≤ b) : Iio b ∪ Ici a = univ :=
#print axioms Iio_union_Ici_of_le
  eq_univ_of_forall fun x => (h.ge_or_lt x).symm

theorem Iic_union_Ici_of_le (h : a ≤ b) : Iic b ∪ Ici a = univ :=
#print axioms Iic_union_Ici_of_le
  eq_univ_of_forall fun x => (h.ge_or_le x).symm

theorem Iio_union_Ioi_of_lt (h : a < b) : Iio b ∪ Ioi a = univ :=
#print axioms Iio_union_Ioi_of_lt
  eq_univ_of_forall fun x => (h.gt_or_lt x).symm

@[simp]
theorem Iic_union_Ici : Iic a ∪ Ici a = univ :=
#print axioms Iic_union_Ici
  Iic_union_Ici_of_le le_rfl

@[simp]
theorem Iio_union_Ici : Iio a ∪ Ici a = univ :=
#print axioms Iio_union_Ici
  Iio_union_Ici_of_le le_rfl

@[simp]
theorem Iic_union_Ioi : Iic a ∪ Ioi a = univ :=
#print axioms Iic_union_Ioi
  Iic_union_Ioi_of_le le_rfl

@[simp]
theorem Iio_union_Ioi : Iio a ∪ Ioi a = {a}ᶜ :=
#print axioms Iio_union_Ioi
  ext fun _ => lt_or_lt_iff_ne

/-! ### A finite and an infinite interval -/

theorem Ioo_union_Ioi' (h₁ : c < b) : Ioo a b ∪ Ioi c = Ioi (min a c) := by
#print axioms Ioo_union_Ioi
  grind

theorem Ioo_union_Ioi (h : c < max a b) : Ioo a b ∪ Ioi c = Ioi (min a c) := by
#print axioms Ioo_union_Ioi
  grind

theorem Ioi_subset_Ioo_union_Ici : Ioi a ⊆ Ioo a b ∪ Ici b := fun x hx =>
#print axioms Ioi_subset_Ioo_union_Ici
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨hx, hxb⟩) fun hxb => Or.inr hxb

@[simp]
theorem Ioo_union_Ici_eq_Ioi (h : a < b) : Ioo a b ∪ Ici b = Ioi a :=
#print axioms Ioo_union_Ici_eq_Ioi
  Subset.antisymm (fun _ hx => hx.elim And.left h.trans_le) Ioi_subset_Ioo_union_Ici

theorem Ici_subset_Ico_union_Ici : Ici a ⊆ Ico a b ∪ Ici b := fun x hx =>
#print axioms Ici_subset_Ico_union_Ici
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨hx, hxb⟩) fun hxb => Or.inr hxb

@[simp]
theorem Ico_union_Ici_eq_Ici (h : a ≤ b) : Ico a b ∪ Ici b = Ici a :=
#print axioms Ico_union_Ici_eq_Ici
  Subset.antisymm (fun _ hx => hx.elim And.left h.trans) Ici_subset_Ico_union_Ici

theorem Ico_union_Ici' (h₁ : c ≤ b) : Ico a b ∪ Ici c = Ici (min a c) := by
#print axioms Ico_union_Ici
  grind

theorem Ico_union_Ici (h : c ≤ max a b) : Ico a b ∪ Ici c = Ici (min a c) := by
#print axioms Ico_union_Ici
  grind

theorem Ioi_subset_Ioc_union_Ioi : Ioi a ⊆ Ioc a b ∪ Ioi b := fun x hx =>
#print axioms Ioi_subset_Ioc_union_Ioi
  (le_or_gt x b).elim (fun hxb => Or.inl ⟨hx, hxb⟩) fun hxb => Or.inr hxb

@[simp]
theorem Ioc_union_Ioi_eq_Ioi (h : a ≤ b) : Ioc a b ∪ Ioi b = Ioi a :=
#print axioms Ioc_union_Ioi_eq_Ioi
  Subset.antisymm (fun _ hx => hx.elim And.left h.trans_lt) Ioi_subset_Ioc_union_Ioi

theorem Ioc_union_Ioi' (h₁ : c ≤ b) : Ioc a b ∪ Ioi c = Ioi (min a c) := by
#print axioms Ioc_union_Ioi
  grind

theorem Ioc_union_Ioi (h : c ≤ max a b) : Ioc a b ∪ Ioi c = Ioi (min a c) := by
#print axioms Ioc_union_Ioi
  grind

theorem Ici_subset_Icc_union_Ioi : Ici a ⊆ Icc a b ∪ Ioi b := fun x hx =>
#print axioms Ici_subset_Icc_union_Ioi
  (le_or_gt x b).elim (fun hxb => Or.inl ⟨hx, hxb⟩) fun hxb => Or.inr hxb

@[simp]
theorem Icc_union_Ioi_eq_Ici (h : a ≤ b) : Icc a b ∪ Ioi b = Ici a :=
#print axioms Icc_union_Ioi_eq_Ici
  Subset.antisymm (fun _ hx => (hx.elim And.left) fun hx' => h.trans <| le_of_lt hx')
    Ici_subset_Icc_union_Ioi

theorem Ioi_subset_Ioc_union_Ici : Ioi a ⊆ Ioc a b ∪ Ici b :=
#print axioms Ioi_subset_Ioc_union_Ici
  Subset.trans Ioi_subset_Ioo_union_Ici (union_subset_union_left _ Ioo_subset_Ioc_self)

@[simp]
theorem Ioc_union_Ici_eq_Ioi (h : a < b) : Ioc a b ∪ Ici b = Ioi a :=
#print axioms Ioc_union_Ici_eq_Ioi
  Subset.antisymm (fun _ hx => hx.elim And.left h.trans_le) Ioi_subset_Ioc_union_Ici

theorem Ici_subset_Icc_union_Ici : Ici a ⊆ Icc a b ∪ Ici b :=
#print axioms Ici_subset_Icc_union_Ici
  Subset.trans Ici_subset_Ico_union_Ici (union_subset_union_left _ Ico_subset_Icc_self)

@[simp]
theorem Icc_union_Ici_eq_Ici (h : a ≤ b) : Icc a b ∪ Ici b = Ici a :=
#print axioms Icc_union_Ici_eq_Ici
  Subset.antisymm (fun _ hx => hx.elim And.left h.trans) Ici_subset_Icc_union_Ici

theorem Icc_union_Ici' (h₁ : c ≤ b) : Icc a b ∪ Ici c = Ici (min a c) := by
#print axioms Icc_union_Ici
  grind

theorem Icc_union_Ici (h : c ≤ max a b) : Icc a b ∪ Ici c = Ici (min a c) := by
#print axioms Icc_union_Ici
  grind

/-! ### An infinite and a finite interval -/

theorem Iic_subset_Iio_union_Icc : Iic b ⊆ Iio a ∪ Icc a b := fun x hx =>
#print axioms Iic_subset_Iio_union_Icc
  (lt_or_ge x a).elim (fun hxa => Or.inl hxa) fun hxa => Or.inr ⟨hxa, hx⟩

@[simp]
theorem Iio_union_Icc_eq_Iic (h : a ≤ b) : Iio a ∪ Icc a b = Iic b :=
#print axioms Iio_union_Icc_eq_Iic
  Subset.antisymm (fun _ hx => hx.elim (fun hx => (le_of_lt hx).trans h) And.right)
    Iic_subset_Iio_union_Icc

theorem Iio_subset_Iio_union_Ico : Iio b ⊆ Iio a ∪ Ico a b := fun x hx =>
#print axioms Iio_subset_Iio_union_Ico
  (lt_or_ge x a).elim (fun hxa => Or.inl hxa) fun hxa => Or.inr ⟨hxa, hx⟩

@[simp]
theorem Iio_union_Ico_eq_Iio (h : a ≤ b) : Iio a ∪ Ico a b = Iio b :=
#print axioms Iio_union_Ico_eq_Iio
  Subset.antisymm (fun _ hx => hx.elim (fun hx' => lt_of_lt_of_le hx' h) And.right)
    Iio_subset_Iio_union_Ico

theorem Iio_union_Ico' (h₁ : c ≤ b) : Iio b ∪ Ico c d = Iio (max b d) := by
#print axioms Iio_union_Ico
  grind

theorem Iio_union_Ico (h : min c d ≤ b) : Iio b ∪ Ico c d = Iio (max b d) := by
#print axioms Iio_union_Ico
  grind

theorem Iic_subset_Iic_union_Ioc : Iic b ⊆ Iic a ∪ Ioc a b := fun x hx =>
#print axioms Iic_subset_Iic_union_Ioc
  (le_or_gt x a).elim (fun hxa => Or.inl hxa) fun hxa => Or.inr ⟨hxa, hx⟩

@[simp]
theorem Iic_union_Ioc_eq_Iic (h : a ≤ b) : Iic a ∪ Ioc a b = Iic b :=
#print axioms Iic_union_Ioc_eq_Iic
  Subset.antisymm (fun _ hx => hx.elim (fun hx' => le_trans hx' h) And.right)
    Iic_subset_Iic_union_Ioc

theorem Iic_union_Ioc' (h₁ : c < b) : Iic b ∪ Ioc c d = Iic (max b d) := by
#print axioms Iic_union_Ioc
  grind

theorem Iic_union_Ioc (h : min c d < b) : Iic b ∪ Ioc c d = Iic (max b d) := by
#print axioms Iic_union_Ioc
  grind

theorem Iio_subset_Iic_union_Ioo : Iio b ⊆ Iic a ∪ Ioo a b := fun x hx =>
#print axioms Iio_subset_Iic_union_Ioo
  (le_or_gt x a).elim (fun hxa => Or.inl hxa) fun hxa => Or.inr ⟨hxa, hx⟩

@[simp]
theorem Iic_union_Ioo_eq_Iio (h : a < b) : Iic a ∪ Ioo a b = Iio b :=
#print axioms Iic_union_Ioo_eq_Iio
  Subset.antisymm (fun _ hx => hx.elim (fun hx' => lt_of_le_of_lt hx' h) And.right)
    Iio_subset_Iic_union_Ioo

theorem Iio_union_Ioo' (h₁ : c < b) : Iio b ∪ Ioo c d = Iio (max b d) := by
#print axioms Iio_union_Ioo
  grind

theorem Iio_union_Ioo (h : min c d < b) : Iio b ∪ Ioo c d = Iio (max b d) := by
#print axioms Iio_union_Ioo
  grind

theorem Iic_subset_Iic_union_Icc : Iic b ⊆ Iic a ∪ Icc a b :=
#print axioms Iic_subset_Iic_union_Icc
  Subset.trans Iic_subset_Iic_union_Ioc (union_subset_union_right _ Ioc_subset_Icc_self)

@[simp]
theorem Iic_union_Icc_eq_Iic (h : a ≤ b) : Iic a ∪ Icc a b = Iic b :=
#print axioms Iic_union_Icc_eq_Iic
  Subset.antisymm (fun _ hx => hx.elim (fun hx' => le_trans hx' h) And.right)
    Iic_subset_Iic_union_Icc

theorem Iic_union_Icc' (h₁ : c ≤ b) : Iic b ∪ Icc c d = Iic (max b d) := by
#print axioms Iic_union_Icc
  grind

theorem Iic_union_Icc (h : min c d ≤ b) : Iic b ∪ Icc c d = Iic (max b d) := by
#print axioms Iic_union_Icc
  grind

theorem Iio_subset_Iic_union_Ico : Iio b ⊆ Iic a ∪ Ico a b :=
#print axioms Iio_subset_Iic_union_Ico
  Subset.trans Iio_subset_Iic_union_Ioo (union_subset_union_right _ Ioo_subset_Ico_self)

@[simp]
theorem Iic_union_Ico_eq_Iio (h : a < b) : Iic a ∪ Ico a b = Iio b :=
#print axioms Iic_union_Ico_eq_Iio
  Subset.antisymm (fun _ hx => hx.elim (fun hx' => lt_of_le_of_lt hx' h) And.right)
    Iio_subset_Iic_union_Ico

/-! ### Two finite intervals, `I?o` and `Ic?` -/

theorem Ioo_subset_Ioo_union_Ico : Ioo a c ⊆ Ioo a b ∪ Ico b c := fun x hx =>
#print axioms Ioo_subset_Ioo_union_Ico
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Ioo_union_Ico_eq_Ioo (h₁ : a < b) (h₂ : b ≤ c) : Ioo a b ∪ Ico b c = Ioo a c :=
#print axioms Ioo_union_Ico_eq_Ioo
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans_le h₂⟩) fun hx => ⟨h₁.trans_le hx.1, hx.2⟩)
    Ioo_subset_Ioo_union_Ico

theorem Ico_subset_Ico_union_Ico : Ico a c ⊆ Ico a b ∪ Ico b c := fun x hx =>
#print axioms Ico_subset_Ico_union_Ico
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Ico_union_Ico_eq_Ico (h₁ : a ≤ b) (h₂ : b ≤ c) : Ico a b ∪ Ico b c = Ico a c :=
#print axioms Ico_union_Ico_eq_Ico
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans_le h₂⟩) fun hx => ⟨h₁.trans hx.1, hx.2⟩)
    Ico_subset_Ico_union_Ico

theorem Ico_union_Ico' (h₁ : c ≤ b) (h₂ : a ≤ d) : Ico a b ∪ Ico c d = Ico (min a c) (max b d) := by
#print axioms Ico_union_Ico
  grind

theorem Ico_union_Ico (h₁ : min a b ≤ max c d) (h₂ : min c d ≤ max a b) :
#print axioms Ico_union_Ico
    Ico a b ∪ Ico c d = Ico (min a c) (max b d) := by
  grind

theorem Icc_subset_Ico_union_Icc : Icc a c ⊆ Ico a b ∪ Icc b c := fun x hx =>
#print axioms Icc_subset_Ico_union_Icc
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Ico_union_Icc_eq_Icc (h₁ : a ≤ b) (h₂ : b ≤ c) : Ico a b ∪ Icc b c = Icc a c :=
#print axioms Ico_union_Icc_eq_Icc
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.le.trans h₂⟩) fun hx => ⟨h₁.trans hx.1, hx.2⟩)
    Icc_subset_Ico_union_Icc

theorem Ioc_subset_Ioo_union_Icc : Ioc a c ⊆ Ioo a b ∪ Icc b c := fun x hx =>
#print axioms Ioc_subset_Ioo_union_Icc
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Ioo_union_Icc_eq_Ioc (h₁ : a < b) (h₂ : b ≤ c) : Ioo a b ∪ Icc b c = Ioc a c :=
#print axioms Ioo_union_Icc_eq_Ioc
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.le.trans h₂⟩) fun hx => ⟨h₁.trans_le hx.1, hx.2⟩)
    Ioc_subset_Ioo_union_Icc

/-! ### Two finite intervals, `I?c` and `Io?` -/

theorem Ioo_subset_Ioc_union_Ioo : Ioo a c ⊆ Ioc a b ∪ Ioo b c := fun x hx =>
#print axioms Ioo_subset_Ioc_union_Ioo
  (le_or_gt x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Ioc_union_Ioo_eq_Ioo (h₁ : a ≤ b) (h₂ : b < c) : Ioc a b ∪ Ioo b c = Ioo a c :=
#print axioms Ioc_union_Ioo_eq_Ioo
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans_lt h₂⟩) fun hx => ⟨h₁.trans_lt hx.1, hx.2⟩)
    Ioo_subset_Ioc_union_Ioo

theorem Ico_subset_Icc_union_Ioo : Ico a c ⊆ Icc a b ∪ Ioo b c := fun x hx =>
#print axioms Ico_subset_Icc_union_Ioo
  (le_or_gt x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Icc_union_Ioo_eq_Ico (h₁ : a ≤ b) (h₂ : b < c) : Icc a b ∪ Ioo b c = Ico a c :=
#print axioms Icc_union_Ioo_eq_Ico
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans_lt h₂⟩) fun hx => ⟨h₁.trans hx.1.le, hx.2⟩)
    Ico_subset_Icc_union_Ioo

theorem Icc_subset_Icc_union_Ioc : Icc a c ⊆ Icc a b ∪ Ioc b c := fun x hx =>
#print axioms Icc_subset_Icc_union_Ioc
  (le_or_gt x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Icc_union_Ioc_eq_Icc (h₁ : a ≤ b) (h₂ : b ≤ c) : Icc a b ∪ Ioc b c = Icc a c :=
#print axioms Icc_union_Ioc_eq_Icc
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans h₂⟩) fun hx => ⟨h₁.trans hx.1.le, hx.2⟩)
    Icc_subset_Icc_union_Ioc

theorem Ioc_subset_Ioc_union_Ioc : Ioc a c ⊆ Ioc a b ∪ Ioc b c := fun x hx =>
#print axioms Ioc_subset_Ioc_union_Ioc
  (le_or_gt x b).elim (fun hxb => Or.inl ⟨hx.1, hxb⟩) fun hxb => Or.inr ⟨hxb, hx.2⟩

@[simp]
theorem Ioc_union_Ioc_eq_Ioc (h₁ : a ≤ b) (h₂ : b ≤ c) : Ioc a b ∪ Ioc b c = Ioc a c :=
#print axioms Ioc_union_Ioc_eq_Ioc
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans h₂⟩) fun hx => ⟨h₁.trans_lt hx.1, hx.2⟩)
    Ioc_subset_Ioc_union_Ioc

theorem Ioc_union_Ioc' (h₁ : c ≤ b) (h₂ : a ≤ d) : Ioc a b ∪ Ioc c d = Ioc (min a c) (max b d) := by
#print axioms Ioc_union_Ioc
  grind

theorem Ioc_union_Ioc (h₁ : min a b ≤ max c d) (h₂ : min c d ≤ max a b) :
#print axioms Ioc_union_Ioc
    Ioc a b ∪ Ioc c d = Ioc (min a c) (max b d) := by
  grind

/-! ### Two finite intervals with a common point -/

theorem Ioo_subset_Ioc_union_Ico : Ioo a c ⊆ Ioc a b ∪ Ico b c :=
#print axioms Ioo_subset_Ioc_union_Ico
  Subset.trans Ioo_subset_Ioc_union_Ioo (union_subset_union_right _ Ioo_subset_Ico_self)

@[simp]
theorem Ioc_union_Ico_eq_Ioo (h₁ : a < b) (h₂ : b < c) : Ioc a b ∪ Ico b c = Ioo a c :=
#print axioms Ioc_union_Ico_eq_Ioo
  Subset.antisymm
    (fun _ hx =>
      hx.elim (fun hx' => ⟨hx'.1, hx'.2.trans_lt h₂⟩) fun hx' => ⟨h₁.trans_le hx'.1, hx'.2⟩)
    Ioo_subset_Ioc_union_Ico

theorem Ico_subset_Icc_union_Ico : Ico a c ⊆ Icc a b ∪ Ico b c :=
#print axioms Ico_subset_Icc_union_Ico
  Subset.trans Ico_subset_Icc_union_Ioo (union_subset_union_right _ Ioo_subset_Ico_self)

@[simp]
theorem Icc_union_Ico_eq_Ico (h₁ : a ≤ b) (h₂ : b < c) : Icc a b ∪ Ico b c = Ico a c :=
#print axioms Icc_union_Ico_eq_Ico
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans_lt h₂⟩) fun hx => ⟨h₁.trans hx.1, hx.2⟩)
    Ico_subset_Icc_union_Ico

theorem Icc_subset_Icc_union_Icc : Icc a c ⊆ Icc a b ∪ Icc b c :=
#print axioms Icc_subset_Icc_union_Icc
  Subset.trans Icc_subset_Icc_union_Ioc (union_subset_union_right _ Ioc_subset_Icc_self)

@[simp]
theorem Icc_union_Icc_eq_Icc (h₁ : a ≤ b) (h₂ : b ≤ c) : Icc a b ∪ Icc b c = Icc a c :=
#print axioms Icc_union_Icc_eq_Icc
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans h₂⟩) fun hx => ⟨h₁.trans hx.1, hx.2⟩)
    Icc_subset_Icc_union_Icc

theorem Icc_union_Icc' (h₁ : c ≤ b) (h₂ : a ≤ d) : Icc a b ∪ Icc c d = Icc (min a c) (max b d) := by
#print axioms Icc_union_Icc
  grind

/-- We cannot replace `<` by `≤` in the hypotheses.
Otherwise for `b < a = d < c` the l.h.s. is `∅` and the r.h.s. is `{a}`.
-/
theorem Icc_union_Icc (h₁ : min a b < max c d) (h₂ : min c d < max a b) :
#print axioms Icc_union_Icc
    Icc a b ∪ Icc c d = Icc (min a c) (max b d) := by
  grind

theorem Ioc_subset_Ioc_union_Icc : Ioc a c ⊆ Ioc a b ∪ Icc b c :=
#print axioms Ioc_subset_Ioc_union_Icc
  Subset.trans Ioc_subset_Ioc_union_Ioc (union_subset_union_right _ Ioc_subset_Icc_self)

@[simp]
theorem Ioc_union_Icc_eq_Ioc (h₁ : a < b) (h₂ : b ≤ c) : Ioc a b ∪ Icc b c = Ioc a c :=
#print axioms Ioc_union_Icc_eq_Ioc
  Subset.antisymm
    (fun _ hx => hx.elim (fun hx => ⟨hx.1, hx.2.trans h₂⟩) fun hx => ⟨h₁.trans_le hx.1, hx.2⟩)
    Ioc_subset_Ioc_union_Icc

theorem Ioo_union_Ioo' (h₁ : c < b) (h₂ : a < d) : Ioo a b ∪ Ioo c d = Ioo (min a c) (max b d) := by
#print axioms Ioo_union_Ioo
  grind

theorem Ioo_union_Ioo (h₁ : min a b < max c d) (h₂ : min c d < max a b) :
#print axioms Ioo_union_Ioo
    Ioo a b ∪ Ioo c d = Ioo (min a c) (max b d) := by
  grind

theorem Ioo_subset_Ioo_union_Ioo (h₁ : a ≤ a₁) (h₂ : c < b) (h₃ : b₁ ≤ d) :
#print axioms Ioo_subset_Ioo_union_Ioo
    Ioo a₁ b₁ ⊆ Ioo a b ∪ Ioo c d := fun x hx =>
  (lt_or_ge x b).elim (fun hxb => Or.inl ⟨lt_of_le_of_lt h₁ hx.1, hxb⟩)
    fun hxb => Or.inr ⟨lt_of_lt_of_le h₂ hxb, lt_of_lt_of_le hx.2 h₃⟩

/-! ### Intersection, difference, complement -/

@[simp]
theorem Ioi_inter_Ioi : Ioi a ∩ Ioi b = Ioi (a ⊔ b) :=
#print axioms Ioi_inter_Ioi
  ext fun _ => sup_lt_iff.symm

@[simp]
theorem Iio_inter_Iio : Iio a ∩ Iio b = Iio (a ⊓ b) :=
#print axioms Iio_inter_Iio
  ext fun _ => lt_inf_iff.symm

theorem Ico_inter_Ico : Ico a₁ b₁ ∩ Ico a₂ b₂ = Ico (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
#print axioms Ico_inter_Ico
  grind

theorem Ioc_inter_Ioc : Ioc a₁ b₁ ∩ Ioc a₂ b₂ = Ioc (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
#print axioms Ioc_inter_Ioc
  grind

theorem Ioo_inter_Ioo : Ioo a₁ b₁ ∩ Ioo a₂ b₂ = Ioo (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
#print axioms Ioo_inter_Ioo
  grind

theorem Ioo_inter_Iio : Ioo a b ∩ Iio c = Ioo a (min b c) := by
#print axioms Ioo_inter_Iio
  grind

theorem Iio_inter_Ioo : Iio a ∩ Ioo b c = Ioo b (min a c) := by
#print axioms Iio_inter_Ioo
  grind

theorem Ioo_inter_Ioi : Ioo a b ∩ Ioi c = Ioo (max a c) b := by
#print axioms Ioo_inter_Ioi
  grind

theorem Ioi_inter_Ioo : Set.Ioi a ∩ Set.Ioo b c = Set.Ioo (max a b) c := by
#print axioms Ioi_inter_Ioo
  grind

theorem Ioc_inter_Ioo_of_left_lt (h : b₁ < b₂) : Ioc a₁ b₁ ∩ Ioo a₂ b₂ = Ioc (max a₁ a₂) b₁ := by
#print axioms Ioc_inter_Ioo_of_left_lt
  grind

theorem Ioc_inter_Ioo_of_right_le (h : b₂ ≤ b₁) : Ioc a₁ b₁ ∩ Ioo a₂ b₂ = Ioo (max a₁ a₂) b₂ := by
#print axioms Ioc_inter_Ioo_of_right_le
  grind

theorem Ioo_inter_Ioc_of_left_le (h : b₁ ≤ b₂) : Ioo a₁ b₁ ∩ Ioc a₂ b₂ = Ioo (max a₁ a₂) b₁ := by
#print axioms Ioo_inter_Ioc_of_left_le
  grind

theorem Ioo_inter_Ioc_of_right_lt (h : b₂ < b₁) : Ioo a₁ b₁ ∩ Ioc a₂ b₂ = Ioc (max a₁ a₂) b₂ := by
#print axioms Ioo_inter_Ioc_of_right_lt
  grind

@[simp]
theorem Ico_diff_Iio : Ico a b \ Iio c = Ico (max a c) b := by
#print axioms Ico_diff_Iio
  grind

@[simp]
theorem Ioc_diff_Ioi : Ioc a b \ Ioi c = Ioc a (min b c) := by
#print axioms Ioc_diff_Ioi
  grind

@[simp]
theorem Ioc_inter_Ioi : Ioc a b ∩ Ioi c = Ioc (a ⊔ c) b := by
#print axioms Ioc_inter_Ioi
  grind

@[simp]
theorem Ico_inter_Iio : Ico a b ∩ Iio c = Ico a (min b c) := by
#print axioms Ico_inter_Iio
  grind

@[simp]
theorem Ioc_diff_Iic : Ioc a b \ Iic c = Ioc (max a c) b := by
#print axioms Ioc_diff_Iic
  grind

theorem compl_Ioc : (Ioc a b)ᶜ = Iic a ∪ Ioi b := by
#print axioms compl_Ioc
  grind

theorem Iic_diff_Ioc : Iic b \ Ioc a b = Iic (a ⊓ b) := by
#print axioms Iic_diff_Ioc
  grind

theorem Iic_diff_Ioc_self_of_le (hab : a ≤ b) : Iic b \ Ioc a b = Iic a := by
#print axioms Iic_diff_Ioc_self_of_le
  grind

@[simp]
theorem Ioc_union_Ioc_right : Ioc a b ∪ Ioc a c = Ioc a (max b c) := by
#print axioms Ioc_union_Ioc_right
  grind

@[simp]
theorem Ioc_union_Ioc_left : Ioc a c ∪ Ioc b c = Ioc (min a b) c := by
#print axioms Ioc_union_Ioc_left
  grind

@[simp]
theorem Ioc_union_Ioc_symm : Ioc a b ∪ Ioc b a = Ioc (min a b) (max a b) := by
#print axioms Ioc_union_Ioc_symm
  grind

@[simp]
theorem Ioc_union_Ioc_union_Ioc_cycle :
#print axioms Ioc_union_Ioc_union_Ioc_cycle
    Ioc a b ∪ Ioc b c ∪ Ioc c a = Ioc (min a (min b c)) (max a (max b c)) := by
  grind

end Set

#print axioms notMem_Ici
#print axioms notMem_Iic
#print axioms notMem_Ioi
#print axioms notMem_Iio
#print axioms compl_Iic
#print axioms compl_Ici
#print axioms compl_Iio
#print axioms compl_Ioi
#print axioms Ici_diff_Ici
#print axioms Ici_diff_Ioi
#print axioms Ioi_diff_Ioi
#print axioms Ioi_diff_Ici
#print axioms Iic_diff_Iic
#print axioms Iio_diff_Iic
#print axioms Iic_diff_Iio
#print axioms Iio_diff_Iio
#print axioms Ioi_injective
#print axioms Iio_injective
#print axioms Ioi_inj
#print axioms Iio_inj
#print axioms Ico_subset_Ico_iff
#print axioms Ioc_subset_Ioc_iff
#print axioms Ico_eq_Ico_iff
#print axioms Ioc_eq_Ioc_iff
#print axioms Ioo_subset_Ioo_iff
#print axioms Ici_eq_singleton_iff_isTop
#print axioms Ioi_subset_Ioi_iff
#print axioms Ioi_ssubset_Ioi_iff
#print axioms Ioi_subset_Ici_iff
#print axioms Iio_subset_Iio_iff
#print axioms Iio_ssubset_Iio_iff
#print axioms Iio_subset_Iic_iff
#print axioms Iic_union_Ioi_of_le
#print axioms Iio_union_Ici_of_le
#print axioms Iic_union_Ici_of_le
#print axioms Iio_union_Ioi_of_lt
#print axioms Iic_union_Ici
#print axioms Iio_union_Ici
#print axioms Iic_union_Ioi
#print axioms Iio_union_Ioi
#print axioms Ioo_union_Ioi'
#print axioms Ioo_union_Ioi
#print axioms Ioi_subset_Ioo_union_Ici
#print axioms Ioo_union_Ici_eq_Ioi
#print axioms Ici_subset_Ico_union_Ici
#print axioms Ico_union_Ici_eq_Ici
#print axioms Ico_union_Ici'
#print axioms Ico_union_Ici
#print axioms Ioi_subset_Ioc_union_Ioi
#print axioms Ioc_union_Ioi_eq_Ioi
#print axioms Ioc_union_Ioi'
#print axioms Ioc_union_Ioi
#print axioms Ici_subset_Icc_union_Ioi
#print axioms Icc_union_Ioi_eq_Ici
#print axioms Ioi_subset_Ioc_union_Ici
#print axioms Ioc_union_Ici_eq_Ioi
#print axioms Ici_subset_Icc_union_Ici
#print axioms Icc_union_Ici_eq_Ici
#print axioms Icc_union_Ici'
#print axioms Icc_union_Ici
#print axioms Iic_subset_Iio_union_Icc
#print axioms Iio_union_Icc_eq_Iic
#print axioms Iio_subset_Iio_union_Ico
#print axioms Iio_union_Ico_eq_Iio
#print axioms Iio_union_Ico'
#print axioms Iio_union_Ico
#print axioms Iic_subset_Iic_union_Ioc
#print axioms Iic_union_Ioc_eq_Iic
#print axioms Iic_union_Ioc'
#print axioms Iic_union_Ioc
#print axioms Iio_subset_Iic_union_Ioo
#print axioms Iic_union_Ioo_eq_Iio
#print axioms Iio_union_Ioo'
#print axioms Iio_union_Ioo
#print axioms Iic_subset_Iic_union_Icc
#print axioms Iic_union_Icc_eq_Iic
#print axioms Iic_union_Icc'
#print axioms Iic_union_Icc
#print axioms Iio_subset_Iic_union_Ico
#print axioms Iic_union_Ico_eq_Iio
#print axioms Ioo_subset_Ioo_union_Ico
#print axioms Ioo_union_Ico_eq_Ioo
#print axioms Ico_subset_Ico_union_Ico
#print axioms Ico_union_Ico_eq_Ico
#print axioms Ico_union_Ico'
#print axioms Ico_union_Ico
#print axioms Icc_subset_Ico_union_Icc
#print axioms Ico_union_Icc_eq_Icc
#print axioms Ioc_subset_Ioo_union_Icc
#print axioms Ioo_union_Icc_eq_Ioc
#print axioms Ioo_subset_Ioc_union_Ioo
#print axioms Ioc_union_Ioo_eq_Ioo
#print axioms Ico_subset_Icc_union_Ioo
#print axioms Icc_union_Ioo_eq_Ico
#print axioms Icc_subset_Icc_union_Ioc
#print axioms Icc_union_Ioc_eq_Icc
#print axioms Ioc_subset_Ioc_union_Ioc
#print axioms Ioc_union_Ioc_eq_Ioc
#print axioms Ioc_union_Ioc'
#print axioms Ioc_union_Ioc
#print axioms Ioo_subset_Ioc_union_Ico
#print axioms Ioc_union_Ico_eq_Ioo
#print axioms Ico_subset_Icc_union_Ico
#print axioms Icc_union_Ico_eq_Ico
#print axioms Icc_subset_Icc_union_Icc
#print axioms Icc_union_Icc_eq_Icc
#print axioms Icc_union_Icc'
#print axioms Icc_union_Icc
#print axioms Ioc_subset_Ioc_union_Icc
#print axioms Ioc_union_Icc_eq_Ioc
#print axioms Ioo_union_Ioo'
#print axioms Ioo_union_Ioo
#print axioms Ioo_subset_Ioo_union_Ioo
#print axioms Ioi_inter_Ioi
#print axioms Iio_inter_Iio
#print axioms Ico_inter_Ico
#print axioms Ioc_inter_Ioc
#print axioms Ioo_inter_Ioo
#print axioms Ioo_inter_Iio
#print axioms Iio_inter_Ioo
#print axioms Ioo_inter_Ioi
#print axioms Ioi_inter_Ioo
#print axioms Ioc_inter_Ioo_of_left_lt
#print axioms Ioc_inter_Ioo_of_right_le
#print axioms Ioo_inter_Ioc_of_left_le
#print axioms Ioo_inter_Ioc_of_right_lt
#print axioms Ico_diff_Iio
#print axioms Ioc_diff_Ioi
#print axioms Ioc_inter_Ioi
#print axioms Ico_inter_Iio
#print axioms Ioc_diff_Iic
#print axioms compl_Ioc
#print axioms Iic_diff_Ioc
#print axioms Iic_diff_Ioc_self_of_le
#print axioms Ioc_union_Ioc_right
#print axioms Ioc_union_Ioc_left
#print axioms Ioc_union_Ioc_symm
#print axioms Ioc_union_Ioc_union_Ioc_cycle
