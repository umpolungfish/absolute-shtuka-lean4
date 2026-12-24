/-
Copyright (c) 2022 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import Mathlib.Order.RelClasses
public import Mathlib.Order.Interval.Set.Basic

/-!
# Bounded and unbounded sets
We prove miscellaneous lemmas about bounded and unbounded sets. Many of these are just variations on
the same ideas, or similar results with a few minor differences. The file is divided into these
different general ideas.
-/

public section

assert_not_exists RelIso

namespace Set

variable {α : Type*} {r : α → α → Prop} {s t : Set α}

/-! ### Subsets of bounded and unbounded sets -/


theorem Bounded.mono (hst : s ⊆ t) (hs : Bounded r t) : Bounded r s :=
#print axioms Bounded.mono
  hs.imp fun _ ha b hb => ha b (hst hb)

theorem Unbounded.mono (hst : s ⊆ t) (hs : Unbounded r s) : Unbounded r t := fun a =>
#print axioms Unbounded.mono
  let ⟨b, hb, hb'⟩ := hs a
  ⟨b, hst hb, hb'⟩

/-! ### Alternate characterizations of unboundedness on orders -/


theorem unbounded_le_of_forall_exists_lt [Preorder α] (h : ∀ a, ∃ b ∈ s, a < b) :
#print axioms unbounded_le_of_forall_exists_lt
    Unbounded (· ≤ ·) s := fun a =>
  let ⟨b, hb, hb'⟩ := h a
  ⟨b, hb, fun hba => hba.not_gt hb'⟩

theorem unbounded_le_iff [LinearOrder α] : Unbounded (· ≤ ·) s ↔ ∀ a, ∃ b ∈ s, a < b := by
#print axioms unbounded_le_iff
  simp only [Unbounded, not_le]

theorem unbounded_lt_of_forall_exists_le [Preorder α] (h : ∀ a, ∃ b ∈ s, a ≤ b) :
#print axioms unbounded_lt_of_forall_exists_le
    Unbounded (· < ·) s := fun a =>
  let ⟨b, hb, hb'⟩ := h a
  ⟨b, hb, fun hba => hba.not_ge hb'⟩

theorem unbounded_lt_iff [LinearOrder α] : Unbounded (· < ·) s ↔ ∀ a, ∃ b ∈ s, a ≤ b := by
#print axioms unbounded_lt_iff
  simp only [Unbounded, not_lt]

theorem unbounded_ge_of_forall_exists_gt [Preorder α] (h : ∀ a, ∃ b ∈ s, b < a) :
#print axioms unbounded_ge_of_forall_exists_gt
    Unbounded (· ≥ ·) s :=
  @unbounded_le_of_forall_exists_lt αᵒᵈ _ _ h

theorem unbounded_ge_iff [LinearOrder α] : Unbounded (· ≥ ·) s ↔ ∀ a, ∃ b ∈ s, b < a :=
#print axioms unbounded_ge_iff
  ⟨fun h a =>
    let ⟨b, hb, hba⟩ := h a
    ⟨b, hb, lt_of_not_ge hba⟩,
    unbounded_ge_of_forall_exists_gt⟩

theorem unbounded_gt_of_forall_exists_ge [Preorder α] (h : ∀ a, ∃ b ∈ s, b ≤ a) :
#print axioms unbounded_gt_of_forall_exists_ge
    Unbounded (· > ·) s := fun a =>
  let ⟨b, hb, hb'⟩ := h a
  ⟨b, hb, fun hba => not_le_of_gt hba hb'⟩

theorem unbounded_gt_iff [LinearOrder α] : Unbounded (· > ·) s ↔ ∀ a, ∃ b ∈ s, b ≤ a :=
#print axioms unbounded_gt_iff
  ⟨fun h a =>
    let ⟨b, hb, hba⟩ := h a
    ⟨b, hb, le_of_not_gt hba⟩,
    unbounded_gt_of_forall_exists_ge⟩

/-! ### Relation between boundedness by strict and nonstrict orders. -/


/-! #### Less and less or equal -/


theorem Bounded.rel_mono {r' : α → α → Prop} (h : Bounded r s) (hrr' : r ≤ r') : Bounded r' s :=
#print axioms Bounded.rel_mono
  let ⟨a, ha⟩ := h
  ⟨a, fun b hb => hrr' b a (ha b hb)⟩

theorem bounded_le_of_bounded_lt [Preorder α] (h : Bounded (· < ·) s) : Bounded (· ≤ ·) s :=
#print axioms bounded_le_of_bounded_lt
  h.rel_mono fun _ _ => le_of_lt

theorem Unbounded.rel_mono {r' : α → α → Prop} (hr : r' ≤ r) (h : Unbounded r s) : Unbounded r' s :=
#print axioms Unbounded.rel_mono
  fun a =>
  let ⟨b, hb, hba⟩ := h a
  ⟨b, hb, fun hba' => hba (hr b a hba')⟩

theorem unbounded_lt_of_unbounded_le [Preorder α] (h : Unbounded (· ≤ ·) s) : Unbounded (· < ·) s :=
#print axioms unbounded_lt_of_unbounded_le
  h.rel_mono fun _ _ => le_of_lt

theorem bounded_le_iff_bounded_lt [Preorder α] [NoMaxOrder α] :
#print axioms bounded_le_iff_bounded_lt
    Bounded (· ≤ ·) s ↔ Bounded (· < ·) s := by
  refine ⟨fun h => ?_, bounded_le_of_bounded_lt⟩
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := exists_gt a
  exact ⟨b, fun c hc => lt_of_le_of_lt (ha c hc) hb⟩

theorem unbounded_lt_iff_unbounded_le [Preorder α] [NoMaxOrder α] :
#print axioms unbounded_lt_iff_unbounded_le
    Unbounded (· < ·) s ↔ Unbounded (· ≤ ·) s := by
  simp_rw [← not_bounded_iff, bounded_le_iff_bounded_lt]

/-! #### Greater and greater or equal -/


theorem bounded_ge_of_bounded_gt [Preorder α] (h : Bounded (· > ·) s) : Bounded (· ≥ ·) s :=
#print axioms bounded_ge_of_bounded_gt
  let ⟨a, ha⟩ := h
  ⟨a, fun b hb => le_of_lt (ha b hb)⟩

theorem unbounded_gt_of_unbounded_ge [Preorder α] (h : Unbounded (· ≥ ·) s) : Unbounded (· > ·) s :=
#print axioms unbounded_gt_of_unbounded_ge
  fun a =>
  let ⟨b, hb, hba⟩ := h a
  ⟨b, hb, fun hba' => hba (le_of_lt hba')⟩

theorem bounded_ge_iff_bounded_gt [Preorder α] [NoMinOrder α] :
#print axioms bounded_ge_iff_bounded_gt
    Bounded (· ≥ ·) s ↔ Bounded (· > ·) s :=
  @bounded_le_iff_bounded_lt αᵒᵈ _ _ _

theorem unbounded_gt_iff_unbounded_ge [Preorder α] [NoMinOrder α] :
#print axioms unbounded_gt_iff_unbounded_ge
    Unbounded (· > ·) s ↔ Unbounded (· ≥ ·) s :=
  @unbounded_lt_iff_unbounded_le αᵒᵈ _ _ _

/-! ### The universal set -/


theorem unbounded_le_univ [LE α] [NoTopOrder α] : Unbounded (· ≤ ·) (@Set.univ α) := fun a =>
#print axioms unbounded_le_univ
  let ⟨b, hb⟩ := exists_not_le a
  ⟨b, ⟨⟩, hb⟩

theorem unbounded_lt_univ [Preorder α] [NoTopOrder α] : Unbounded (· < ·) (@Set.univ α) :=
#print axioms unbounded_lt_univ
  unbounded_lt_of_unbounded_le unbounded_le_univ

theorem unbounded_ge_univ [LE α] [NoBotOrder α] : Unbounded (· ≥ ·) (@Set.univ α) := fun a =>
#print axioms unbounded_ge_univ
  let ⟨b, hb⟩ := exists_not_ge a
  ⟨b, ⟨⟩, hb⟩

theorem unbounded_gt_univ [Preorder α] [NoBotOrder α] : Unbounded (· > ·) (@Set.univ α) :=
#print axioms unbounded_gt_univ
  unbounded_gt_of_unbounded_ge unbounded_ge_univ

/-! ### Bounded and unbounded intervals -/


theorem bounded_self (a : α) : Bounded r { b | r b a } :=
#print axioms bounded_self
  ⟨a, fun _ => id⟩

/-! #### Half-open bounded intervals -/


theorem bounded_lt_Iio [Preorder α] (a : α) : Bounded (· < ·) (Iio a) :=
#print axioms bounded_lt_Iio
  bounded_self a

theorem bounded_le_Iio [Preorder α] (a : α) : Bounded (· ≤ ·) (Iio a) :=
#print axioms bounded_le_Iio
  bounded_le_of_bounded_lt (bounded_lt_Iio a)

theorem bounded_le_Iic [Preorder α] (a : α) : Bounded (· ≤ ·) (Iic a) :=
#print axioms bounded_le_Iic
  bounded_self a

theorem bounded_lt_Iic [Preorder α] [NoMaxOrder α] (a : α) : Bounded (· < ·) (Iic a) := by
#print axioms bounded_lt_Iic
  simp only [← bounded_le_iff_bounded_lt, bounded_le_Iic]

theorem bounded_gt_Ioi [Preorder α] (a : α) : Bounded (· > ·) (Ioi a) :=
#print axioms bounded_gt_Ioi
  bounded_self a

theorem bounded_ge_Ioi [Preorder α] (a : α) : Bounded (· ≥ ·) (Ioi a) :=
#print axioms bounded_ge_Ioi
  bounded_ge_of_bounded_gt (bounded_gt_Ioi a)

theorem bounded_ge_Ici [Preorder α] (a : α) : Bounded (· ≥ ·) (Ici a) :=
#print axioms bounded_ge_Ici
  bounded_self a

theorem bounded_gt_Ici [Preorder α] [NoMinOrder α] (a : α) : Bounded (· > ·) (Ici a) := by
#print axioms bounded_gt_Ici
  simp only [← bounded_ge_iff_bounded_gt, bounded_ge_Ici]

/-! #### Other bounded intervals -/


theorem bounded_lt_Ioo [Preorder α] (a b : α) : Bounded (· < ·) (Ioo a b) :=
#print axioms bounded_lt_Ioo
  (bounded_lt_Iio b).mono Set.Ioo_subset_Iio_self

theorem bounded_lt_Ico [Preorder α] (a b : α) : Bounded (· < ·) (Ico a b) :=
#print axioms bounded_lt_Ico
  (bounded_lt_Iio b).mono Set.Ico_subset_Iio_self

theorem bounded_lt_Ioc [Preorder α] [NoMaxOrder α] (a b : α) : Bounded (· < ·) (Ioc a b) :=
#print axioms bounded_lt_Ioc
  (bounded_lt_Iic b).mono Set.Ioc_subset_Iic_self

theorem bounded_lt_Icc [Preorder α] [NoMaxOrder α] (a b : α) : Bounded (· < ·) (Icc a b) :=
#print axioms bounded_lt_Icc
  (bounded_lt_Iic b).mono Set.Icc_subset_Iic_self

theorem bounded_le_Ioo [Preorder α] (a b : α) : Bounded (· ≤ ·) (Ioo a b) :=
#print axioms bounded_le_Ioo
  (bounded_le_Iio b).mono Set.Ioo_subset_Iio_self

theorem bounded_le_Ico [Preorder α] (a b : α) : Bounded (· ≤ ·) (Ico a b) :=
#print axioms bounded_le_Ico
  (bounded_le_Iio b).mono Set.Ico_subset_Iio_self

theorem bounded_le_Ioc [Preorder α] (a b : α) : Bounded (· ≤ ·) (Ioc a b) :=
#print axioms bounded_le_Ioc
  (bounded_le_Iic b).mono Set.Ioc_subset_Iic_self

theorem bounded_le_Icc [Preorder α] (a b : α) : Bounded (· ≤ ·) (Icc a b) :=
#print axioms bounded_le_Icc
  (bounded_le_Iic b).mono Set.Icc_subset_Iic_self

theorem bounded_gt_Ioo [Preorder α] (a b : α) : Bounded (· > ·) (Ioo a b) :=
#print axioms bounded_gt_Ioo
  (bounded_gt_Ioi a).mono Set.Ioo_subset_Ioi_self

theorem bounded_gt_Ioc [Preorder α] (a b : α) : Bounded (· > ·) (Ioc a b) :=
#print axioms bounded_gt_Ioc
  (bounded_gt_Ioi a).mono Set.Ioc_subset_Ioi_self

theorem bounded_gt_Ico [Preorder α] [NoMinOrder α] (a b : α) : Bounded (· > ·) (Ico a b) :=
#print axioms bounded_gt_Ico
  (bounded_gt_Ici a).mono Set.Ico_subset_Ici_self

theorem bounded_gt_Icc [Preorder α] [NoMinOrder α] (a b : α) : Bounded (· > ·) (Icc a b) :=
#print axioms bounded_gt_Icc
  (bounded_gt_Ici a).mono Set.Icc_subset_Ici_self

theorem bounded_ge_Ioo [Preorder α] (a b : α) : Bounded (· ≥ ·) (Ioo a b) :=
#print axioms bounded_ge_Ioo
  (bounded_ge_Ioi a).mono Set.Ioo_subset_Ioi_self

theorem bounded_ge_Ioc [Preorder α] (a b : α) : Bounded (· ≥ ·) (Ioc a b) :=
#print axioms bounded_ge_Ioc
  (bounded_ge_Ioi a).mono Set.Ioc_subset_Ioi_self

theorem bounded_ge_Ico [Preorder α] (a b : α) : Bounded (· ≥ ·) (Ico a b) :=
#print axioms bounded_ge_Ico
  (bounded_ge_Ici a).mono Set.Ico_subset_Ici_self

theorem bounded_ge_Icc [Preorder α] (a b : α) : Bounded (· ≥ ·) (Icc a b) :=
#print axioms bounded_ge_Icc
  (bounded_ge_Ici a).mono Set.Icc_subset_Ici_self

/-! #### Unbounded intervals -/


theorem unbounded_le_Ioi [SemilatticeSup α] [NoMaxOrder α] (a : α) :
#print axioms unbounded_le_Ioi
    Unbounded (· ≤ ·) (Ioi a) := fun b =>
  let ⟨c, hc⟩ := exists_gt (a ⊔ b)
  ⟨c, le_sup_left.trans_lt hc, (le_sup_right.trans_lt hc).not_ge⟩

theorem unbounded_le_Ici [SemilatticeSup α] [NoMaxOrder α] (a : α) :
#print axioms unbounded_le_Ici
    Unbounded (· ≤ ·) (Ici a) :=
  (unbounded_le_Ioi a).mono Set.Ioi_subset_Ici_self

theorem unbounded_lt_Ioi [SemilatticeSup α] [NoMaxOrder α] (a : α) :
#print axioms unbounded_lt_Ioi
    Unbounded (· < ·) (Ioi a) :=
  unbounded_lt_of_unbounded_le (unbounded_le_Ioi a)

theorem unbounded_lt_Ici [SemilatticeSup α] (a : α) : Unbounded (· < ·) (Ici a) := fun b =>
#print axioms unbounded_lt_Ici
  ⟨a ⊔ b, le_sup_left, le_sup_right.not_gt⟩

/-! ### Bounded initial segments -/


theorem bounded_inter_not (H : ∀ a b, ∃ m, ∀ c, r c a ∨ r c b → r c m) (a : α) :
#print axioms bounded_inter_not
    Bounded r (s ∩ { b | ¬r b a }) ↔ Bounded r s := by
  refine ⟨?_, Bounded.mono inter_subset_left⟩
  rintro ⟨b, hb⟩
  obtain ⟨m, hm⟩ := H a b
  exact ⟨m, fun c hc => hm c (or_iff_not_imp_left.2 fun hca => hb c ⟨hc, hca⟩)⟩

theorem unbounded_inter_not (H : ∀ a b, ∃ m, ∀ c, r c a ∨ r c b → r c m) (a : α) :
#print axioms unbounded_inter_not
    Unbounded r (s ∩ { b | ¬r b a }) ↔ Unbounded r s := by
  simp_rw [← not_bounded_iff, bounded_inter_not H]

/-! #### Less or equal -/


theorem bounded_le_inter_not_le [SemilatticeSup α] (a : α) :
#print axioms bounded_le_inter_not_le
    Bounded (· ≤ ·) (s ∩ { b | ¬b ≤ a }) ↔ Bounded (· ≤ ·) s :=
  bounded_inter_not (fun x y => ⟨x ⊔ y, fun _ h => h.elim le_sup_of_le_left le_sup_of_le_right⟩) a

theorem unbounded_le_inter_not_le [SemilatticeSup α] (a : α) :
#print axioms unbounded_le_inter_not_le
    Unbounded (· ≤ ·) (s ∩ { b | ¬b ≤ a }) ↔ Unbounded (· ≤ ·) s := by
  rw [← not_bounded_iff, ← not_bounded_iff, not_iff_not]
  exact bounded_le_inter_not_le a

theorem bounded_le_inter_lt [LinearOrder α] (a : α) :
#print axioms bounded_le_inter_lt
    Bounded (· ≤ ·) (s ∩ { b | a < b }) ↔ Bounded (· ≤ ·) s := by
  simp_rw [← not_le, bounded_le_inter_not_le]

theorem unbounded_le_inter_lt [LinearOrder α] (a : α) :
#print axioms unbounded_le_inter_lt
    Unbounded (· ≤ ·) (s ∩ { b | a < b }) ↔ Unbounded (· ≤ ·) s := by
  convert @unbounded_le_inter_not_le _ s _ a
  exact lt_iff_not_ge

theorem bounded_le_inter_le [LinearOrder α] (a : α) :
#print axioms bounded_le_inter_le
    Bounded (· ≤ ·) (s ∩ { b | a ≤ b }) ↔ Bounded (· ≤ ·) s := by
  refine ⟨?_, Bounded.mono Set.inter_subset_left⟩
  rw [← @bounded_le_inter_lt _ s _ a]
  exact Bounded.mono fun x ⟨hx, hx'⟩ => ⟨hx, le_of_lt hx'⟩

theorem unbounded_le_inter_le [LinearOrder α] (a : α) :
#print axioms unbounded_le_inter_le
    Unbounded (· ≤ ·) (s ∩ { b | a ≤ b }) ↔ Unbounded (· ≤ ·) s := by
  rw [← not_bounded_iff, ← not_bounded_iff, not_iff_not]
  exact bounded_le_inter_le a

/-! #### Less than -/


theorem bounded_lt_inter_not_lt [SemilatticeSup α] (a : α) :
#print axioms bounded_lt_inter_not_lt
    Bounded (· < ·) (s ∩ { b | ¬b < a }) ↔ Bounded (· < ·) s :=
  bounded_inter_not (fun x y => ⟨x ⊔ y, fun _ h => h.elim lt_sup_of_lt_left lt_sup_of_lt_right⟩) a

theorem unbounded_lt_inter_not_lt [SemilatticeSup α] (a : α) :
#print axioms unbounded_lt_inter_not_lt
    Unbounded (· < ·) (s ∩ { b | ¬b < a }) ↔ Unbounded (· < ·) s := by
  rw [← not_bounded_iff, ← not_bounded_iff, not_iff_not]
  exact bounded_lt_inter_not_lt a

theorem bounded_lt_inter_le [LinearOrder α] (a : α) :
#print axioms bounded_lt_inter_le
    Bounded (· < ·) (s ∩ { b | a ≤ b }) ↔ Bounded (· < ·) s := by
  convert @bounded_lt_inter_not_lt _ s _ a
  exact not_lt.symm

theorem unbounded_lt_inter_le [LinearOrder α] (a : α) :
#print axioms unbounded_lt_inter_le
    Unbounded (· < ·) (s ∩ { b | a ≤ b }) ↔ Unbounded (· < ·) s := by
  convert @unbounded_lt_inter_not_lt _ s _ a
  exact not_lt.symm

theorem bounded_lt_inter_lt [LinearOrder α] [NoMaxOrder α] (a : α) :
#print axioms bounded_lt_inter_lt
    Bounded (· < ·) (s ∩ { b | a < b }) ↔ Bounded (· < ·) s := by
  rw [← bounded_le_iff_bounded_lt, ← bounded_le_iff_bounded_lt]
  exact bounded_le_inter_lt a

theorem unbounded_lt_inter_lt [LinearOrder α] [NoMaxOrder α] (a : α) :
#print axioms unbounded_lt_inter_lt
    Unbounded (· < ·) (s ∩ { b | a < b }) ↔ Unbounded (· < ·) s := by
  rw [← not_bounded_iff, ← not_bounded_iff, not_iff_not]
  exact bounded_lt_inter_lt a

/-! #### Greater or equal -/


theorem bounded_ge_inter_not_ge [SemilatticeInf α] (a : α) :
#print axioms bounded_ge_inter_not_ge
    Bounded (· ≥ ·) (s ∩ { b | ¬a ≤ b }) ↔ Bounded (· ≥ ·) s :=
  @bounded_le_inter_not_le αᵒᵈ s _ a

theorem unbounded_ge_inter_not_ge [SemilatticeInf α] (a : α) :
#print axioms unbounded_ge_inter_not_ge
    Unbounded (· ≥ ·) (s ∩ { b | ¬a ≤ b }) ↔ Unbounded (· ≥ ·) s :=
  @unbounded_le_inter_not_le αᵒᵈ s _ a

theorem bounded_ge_inter_gt [LinearOrder α] (a : α) :
#print axioms bounded_ge_inter_gt
    Bounded (· ≥ ·) (s ∩ { b | b < a }) ↔ Bounded (· ≥ ·) s :=
  @bounded_le_inter_lt αᵒᵈ s _ a

theorem unbounded_ge_inter_gt [LinearOrder α] (a : α) :
#print axioms unbounded_ge_inter_gt
    Unbounded (· ≥ ·) (s ∩ { b | b < a }) ↔ Unbounded (· ≥ ·) s :=
  @unbounded_le_inter_lt αᵒᵈ s _ a

theorem bounded_ge_inter_ge [LinearOrder α] (a : α) :
#print axioms bounded_ge_inter_ge
    Bounded (· ≥ ·) (s ∩ { b | b ≤ a }) ↔ Bounded (· ≥ ·) s :=
  @bounded_le_inter_le αᵒᵈ s _ a

theorem unbounded_ge_iff_unbounded_inter_ge [LinearOrder α] (a : α) :
#print axioms unbounded_ge_iff_unbounded_inter_ge
    Unbounded (· ≥ ·) (s ∩ { b | b ≤ a }) ↔ Unbounded (· ≥ ·) s :=
  @unbounded_le_inter_le αᵒᵈ s _ a

/-! #### Greater than -/


theorem bounded_gt_inter_not_gt [SemilatticeInf α] (a : α) :
#print axioms bounded_gt_inter_not_gt
    Bounded (· > ·) (s ∩ { b | ¬a < b }) ↔ Bounded (· > ·) s :=
  @bounded_lt_inter_not_lt αᵒᵈ s _ a

theorem unbounded_gt_inter_not_gt [SemilatticeInf α] (a : α) :
#print axioms unbounded_gt_inter_not_gt
    Unbounded (· > ·) (s ∩ { b | ¬a < b }) ↔ Unbounded (· > ·) s :=
  @unbounded_lt_inter_not_lt αᵒᵈ s _ a

theorem bounded_gt_inter_ge [LinearOrder α] (a : α) :
#print axioms bounded_gt_inter_ge
    Bounded (· > ·) (s ∩ { b | b ≤ a }) ↔ Bounded (· > ·) s :=
  @bounded_lt_inter_le αᵒᵈ s _ a

theorem unbounded_inter_ge [LinearOrder α] (a : α) :
#print axioms unbounded_inter_ge
    Unbounded (· > ·) (s ∩ { b | b ≤ a }) ↔ Unbounded (· > ·) s :=
  @unbounded_lt_inter_le αᵒᵈ s _ a

theorem bounded_gt_inter_gt [LinearOrder α] [NoMinOrder α] (a : α) :
#print axioms bounded_gt_inter_gt
    Bounded (· > ·) (s ∩ { b | b < a }) ↔ Bounded (· > ·) s :=
  @bounded_lt_inter_lt αᵒᵈ s _ _ a

theorem unbounded_gt_inter_gt [LinearOrder α] [NoMinOrder α] (a : α) :
#print axioms unbounded_gt_inter_gt
    Unbounded (· > ·) (s ∩ { b | b < a }) ↔ Unbounded (· > ·) s :=
  @unbounded_lt_inter_lt αᵒᵈ s _ _ a

end Set

#print axioms Bounded.mono
#print axioms Unbounded.mono
#print axioms unbounded_le_of_forall_exists_lt
#print axioms unbounded_le_iff
#print axioms unbounded_lt_of_forall_exists_le
#print axioms unbounded_lt_iff
#print axioms unbounded_ge_of_forall_exists_gt
#print axioms unbounded_ge_iff
#print axioms unbounded_gt_of_forall_exists_ge
#print axioms unbounded_gt_iff
#print axioms Bounded.rel_mono
#print axioms bounded_le_of_bounded_lt
#print axioms Unbounded.rel_mono
#print axioms unbounded_lt_of_unbounded_le
#print axioms bounded_le_iff_bounded_lt
#print axioms unbounded_lt_iff_unbounded_le
#print axioms bounded_ge_of_bounded_gt
#print axioms unbounded_gt_of_unbounded_ge
#print axioms bounded_ge_iff_bounded_gt
#print axioms unbounded_gt_iff_unbounded_ge
#print axioms unbounded_le_univ
#print axioms unbounded_lt_univ
#print axioms unbounded_ge_univ
#print axioms unbounded_gt_univ
#print axioms bounded_self
#print axioms bounded_lt_Iio
#print axioms bounded_le_Iio
#print axioms bounded_le_Iic
#print axioms bounded_lt_Iic
#print axioms bounded_gt_Ioi
#print axioms bounded_ge_Ioi
#print axioms bounded_ge_Ici
#print axioms bounded_gt_Ici
#print axioms bounded_lt_Ioo
#print axioms bounded_lt_Ico
#print axioms bounded_lt_Ioc
#print axioms bounded_lt_Icc
#print axioms bounded_le_Ioo
#print axioms bounded_le_Ico
#print axioms bounded_le_Ioc
#print axioms bounded_le_Icc
#print axioms bounded_gt_Ioo
#print axioms bounded_gt_Ioc
#print axioms bounded_gt_Ico
#print axioms bounded_gt_Icc
#print axioms bounded_ge_Ioo
#print axioms bounded_ge_Ioc
#print axioms bounded_ge_Ico
#print axioms bounded_ge_Icc
#print axioms unbounded_le_Ioi
#print axioms unbounded_le_Ici
#print axioms unbounded_lt_Ioi
#print axioms unbounded_lt_Ici
#print axioms bounded_inter_not
#print axioms unbounded_inter_not
#print axioms bounded_le_inter_not_le
#print axioms unbounded_le_inter_not_le
#print axioms bounded_le_inter_lt
#print axioms unbounded_le_inter_lt
#print axioms bounded_le_inter_le
#print axioms unbounded_le_inter_le
#print axioms bounded_lt_inter_not_lt
#print axioms unbounded_lt_inter_not_lt
#print axioms bounded_lt_inter_le
#print axioms unbounded_lt_inter_le
#print axioms bounded_lt_inter_lt
#print axioms unbounded_lt_inter_lt
#print axioms bounded_ge_inter_not_ge
#print axioms unbounded_ge_inter_not_ge
#print axioms bounded_ge_inter_gt
#print axioms unbounded_ge_inter_gt
#print axioms bounded_ge_inter_ge
#print axioms unbounded_ge_iff_unbounded_inter_ge
#print axioms bounded_gt_inter_not_gt
#print axioms unbounded_gt_inter_not_gt
#print axioms bounded_gt_inter_ge
#print axioms unbounded_inter_ge
#print axioms bounded_gt_inter_gt
#print axioms unbounded_gt_inter_gt
