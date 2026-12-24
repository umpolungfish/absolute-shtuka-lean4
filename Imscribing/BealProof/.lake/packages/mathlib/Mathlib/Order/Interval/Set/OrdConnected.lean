/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Interval.Set.OrderEmbedding
public import Mathlib.Order.Antichain
public import Mathlib.Order.SetNotation

/-!
# Order-connected sets

We say that a set `s : Set α` is `OrdConnected` if for all `x y ∈ s` it includes the
interval `[[x, y]]`. If `α` is a `DenselyOrdered` `ConditionallyCompleteLinearOrder` with
the `OrderTopology`, then this condition is equivalent to `IsPreconnected s`. If `α` is a
`LinearOrderedField`, then this condition is also equivalent to `Convex α s`.

In this file we prove that intersection of a family of `OrdConnected` sets is `OrdConnected` and
that all standard intervals are `OrdConnected`.
-/

@[expose] public section

open scoped Interval
open Set
open OrderDual (toDual ofDual)

namespace Set

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β] {s : Set α}

theorem OrdConnected.out (h : OrdConnected s) : ∀ ⦃x⦄ (_ : x ∈ s) ⦃y⦄ (_ : y ∈ s), Icc x y ⊆ s :=
#print axioms OrdConnected.out
  h.1

theorem ordConnected_def : OrdConnected s ↔ ∀ ⦃x⦄ (_ : x ∈ s) ⦃y⦄ (_ : y ∈ s), Icc x y ⊆ s :=
#print axioms ordConnected_def
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

/-- It suffices to prove `[[x, y]] ⊆ s` for `x y ∈ s`, `x ≤ y`. -/
theorem ordConnected_iff : OrdConnected s ↔ ∀ x ∈ s, ∀ y ∈ s, x ≤ y → Icc x y ⊆ s :=
#print axioms ordConnected_iff
  ordConnected_def.trans
    ⟨fun hs _ hx _ hy _ => hs hx hy, fun H x hx y hy _ hz => H x hx y hy (le_trans hz.1 hz.2) hz⟩

theorem ordConnected_of_Ioo {α : Type*} [PartialOrder α] {s : Set α}
#print axioms ordConnected_of_Ioo
    (hs : ∀ x ∈ s, ∀ y ∈ s, x < y → Ioo x y ⊆ s) : OrdConnected s := by
  rw [ordConnected_iff]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with (rfl | hxy'); · simpa
  rw [← Ioc_insert_left hxy, ← Ioo_insert_right hxy']
  exact insert_subset_iff.2 ⟨hx, insert_subset_iff.2 ⟨hy, hs x hx y hy hxy'⟩⟩

theorem OrdConnected.preimage_mono {f : β → α} (hs : OrdConnected s) (hf : Monotone f) :
#print axioms OrdConnected.preimage_mono
    OrdConnected (f ⁻¹' s) :=
  ⟨fun _ hx _ hy _ hz => hs.out hx hy ⟨hf hz.1, hf hz.2⟩⟩

theorem OrdConnected.preimage_anti {f : β → α} (hs : OrdConnected s) (hf : Antitone f) :
#print axioms OrdConnected.preimage_anti
    OrdConnected (f ⁻¹' s) :=
  ⟨fun _ hx _ hy _ hz => hs.out hy hx ⟨hf hz.2, hf hz.1⟩⟩

protected theorem Icc_subset (s : Set α) [hs : OrdConnected s] {x y} (hx : x ∈ s) (hy : y ∈ s) :
#print axioms Icc_subset
    Icc x y ⊆ s :=
  hs.out hx hy

end Preorder

end Set

namespace OrderEmbedding

variable {α β : Type*} [Preorder α] [Preorder β]

theorem image_Icc (e : α ↪o β) (he : OrdConnected (range e)) (x y : α) :
#print axioms image_Icc
    e '' Icc x y = Icc (e x) (e y) := by
  rw [← e.preimage_Icc, image_preimage_eq_inter_range, inter_eq_left.2 (he.out ⟨_, rfl⟩ ⟨_, rfl⟩)]

theorem image_Ico (e : α ↪o β) (he : OrdConnected (range e)) (x y : α) :
#print axioms image_Ico
    e '' Ico x y = Ico (e x) (e y) := by
  rw [← e.preimage_Ico, image_preimage_eq_inter_range,
    inter_eq_left.2 <| Ico_subset_Icc_self.trans <| he.out ⟨_, rfl⟩ ⟨_, rfl⟩]

theorem image_Ioc (e : α ↪o β) (he : OrdConnected (range e)) (x y : α) :
#print axioms image_Ioc
    e '' Ioc x y = Ioc (e x) (e y) := by
  rw [← e.preimage_Ioc, image_preimage_eq_inter_range,
    inter_eq_left.2 <| Ioc_subset_Icc_self.trans <| he.out ⟨_, rfl⟩ ⟨_, rfl⟩]

theorem image_Ioo (e : α ↪o β) (he : OrdConnected (range e)) (x y : α) :
#print axioms image_Ioo
    e '' Ioo x y = Ioo (e x) (e y) := by
  rw [← e.preimage_Ioo, image_preimage_eq_inter_range,
    inter_eq_left.2 <| Ioo_subset_Icc_self.trans <| he.out ⟨_, rfl⟩ ⟨_, rfl⟩]

end OrderEmbedding

namespace Set

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β]

@[simp]
lemma image_subtype_val_Icc {s : Set α} [OrdConnected s] (x y : s) :
#print axioms image_subtype_val_Icc
    Subtype.val '' Icc x y = Icc x.1 y :=
  (OrderEmbedding.subtype (· ∈ s)).image_Icc (by simpa) x y

@[simp]
lemma image_subtype_val_Ico {s : Set α} [OrdConnected s] (x y : s) :
#print axioms image_subtype_val_Ico
    Subtype.val '' Ico x y = Ico x.1 y :=
  (OrderEmbedding.subtype (· ∈ s)).image_Ico (by simpa) x y

@[simp]
lemma image_subtype_val_Ioc {s : Set α} [OrdConnected s] (x y : s) :
#print axioms image_subtype_val_Ioc
    Subtype.val '' Ioc x y = Ioc x.1 y :=
  (OrderEmbedding.subtype (· ∈ s)).image_Ioc (by simpa) x y

@[simp]
lemma image_subtype_val_Ioo {s : Set α} [OrdConnected s] (x y : s) :
#print axioms image_subtype_val_Ioo
    Subtype.val '' Ioo x y = Ioo x.1 y :=
  (OrderEmbedding.subtype (· ∈ s)).image_Ioo (by simpa) x y

theorem OrdConnected.inter {s t : Set α} (hs : OrdConnected s) (ht : OrdConnected t) :
#print axioms OrdConnected.inter
    OrdConnected (s ∩ t) :=
  ⟨fun _ hx _ hy => subset_inter (hs.out hx.1 hy.1) (ht.out hx.2 hy.2)⟩

instance OrdConnected.inter' {s t : Set α} [OrdConnected s] [OrdConnected t] :
    OrdConnected (s ∩ t) :=
  OrdConnected.inter ‹_› ‹_›

theorem OrdConnected.dual {s : Set α} (hs : OrdConnected s) :
#print axioms OrdConnected.dual
    OrdConnected (OrderDual.ofDual ⁻¹' s) :=
  ⟨fun _ hx _ hy _ hz => hs.out hy hx ⟨hz.2, hz.1⟩⟩

@[instance]
theorem dual_ordConnected {s : Set α} [OrdConnected s] : OrdConnected (ofDual ⁻¹' s) :=
#print axioms dual_ordConnected
  .dual ‹OrdConnected s›

@[simp]
theorem ordConnected_dual {s : Set α} : OrdConnected (OrderDual.ofDual ⁻¹' s) ↔ OrdConnected s :=
#print axioms ordConnected_dual
  ⟨fun h => by simpa only [ordConnected_def] using h.dual, fun h => h.dual⟩

@[deprecated (since := "2025-10-28")] alias dual_ordConnected_iff := ordConnected_dual

theorem ordConnected_sInter {S : Set (Set α)} (hS : ∀ s ∈ S, OrdConnected s) :
#print axioms ordConnected_sInter
    OrdConnected (⋂₀ S) :=
  ⟨fun _x hx _y hy _z hz s hs => (hS s hs).out (hx s hs) (hy s hs) hz⟩

theorem ordConnected_iInter {ι : Sort*} {s : ι → Set α} (hs : ∀ i, OrdConnected (s i)) :
#print axioms ordConnected_iInter
    OrdConnected (⋂ i, s i) :=
  ordConnected_sInter <| forall_mem_range.2 hs

instance ordConnected_iInter' {ι : Sort*} {s : ι → Set α} [∀ i, OrdConnected (s i)] :
    OrdConnected (⋂ i, s i) :=
  ordConnected_iInter ‹_›

theorem ordConnected_biInter {ι : Sort*} {p : ι → Prop} {s : ∀ i, p i → Set α}
#print axioms ordConnected_biInter
    (hs : ∀ i hi, OrdConnected (s i hi)) : OrdConnected (⋂ (i) (hi), s i hi) :=
  ordConnected_iInter fun i => ordConnected_iInter <| hs i

theorem ordConnected_pi {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)] {s : Set ι}
#print axioms ordConnected_pi
    {t : ∀ i, Set (α i)} (h : ∀ i ∈ s, OrdConnected (t i)) : OrdConnected (s.pi t) :=
  ⟨fun _ hx _ hy _ hz i hi => (h i hi).out (hx i hi) (hy i hi) ⟨hz.1 i, hz.2 i⟩⟩

instance ordConnected_pi' {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)] {s : Set ι}
    {t : ∀ i, Set (α i)} [h : ∀ i, OrdConnected (t i)] : OrdConnected (s.pi t) :=
  ordConnected_pi fun i _ => h i

@[instance]
theorem ordConnected_Ici {a : α} : OrdConnected (Ici a) :=
#print axioms ordConnected_Ici
  ⟨fun _ hx _ _ _ hz => le_trans hx hz.1⟩

@[instance]
theorem ordConnected_Iic {a : α} : OrdConnected (Iic a) :=
#print axioms ordConnected_Iic
  ⟨fun _ _ _ hy _ hz => le_trans hz.2 hy⟩

@[instance]
theorem ordConnected_Ioi {a : α} : OrdConnected (Ioi a) :=
#print axioms ordConnected_Ioi
  ⟨fun _ hx _ _ _ hz => lt_of_lt_of_le hx hz.1⟩

@[instance]
theorem ordConnected_Iio {a : α} : OrdConnected (Iio a) :=
#print axioms ordConnected_Iio
  ⟨fun _ _ _ hy _ hz => lt_of_le_of_lt hz.2 hy⟩

@[instance]
theorem ordConnected_Icc {a b : α} : OrdConnected (Icc a b) :=
#print axioms ordConnected_Icc
  ordConnected_Ici.inter ordConnected_Iic

@[instance]
theorem ordConnected_Ico {a b : α} : OrdConnected (Ico a b) :=
#print axioms ordConnected_Ico
  ordConnected_Ici.inter ordConnected_Iio

@[instance]
theorem ordConnected_Ioc {a b : α} : OrdConnected (Ioc a b) :=
#print axioms ordConnected_Ioc
  ordConnected_Ioi.inter ordConnected_Iic

@[instance]
theorem ordConnected_Ioo {a b : α} : OrdConnected (Ioo a b) :=
#print axioms ordConnected_Ioo
  ordConnected_Ioi.inter ordConnected_Iio

@[instance]
theorem ordConnected_singleton {α : Type*} [PartialOrder α] {a : α} :
#print axioms ordConnected_singleton
    OrdConnected ({a} : Set α) := by
  rw [← Icc_self]
  exact ordConnected_Icc

@[instance]
theorem ordConnected_empty : OrdConnected (∅ : Set α) :=
#print axioms ordConnected_empty
  ⟨fun _ => False.elim⟩

@[instance]
theorem ordConnected_univ : OrdConnected (univ : Set α) :=
#print axioms ordConnected_univ
  ⟨fun _ _ _ _ => subset_univ _⟩

/-- In a dense order `α`, the subtype from an `OrdConnected` set is also densely ordered. -/
instance instDenselyOrdered [DenselyOrdered α] {s : Set α} [hs : OrdConnected s] :
    DenselyOrdered s :=
  ⟨fun a b (h : (a : α) < b) =>
    let ⟨x, H⟩ := exists_between h
    ⟨⟨x, (hs.out a.2 b.2) (Ioo_subset_Icc_self H)⟩, H⟩⟩

@[instance]
theorem ordConnected_preimage {F : Type*} [FunLike F α β] [OrderHomClass F α β] (f : F)
#print axioms ordConnected_preimage
    {s : Set β} [hs : OrdConnected s] : OrdConnected (f ⁻¹' s) :=
  ⟨fun _ hx _ hy _ hz => hs.out hx hy ⟨OrderHomClass.mono _ hz.1, OrderHomClass.mono _ hz.2⟩⟩

@[instance]
theorem ordConnected_image {E : Type*} [EquivLike E α β] [OrderIsoClass E α β] (e : E) {s : Set α}
#print axioms ordConnected_image
    [hs : OrdConnected s] : OrdConnected (e '' s) := by
  erw [(e : α ≃o β).image_eq_preimage_symm]
  apply ordConnected_preimage (e : α ≃o β).symm

@[instance]
theorem ordConnected_range {E : Type*} [EquivLike E α β] [OrderIsoClass E α β] (e : E) :
#print axioms ordConnected_range
    OrdConnected (range e) := by
  simp_rw [← image_univ]
  exact ordConnected_image (e : α ≃o β)

/-- The preimage of an `OrdConnected` set under a map which is monotone on a set `t`,
when intersected with `t`, is `OrdConnected`. More precisely, it is the intersection with `t`
of an `OrdConnected` set. -/
theorem OrdConnected.preimage_monotoneOn {f : β → α} {t : Set β} {s : Set α}
#print axioms OrdConnected.preimage_monotoneOn
    (hs : OrdConnected s) (hf : MonotoneOn f t) :
    ∃ u, OrdConnected u ∧ t ∩ f ⁻¹' s = t ∩ u := by
  let u := {x | (∃ y ∈ t, y ≤ x ∧ f y ∈ s) ∧ (∃ z ∈ t, x ≤ z ∧ f z ∈ s)}
  refine ⟨u, ⟨?_⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨y, yt, yx, ys⟩, -⟩ x' ⟨-, ⟨z, zt, x'z, zs⟩⟩ a ha
    exact ⟨⟨y, yt, yx.trans ha.1, ys⟩, ⟨z, zt, ha.2.trans x'z, zs⟩⟩
  · rintro x ⟨xt, xs⟩
    exact ⟨xt, ⟨x, xt, le_rfl, xs⟩, ⟨x, xt, le_rfl, xs⟩⟩
  · rintro x ⟨xt, ⟨y, yt, yx, ys⟩, ⟨z, zt, xz, zs⟩⟩
    refine ⟨xt, ?_⟩
    apply hs.out ys zs
    exact ⟨hf yt xt yx, hf xt zt xz⟩

/-- The preimage of an `OrdConnected` set under a map which is antitone on a set `t`,
when intersected with `t`, is `OrdConnected`. More precisely, it is the intersection with `t`
of an `OrdConnected` set. -/
theorem OrdConnected.preimage_antitoneOn {f : β → α} {t : Set β} {s : Set α}
#print axioms OrdConnected.preimage_antitoneOn
    (hs : OrdConnected s) (hf : AntitoneOn f t) :
    ∃ u, OrdConnected u ∧ t ∩ f ⁻¹' s = t ∩ u :=
  (OrdConnected.preimage_monotoneOn hs.dual hf.dual_right :)

end Preorder

section PartialOrder

variable {α : Type*} [PartialOrder α] {s : Set α} {x y : α}

protected theorem _root_.IsAntichain.ordConnected (hs : IsAntichain (· ≤ ·) s) : s.OrdConnected :=
#print axioms _root_.IsAntichain.ordConnected
  ⟨fun x hx y hy z hz => by
    obtain rfl := hs.eq hx hy (hz.1.trans hz.2)
    rw [Icc_self, mem_singleton_iff] at hz
    rwa [hz]⟩

lemma ordConnected_inter_Icc_of_subset (h : Ioo x y ⊆ s) : OrdConnected (s ∩ Icc x y) :=
#print axioms ordConnected_inter_Icc_of_subset
  ordConnected_of_Ioo fun _u ⟨_, hu, _⟩ _v ⟨_, _, hv⟩ _ ↦
    Ioo_subset_Ioo hu hv |>.trans <| subset_inter h Ioo_subset_Icc_self

lemma ordConnected_inter_Icc_iff (hx : x ∈ s) (hy : y ∈ s) :
#print axioms ordConnected_inter_Icc_iff
    OrdConnected (s ∩ Icc x y) ↔ Ioo x y ⊆ s := by
  refine ⟨fun h ↦ Ioo_subset_Icc_self.trans fun z hz ↦ ?_, ordConnected_inter_Icc_of_subset⟩
  have hxy : x ≤ y := hz.1.trans hz.2
  exact h.out ⟨hx, left_mem_Icc.2 hxy⟩ ⟨hy, right_mem_Icc.2 hxy⟩ hz |>.1

lemma not_ordConnected_inter_Icc_iff (hx : x ∈ s) (hy : y ∈ s) :
#print axioms not_ordConnected_inter_Icc_iff
    ¬ OrdConnected (s ∩ Icc x y) ↔ ∃ z ∉ s, z ∈ Ioo x y := by
  simp_rw [ordConnected_inter_Icc_iff hx hy, subset_def, not_forall, exists_prop, and_comm]

end PartialOrder

section LinearOrder

open scoped Interval

variable {α : Type*} [LinearOrder α] {s : Set α} {x : α}

@[instance]
theorem ordConnected_uIcc {a b : α} : OrdConnected [[a, b]] :=
#print axioms ordConnected_uIcc
  ordConnected_Icc

@[instance]
theorem ordConnected_uIoc {a b : α} : OrdConnected (Ι a b) :=
#print axioms ordConnected_uIoc
  ordConnected_Ioc

theorem OrdConnected.uIcc_subset (hs : OrdConnected s) ⦃x⦄ (hx : x ∈ s) ⦃y⦄ (hy : y ∈ s) :
#print axioms OrdConnected.uIcc_subset
    [[x, y]] ⊆ s :=
  hs.out (min_rec' (· ∈ s) hx hy) (max_rec' (· ∈ s) hx hy)

theorem OrdConnected.uIoc_subset (hs : OrdConnected s) ⦃x⦄ (hx : x ∈ s) ⦃y⦄ (hy : y ∈ s) :
#print axioms OrdConnected.uIoc_subset
    Ι x y ⊆ s :=
  Ioc_subset_Icc_self.trans <| hs.uIcc_subset hx hy

theorem ordConnected_iff_uIcc_subset :
#print axioms ordConnected_iff_uIcc_subset
    OrdConnected s ↔ ∀ ⦃x⦄ (_ : x ∈ s) ⦃y⦄ (_ : y ∈ s), [[x, y]] ⊆ s :=
  ⟨fun h => h.uIcc_subset, fun H => ⟨fun _ hx _ hy => Icc_subset_uIcc.trans <| H hx hy⟩⟩

theorem ordConnected_of_uIcc_subset_left (h : ∀ y ∈ s, [[x, y]] ⊆ s) : OrdConnected s :=
#print axioms ordConnected_of_uIcc_subset_left
  ordConnected_iff_uIcc_subset.2 fun y hy z hz =>
    calc
      [[y, z]] ⊆ [[y, x]] ∪ [[x, z]] := uIcc_subset_uIcc_union_uIcc
      _ = [[x, y]] ∪ [[x, z]] := by rw [uIcc_comm]
      _ ⊆ s := union_subset (h y hy) (h z hz)

theorem ordConnected_iff_uIcc_subset_left (hx : x ∈ s) :
#print axioms ordConnected_iff_uIcc_subset_left
    OrdConnected s ↔ ∀ ⦃y⦄, y ∈ s → [[x, y]] ⊆ s :=
  ⟨fun hs => hs.uIcc_subset hx, ordConnected_of_uIcc_subset_left⟩

theorem ordConnected_iff_uIcc_subset_right (hx : x ∈ s) :
#print axioms ordConnected_iff_uIcc_subset_right
    OrdConnected s ↔ ∀ ⦃y⦄, y ∈ s → [[y, x]] ⊆ s := by
  simp_rw [ordConnected_iff_uIcc_subset_left hx, uIcc_comm]

@[simp]
theorem image_subtype_val_uIcc [OrdConnected s] (a b : s) :
#print axioms image_subtype_val_uIcc
    Subtype.val '' [[a, b]] = [[a.1, b.1]] := by
  simp [uIcc, (Subtype.mono_coe s).map_inf, (Subtype.mono_coe s).map_sup]

@[simp]
theorem image_subtype_val_uIoc [OrdConnected s] (a b : s) :
#print axioms image_subtype_val_uIoc
    Subtype.val '' uIoc a b = uIoc a.1 b.1 := by
  simp [uIoc, (Subtype.mono_coe s).map_inf, (Subtype.mono_coe s).map_sup]

@[simp]
theorem image_subtype_val_uIoo [OrdConnected s] (a b : s) :
#print axioms image_subtype_val_uIoo
    Subtype.val '' uIoo a b = uIoo a.1 b.1 := by
  simp [uIoo, (Subtype.mono_coe s).map_inf, (Subtype.mono_coe s).map_sup]

end LinearOrder

end Set

#print axioms OrdConnected.out
#print axioms ordConnected_def
#print axioms ordConnected_iff
#print axioms ordConnected_of_Ioo
#print axioms OrdConnected.preimage_mono
#print axioms OrdConnected.preimage_anti
#print axioms Icc_subset
#print axioms image_Icc
#print axioms image_Ico
#print axioms image_Ioc
#print axioms image_Ioo
#print axioms image_subtype_val_Icc
#print axioms image_subtype_val_Ico
#print axioms image_subtype_val_Ioc
#print axioms image_subtype_val_Ioo
#print axioms OrdConnected.inter
#print axioms OrdConnected.inter'
#print axioms OrdConnected.dual
#print axioms dual_ordConnected
#print axioms ordConnected_dual
#print axioms ordConnected_sInter
#print axioms ordConnected_iInter
#print axioms ordConnected_iInter'
#print axioms ordConnected_biInter
#print axioms ordConnected_pi
#print axioms ordConnected_pi'
#print axioms ordConnected_Ici
#print axioms ordConnected_Iic
#print axioms ordConnected_Ioi
#print axioms ordConnected_Iio
#print axioms ordConnected_Icc
#print axioms ordConnected_Ico
#print axioms ordConnected_Ioc
#print axioms ordConnected_Ioo
#print axioms ordConnected_singleton
#print axioms ordConnected_empty
#print axioms ordConnected_univ
#print axioms instDenselyOrdered
#print axioms ordConnected_preimage
#print axioms ordConnected_image
#print axioms ordConnected_range
#print axioms OrdConnected.preimage_monotoneOn
#print axioms OrdConnected.preimage_antitoneOn
#print axioms _root_.IsAntichain.ordConnected
#print axioms ordConnected_inter_Icc_of_subset
#print axioms ordConnected_inter_Icc_iff
#print axioms not_ordConnected_inter_Icc_iff
#print axioms ordConnected_uIcc
#print axioms ordConnected_uIoc
#print axioms OrdConnected.uIcc_subset
#print axioms OrdConnected.uIoc_subset
#print axioms ordConnected_iff_uIcc_subset
#print axioms ordConnected_of_uIcc_subset_left
#print axioms ordConnected_iff_uIcc_subset_left
#print axioms ordConnected_iff_uIcc_subset_right
#print axioms image_subtype_val_uIcc
#print axioms image_subtype_val_uIoc
#print axioms image_subtype_val_uIoo
