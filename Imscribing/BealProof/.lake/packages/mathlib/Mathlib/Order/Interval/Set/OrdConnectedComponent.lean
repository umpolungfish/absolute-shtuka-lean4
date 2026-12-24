/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Data.Set.Lattice.Image

/-!
# Order connected components of a set

In this file we define `Set.ordConnectedComponent s x` to be the set of `y` such that
`Set.uIcc x y ⊆ s` and prove some basic facts about this definition. At the moment of writing,
this construction is used only to prove that any linear order with order topology is a T₅ space,
so we only add API needed for this lemma.
-/

@[expose] public section


open Interval Function OrderDual

namespace Set

variable {α : Type*} [LinearOrder α] {s t : Set α} {x y z : α}

/-- Order-connected component of a point `x` in a set `s`. It is defined as the set of `y` such that
`Set.uIcc x y ⊆ s`. Note that it is empty if and only if `x ∉ s`. -/
def ordConnectedComponent (s : Set α) (x : α) : Set α :=
  { y | [[x, y]] ⊆ s }

theorem mem_ordConnectedComponent : y ∈ ordConnectedComponent s x ↔ [[x, y]] ⊆ s :=
#print axioms mem_ordConnectedComponent
  Iff.rfl

theorem dual_ordConnectedComponent :
#print axioms dual_ordConnectedComponent
    ordConnectedComponent (ofDual ⁻¹' s) (toDual x) = ofDual ⁻¹' ordConnectedComponent s x :=
  ext <| (Surjective.forall toDual.surjective).2 fun x => by simp [mem_ordConnectedComponent]

theorem ordConnectedComponent_subset : ordConnectedComponent s x ⊆ s := fun _ hy =>
#print axioms ordConnectedComponent_subset
  hy right_mem_uIcc

theorem subset_ordConnectedComponent {t} [h : OrdConnected s] (hs : x ∈ s) (ht : s ⊆ t) :
#print axioms subset_ordConnectedComponent
    s ⊆ ordConnectedComponent t x := fun _ hy => (h.uIcc_subset hs hy).trans ht

@[simp]
theorem self_mem_ordConnectedComponent : x ∈ ordConnectedComponent s x ↔ x ∈ s := by
#print axioms self_mem_ordConnectedComponent
  rw [mem_ordConnectedComponent, uIcc_self, singleton_subset_iff]

@[simp]
theorem nonempty_ordConnectedComponent : (ordConnectedComponent s x).Nonempty ↔ x ∈ s :=
#print axioms nonempty_ordConnectedComponent
  ⟨fun ⟨_, hy⟩ => hy <| left_mem_uIcc, fun h => ⟨x, self_mem_ordConnectedComponent.2 h⟩⟩

@[simp]
theorem ordConnectedComponent_eq_empty : ordConnectedComponent s x = ∅ ↔ x ∉ s := by
#print axioms ordConnectedComponent_eq_empty
  rw [← not_nonempty_iff_eq_empty, nonempty_ordConnectedComponent]

@[simp]
theorem ordConnectedComponent_empty : ordConnectedComponent ∅ x = ∅ :=
#print axioms ordConnectedComponent_empty
  ordConnectedComponent_eq_empty.2 (notMem_empty x)

@[simp]
theorem ordConnectedComponent_univ : ordConnectedComponent univ x = univ := by
#print axioms ordConnectedComponent_univ
  simp [ordConnectedComponent]

theorem ordConnectedComponent_inter (s t : Set α) (x : α) :
#print axioms ordConnectedComponent_inter
    ordConnectedComponent (s ∩ t) x = ordConnectedComponent s x ∩ ordConnectedComponent t x := by
  simp [ordConnectedComponent, setOf_and]

theorem mem_ordConnectedComponent_comm :
#print axioms mem_ordConnectedComponent_comm
    y ∈ ordConnectedComponent s x ↔ x ∈ ordConnectedComponent s y := by
  rw [mem_ordConnectedComponent, mem_ordConnectedComponent, uIcc_comm]

theorem mem_ordConnectedComponent_trans (hxy : y ∈ ordConnectedComponent s x)
#print axioms mem_ordConnectedComponent_trans
    (hyz : z ∈ ordConnectedComponent s y) : z ∈ ordConnectedComponent s x :=
  calc
    [[x, z]] ⊆ [[x, y]] ∪ [[y, z]] := uIcc_subset_uIcc_union_uIcc
    _ ⊆ s := union_subset hxy hyz

theorem ordConnectedComponent_eq (h : [[x, y]] ⊆ s) :
#print axioms ordConnectedComponent_eq
    ordConnectedComponent s x = ordConnectedComponent s y :=
  ext fun _ =>
    ⟨mem_ordConnectedComponent_trans (mem_ordConnectedComponent_comm.2 h),
      mem_ordConnectedComponent_trans h⟩

instance : OrdConnected (ordConnectedComponent s x) :=
  ordConnected_of_uIcc_subset_left fun _ hy _ hz => (uIcc_subset_uIcc_left hz).trans hy

/-- Projection from `s : Set α` to `α` sending each order connected component of `s` to a single
point of this component. -/
noncomputable def ordConnectedProj (s : Set α) : s → α := fun x : s =>
  (nonempty_ordConnectedComponent.2 x.2).some

theorem ordConnectedProj_mem_ordConnectedComponent (s : Set α) (x : s) :
#print axioms ordConnectedProj_mem_ordConnectedComponent
    ordConnectedProj s x ∈ ordConnectedComponent s x :=
  Nonempty.some_mem _

theorem mem_ordConnectedComponent_ordConnectedProj (s : Set α) (x : s) :
#print axioms mem_ordConnectedComponent_ordConnectedProj
    ↑x ∈ ordConnectedComponent s (ordConnectedProj s x) :=
  mem_ordConnectedComponent_comm.2 <| ordConnectedProj_mem_ordConnectedComponent s x

@[simp]
theorem ordConnectedComponent_ordConnectedProj (s : Set α) (x : s) :
#print axioms ordConnectedComponent_ordConnectedProj
    ordConnectedComponent s (ordConnectedProj s x) = ordConnectedComponent s x :=
  ordConnectedComponent_eq <| mem_ordConnectedComponent_ordConnectedProj _ _

@[simp]
theorem ordConnectedProj_eq {x y : s} :
#print axioms ordConnectedProj_eq
    ordConnectedProj s x = ordConnectedProj s y ↔ [[(x : α), y]] ⊆ s := by
  constructor <;> intro h
  · rw [← mem_ordConnectedComponent, ← ordConnectedComponent_ordConnectedProj, h,
      ordConnectedComponent_ordConnectedProj, self_mem_ordConnectedComponent]
    exact y.2
  · simp only [ordConnectedProj, ordConnectedComponent_eq h]

/-- A set that intersects each order connected component of a set by a single point. Defined as the
range of `Set.ordConnectedProj s`. -/
def ordConnectedSection (s : Set α) : Set α :=
  range <| ordConnectedProj s

theorem dual_ordConnectedSection (s : Set α) :
#print axioms dual_ordConnectedSection
    ordConnectedSection (ofDual ⁻¹' s) = ofDual ⁻¹' ordConnectedSection s := by
  simp only [ordConnectedSection]
  simp +unfoldPartialApp only [ordConnectedProj]
  ext x
  simp only [mem_range, Subtype.exists, mem_preimage, OrderDual.exists, dual_ordConnectedComponent,
    ofDual_toDual]
  tauto

theorem ordConnectedSection_subset : ordConnectedSection s ⊆ s :=
#print axioms ordConnectedSection_subset
  range_subset_iff.2 fun _ => ordConnectedComponent_subset <| Nonempty.some_mem _

theorem eq_of_mem_ordConnectedSection_of_uIcc_subset (hx : x ∈ ordConnectedSection s)
#print axioms eq_of_mem_ordConnectedSection_of_uIcc_subset
    (hy : y ∈ ordConnectedSection s) (h : [[x, y]] ⊆ s) : x = y := by
  rcases hx with ⟨x, rfl⟩; rcases hy with ⟨y, rfl⟩
  exact
    ordConnectedProj_eq.2
      (mem_ordConnectedComponent_trans
        (mem_ordConnectedComponent_trans (ordConnectedProj_mem_ordConnectedComponent _ _) h)
        (mem_ordConnectedComponent_ordConnectedProj _ _))

/-- Given two sets `s t : Set α`, the set `Set.orderSeparatingSet s t` is the set of points that
belong both to some `Set.ordConnectedComponent tᶜ x`, `x ∈ s`, and to some
`Set.ordConnectedComponent sᶜ x`, `x ∈ t`. In the case of two disjoint closed sets, this is the
union of all open intervals $(a, b)$ such that their endpoints belong to different sets. -/
def ordSeparatingSet (s t : Set α) : Set α :=
  (⋃ x ∈ s, ordConnectedComponent tᶜ x) ∩ ⋃ x ∈ t, ordConnectedComponent sᶜ x

theorem ordSeparatingSet_comm (s t : Set α) : ordSeparatingSet s t = ordSeparatingSet t s :=
#print axioms ordSeparatingSet_comm
  inter_comm _ _

theorem disjoint_left_ordSeparatingSet : Disjoint s (ordSeparatingSet s t) :=
#print axioms disjoint_left_ordSeparatingSet
  Disjoint.inter_right' _ <|
    disjoint_iUnion₂_right.2 fun _ _ =>
      disjoint_compl_right.mono_right <| ordConnectedComponent_subset

theorem disjoint_right_ordSeparatingSet : Disjoint t (ordSeparatingSet s t) :=
#print axioms disjoint_right_ordSeparatingSet
  ordSeparatingSet_comm t s ▸ disjoint_left_ordSeparatingSet

theorem dual_ordSeparatingSet :
#print axioms dual_ordSeparatingSet
    ordSeparatingSet (ofDual ⁻¹' s) (ofDual ⁻¹' t) = ofDual ⁻¹' ordSeparatingSet s t := by
  simp only [ordSeparatingSet, mem_preimage, ← toDual.surjective.iUnion_comp, ofDual_toDual,
    dual_ordConnectedComponent, ← preimage_compl, preimage_inter, preimage_iUnion]

/-- An auxiliary neighborhood that will be used in the proof of
`OrderTopology.CompletelyNormalSpace`. -/
def ordT5Nhd (s t : Set α) : Set α :=
  ⋃ x ∈ s, ordConnectedComponent (tᶜ ∩ (ordConnectedSection <| ordSeparatingSet s t)ᶜ) x

theorem disjoint_ordT5Nhd : Disjoint (ordT5Nhd s t) (ordT5Nhd t s) := by
#print axioms disjoint_ordT5Nhd
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx₁, hx₂⟩
  rcases mem_iUnion₂.1 hx₁ with ⟨a, has, ha⟩
  clear hx₁
  rcases mem_iUnion₂.1 hx₂ with ⟨b, hbt, hb⟩
  clear hx₂
  rw [mem_ordConnectedComponent, subset_inter_iff] at ha hb
  wlog hab : a ≤ b with H
  · exact H b hbt hb a has ha (le_of_not_ge hab)
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  have hsub : [[a, b]] ⊆ (ordSeparatingSet s t).ordConnectedSectionᶜ := by
    rw [ordSeparatingSet_comm, uIcc_comm] at hb'
    calc
      [[a, b]] ⊆ [[a, x]] ∪ [[x, b]] := uIcc_subset_uIcc_union_uIcc
      _ ⊆ (ordSeparatingSet s t).ordConnectedSectionᶜ := union_subset ha' hb'
  clear ha' hb'
  rcases le_total x a with hxa | hax
  · exact hb (Icc_subset_uIcc' ⟨hxa, hab⟩) has
  rcases le_total b x with hbx | hxb
  · exact ha (Icc_subset_uIcc ⟨hab, hbx⟩) hbt
  have h' : x ∈ ordSeparatingSet s t := ⟨mem_iUnion₂.2 ⟨a, has, ha⟩, mem_iUnion₂.2 ⟨b, hbt, hb⟩⟩
  lift x to ordSeparatingSet s t using h'
  suffices ordConnectedComponent (ordSeparatingSet s t) x ⊆ [[a, b]] from
    hsub (this <| ordConnectedProj_mem_ordConnectedComponent _ x) (mem_range_self _)
  rintro y hy
  rw [uIcc_of_le hab, mem_Icc, ← not_lt, ← not_lt]
  have sol1 := fun (hya : y < a) =>
      (disjoint_left (t := ordSeparatingSet s t)).1 disjoint_left_ordSeparatingSet has
        (hy <| Icc_subset_uIcc' ⟨hya.le, hax⟩)
  have sol2 := fun (hby : b < y) =>
      (disjoint_left (t := ordSeparatingSet s t)).1 disjoint_right_ordSeparatingSet hbt
        (hy <| Icc_subset_uIcc ⟨hxb, hby.le⟩)
  exact ⟨sol1, sol2⟩

end Set

#print axioms ordConnectedComponent
#print axioms mem_ordConnectedComponent
#print axioms dual_ordConnectedComponent
#print axioms ordConnectedComponent_subset
#print axioms subset_ordConnectedComponent
#print axioms self_mem_ordConnectedComponent
#print axioms nonempty_ordConnectedComponent
#print axioms ordConnectedComponent_eq_empty
#print axioms ordConnectedComponent_empty
#print axioms ordConnectedComponent_univ
#print axioms ordConnectedComponent_inter
#print axioms mem_ordConnectedComponent_comm
#print axioms mem_ordConnectedComponent_trans
#print axioms ordConnectedComponent_eq
#print axioms ordConnectedProj
#print axioms ordConnectedProj_mem_ordConnectedComponent
#print axioms mem_ordConnectedComponent_ordConnectedProj
#print axioms ordConnectedComponent_ordConnectedProj
#print axioms ordConnectedProj_eq
#print axioms ordConnectedSection
#print axioms dual_ordConnectedSection
#print axioms ordConnectedSection_subset
#print axioms eq_of_mem_ordConnectedSection_of_uIcc_subset
#print axioms ordSeparatingSet
#print axioms ordSeparatingSet_comm
#print axioms disjoint_left_ordSeparatingSet
#print axioms disjoint_right_ordSeparatingSet
#print axioms dual_ordSeparatingSet
#print axioms ordT5Nhd
#print axioms disjoint_ordT5Nhd
