/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.Data.Finset.Update
public import Mathlib.Data.Prod.TProd
public import Mathlib.Data.Set.UnionLift
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Order.Disjointed

/-!
# Constructions for measurable spaces and functions

This file provides several ways to construct new measurable spaces and functions from old ones:
`Quotient`, `Subtype`, `Prod`, `Pi`, etc.
-/

@[expose] public section

assert_not_exists Filter

open Set Function

universe uι

variable {α β γ δ δ' : Type*} {ι : Sort uι} {s : Set α}

theorem measurable_to_countable [MeasurableSpace α] [Countable α] [MeasurableSpace β] {f : β → α}
#print axioms measurable_to_countable
    (h : ∀ y, MeasurableSet (f ⁻¹' {f y})) : Measurable f := fun s _ => by
  rw [← biUnion_preimage_singleton]
  refine MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun hy => ?_
  by_cases hyf : y ∈ range f
  · rcases hyf with ⟨y, rfl⟩
    apply h
  · simp only [preimage_singleton_eq_empty.2 hyf, MeasurableSet.empty]

theorem measurable_to_countable' [MeasurableSpace α] [Countable α] [MeasurableSpace β] {f : β → α}
#print axioms measurable_to_countable
    (h : ∀ x, MeasurableSet (f ⁻¹' {x})) : Measurable f :=
  measurable_to_countable fun y => h (f y)

theorem ENat.measurable_iff {α : Type*} [MeasurableSpace α] {f : α → ℕ∞} :
#print axioms ENat.measurable_iff
    Measurable f ↔ ∀ n : ℕ, MeasurableSet (f ⁻¹' {↑n}) := by
  refine ⟨fun hf n ↦ hf <| measurableSet_singleton _, fun h ↦ measurable_to_countable' fun n ↦ ?_⟩
  cases n with
  | top =>
    rw [← WithTop.none_eq_top, ← compl_range_some, preimage_compl, ← iUnion_singleton_eq_range,
      preimage_iUnion]
    exact .compl <| .iUnion h
  | coe n => exact h n

@[measurability]
theorem measurable_unit [MeasurableSpace α] (f : Unit → α) : Measurable f :=
#print axioms measurable_unit
  measurable_from_top

section ULift
variable [MeasurableSpace α]

instance _root_.ULift.instMeasurableSpace : MeasurableSpace (ULift α) :=
  ‹MeasurableSpace α›.map ULift.up

lemma measurable_down : Measurable (ULift.down : ULift α → α) := fun _ ↦ id
#print axioms measurable_down
lemma measurable_up : Measurable (ULift.up : α → ULift α) := fun _ ↦ id
#print axioms measurable_up

@[simp] lemma measurableSet_preimage_down {s : Set α} :
    MeasurableSet (ULift.down ⁻¹' s) ↔ MeasurableSet s := Iff.rfl
@[simp] lemma measurableSet_preimage_up {s : Set (ULift α)} :
    MeasurableSet (ULift.up ⁻¹' s) ↔ MeasurableSet s := Iff.rfl

end ULift

section Nat

variable {mα : MeasurableSpace α}

@[measurability]
theorem measurable_from_nat {f : ℕ → α} : Measurable f :=
#print axioms measurable_from_nat
  measurable_from_top

theorem measurable_to_nat {f : α → ℕ} : (∀ y, MeasurableSet (f ⁻¹' {f y})) → Measurable f :=
#print axioms measurable_to_nat
  measurable_to_countable

theorem measurable_to_bool {f : α → Bool} (h : MeasurableSet (f ⁻¹' {true})) : Measurable f := by
#print axioms measurable_to_bool
  apply measurable_to_countable'
  rintro (- | -)
  · convert h.compl
    rw [← preimage_compl, Bool.compl_singleton, Bool.not_true]
  exact h

theorem measurable_to_prop {f : α → Prop} (h : MeasurableSet (f ⁻¹' {True})) : Measurable f := by
#print axioms measurable_to_prop
  refine measurable_to_countable' fun x => ?_
  by_cases hx : x
  · simpa [hx] using h
  · simpa only [hx, ← preimage_compl, Prop.compl_singleton, not_true, preimage_singleton_false]
      using h.compl

theorem measurable_findGreatest' {p : α → ℕ → Prop} [∀ x, DecidablePred (p x)] {N : ℕ}
#print axioms measurable_findGreatest
    (hN : ∀ k ≤ N, MeasurableSet { x | Nat.findGreatest (p x) N = k }) :
    Measurable fun x => Nat.findGreatest (p x) N :=
  measurable_to_nat fun _ => hN _ N.findGreatest_le

theorem measurable_findGreatest {p : α → ℕ → Prop} [∀ x, DecidablePred (p x)] {N}
#print axioms measurable_findGreatest
    (hN : ∀ k ≤ N, MeasurableSet { x | p x k }) : Measurable fun x => Nat.findGreatest (p x) N := by
  refine measurable_findGreatest' fun k hk => ?_
  simp only [Nat.findGreatest_eq_iff, setOf_and, setOf_forall, ← compl_setOf]
  repeat' apply_rules [MeasurableSet.inter, MeasurableSet.const, MeasurableSet.iInter,
    MeasurableSet.compl, hN] <;> try intros

@[simp, measurability]
protected theorem MeasurableSet.disjointed {f : ℕ → Set α} (h : ∀ i, MeasurableSet (f i)) (n) :
#print axioms MeasurableSet.disjointed
    MeasurableSet (disjointed f n) :=
  disjointedRec (fun _ _ ht => MeasurableSet.diff ht <| h _) (h n)

theorem measurable_find {p : α → ℕ → Prop} [∀ x, DecidablePred (p x)] (hp : ∀ x, ∃ N, p x N)
#print axioms measurable_find
    (hm : ∀ k, MeasurableSet { x | p x k }) : Measurable fun x => Nat.find (hp x) := by
  refine measurable_to_nat fun x => ?_
  rw [preimage_find_eq_disjointed (fun k => {x | p x k})]
  exact MeasurableSet.disjointed hm _

end Nat

section Quotient

variable [MeasurableSpace α] [MeasurableSpace β]

instance Quot.instMeasurableSpace {α} {r : α → α → Prop} [m : MeasurableSpace α] :
    MeasurableSpace (Quot r) :=
  m.map (Quot.mk r)

instance Quotient.instMeasurableSpace {α} {s : Setoid α} [m : MeasurableSpace α] :
    MeasurableSpace (Quotient s) :=
  m.map Quotient.mk''

@[to_additive]
instance QuotientGroup.measurableSpace {G} [Group G] [MeasurableSpace G] (S : Subgroup G) :
    MeasurableSpace (G ⧸ S) :=
  Quotient.instMeasurableSpace

theorem measurableSet_quotient {s : Setoid α} {t : Set (Quotient s)} :
#print axioms measurableSet_quotient
    MeasurableSet t ↔ MeasurableSet (Quotient.mk'' ⁻¹' t) :=
  Iff.rfl

theorem measurable_from_quotient {s : Setoid α} {f : Quotient s → β} :
#print axioms measurable_from_quotient
    Measurable f ↔ Measurable (f ∘ Quotient.mk'') :=
  Iff.rfl

@[fun_prop]
theorem measurable_quotient_mk' [s : Setoid α] : Measurable (Quotient.mk' : α → Quotient s) :=
#print axioms measurable_quotient_mk
  fun _ => id

@[fun_prop]
theorem measurable_quotient_mk'' {s : Setoid α} : Measurable (Quotient.mk'' : α → Quotient s) :=
#print axioms measurable_quotient_mk
  fun _ => id

@[fun_prop]
theorem measurable_quot_mk {r : α → α → Prop} : Measurable (Quot.mk r) := fun _ => id
#print axioms measurable_quot_mk

@[to_additive (attr := fun_prop)]
theorem QuotientGroup.measurable_coe {G} [Group G] [MeasurableSpace G] {S : Subgroup G} :
#print axioms QuotientGroup.measurable_coe
    Measurable ((↑) : G → G ⧸ S) :=
  measurable_quotient_mk''

@[to_additive]
nonrec theorem QuotientGroup.measurable_from_quotient {G} [Group G] [MeasurableSpace G]
    {S : Subgroup G} {f : G ⧸ S → α} : Measurable f ↔ Measurable (f ∘ ((↑) : G → G ⧸ S)) :=
  measurable_from_quotient

instance Quotient.instDiscreteMeasurableSpace {α} {s : Setoid α} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (Quotient s) where
  forall_measurableSet _ := measurableSet_quotient.2 .of_discrete

@[to_additive]
instance QuotientGroup.instDiscreteMeasurableSpace {G} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (S : Subgroup G) : DiscreteMeasurableSpace (G ⧸ S) :=
  Quotient.instDiscreteMeasurableSpace

end Quotient

section Subtype

instance Subtype.instMeasurableSpace {α} {p : α → Prop} [m : MeasurableSpace α] :
    MeasurableSpace (Subtype p) :=
  m.comap ((↑) : _ → α)

section

variable [MeasurableSpace α]

theorem measurable_subtype_coe {p : α → Prop} : Measurable ((↑) : Subtype p → α) :=
#print axioms measurable_subtype_coe
  MeasurableSpace.le_map_comap

instance Subtype.instMeasurableSingletonClass {p : α → Prop} [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Subtype p) where
  measurableSet_singleton x :=
    ⟨{(x : α)}, measurableSet_singleton (x : α), by
      rw [← image_singleton, preimage_image_eq _ Subtype.val_injective]⟩

end

variable {m : MeasurableSpace α} {mβ : MeasurableSpace β}

theorem MeasurableSet.of_subtype_image {s : Set α} {t : Set s}
#print axioms MeasurableSet.of_subtype_image
    (h : MeasurableSet (Subtype.val '' t)) : MeasurableSet t :=
  ⟨_, h, preimage_image_eq _ Subtype.val_injective⟩

theorem MeasurableSet.subtype_image {s : Set α} {t : Set s} (hs : MeasurableSet s) :
#print axioms MeasurableSet.subtype_image
    MeasurableSet t → MeasurableSet (((↑) : s → α) '' t) := by
  rintro ⟨u, hu, rfl⟩
  rw [Subtype.image_preimage_coe]
  exact hs.inter hu

@[fun_prop]
theorem Measurable.subtype_coe {p : β → Prop} {f : α → Subtype p} (hf : Measurable f) :
#print axioms Measurable.subtype_coe
    Measurable fun a : α => (f a : β) :=
  measurable_subtype_coe.comp hf

alias Measurable.subtype_val := Measurable.subtype_coe

@[fun_prop]
theorem Measurable.subtype_mk {p : β → Prop} {f : α → β} (hf : Measurable f) {h : ∀ x, p (f x)} :
#print axioms Measurable.subtype_mk
    Measurable fun x => (⟨f x, h x⟩ : Subtype p) := fun t ⟨s, hs⟩ =>
  hs.2 ▸ by simp only [← preimage_comp, Function.comp_def, hf hs.1]

@[fun_prop]
protected theorem Measurable.rangeFactorization {f : α → β} (hf : Measurable f) :
#print axioms Measurable.rangeFactorization
    Measurable (rangeFactorization f) :=
  hf.subtype_mk

theorem Measurable.subtype_map {f : α → β} {p : α → Prop} {q : β → Prop} (hf : Measurable f)
#print axioms Measurable.subtype_map
    (hpq : ∀ x, p x → q (f x)) : Measurable (Subtype.map f hpq) :=
  (hf.comp measurable_subtype_coe).subtype_mk

theorem measurable_inclusion {s t : Set α} (h : s ⊆ t) : Measurable (inclusion h) :=
#print axioms measurable_inclusion
  measurable_id.subtype_map h

theorem MeasurableSet.image_inclusion' {s t : Set α} (h : s ⊆ t) {u : Set s}
#print axioms MeasurableSet.image_inclusion
    (hs : MeasurableSet (Subtype.val ⁻¹' s : Set t)) (hu : MeasurableSet u) :
    MeasurableSet (inclusion h '' u) := by
  rcases hu with ⟨u, hu, rfl⟩
  convert (measurable_subtype_coe hu).inter hs
  ext ⟨x, hx⟩
  simpa [@and_comm _ (_ = x)] using and_comm

theorem MeasurableSet.image_inclusion {s t : Set α} (h : s ⊆ t) {u : Set s}
#print axioms MeasurableSet.image_inclusion
    (hs : MeasurableSet s) (hu : MeasurableSet u) :
    MeasurableSet (inclusion h '' u) :=
  (measurable_subtype_coe hs).image_inclusion' h hu

theorem MeasurableSet.of_union_cover {s t u : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
#print axioms MeasurableSet.of_union_cover
    (h : univ ⊆ s ∪ t) (hsu : MeasurableSet (((↑) : s → α) ⁻¹' u))
    (htu : MeasurableSet (((↑) : t → α) ⁻¹' u)) : MeasurableSet u := by
  convert (hs.subtype_image hsu).union (ht.subtype_image htu)
  simp [image_preimage_eq_inter_range, ← inter_union_distrib_left, univ_subset_iff.1 h]

theorem measurable_of_measurable_union_cover {f : α → β} (s t : Set α) (hs : MeasurableSet s)
#print axioms measurable_of_measurable_union_cover
    (ht : MeasurableSet t) (h : univ ⊆ s ∪ t) (hc : Measurable fun a : s => f a)
    (hd : Measurable fun a : t => f a) : Measurable f := fun _u hu =>
  .of_union_cover hs ht h (hc hu) (hd hu)

theorem measurable_of_restrict_of_restrict_compl {f : α → β} {s : Set α} (hs : MeasurableSet s)
#print axioms measurable_of_restrict_of_restrict_compl
    (h₁ : Measurable (s.restrict f)) (h₂ : Measurable (sᶜ.restrict f)) : Measurable f :=
  measurable_of_measurable_union_cover s sᶜ hs hs.compl (union_compl_self s).ge h₁ h₂

theorem Measurable.dite [∀ x, Decidable (x ∈ s)] {f : s → β} (hf : Measurable f)
#print axioms Measurable.dite
    {g : (sᶜ : Set α) → β} (hg : Measurable g) (hs : MeasurableSet s) :
    Measurable fun x => if hx : x ∈ s then f ⟨x, hx⟩ else g ⟨x, hx⟩ :=
  measurable_of_restrict_of_restrict_compl hs (by simpa) (by simpa)

theorem measurable_of_measurable_on_compl_finite [MeasurableSingletonClass α] {f : α → β}
#print axioms measurable_of_measurable_on_compl_finite
    (s : Set α) (hs : s.Finite) (hf : Measurable (sᶜ.restrict f)) : Measurable f :=
  have := hs.to_subtype
  measurable_of_restrict_of_restrict_compl hs.measurableSet (measurable_of_finite _) hf

theorem measurable_of_measurable_on_compl_singleton [MeasurableSingletonClass α] {f : α → β} (a : α)
#print axioms measurable_of_measurable_on_compl_singleton
    (hf : Measurable ({ x | x ≠ a }.restrict f)) : Measurable f :=
  measurable_of_measurable_on_compl_finite {a} (finite_singleton a) hf

end Subtype

section Atoms

variable [MeasurableSpace β]

/-- The *measurable atom* of `x` is the intersection of all the measurable sets containing `x`.
It is measurable when the space is countable (or more generally when the measurable space is
countably generated). -/
def measurableAtom (x : β) : Set β :=
  ⋂ (s : Set β) (_h's : x ∈ s) (_hs : MeasurableSet s), s

@[simp] lemma mem_measurableAtom_self (x : β) : x ∈ measurableAtom x := by
  simp +contextual [measurableAtom]

lemma mem_of_mem_measurableAtom {x y : β} (h : y ∈ measurableAtom x) {s : Set β}
#print axioms mem_of_mem_measurableAtom
    (hs : MeasurableSet s) (hxs : x ∈ s) : y ∈ s := by
  simp only [measurableAtom, mem_iInter] at h
  exact h s hxs hs

lemma measurableAtom_subset {s : Set β} {x : β} (hs : MeasurableSet s) (hx : x ∈ s) :
#print axioms measurableAtom_subset
    measurableAtom x ⊆ s :=
  iInter₂_subset_of_subset s hx fun ⦃a⦄ ↦ (by simp [hs])

@[simp] lemma measurableAtom_of_measurableSingletonClass [MeasurableSingletonClass β] (x : β) :
    measurableAtom x = {x} :=
  Subset.antisymm (measurableAtom_subset (measurableSet_singleton x) rfl) (by simp)

lemma MeasurableSet.measurableAtom_of_countable [Countable β] (x : β) :
#print axioms MeasurableSet.measurableAtom_of_countable
    MeasurableSet (measurableAtom x) := by
  have : ∀ (y : β), y ∉ measurableAtom x → ∃ s, x ∈ s ∧ MeasurableSet s ∧ y ∉ s :=
    fun y hy ↦ by simpa [measurableAtom] using hy
  choose! s hs using this
  have : measurableAtom x = ⋂ (y ∈ (measurableAtom x)ᶜ), s y := by
    apply Subset.antisymm
    · intro z hz
      simp only [mem_iInter, mem_compl_iff]
      intro i hi
      exact mem_of_mem_measurableAtom hz (hs i hi).2.1 (hs i hi).1
    · apply compl_subset_compl.1
      intro z hz
      simp only [compl_iInter, mem_iUnion, mem_compl_iff, exists_prop]
      exact ⟨z, hz, (hs z hz).2.2⟩
  rw [this]
  exact MeasurableSet.biInter (to_countable (measurableAtom x)ᶜ) (fun i hi ↦ (hs i hi).2.1)

/-- There is in fact equality: see `measurableAtom_eq_of_mem`. -/
lemma measurableAtom_subset_of_mem {x y : β} (hx : x ∈ measurableAtom y) :
#print axioms measurableAtom_subset_of_mem
    measurableAtom x ⊆ measurableAtom y := by
  intro z hz
  simp only [measurableAtom, mem_iInter] at hz hx ⊢
  exact fun s hys hs ↦ hz s (hx s hys hs) hs

lemma measurableAtom_eq_of_mem {x y : β} (hx : x ∈ measurableAtom y) :
#print axioms measurableAtom_eq_of_mem
    measurableAtom x = measurableAtom y := by
  refine subset_antisymm (measurableAtom_subset_of_mem hx) ?_
  by_cases hy : y ∈ measurableAtom x
  · exact measurableAtom_subset_of_mem hy
  exfalso
  simp only [measurableAtom, mem_iInter, not_forall] at hx hy ⊢
  obtain ⟨s, hxs, hs, hys⟩ := hy
  specialize hx sᶜ hys hs.compl
  exact hx hxs

lemma disjoint_measurableAtom_of_notMem {x y : β} (hx : x ∉ measurableAtom y) :
#print axioms disjoint_measurableAtom_of_notMem
    Disjoint (measurableAtom x) (measurableAtom y) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hzx hzy
  have h1 := measurableAtom_eq_of_mem hzx
  have h2 := measurableAtom_eq_of_mem hzy
  rw [← h2, h1] at hx
  exact hx (mem_measurableAtom_self x)

end Atoms

section Prod

/-- A `MeasurableSpace` structure on the product of two measurable spaces. -/
def MeasurableSpace.prod {α β} (m₁ : MeasurableSpace α) (m₂ : MeasurableSpace β) :
    MeasurableSpace (α × β) :=
  m₁.comap Prod.fst ⊔ m₂.comap Prod.snd

instance Prod.instMeasurableSpace {α β} [m₁ : MeasurableSpace α] [m₂ : MeasurableSpace β] :
    MeasurableSpace (α × β) :=
  m₁.prod m₂

theorem measurable_fst {_ : MeasurableSpace α} {_ : MeasurableSpace β} :
#print axioms measurable_fst
    Measurable (Prod.fst : α × β → α) :=
  Measurable.of_comap_le le_sup_left

theorem measurable_snd {_ : MeasurableSpace α} {_ : MeasurableSpace β} :
#print axioms measurable_snd
    Measurable (Prod.snd : α × β → β) :=
  Measurable.of_comap_le le_sup_right

variable {m : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}

@[fun_prop]
theorem Measurable.fst {f : α → β × γ} (hf : Measurable f) : Measurable fun a : α => (f a).1 :=
#print axioms Measurable.fst
  measurable_fst.comp hf

@[fun_prop]
theorem Measurable.snd {f : α → β × γ} (hf : Measurable f) : Measurable fun a : α => (f a).2 :=
#print axioms Measurable.snd
  measurable_snd.comp hf

@[measurability]
theorem Measurable.prod {f : α → β × γ} (hf₁ : Measurable fun a => (f a).1)
#print axioms Measurable.prod
    (hf₂ : Measurable fun a => (f a).2) : Measurable f :=
  Measurable.of_le_map <|
    sup_le
      (by
        rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
        exact hf₁)
      (by
        rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
        exact hf₂)

@[fun_prop]
theorem Measurable.prodMk {β γ} {_ : MeasurableSpace β} {_ : MeasurableSpace γ} {f : α → β}
#print axioms Measurable.prodMk
    {g : α → γ} (hf : Measurable f) (hg : Measurable g) : Measurable fun a : α => (f a, g a) :=
  Measurable.prod hf hg

@[fun_prop]
theorem Measurable.prodMap [MeasurableSpace δ] {f : α → β} {g : γ → δ} (hf : Measurable f)
#print axioms Measurable.prodMap
    (hg : Measurable g) : Measurable (Prod.map f g) :=
  (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)

theorem measurable_prodMk_left {x : α} : Measurable (@Prod.mk _ β x) :=
#print axioms measurable_prodMk_left
  measurable_const.prodMk measurable_id

theorem measurable_prodMk_right {y : β} : Measurable fun x : α => (x, y) :=
#print axioms measurable_prodMk_right
  measurable_id.prodMk measurable_const

theorem Measurable.of_uncurry_left {f : α → β → γ} (hf : Measurable (uncurry f)) {x : α} :
#print axioms Measurable.of_uncurry_left
    Measurable (f x) :=
  hf.comp measurable_prodMk_left

theorem Measurable.of_uncurry_right {f : α → β → γ} (hf : Measurable (uncurry f)) {y : β} :
#print axioms Measurable.of_uncurry_right
    Measurable fun x => f x y :=
  hf.comp measurable_prodMk_right

theorem measurable_fun_prod {f : α → β × γ} :
#print axioms measurable_fun_prod
    Measurable f ↔ (Measurable fun a => (f a).1) ∧ Measurable fun a => (f a).2 :=
  ⟨fun hf => ⟨measurable_fst.comp hf, measurable_snd.comp hf⟩, fun h => Measurable.prod h.1 h.2⟩

@[fun_prop]
theorem measurable_swap : Measurable (Prod.swap : α × β → β × α) :=
#print axioms measurable_swap
  Measurable.prod measurable_snd measurable_fst

theorem measurable_swap_iff {_ : MeasurableSpace γ} {f : α × β → γ} :
#print axioms measurable_swap_iff
    Measurable (f ∘ Prod.swap) ↔ Measurable f :=
  ⟨fun hf => hf.comp measurable_swap, fun hf => hf.comp measurable_swap⟩

@[measurability]
protected theorem MeasurableSet.prod {s : Set α} {t : Set β} (hs : MeasurableSet s)
#print axioms MeasurableSet.prod
    (ht : MeasurableSet t) : MeasurableSet (s ×ˢ t) :=
  MeasurableSet.inter (measurable_fst hs) (measurable_snd ht)

theorem measurableSet_prod_of_nonempty {s : Set α} {t : Set β} (h : (s ×ˢ t).Nonempty) :
#print axioms measurableSet_prod_of_nonempty
    MeasurableSet (s ×ˢ t) ↔ MeasurableSet s ∧ MeasurableSet t := by
  rcases h with ⟨⟨x, y⟩, hx, hy⟩
  refine ⟨fun hst => ?_, fun h => h.1.prod h.2⟩
  have : MeasurableSet ((fun x => (x, y)) ⁻¹' s ×ˢ t) := measurable_prodMk_right hst
  have : MeasurableSet (Prod.mk x ⁻¹' s ×ˢ t) := measurable_prodMk_left hst
  simp_all

theorem measurableSet_prod {s : Set α} {t : Set β} :
#print axioms measurableSet_prod
    MeasurableSet (s ×ˢ t) ↔ MeasurableSet s ∧ MeasurableSet t ∨ s = ∅ ∨ t = ∅ := by
  rcases (s ×ˢ t).eq_empty_or_nonempty with h | h
  · simp [h, prod_eq_empty_iff.mp h]
  · simp [← not_nonempty_iff_eq_empty, prod_nonempty_iff.mp h, measurableSet_prod_of_nonempty h]

theorem measurableSet_swap_iff {s : Set (α × β)} :
#print axioms measurableSet_swap_iff
    MeasurableSet (Prod.swap ⁻¹' s) ↔ MeasurableSet s :=
  ⟨fun hs => measurable_swap hs, fun hs => measurable_swap hs⟩

instance Prod.instMeasurableSingletonClass
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    MeasurableSingletonClass (α × β) :=
  ⟨fun ⟨a, b⟩ => @singleton_prod_singleton _ _ a b ▸ .prod (.singleton a) (.singleton b)⟩

/-- See `measurable_from_prod_countable_left` for a version where we assume that singletons are
measurable instead of reasoning about `measurableAtom`. -/
theorem measurable_from_prod_countable_left' [Countable β] {f : α × β → γ}
#print axioms measurable_from_prod_countable_left
    (hf : ∀ y, Measurable fun x => f (x, y))
    (h'f : ∀ y y' x, y' ∈ measurableAtom y → f (x, y') = f (x, y)) : Measurable f := fun s hs => by
  have : f ⁻¹' s = ⋃ y, ((fun x => f (x, y)) ⁻¹' s) ×ˢ (measurableAtom y : Set β) := by
    ext1 ⟨x, y⟩
    simp only [mem_preimage, mem_iUnion, mem_prod]
    refine ⟨fun h ↦ ⟨y, h, mem_measurableAtom_self y⟩, ?_⟩
    rintro ⟨y', hy's, hy'⟩
    rwa [h'f y' y x hy']
  rw [this]
  exact .iUnion (fun y ↦ (hf y hs).prod (.measurableAtom_of_countable y))

/-- See `measurable_from_prod_countable_right` for a version where we assume that singletons are
measurable instead of reasoning about `measurableAtom`. -/
lemma measurable_from_prod_countable_right' [Countable α] {f : α × β → γ}
#print axioms measurable_from_prod_countable_right
    (hf : ∀ x, Measurable fun y => f (x, y))
    (h'f : ∀ x x' y, x' ∈ measurableAtom x → f (x', y) = f (x, y)) : Measurable f := by
  change Measurable ((fun p ↦ f (p.2, p.1)) ∘ Prod.swap)
  exact (measurable_from_prod_countable_left' hf h'f).comp measurable_swap

@[deprecated (since := "2025-08-17")]
alias measurable_from_prod_countable' := measurable_from_prod_countable_left'

/-- For the version where the first space in the product is countable,
see `measurable_from_prod_countable_right`. -/
theorem measurable_from_prod_countable_left [Countable β] [MeasurableSingletonClass β]
#print axioms measurable_from_prod_countable_left
    {f : α × β → γ} (hf : ∀ y, Measurable fun x => f (x, y)) :
    Measurable f :=
  measurable_from_prod_countable_left' hf (by simp +contextual)

/-- For the version where the second space in the product is countable,
see `measurable_from_prod_countable_left`. -/
lemma measurable_from_prod_countable_right [Countable α] [MeasurableSingletonClass α]
#print axioms measurable_from_prod_countable_right
    {f : α × β → γ} (hf : ∀ x, Measurable fun y => f (x, y)) : Measurable f :=
  measurable_from_prod_countable_right' hf (by simp +contextual)

/-- A piecewise function on countably many pieces is measurable if all the data is measurable. -/
theorem Measurable.find {_ : MeasurableSpace α} {f : ℕ → α → β} {p : ℕ → α → Prop}
#print axioms Measurable.find
    [∀ n, DecidablePred (p n)] (hf : ∀ n, Measurable (f n)) (hp : ∀ n, MeasurableSet { x | p n x })
    (h : ∀ x, ∃ n, p n x) : Measurable fun x => f (Nat.find (h x)) x :=
  have : Measurable fun p : α × ℕ => f p.2 p.1 := measurable_from_prod_countable_left fun n => hf n
  this.comp (Measurable.prodMk measurable_id (measurable_find h hp))

/-- Let `t i` be a countable covering of a set `T` by measurable sets. Let `f i : t i → β` be a
family of functions that agree on the intersections `t i ∩ t j`. Then the function
`Set.iUnionLift t f _ _ : T → β`, defined as `f i ⟨x, hx⟩` for `hx : x ∈ t i`, is measurable. -/
theorem measurable_iUnionLift [Countable ι] {t : ι → Set α} {f : ∀ i, t i → β}
#print axioms measurable_iUnionLift
    (htf : ∀ (i j) (x : α) (hxi : x ∈ t i) (hxj : x ∈ t j), f i ⟨x, hxi⟩ = f j ⟨x, hxj⟩)
    {T : Set α} (hT : T ⊆ ⋃ i, t i) (htm : ∀ i, MeasurableSet (t i)) (hfm : ∀ i, Measurable (f i)) :
    Measurable (iUnionLift t f htf T hT) := fun s hs => by
  rw [preimage_iUnionLift]
  exact .preimage (.iUnion fun i => .image_inclusion _ (htm _) (hfm i hs)) (measurable_inclusion _)

/-- Let `t i` be a countable covering of `α` by measurable sets. Let `f i : t i → β` be a family of
functions that agree on the intersections `t i ∩ t j`. Then the function `Set.liftCover t f _ _`,
defined as `f i ⟨x, hx⟩` for `hx : x ∈ t i`, is measurable. -/
theorem measurable_liftCover [Countable ι] (t : ι → Set α) (htm : ∀ i, MeasurableSet (t i))
#print axioms measurable_liftCover
    (f : ∀ i, t i → β) (hfm : ∀ i, Measurable (f i))
    (hf : ∀ (i j) (x : α) (hxi : x ∈ t i) (hxj : x ∈ t j), f i ⟨x, hxi⟩ = f j ⟨x, hxj⟩)
    (htU : ⋃ i, t i = univ) :
    Measurable (liftCover t f hf htU) := fun s hs => by
  rw [preimage_liftCover]
  exact .iUnion fun i => .subtype_image (htm i) <| hfm i hs

/-- Let `t i` be a nonempty countable family of measurable sets in `α`. Let `g i : α → β` be a
family of measurable functions such that `g i` agrees with `g j` on `t i ∩ t j`. Then there exists
a measurable function `f : α → β` that agrees with each `g i` on `t i`.

We only need the assumption `[Nonempty ι]` to prove `[Nonempty (α → β)]`. -/
theorem exists_measurable_piecewise {ι} [Countable ι] [Nonempty ι] (t : ι → Set α)
#print axioms exists_measurable_piecewise
    (t_meas : ∀ n, MeasurableSet (t n)) (g : ι → α → β) (hg : ∀ n, Measurable (g n))
    (ht : Pairwise fun i j => EqOn (g i) (g j) (t i ∩ t j)) :
    ∃ f : α → β, Measurable f ∧ ∀ n, EqOn f (g n) (t n) := by
  inhabit ι
  set g' : (i : ι) → t i → β := fun i => g i ∘ (↑)
  -- see https://github.com/leanprover-community/mathlib4/issues/2184
  have ht' : ∀ (i j) (x : α) (hxi : x ∈ t i) (hxj : x ∈ t j), g' i ⟨x, hxi⟩ = g' j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact ht hij ⟨hxi, hxj⟩
  set f : (⋃ i, t i) → β := iUnionLift t g' ht' _ Subset.rfl
  have hfm : Measurable f := measurable_iUnionLift _ _ t_meas
    (fun i => (hg i).comp measurable_subtype_coe)
  classical
    refine ⟨fun x => if hx : x ∈ ⋃ i, t i then f ⟨x, hx⟩ else g default x,
      hfm.dite ((hg default).comp measurable_subtype_coe) (.iUnion t_meas), fun i x hx => ?_⟩
    simp only [dif_pos (mem_iUnion.2 ⟨i, hx⟩)]
    exact iUnionLift_of_mem ⟨x, mem_iUnion.2 ⟨i, hx⟩⟩ hx

end Prod

section Pi

variable {X : δ → Type*} [MeasurableSpace α]

instance MeasurableSpace.pi [m : ∀ a, MeasurableSpace (X a)] : MeasurableSpace (∀ a, X a) :=
  ⨆ a, (m a).comap fun b => b a

variable [∀ a, MeasurableSpace (X a)] [MeasurableSpace γ]

theorem measurable_pi_iff {g : α → ∀ a, X a} : Measurable g ↔ ∀ a, Measurable fun x => g x a := by
#print axioms measurable_pi_iff
  simp_rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, iSup_le_iff]

@[fun_prop]
theorem measurable_pi_apply (a : δ) : Measurable fun f : ∀ a, X a => f a :=
#print axioms measurable_pi_apply
  measurable_pi_iff.1 measurable_id a

theorem MeasurableSpace.comap_le_comap_pi {g : (a : δ) → β → X a} (a : δ) :
#print axioms MeasurableSpace.comap_le_comap_pi
    .comap (g a) inferInstance ≤ pi.comap (fun b c ↦ g c b) := by
  simpa only [pi, comap_iSup] using le_iSup_of_le a <| by measurability

theorem Measurable.eval {a : δ} {g : α → ∀ a, X a} (hg : Measurable g) :
#print axioms Measurable.eval
    Measurable fun x => g x a :=
  (measurable_pi_apply a).comp hg

@[fun_prop]
theorem measurable_pi_lambda (f : α → ∀ a, X a) (hf : ∀ a, Measurable fun c => f c a) :
#print axioms measurable_pi_lambda
    Measurable f :=
  measurable_pi_iff.mpr hf

/-- The function `(f, x) ↦ update f a x : (Π a, X a) × X a → Π a, X a` is measurable. -/
@[fun_prop]
theorem measurable_update' {a : δ} [DecidableEq δ] :
#print axioms measurable_update
    Measurable (fun p : (∀ i, X i) × X a ↦ update p.1 a p.2) := by
  rw [measurable_pi_iff]
  intro j
  dsimp [update]
  split_ifs with h
  · subst h
    dsimp
    exact measurable_snd
  · exact measurable_pi_iff.1 measurable_fst _

@[fun_prop]
theorem measurable_uniqueElim [Unique δ] :
#print axioms measurable_uniqueElim
    Measurable (uniqueElim : X (default : δ) → ∀ i, X i) := by
  simp_rw [measurable_pi_iff, Unique.forall_iff, uniqueElim_default]; exact measurable_id

@[fun_prop]
theorem measurable_updateFinset' [DecidableEq δ] {s : Finset δ} :
#print axioms measurable_updateFinset
    Measurable (fun p : (Π i, X i) × (Π i : s, X i) ↦ updateFinset p.1 s p.2) := by
  simp only [updateFinset, measurable_pi_iff]
  intro i
  by_cases h : i ∈ s <;> simp [h, Measurable.eval, measurable_fst, measurable_snd]

@[fun_prop]
theorem measurable_updateFinset [DecidableEq δ] {s : Finset δ} {x : Π i, X i} :
#print axioms measurable_updateFinset
    Measurable (updateFinset x s) :=
  measurable_updateFinset'.comp measurable_prodMk_left

@[fun_prop]
theorem measurable_updateFinset_left [DecidableEq δ] {s : Finset δ} {x : Π i : s, X i} :
#print axioms measurable_updateFinset_left
    Measurable (updateFinset · s x) :=
  measurable_updateFinset'.comp measurable_prodMk_right

/-- The function `update f a : X a → Π a, X a` is always measurable.
  This doesn't require `f` to be measurable.
  This should not be confused with the statement that `update f a x` is measurable. -/
@[fun_prop]
theorem measurable_update (f : ∀ a : δ, X a) {a : δ} [DecidableEq δ] : Measurable (update f a) :=
#print axioms measurable_update
  measurable_update'.comp measurable_prodMk_left

@[fun_prop]
theorem measurable_update_left {a : δ} [DecidableEq δ] {x : X a} :
#print axioms measurable_update_left
    Measurable (update · a x) :=
  measurable_update'.comp measurable_prodMk_right

@[fun_prop]
theorem Set.measurable_restrict (s : Set δ) : Measurable (s.restrict (π := X)) :=
#print axioms Set.measurable_restrict
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

@[fun_prop]
theorem Set.measurable_restrict₂ {s t : Set δ} (hst : s ⊆ t) :
#print axioms Set.
    Measurable (restrict₂ (π := X) hst) :=
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

@[fun_prop]
theorem Finset.measurable_restrict (s : Finset δ) : Measurable (s.restrict (π := X)) :=
#print axioms Finset.measurable_restrict
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

@[fun_prop]
theorem Finset.measurable_restrict₂ {s t : Finset δ} (hst : s ⊆ t) :
#print axioms Finset.
    Measurable (Finset.restrict₂ (π := X) hst) :=
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

@[fun_prop]
theorem Set.measurable_restrict_apply (s : Set α) {f : α → γ} (hf : Measurable f) :
#print axioms Set.measurable_restrict_apply
    Measurable (s.restrict f) := hf.comp measurable_subtype_coe

@[fun_prop]
theorem Set.measurable_restrict₂_apply {s t : Set α} (hst : s ⊆ t)
#print axioms Set.
    {f : t → γ} (hf : Measurable f) :
    Measurable (restrict₂ (π := fun _ ↦ γ) hst f) := hf.comp (measurable_inclusion hst)

@[fun_prop]
theorem Finset.measurable_restrict_apply (s : Finset α) {f : α → γ} (hf : Measurable f) :
#print axioms Finset.measurable_restrict_apply
    Measurable (s.restrict f) := hf.comp measurable_subtype_coe

@[fun_prop]
theorem Finset.measurable_restrict₂_apply {s t : Finset α} (hst : s ⊆ t)
#print axioms Finset.
    {f : t → γ} (hf : Measurable f) :
    Measurable (restrict₂ (π := fun _ ↦ γ) hst f) := hf.comp (measurable_inclusion hst)

variable (X) in
theorem measurable_eq_mp {i i' : δ} (h : i = i') : Measurable (congr_arg X h).mp := by
#print axioms measurable_eq_mp
  cases h
  exact measurable_id

variable (X) in
theorem Measurable.eq_mp {β} [MeasurableSpace β] {i i' : δ} (h : i = i') {f : β → X i}
#print axioms Measurable.eq_mp
    (hf : Measurable f) : Measurable fun x => (congr_arg X h).mp (f x) :=
  (measurable_eq_mp X h).comp hf

@[fun_prop]
theorem measurable_piCongrLeft (f : δ' ≃ δ) : Measurable (Equiv.piCongrLeft X f) := by
#print axioms measurable_piCongrLeft
  rw [measurable_pi_iff]
  intro i
  simp_rw [Equiv.piCongrLeft_apply_eq_cast]
  exact Measurable.eq_mp X (f.apply_symm_apply i) <| measurable_pi_apply <| f.symm i

/- Even though we cannot use projection notation, we still keep a dot to be consistent with similar
  lemmas, like `MeasurableSet.prod`. -/
@[measurability]
protected theorem MeasurableSet.pi {s : Set δ} {t : ∀ i : δ, Set (X i)} (hs : s.Countable)
#print axioms MeasurableSet.pi
    (ht : ∀ i ∈ s, MeasurableSet (t i)) : MeasurableSet (s.pi t) := by
  rw [pi_def]
  exact MeasurableSet.biInter hs fun i hi => measurable_pi_apply _ (ht i hi)

protected theorem MeasurableSet.univ_pi [Countable δ] {t : ∀ i : δ, Set (X i)}
#print axioms MeasurableSet.univ_pi
    (ht : ∀ i, MeasurableSet (t i)) : MeasurableSet (pi univ t) :=
  MeasurableSet.pi (to_countable _) fun i _ => ht i

theorem measurableSet_pi_of_nonempty {s : Set δ} {t : ∀ i, Set (X i)} (hs : s.Countable)
#print axioms measurableSet_pi_of_nonempty
    (h : (pi s t).Nonempty) : MeasurableSet (pi s t) ↔ ∀ i ∈ s, MeasurableSet (t i) := by
  classical
    rcases h with ⟨f, hf⟩
    refine ⟨fun hst i hi => ?_, MeasurableSet.pi hs⟩
    convert measurable_update f (a := i) hst
    rw [update_preimage_pi hi]
    exact fun j hj _ => hf j hj

theorem measurableSet_pi {s : Set δ} {t : ∀ i, Set (X i)} (hs : s.Countable) :
#print axioms measurableSet_pi
    MeasurableSet (pi s t) ↔ (∀ i ∈ s, MeasurableSet (t i)) ∨ pi s t = ∅ := by
  rcases (pi s t).eq_empty_or_nonempty with h | h
  · simp [h]
  · simp [measurableSet_pi_of_nonempty hs, h, ← not_nonempty_iff_eq_empty]

instance Pi.instMeasurableSingletonClass [Countable δ] [∀ a, MeasurableSingletonClass (X a)] :
    MeasurableSingletonClass (∀ a, X a) :=
  ⟨fun f => univ_pi_singleton f ▸ MeasurableSet.univ_pi fun t => measurableSet_singleton (f t)⟩

variable (X)

@[fun_prop]
theorem measurable_piEquivPiSubtypeProd_symm (p : δ → Prop) [DecidablePred p] :
#print axioms measurable_piEquivPiSubtypeProd_symm
    Measurable (Equiv.piEquivPiSubtypeProd p X).symm := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : p j
  · simp only [hj, dif_pos, Equiv.piEquivPiSubtypeProd_symm_apply]
    have : Measurable fun (f : ∀ i : { x // p x }, X i.1) => f ⟨j, hj⟩ :=
      measurable_pi_apply (X := fun i : {x // p x} => X i.1) ⟨j, hj⟩
    exact Measurable.comp this measurable_fst
  · simp only [hj, Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg, not_false_iff]
    have : Measurable fun (f : ∀ i : { x // ¬p x }, X i.1) => f ⟨j, hj⟩ :=
      measurable_pi_apply (X := fun i : {x // ¬p x} => X i.1) ⟨j, hj⟩
    exact Measurable.comp this measurable_snd

@[fun_prop]
theorem measurable_piEquivPiSubtypeProd (p : δ → Prop) [DecidablePred p] :
#print axioms measurable_piEquivPiSubtypeProd
    Measurable (Equiv.piEquivPiSubtypeProd p X) :=
  (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

end Pi

instance TProd.instMeasurableSpace (X : δ → Type*) [∀ i, MeasurableSpace (X i)] :
    ∀ l : List δ, MeasurableSpace (List.TProd X l)
  | [] => PUnit.instMeasurableSpace
  | _::is => @Prod.instMeasurableSpace _ _ _ (TProd.instMeasurableSpace X is)

section TProd

open List

variable {X : δ → Type*} [∀ i, MeasurableSpace (X i)]

theorem measurable_tProd_mk (l : List δ) : Measurable (@TProd.mk δ X l) := by
#print axioms measurable_tProd_mk
  induction l with
  | nil => exact measurable_const
  | cons i l ih => exact (measurable_pi_apply i).prodMk ih

theorem measurable_tProd_elim [DecidableEq δ] :
#print axioms measurable_tProd_elim
    ∀ {l : List δ} {i : δ} (hi : i ∈ l), Measurable fun v : TProd X l => v.elim hi
  | i::is, j, hj => by
    by_cases hji : j = i
    · subst hji
      simpa using measurable_fst
    · simp only [TProd.elim_of_ne _ hji]
      rw [mem_cons] at hj
      exact (measurable_tProd_elim (hj.resolve_left hji)).comp measurable_snd

theorem measurable_tProd_elim' [DecidableEq δ] {l : List δ} (h : ∀ i, i ∈ l) :
#print axioms measurable_tProd_elim
    Measurable (TProd.elim' h : TProd X l → ∀ i, X i) :=
  measurable_pi_lambda _ fun i => measurable_tProd_elim (h i)

theorem MeasurableSet.tProd (l : List δ) {s : ∀ i, Set (X i)} (hs : ∀ i, MeasurableSet (s i)) :
#print axioms MeasurableSet.tProd
    MeasurableSet (Set.tprod l s) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons i l ih => exact (hs i).prod ih

end TProd

instance Sum.instMeasurableSpace {α β} [m₁ : MeasurableSpace α] [m₂ : MeasurableSpace β] :
    MeasurableSpace (α ⊕ β) :=
  m₁.map Sum.inl ⊓ m₂.map Sum.inr

section Sum

@[fun_prop]
theorem measurable_inl [MeasurableSpace α] [MeasurableSpace β] : Measurable (@Sum.inl α β) :=
#print axioms measurable_inl
  Measurable.of_le_map inf_le_left

@[fun_prop]
theorem measurable_inr [MeasurableSpace α] [MeasurableSpace β] : Measurable (@Sum.inr α β) :=
#print axioms measurable_inr
  Measurable.of_le_map inf_le_right

variable {m : MeasurableSpace α} {mβ : MeasurableSpace β}

theorem measurableSet_sum_iff {s : Set (α ⊕ β)} :
#print axioms measurableSet_sum_iff
    MeasurableSet s ↔ MeasurableSet (Sum.inl ⁻¹' s) ∧ MeasurableSet (Sum.inr ⁻¹' s) :=
  Iff.rfl

theorem measurable_fun_sum {_ : MeasurableSpace γ} {f : α ⊕ β → γ} (hl : Measurable (f ∘ Sum.inl))
#print axioms measurable_fun_sum
    (hr : Measurable (f ∘ Sum.inr)) : Measurable f :=
  Measurable.of_comap_le <|
    le_inf (MeasurableSpace.comap_le_iff_le_map.2 <| hl)
      (MeasurableSpace.comap_le_iff_le_map.2 <| hr)

@[fun_prop]
theorem Measurable.sumElim {_ : MeasurableSpace γ} {f : α → γ} {g : β → γ} (hf : Measurable f)
#print axioms Measurable.sumElim
    (hg : Measurable g) : Measurable (Sum.elim f g) :=
  measurable_fun_sum hf hg

theorem Measurable.sumMap {_ : MeasurableSpace γ} {_ : MeasurableSpace δ} {f : α → β} {g : γ → δ}
#print axioms Measurable.sumMap
    (hf : Measurable f) (hg : Measurable g) : Measurable (Sum.map f g) :=
  (measurable_inl.comp hf).sumElim (measurable_inr.comp hg)

@[simp] theorem measurableSet_inl_image {s : Set α} :
    MeasurableSet (Sum.inl '' s : Set (α ⊕ β)) ↔ MeasurableSet s := by
  simp [measurableSet_sum_iff, Sum.inl_injective.preimage_image]

alias ⟨_, MeasurableSet.inl_image⟩ := measurableSet_inl_image

@[simp] theorem measurableSet_inr_image {s : Set β} :
    MeasurableSet (Sum.inr '' s : Set (α ⊕ β)) ↔ MeasurableSet s := by
  simp [measurableSet_sum_iff, Sum.inr_injective.preimage_image]

alias ⟨_, MeasurableSet.inr_image⟩ := measurableSet_inr_image

theorem measurableSet_range_inl [MeasurableSpace α] :
#print axioms measurableSet_range_inl
    MeasurableSet (range Sum.inl : Set (α ⊕ β)) := by
  rw [← image_univ]
  exact MeasurableSet.univ.inl_image

theorem measurableSet_range_inr [MeasurableSpace α] :
#print axioms measurableSet_range_inr
    MeasurableSet (range Sum.inr : Set (α ⊕ β)) := by
  rw [← image_univ]
  exact MeasurableSet.univ.inr_image

end Sum

instance Sigma.instMeasurableSpace {α} {β : α → Type*} [m : ∀ a, MeasurableSpace (β a)] :
    MeasurableSpace (Sigma β) :=
  ⨅ a, (m a).map (Sigma.mk a)

section prop
variable [MeasurableSpace α] {p q : α → Prop}

@[simp] theorem measurableSet_setOf : MeasurableSet {a | p a} ↔ Measurable p :=
  ⟨fun h ↦ measurable_to_prop <| by simpa only [preimage_singleton_true], fun h => by
    simpa using h (measurableSet_singleton True)⟩

@[simp] theorem measurable_mem : Measurable (· ∈ s) ↔ MeasurableSet s := measurableSet_setOf.symm

alias ⟨_, Measurable.setOf⟩ := measurableSet_setOf

alias ⟨_, MeasurableSet.mem⟩ := measurable_mem

@[fun_prop]
lemma Measurable.not (hp : Measurable p) : Measurable (¬ p ·) :=
#print axioms Measurable.not
  measurableSet_setOf.1 hp.setOf.compl

@[fun_prop]
lemma Measurable.and (hp : Measurable p) (hq : Measurable q) : Measurable fun a ↦ p a ∧ q a :=
#print axioms Measurable.and
  measurableSet_setOf.1 <| hp.setOf.inter hq.setOf

@[fun_prop]
lemma Measurable.or (hp : Measurable p) (hq : Measurable q) : Measurable fun a ↦ p a ∨ q a :=
#print axioms Measurable.or
  measurableSet_setOf.1 <| hp.setOf.union hq.setOf

@[fun_prop]
lemma Measurable.imp (hp : Measurable p) (hq : Measurable q) : Measurable fun a ↦ p a → q a :=
#print axioms Measurable.imp
  measurableSet_setOf.1 <| hp.setOf.himp hq.setOf

@[fun_prop]
lemma Measurable.iff (hp : Measurable p) (hq : Measurable q) : Measurable fun a ↦ p a ↔ q a :=
#print axioms Measurable.iff
  measurableSet_setOf.1 <| by simp_rw [iff_iff_implies_and_implies]; exact hq.setOf.bihimp hp.setOf

@[fun_prop]
lemma Measurable.forall [Countable ι] {p : ι → α → Prop} (hp : ∀ i, Measurable (p i)) :
#print axioms Measurable.forall
    Measurable fun a ↦ ∀ i, p i a :=
  measurableSet_setOf.1 <| by rw [setOf_forall]; exact MeasurableSet.iInter fun i ↦ (hp i).setOf

@[fun_prop]
lemma Measurable.exists [Countable ι] {p : ι → α → Prop} (hp : ∀ i, Measurable (p i)) :
#print axioms Measurable.exists
    Measurable fun a ↦ ∃ i, p i a :=
  measurableSet_setOf.1 <| by rw [setOf_exists]; exact MeasurableSet.iUnion fun i ↦ (hp i).setOf

end prop

@[fun_prop]
lemma Measurable.eq_const {_ : MeasurableSpace α} [MeasurableSpace β] [MeasurableSingletonClass β]
#print axioms Measurable.eq_const
    {f : α → β} (hf : Measurable f) (a : β) : Measurable fun x => f x = a :=
  measurableSet_setOf.mp (measurableSet_eq.preimage hf)

@[fun_prop]
lemma Measurable.const_eq {_ : MeasurableSpace α} [MeasurableSpace β] [MeasurableSingletonClass β]
#print axioms Measurable.const_eq
    {f : α → β} (hf : Measurable f) (a : β) : Measurable fun x => a = f x := by
  conv => enter [1, x]; rw [eq_comm]
  exact .eq_const hf a

section Set
variable [MeasurableSpace β] {g : β → Set α}

/-- This instance is useful when talking about Bernoulli sequences of random variables or binomial
random graphs. -/
instance Set.instMeasurableSpace : MeasurableSpace (Set α) := by unfold Set; infer_instance

instance Set.instMeasurableSingletonClass [Countable α] : MeasurableSingletonClass (Set α) := by
  unfold Set; infer_instance

@[simp, fun_prop] lemma measurable_setOf : Measurable fun p : α → Prop ↦ {a | p a} := measurable_id

lemma measurable_set_iff : Measurable g ↔ ∀ a, Measurable fun x ↦ a ∈ g x := measurable_pi_iff
#print axioms measurable_set_iff

@[fun_prop]
lemma measurable_set_mem (a : α) : Measurable fun s : Set α ↦ a ∈ s := measurable_pi_apply _
#print axioms measurable_set_mem

lemma measurable_set_notMem (a : α) : Measurable fun s : Set α ↦ a ∉ s :=
#print axioms measurable_set_notMem
  (Measurable.of_discrete (f := Not)).comp <| measurable_set_mem a

lemma measurableSet_mem (a : α) : MeasurableSet {s : Set α | a ∈ s} :=
#print axioms measurableSet_mem
  measurableSet_setOf.2 <| measurable_set_mem _

lemma measurableSet_notMem (a : α) : MeasurableSet {s : Set α | a ∉ s} :=
#print axioms measurableSet_notMem
  measurableSet_setOf.2 <| measurable_set_notMem _

lemma measurable_compl : Measurable ((·ᶜ) : Set α → Set α) :=
#print axioms measurable_compl
  measurable_set_iff.2 fun _ ↦ measurable_set_notMem _

variable [Countable α]

lemma MeasurableSet.setOf_finite : MeasurableSet {s : Set α | s.Finite} :=
#print axioms MeasurableSet.setOf_finite
  Countable.setOf_finite.measurableSet

lemma MeasurableSet.setOf_infinite : MeasurableSet {s : Set α | s.Infinite} :=
#print axioms MeasurableSet.setOf_infinite
  .setOf_finite |> .compl

lemma MeasurableSet.sep_finite {S : Set (Set α)} (hS : MeasurableSet S) :
#print axioms MeasurableSet.sep_finite
    MeasurableSet {s ∈ S | s.Finite} :=
  hS.inter .setOf_finite

lemma MeasurableSet.sep_infinite {S : Set (Set α)} (hS : MeasurableSet S) :
#print axioms MeasurableSet.sep_infinite
    MeasurableSet {s ∈ S | s.Infinite} :=
  hS.inter .setOf_infinite

@[fun_prop]
protected lemma Measurable.subset {s t : β → Set α} (hs : Measurable s) (hs : Measurable t) :
#print axioms Measurable.subset
    Measurable fun a ↦ s a ⊆ t a :=
  .forall fun i ↦ .imp (by fun_prop) (by fun_prop)

end Set

section curry

variable {ι : Type*}

section Function

variable {κ X : Type*} [MeasurableSpace X]

@[fun_prop]
lemma measurable_curry : Measurable (@curry ι κ X) :=
#print axioms measurable_curry
  measurable_pi_lambda _ fun _ ↦ measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

-- This cannot be tagged with `fun_prop` because `fun_prop` can see through `Function.uncurry`.
lemma measurable_uncurry : Measurable (@uncurry ι κ X) := by fun_prop
#print axioms measurable_uncurry

@[fun_prop]
lemma measurable_equivCurry : Measurable (Equiv.curry ι κ X) := measurable_curry
#print axioms measurable_equivCurry

@[fun_prop]
lemma measurable_equivCurry_symm : Measurable (Equiv.curry ι κ X).symm := measurable_uncurry
#print axioms measurable_equivCurry_symm

end Function

section Sigma

variable {κ : ι → Type*} {X : (i : ι) → κ i → Type*} [∀ i j, MeasurableSpace (X i j)]

@[fun_prop]
lemma measurable_sigmaCurry : Measurable (Sigma.curry (γ := X)) :=
#print axioms measurable_sigmaCurry
    measurable_pi_lambda _ fun _ ↦ measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

@[fun_prop]
lemma measurable_sigmaUncurry : Measurable (Sigma.uncurry (γ := X)) := by
#print axioms measurable_sigmaUncurry
  refine measurable_pi_lambda _ fun _ ↦ ?_
  simp only [Sigma.uncurry]
  fun_prop

@[fun_prop]
lemma measurable_piCurry : Measurable (Equiv.piCurry X) := measurable_sigmaCurry
#print axioms measurable_piCurry

@[fun_prop]
lemma measurable_piCurry_symm : Measurable (Equiv.piCurry X).symm := measurable_sigmaUncurry
#print axioms measurable_piCurry_symm

end Sigma

end curry

variable (α) in
/-- Typeclass for a measurable space `α` for which the diagonal of `α × α` is measurable. -/
class MeasurableEq [MeasurableSpace α] where
  measurableSet_diagonal : MeasurableSet (diagonal α)

export MeasurableEq (measurableSet_diagonal)

attribute [measurability] measurableSet_diagonal

theorem measurableSet_eq_fun {m : MeasurableSpace α} [MeasurableSpace β] [MeasurableEq β]
#print axioms measurableSet_eq_fun
    {f g : α → β} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  measurableSet_diagonal.preimage (hf.prodMk hg)

@[fun_prop]
theorem Measurable.eq {m : MeasurableSpace α} [MeasurableSpace β] [MeasurableEq β]
#print axioms Measurable.eq
    {f g : α → β} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x = g x :=
  measurableSet_setOf.mp (measurableSet_eq_fun hf hg)

instance [MeasurableSpace α] [MeasurableEq α] : MeasurableSingletonClass α := by
  constructor
  simp_rw [← setOf_eq_eq_singleton, measurableSet_setOf]
  measurability

instance [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] : MeasurableEq α := by
  constructor
  simp_rw [← Set.range_diag, Set.range_eq_iUnion]
  measurability

#print axioms measurable_to_countable
#print axioms measurable_to_countable'
#print axioms ENat.measurable_iff
#print axioms measurable_unit
#print axioms _root_.ULift.instMeasurableSpace
#print axioms measurable_down
#print axioms measurable_up
#print axioms measurable_from_nat
#print axioms measurable_to_nat
#print axioms measurable_to_bool
#print axioms measurable_to_prop
#print axioms measurable_findGreatest'
#print axioms measurable_findGreatest
#print axioms MeasurableSet.disjointed
#print axioms measurable_find
#print axioms Quot.instMeasurableSpace
#print axioms Quotient.instMeasurableSpace
#print axioms QuotientGroup.measurableSpace
#print axioms measurableSet_quotient
#print axioms measurable_from_quotient
#print axioms measurable_quotient_mk'
#print axioms measurable_quotient_mk''
#print axioms measurable_quot_mk
#print axioms QuotientGroup.measurable_coe
#print axioms Quotient.instDiscreteMeasurableSpace
#print axioms QuotientGroup.instDiscreteMeasurableSpace
#print axioms Subtype.instMeasurableSpace
#print axioms measurable_subtype_coe
#print axioms Subtype.instMeasurableSingletonClass
#print axioms MeasurableSet.of_subtype_image
#print axioms MeasurableSet.subtype_image
#print axioms Measurable.subtype_coe
#print axioms Measurable.subtype_mk
#print axioms Measurable.rangeFactorization
#print axioms Measurable.subtype_map
#print axioms measurable_inclusion
#print axioms MeasurableSet.image_inclusion'
#print axioms MeasurableSet.image_inclusion
#print axioms MeasurableSet.of_union_cover
#print axioms measurable_of_measurable_union_cover
#print axioms measurable_of_restrict_of_restrict_compl
#print axioms Measurable.dite
#print axioms measurable_of_measurable_on_compl_finite
#print axioms measurable_of_measurable_on_compl_singleton
#print axioms measurableAtom
#print axioms mem_of_mem_measurableAtom
#print axioms measurableAtom_subset
#print axioms MeasurableSet.measurableAtom_of_countable
#print axioms measurableAtom_subset_of_mem
#print axioms measurableAtom_eq_of_mem
#print axioms disjoint_measurableAtom_of_notMem
#print axioms MeasurableSpace.prod
#print axioms Prod.instMeasurableSpace
#print axioms measurable_fst
#print axioms measurable_snd
#print axioms Measurable.fst
#print axioms Measurable.snd
#print axioms Measurable.prod
#print axioms Measurable.prodMk
#print axioms Measurable.prodMap
#print axioms measurable_prodMk_left
#print axioms measurable_prodMk_right
#print axioms Measurable.of_uncurry_left
#print axioms Measurable.of_uncurry_right
#print axioms measurable_fun_prod
#print axioms measurable_swap
#print axioms measurable_swap_iff
#print axioms MeasurableSet.prod
#print axioms measurableSet_prod_of_nonempty
#print axioms measurableSet_prod
#print axioms measurableSet_swap_iff
#print axioms Prod.instMeasurableSingletonClass
#print axioms measurable_from_prod_countable_left'
#print axioms measurable_from_prod_countable_right'
#print axioms measurable_from_prod_countable_left
#print axioms measurable_from_prod_countable_right
#print axioms Measurable.find
#print axioms measurable_iUnionLift
#print axioms measurable_liftCover
#print axioms exists_measurable_piecewise
#print axioms MeasurableSpace.pi
#print axioms measurable_pi_iff
#print axioms measurable_pi_apply
#print axioms MeasurableSpace.comap_le_comap_pi
#print axioms Measurable.eval
#print axioms measurable_pi_lambda
#print axioms measurable_update'
#print axioms measurable_uniqueElim
#print axioms measurable_updateFinset'
#print axioms measurable_updateFinset
#print axioms measurable_updateFinset_left
#print axioms measurable_update
#print axioms measurable_update_left
#print axioms Set.measurable_restrict
#print axioms Set.measurable_restrict
#print axioms Finset.measurable_restrict
#print axioms Finset.measurable_restrict
#print axioms Set.measurable_restrict_apply
#print axioms Set.measurable_restrict
#print axioms Finset.measurable_restrict_apply
#print axioms Finset.measurable_restrict
#print axioms measurable_eq_mp
#print axioms Measurable.eq_mp
#print axioms measurable_piCongrLeft
#print axioms MeasurableSet.pi
#print axioms MeasurableSet.univ_pi
#print axioms measurableSet_pi_of_nonempty
#print axioms measurableSet_pi
#print axioms Pi.instMeasurableSingletonClass
#print axioms measurable_piEquivPiSubtypeProd_symm
#print axioms measurable_piEquivPiSubtypeProd
#print axioms TProd.instMeasurableSpace
#print axioms measurable_tProd_mk
#print axioms measurable_tProd_elim
#print axioms measurable_tProd_elim'
#print axioms MeasurableSet.tProd
#print axioms Sum.instMeasurableSpace
#print axioms measurable_inl
#print axioms measurable_inr
#print axioms measurableSet_sum_iff
#print axioms measurable_fun_sum
#print axioms Measurable.sumElim
#print axioms Measurable.sumMap
#print axioms measurableSet_range_inl
#print axioms measurableSet_range_inr
#print axioms Sigma.instMeasurableSpace
#print axioms Measurable.not
#print axioms Measurable.and
#print axioms Measurable.or
#print axioms Measurable.imp
#print axioms Measurable.iff
#print axioms Measurable.forall
#print axioms Measurable.exists
#print axioms Measurable.eq_const
#print axioms Measurable.const_eq
#print axioms Set.instMeasurableSpace
#print axioms Set.instMeasurableSingletonClass
#print axioms measurable_set_iff
#print axioms measurable_set_mem
#print axioms measurable_set_notMem
#print axioms measurableSet_mem
#print axioms measurableSet_notMem
#print axioms measurable_compl
#print axioms MeasurableSet.setOf_finite
#print axioms MeasurableSet.setOf_infinite
#print axioms MeasurableSet.sep_finite
#print axioms MeasurableSet.sep_infinite
#print axioms Measurable.subset
#print axioms measurable_curry
#print axioms measurable_uncurry
#print axioms measurable_equivCurry
#print axioms measurable_equivCurry_symm
#print axioms measurable_sigmaCurry
#print axioms measurable_sigmaUncurry
#print axioms measurable_piCurry
#print axioms measurable_piCurry_symm
#print axioms MeasurableEq
#print axioms measurableSet_eq_fun
#print axioms Measurable.eq
