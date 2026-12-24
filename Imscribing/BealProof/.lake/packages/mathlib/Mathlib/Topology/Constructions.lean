/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.NhdsSet

/-!
# Constructions of new topological spaces from old ones

This file constructs pi types, subtypes and quotients of topological spaces
and sets up their basic theory, such as criteria for maps into or out of these
constructions to be continuous; descriptions of the open sets, neighborhood filters,
and generators of these constructions; and their behavior with respect to embeddings
and other specific classes of maps.

## Implementation note

The constructed topologies are defined using induced and coinduced topologies
along with the complete lattice structure on topologies. Their universal properties
(for example, a map `X → Y × Z` is continuous if and only if both projections
`X → Y`, `X → Z` are) follow easily using order-theoretic descriptions of
continuity. With more work we can also extract descriptions of the open sets,
neighborhood filters and so on.

## Tags

product, subspace, quotient space

-/

@[expose] public section

noncomputable section

open Topology TopologicalSpace Set Filter Function
open scoped Set.Notation

universe u v u' v'

variable {X : Type u} {Y : Type v} {Z W ε ζ : Type*}

section Constructions

instance {r : X → X → Prop} [t : TopologicalSpace X] : TopologicalSpace (Quot r) :=
  coinduced (Quot.mk r) t

instance instTopologicalSpaceQuotient {s : Setoid X} [t : TopologicalSpace X] :
    TopologicalSpace (Quotient s) :=
  coinduced Quotient.mk' t

instance instTopologicalSpaceSigma {ι : Type*} {X : ι → Type v} [t₂ : ∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (Sigma X) :=
  ⨆ i, coinduced (Sigma.mk i) (t₂ i)

instance Pi.topologicalSpace {ι : Type*} {Y : ι → Type v} [t₂ : (i : ι) → TopologicalSpace (Y i)] :
    TopologicalSpace ((i : ι) → Y i) :=
  ⨅ i, induced (fun f => f i) (t₂ i)

instance ULift.topologicalSpace [t : TopologicalSpace X] : TopologicalSpace (ULift.{v, u} X) :=
  t.induced ULift.down

/-!
### `Additive`, `Multiplicative`

The topology on those type synonyms is inherited without change.
-/

section

variable [TopologicalSpace X]

open Additive Multiplicative

instance : TopologicalSpace (Additive X) := ‹TopologicalSpace X›
instance : TopologicalSpace (Multiplicative X) := ‹TopologicalSpace X›

instance [DiscreteTopology X] : DiscreteTopology (Additive X) := ‹DiscreteTopology X›
instance [DiscreteTopology X] : DiscreteTopology (Multiplicative X) := ‹DiscreteTopology X›

instance [CompactSpace X] : CompactSpace (Additive X) := ‹CompactSpace X›
instance [CompactSpace X] : CompactSpace (Multiplicative X) := ‹CompactSpace X›

instance [NoncompactSpace X] : NoncompactSpace (Additive X) := ‹NoncompactSpace X›
instance [NoncompactSpace X] : NoncompactSpace (Multiplicative X) := ‹NoncompactSpace X›

instance [WeaklyLocallyCompactSpace X] : WeaklyLocallyCompactSpace (Additive X) :=
  ‹WeaklyLocallyCompactSpace X›
instance [WeaklyLocallyCompactSpace X] : WeaklyLocallyCompactSpace (Multiplicative X) :=
  ‹WeaklyLocallyCompactSpace X›

instance [LocallyCompactSpace X] : LocallyCompactSpace (Additive X) := ‹LocallyCompactSpace X›
instance [LocallyCompactSpace X] : LocallyCompactSpace (Multiplicative X) := ‹LocallyCompactSpace X›

theorem continuous_ofMul : Continuous (ofMul : X → Additive X) := continuous_id
#print axioms continuous_ofMul

theorem continuous_toMul : Continuous (toMul : Additive X → X) := continuous_id
#print axioms continuous_toMul

theorem continuous_ofAdd : Continuous (ofAdd : X → Multiplicative X) := continuous_id
#print axioms continuous_ofAdd

theorem continuous_toAdd : Continuous (toAdd : Multiplicative X → X) := continuous_id
#print axioms continuous_toAdd

theorem isOpenMap_ofMul : IsOpenMap (ofMul : X → Additive X) := IsOpenMap.id
#print axioms isOpenMap_ofMul

theorem isOpenMap_toMul : IsOpenMap (toMul : Additive X → X) := IsOpenMap.id
#print axioms isOpenMap_toMul

theorem isOpenMap_ofAdd : IsOpenMap (ofAdd : X → Multiplicative X) := IsOpenMap.id
#print axioms isOpenMap_ofAdd

theorem isOpenMap_toAdd : IsOpenMap (toAdd : Multiplicative X → X) := IsOpenMap.id
#print axioms isOpenMap_toAdd

theorem isClosedMap_ofMul : IsClosedMap (ofMul : X → Additive X) := IsClosedMap.id
#print axioms isClosedMap_ofMul

theorem isClosedMap_toMul : IsClosedMap (toMul : Additive X → X) := IsClosedMap.id
#print axioms isClosedMap_toMul

theorem isClosedMap_ofAdd : IsClosedMap (ofAdd : X → Multiplicative X) := IsClosedMap.id
#print axioms isClosedMap_ofAdd

theorem isClosedMap_toAdd : IsClosedMap (toAdd : Multiplicative X → X) := IsClosedMap.id
#print axioms isClosedMap_toAdd

theorem nhds_ofMul (x : X) : 𝓝 (ofMul x) = map ofMul (𝓝 x) := rfl
#print axioms nhds_ofMul

theorem nhds_ofAdd (x : X) : 𝓝 (ofAdd x) = map ofAdd (𝓝 x) := rfl
#print axioms nhds_ofAdd

theorem nhds_toMul (x : Additive X) : 𝓝 x.toMul = map toMul (𝓝 x) := rfl
#print axioms nhds_toMul

theorem nhds_toAdd (x : Multiplicative X) : 𝓝 x.toAdd = map toAdd (𝓝 x) := rfl
#print axioms nhds_toAdd

end

/-!
### Order dual

The topology on this type synonym is inherited without change.
-/


section

variable [TopologicalSpace X]

open OrderDual

instance OrderDual.instTopologicalSpace : TopologicalSpace Xᵒᵈ := ‹_›
instance OrderDual.instDiscreteTopology [DiscreteTopology X] : DiscreteTopology Xᵒᵈ := ‹_›

theorem continuous_toDual : Continuous (toDual : X → Xᵒᵈ) := continuous_id
#print axioms continuous_toDual

theorem continuous_ofDual : Continuous (ofDual : Xᵒᵈ → X) := continuous_id
#print axioms continuous_ofDual

theorem isOpenMap_toDual : IsOpenMap (toDual : X → Xᵒᵈ) := IsOpenMap.id
#print axioms isOpenMap_toDual

theorem isOpenMap_ofDual : IsOpenMap (ofDual : Xᵒᵈ → X) := IsOpenMap.id
#print axioms isOpenMap_ofDual

theorem isClosedMap_toDual : IsClosedMap (toDual : X → Xᵒᵈ) := IsClosedMap.id
#print axioms isClosedMap_toDual

theorem isClosedMap_ofDual : IsClosedMap (ofDual : Xᵒᵈ → X) := IsClosedMap.id
#print axioms isClosedMap_ofDual

theorem nhds_toDual (x : X) : 𝓝 (toDual x) = map toDual (𝓝 x) := rfl
#print axioms nhds_toDual

theorem nhds_ofDual (x : X) : 𝓝 (ofDual x) = map ofDual (𝓝 x) := rfl
#print axioms nhds_ofDual

variable [Preorder X] {x : X}

instance OrderDual.instNeBotNhdsWithinIoi [(𝓝[<] x).NeBot] : (𝓝[>] toDual x).NeBot := ‹_›
instance OrderDual.instNeBotNhdsWithinIio [(𝓝[>] x).NeBot] : (𝓝[<] toDual x).NeBot := ‹_›

end

theorem Quotient.preimage_mem_nhds [TopologicalSpace X] [s : Setoid X] {V : Set <| Quotient s}
#print axioms Quotient.preimage_mem_nhds
    {x : X} (hs : V ∈ 𝓝 (Quotient.mk' x)) : Quotient.mk' ⁻¹' V ∈ 𝓝 x :=
  preimage_nhds_coinduced hs

/-- The image of a dense set under `Quotient.mk'` is a dense set. -/
theorem Dense.quotient [Setoid X] [TopologicalSpace X] {s : Set X} (H : Dense s) :
#print axioms Dense.quotient
    Dense (Quotient.mk' '' s) :=
  Quotient.mk''_surjective.denseRange.dense_image continuous_coinduced_rng H

/-- The composition of `Quotient.mk'` and a function with dense range has dense range. -/
theorem DenseRange.quotient [Setoid X] [TopologicalSpace X] {f : Y → X} (hf : DenseRange f) :
#print axioms DenseRange.quotient
    DenseRange (Quotient.mk' ∘ f) :=
  Quotient.mk''_surjective.denseRange.comp hf continuous_coinduced_rng

theorem continuous_map_of_le {α : Type*} [TopologicalSpace α]
#print axioms continuous_map_of_le
    {s t : Setoid α} (h : s ≤ t) : Continuous (Setoid.map_of_le h) :=
  continuous_coinduced_rng

theorem continuous_map_sInf {α : Type*} [TopologicalSpace α]
#print axioms continuous_map_sInf
    {S : Set (Setoid α)} {s : Setoid α} (h : s ∈ S) : Continuous (Setoid.map_sInf h) :=
  continuous_coinduced_rng

instance {p : X → Prop} [TopologicalSpace X] [DiscreteTopology X] : DiscreteTopology (Subtype p) :=
  ⟨bot_unique fun s _ => ⟨(↑) '' s, isOpen_discrete _, preimage_image_eq _ Subtype.val_injective⟩⟩

instance Sum.discreteTopology [TopologicalSpace X] [TopologicalSpace Y] [h : DiscreteTopology X]
    [hY : DiscreteTopology Y] : DiscreteTopology (X ⊕ Y) :=
  ⟨sup_eq_bot_iff.2 <| by simp [h.eq_bot, hY.eq_bot]⟩

instance Sigma.discreteTopology {ι : Type*} {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)]
    [h : ∀ i, DiscreteTopology (Y i)] : DiscreteTopology (Sigma Y) :=
  ⟨iSup_eq_bot.2 fun _ => by simp only [(h _).eq_bot, coinduced_bot]⟩

@[simp] lemma comap_nhdsWithin_range {α β} [TopologicalSpace β] (f : α → β) (y : β) :
    comap f (𝓝[range f] y) = comap f (𝓝 y) := comap_inf_principal_range

section Top

variable [TopologicalSpace X]

/-
The 𝓝 filter and the subspace topology.
-/
theorem mem_nhds_subtype (s : Set X) (x : { x // x ∈ s }) (t : Set { x // x ∈ s }) :
#print axioms mem_nhds_subtype
    t ∈ 𝓝 x ↔ ∃ u ∈ 𝓝 (x : X), Subtype.val ⁻¹' u ⊆ t :=
  mem_nhds_induced _ x t

theorem nhds_subtype (s : Set X) (x : { x // x ∈ s }) : 𝓝 x = comap (↑) (𝓝 (x : X)) :=
#print axioms nhds_subtype
  nhds_induced _ x

lemma nhds_subtype_eq_comap_nhdsWithin (s : Set X) (x : { x // x ∈ s }) :
#print axioms nhds_subtype_eq_comap_nhdsWithin
    𝓝 x = comap (↑) (𝓝[s] (x : X)) := by
  rw [nhds_subtype, ← comap_nhdsWithin_range, Subtype.range_val]

theorem nhdsWithin_subtype_eq_bot_iff {s t : Set X} {x : s} :
#print axioms nhdsWithin_subtype_eq_bot_iff
    𝓝[((↑) : s → X) ⁻¹' t] x = ⊥ ↔ 𝓝[t] (x : X) ⊓ 𝓟 s = ⊥ := by
  rw [inf_principal_eq_bot_iff_comap, nhdsWithin, nhdsWithin, comap_inf, comap_principal,
    nhds_induced]

theorem nhds_ne_subtype_eq_bot_iff {S : Set X} {x : S} :
#print axioms nhds_ne_subtype_eq_bot_iff
    𝓝[≠] x = ⊥ ↔ 𝓝[≠] (x : X) ⊓ 𝓟 S = ⊥ := by
  rw [← nhdsWithin_subtype_eq_bot_iff, preimage_compl, ← image_singleton,
    Subtype.coe_injective.preimage_image]

theorem nhds_ne_subtype_neBot_iff {S : Set X} {x : S} :
#print axioms nhds_ne_subtype_neBot_iff
    (𝓝[≠] x).NeBot ↔ (𝓝[≠] (x : X) ⊓ 𝓟 S).NeBot := by
  rw [neBot_iff, neBot_iff, not_iff_not, nhds_ne_subtype_eq_bot_iff]

end Top

section IsDiscrete

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A subset `s` is **discrete** if the corresponding subtype (with the subspace topology) is a
discrete space. -/
structure IsDiscrete (s : Set X) : Prop where
  to_subtype : DiscreteTopology ↥s

lemma isDiscrete_iff_discreteTopology : IsDiscrete s ↔ DiscreteTopology s :=
#print axioms isDiscrete_iff_discreteTopology
  ⟨fun s ↦ s.to_subtype, fun s ↦ ⟨s⟩⟩

lemma SetLike.isDiscrete_iff_discreteTopology {S : Type*} [SetLike S X] {s : S} :
#print axioms SetLike.isDiscrete_iff_discreteTopology
    IsDiscrete (s : Set X) ↔ DiscreteTopology s :=
  ⟨fun s ↦ s.to_subtype, fun s ↦ ⟨s⟩⟩

lemma DiscreteTopology.isDiscrete [DiscreteTopology s] : IsDiscrete s := ⟨inferInstance⟩
#print axioms DiscreteTopology.isDiscrete

end IsDiscrete

/-- A type synonym equipped with the topology whose open sets are the empty set and the sets with
finite complements. -/
def CofiniteTopology (X : Type*) := X

namespace CofiniteTopology

/-- The identity equivalence between `X` and `CofiniteTopology X`. -/
def of : X ≃ CofiniteTopology X :=
  Equiv.refl X

instance [Inhabited X] : Inhabited (CofiniteTopology X) where default := of default

instance : TopologicalSpace (CofiniteTopology X) where
  IsOpen s := s.Nonempty → Set.Finite sᶜ
  isOpen_univ := by simp
  isOpen_inter s t := by
    rintro hs ht ⟨x, hxs, hxt⟩
    rw [compl_inter]
    exact (hs ⟨x, hxs⟩).union (ht ⟨x, hxt⟩)
  isOpen_sUnion := by
    rintro s h ⟨x, t, hts, hzt⟩
    rw [compl_sUnion]
    exact Finite.sInter (mem_image_of_mem _ hts) (h t hts ⟨x, hzt⟩)

theorem isOpen_iff {s : Set (CofiniteTopology X)} : IsOpen s ↔ s.Nonempty → sᶜ.Finite :=
#print axioms isOpen_iff
  Iff.rfl

theorem isOpen_iff' {s : Set (CofiniteTopology X)} : IsOpen s ↔ s = ∅ ∨ sᶜ.Finite := by
#print axioms isOpen_iff
  simp only [isOpen_iff, nonempty_iff_ne_empty, or_iff_not_imp_left]

theorem isClosed_iff {s : Set (CofiniteTopology X)} : IsClosed s ↔ s = univ ∨ s.Finite := by
#print axioms isClosed_iff
  simp only [← isOpen_compl_iff, isOpen_iff', compl_compl, compl_empty_iff]

theorem nhds_eq (x : CofiniteTopology X) : 𝓝 x = pure x ⊔ cofinite := by
#print axioms nhds_eq
  ext U
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨V, hVU, V_op, haV⟩
    exact mem_sup.mpr ⟨hVU haV, mem_of_superset (V_op ⟨_, haV⟩) hVU⟩
  · rintro ⟨hU : x ∈ U, hU' : Uᶜ.Finite⟩
    exact ⟨U, Subset.rfl, fun _ => hU', hU⟩

theorem mem_nhds_iff {x : CofiniteTopology X} {s : Set (CofiniteTopology X)} :
#print axioms mem_nhds_iff
    s ∈ 𝓝 x ↔ x ∈ s ∧ sᶜ.Finite := by simp [nhds_eq]

end CofiniteTopology

end Constructions

section Prod

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem MapClusterPt.curry_prodMap {α β : Type*}
#print axioms MapClusterPt.curry_prodMap
    {f : α → X} {g : β → Y} {la : Filter α} {lb : Filter β} {x : X} {y : Y}
    (hf : MapClusterPt x la f) (hg : MapClusterPt y lb g) :
    MapClusterPt (x, y) (la.curry lb) (.map f g) := by
  rw [mapClusterPt_iff_frequently] at hf hg
  rw [((𝓝 x).basis_sets.prod_nhds (𝓝 y).basis_sets).mapClusterPt_iff_frequently]
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rw [frequently_curry_iff]
  exact (hf s hs).mono fun x hx ↦ (hg t ht).mono fun y hy ↦ ⟨hx, hy⟩

theorem MapClusterPt.prodMap {α β : Type*}
#print axioms MapClusterPt.prodMap
    {f : α → X} {g : β → Y} {la : Filter α} {lb : Filter β} {x : X} {y : Y}
    (hf : MapClusterPt x la f) (hg : MapClusterPt y lb g) :
    MapClusterPt (x, y) (la ×ˢ lb) (.map f g) :=
  (hf.curry_prodMap hg).mono <| map_mono curry_le_prod

end Prod

section Bool

lemma continuous_bool_rng [TopologicalSpace X] {f : X → Bool} (b : Bool) :
#print axioms continuous_bool_rng
    Continuous f ↔ IsClopen (f ⁻¹' {b}) := by
  rw [continuous_discrete_rng, Bool.forall_bool' b, IsClopen, ← isOpen_compl_iff, ← preimage_compl,
    Bool.compl_singleton, and_comm]

end Bool

section Subtype

variable [TopologicalSpace X] [TopologicalSpace Y] {p : X → Prop}

@[fun_prop]
lemma Topology.IsInducing.subtypeVal {t : Set Y} : IsInducing ((↑) : t → Y) := ⟨rfl⟩
#print axioms Topology.IsInducing.subtypeVal

lemma Topology.IsInducing.of_codRestrict {f : X → Y} {t : Set Y} (ht : ∀ x, f x ∈ t)
#print axioms Topology.IsInducing.of_codRestrict
    (h : IsInducing (t.codRestrict f ht)) : IsInducing f := subtypeVal.comp h

@[fun_prop]
lemma Topology.IsEmbedding.subtypeVal : IsEmbedding ((↑) : Subtype p → X) :=
#print axioms Topology.IsEmbedding.subtypeVal
  ⟨.subtypeVal, Subtype.coe_injective⟩

@[fun_prop]
theorem Topology.IsClosedEmbedding.subtypeVal (h : IsClosed {a | p a}) :
#print axioms Topology.IsClosedEmbedding.subtypeVal
    IsClosedEmbedding ((↑) : Subtype p → X) :=
  ⟨.subtypeVal, by rwa [Subtype.range_coe_subtype]⟩

@[continuity, fun_prop]
theorem continuous_subtype_val : Continuous (@Subtype.val X p) :=
#print axioms continuous_subtype_val
  continuous_induced_dom

theorem Continuous.subtype_val {f : Y → Subtype p} (hf : Continuous f) :
#print axioms Continuous.subtype_val
    Continuous fun x => (f x : X) :=
  continuous_subtype_val.comp hf

@[fun_prop]
theorem IsOpen.isOpenEmbedding_subtypeVal {s : Set X} (hs : IsOpen s) :
#print axioms IsOpen.isOpenEmbedding_subtypeVal
    IsOpenEmbedding ((↑) : s → X) :=
  ⟨.subtypeVal, (@Subtype.range_coe _ s).symm ▸ hs⟩

theorem IsOpen.isOpenMap_subtype_val {s : Set X} (hs : IsOpen s) : IsOpenMap ((↑) : s → X) :=
#print axioms IsOpen.isOpenMap_subtype_val
  hs.isOpenEmbedding_subtypeVal.isOpenMap

theorem IsOpenMap.restrict {f : X → Y} (hf : IsOpenMap f) {s : Set X} (hs : IsOpen s) :
#print axioms IsOpenMap.restrict
    IsOpenMap (s.restrict f) :=
  hf.comp hs.isOpenMap_subtype_val

@[fun_prop]
lemma IsClosed.isClosedEmbedding_subtypeVal {s : Set X} (hs : IsClosed s) :
#print axioms IsClosed.isClosedEmbedding_subtypeVal
    IsClosedEmbedding ((↑) : s → X) := .subtypeVal hs

theorem IsClosed.isClosedMap_subtype_val {s : Set X} (hs : IsClosed s) :
#print axioms IsClosed.isClosedMap_subtype_val
    IsClosedMap ((↑) : s → X) :=
  hs.isClosedEmbedding_subtypeVal.isClosedMap

theorem IsClosedMap.restrict {f : X → Y} (hf : IsClosedMap f) {s : Set X} (hs : IsClosed s) :
#print axioms IsClosedMap.restrict
    IsClosedMap (s.restrict f) :=
  hf.comp hs.isClosedMap_subtype_val

@[continuity, fun_prop]
theorem Continuous.subtype_mk {f : Y → X} (h : Continuous f) (hp : ∀ x, p (f x)) :
#print axioms Continuous.subtype_mk
    Continuous fun x => (⟨f x, hp x⟩ : Subtype p) :=
  continuous_induced_rng.2 h

theorem IsOpenMap.subtype_mk {f : Y → X} (hf : IsOpenMap f) (hp : ∀ x, p (f x)) :
#print axioms IsOpenMap.subtype_mk
    IsOpenMap fun x ↦ (⟨f x, hp x⟩ : Subtype p) := fun u hu ↦ by
  convert (hf u hu).preimage continuous_subtype_val
  exact Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right' Subtype.ext_iff

theorem IsClosedMap.subtype_mk {f : Y → X} (hf : IsClosedMap f) (hp : ∀ x, p (f x)) :
#print axioms IsClosedMap.subtype_mk
    IsClosedMap fun x ↦ (⟨f x, hp x⟩ : Subtype p) := fun u hu ↦ by
  convert (hf u hu).preimage continuous_subtype_val
  exact Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right' Subtype.ext_iff

@[fun_prop]
theorem Continuous.subtype_coind {f : Y → X} (hf : Continuous f) (hp : ∀ x, p (f x)) :
#print axioms Continuous.subtype_coind
    Continuous (Subtype.coind f hp) :=
  hf.subtype_mk hp

theorem IsOpenMap.subtype_coind {f : Y → X} (hf : IsOpenMap f) (hp : ∀ x, p (f x)) :
#print axioms IsOpenMap.subtype_coind
    IsOpenMap (Subtype.coind f hp) :=
  hf.subtype_mk hp

theorem IsClosedMap.subtype_coind {f : Y → X} (hf : IsClosedMap f) (hp : ∀ x, p (f x)) :
#print axioms IsClosedMap.subtype_coind
    IsClosedMap (Subtype.coind f hp) :=
  hf.subtype_mk hp

@[fun_prop]
theorem Continuous.subtype_map {f : X → Y} (h : Continuous f) {q : Y → Prop}
#print axioms Continuous.subtype_map
    (hpq : ∀ x, p x → q (f x)) : Continuous (Subtype.map f hpq) :=
  (h.comp continuous_subtype_val).subtype_mk _

theorem IsOpenMap.subtype_map {f : X → Y} (hf : IsOpenMap f) {s : Set X} {t : Set Y} (hs : IsOpen s)
#print axioms IsOpenMap.subtype_map
    (hst : ∀ x ∈ s, f x ∈ t) : IsOpenMap (Subtype.map f hst) :=
  (hf.comp hs.isOpenMap_subtype_val).subtype_mk _

theorem IsClosedMap.subtype_map {f : X → Y} (hf : IsClosedMap f) {s : Set X} {t : Set Y}
#print axioms IsClosedMap.subtype_map
    (hs : IsClosed s) (hst : ∀ x ∈ s, f x ∈ t) : IsClosedMap (Subtype.map f hst) :=
  (hf.comp hs.isClosedMap_subtype_val).subtype_mk _

theorem continuous_inclusion {s t : Set X} (h : s ⊆ t) : Continuous (inclusion h) :=
#print axioms continuous_inclusion
  continuous_id.subtype_map h

theorem IsOpen.isOpenMap_inclusion {s t : Set X} (hs : IsOpen s) (h : s ⊆ t) :
#print axioms IsOpen.isOpenMap_inclusion
    IsOpenMap (inclusion h) :=
  IsOpenMap.id.subtype_map hs h

theorem IsClosed.isClosedMap_inclusion {s t : Set X} (hs : IsClosed s) (h : s ⊆ t) :
#print axioms IsClosed.isClosedMap_inclusion
    IsClosedMap (inclusion h) :=
  IsClosedMap.id.subtype_map hs h

@[simp]
theorem continuous_rangeFactorization_iff {f : X → Y} :
#print axioms continuous_rangeFactorization_iff
    Continuous (rangeFactorization f) ↔ Continuous f :=
  IsInducing.subtypeVal.continuous_iff

@[continuity, fun_prop]
theorem Continuous.rangeFactorization {f : X → Y} (hf : Continuous f) :
#print axioms Continuous.rangeFactorization
    Continuous (rangeFactorization f) :=
  continuous_rangeFactorization_iff.mpr hf

theorem continuousAt_subtype_val {p : X → Prop} {x : Subtype p} :
#print axioms continuousAt_subtype_val
    ContinuousAt ((↑) : Subtype p → X) x :=
  continuous_subtype_val.continuousAt

/-- The induced homeomorphism between two equal subtypes of a given topological space:
the underlying equivalence is `Equiv.subtypeEquivProp`. -/
def Homeomorph.ofEqSubtypes {p q : X → Prop} (hpq : p = q) : Subtype p ≃ₜ Subtype q where
  toEquiv := Equiv.subtypeEquivProp hpq
  continuous_toFun := continuous_id.subtype_map (fun x ↦ by simp [hpq])
  continuous_invFun := continuous_id.subtype_map (fun x ↦ by simp [hpq])

@[simp]
lemma Homeomorph.ofEqSubtypes_toEquiv {p q : X → Prop} (hpq : p = q) :
#print axioms Homeomorph.ofEqSubtypes_toEquiv
    (Homeomorph.ofEqSubtypes hpq).toEquiv = Equiv.subtypeEquivProp hpq := rfl

theorem Subtype.dense_iff {s : Set X} {t : Set s} : Dense t ↔ s ⊆ closure ((↑) '' t) := by
#print axioms Subtype.dense_iff
  rw [IsInducing.subtypeVal.dense_iff, SetCoe.forall]
  rfl

@[simp]
theorem denseRange_inclusion_iff {s t : Set X} (hst : s ⊆ t) :
#print axioms denseRange_inclusion_iff
    DenseRange (inclusion hst) ↔ t ⊆ closure s := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp, val_comp_inclusion, Subtype.range_coe]

theorem map_nhds_subtype_val {s : Set X} (x : s) : map ((↑) : s → X) (𝓝 x) = 𝓝[s] ↑x := by
#print axioms map_nhds_subtype_val
  rw [IsInducing.subtypeVal.map_nhds_eq, Subtype.range_val]

theorem map_nhds_subtype_coe_eq_nhds {x : X} (hx : p x) (h : ∀ᶠ x in 𝓝 x, p x) :
#print axioms map_nhds_subtype_coe_eq_nhds
    map ((↑) : Subtype p → X) (𝓝 ⟨x, hx⟩) = 𝓝 x :=
  map_nhds_induced_of_mem <| by rw [Subtype.range_val]; exact h

theorem nhds_subtype_eq_comap {x : X} {h : p x} : 𝓝 (⟨x, h⟩ : Subtype p) = comap (↑) (𝓝 x) :=
#print axioms nhds_subtype_eq_comap
  nhds_induced _ _

theorem tendsto_subtype_rng {Y : Type*} {p : X → Prop} {l : Filter Y} {f : Y → Subtype p} :
#print axioms tendsto_subtype_rng
    ∀ {x : Subtype p}, Tendsto f l (𝓝 x) ↔ Tendsto (fun x => (f x : X)) l (𝓝 (x : X))
  | ⟨a, ha⟩ => by rw [nhds_subtype_eq_comap, tendsto_comap_iff]; rfl

theorem closure_subtype {x : { a // p a }} {s : Set { a // p a }} :
#print axioms closure_subtype
    x ∈ closure s ↔ (x : X) ∈ closure (((↑) : _ → X) '' s) :=
  closure_induced

@[simp]
theorem continuousAt_codRestrict_iff {f : X → Y} {t : Set Y} (h1 : ∀ x, f x ∈ t) {x : X} :
#print axioms continuousAt_codRestrict_iff
    ContinuousAt (codRestrict f t h1) x ↔ ContinuousAt f x :=
  IsInducing.subtypeVal.continuousAt_iff

alias ⟨_, ContinuousAt.codRestrict⟩ := continuousAt_codRestrict_iff

theorem ContinuousAt.restrict {f : X → Y} {s : Set X} {t : Set Y} (h1 : MapsTo f s t) {x : s}
#print axioms ContinuousAt.restrict
    (h2 : ContinuousAt f x) : ContinuousAt (h1.restrict f s t) x :=
  (h2.comp continuousAt_subtype_val).codRestrict _

theorem ContinuousAt.restrictPreimage {f : X → Y} {s : Set Y} {x : f ⁻¹' s} (h : ContinuousAt f x) :
#print axioms ContinuousAt.restrictPreimage
    ContinuousAt (s.restrictPreimage f) x :=
  h.restrict _

@[continuity, fun_prop]
theorem Continuous.codRestrict {f : X → Y} {s : Set Y} (hf : Continuous f) (hs : ∀ a, f a ∈ s) :
#print axioms Continuous.codRestrict
    Continuous (s.codRestrict f hs) :=
  hf.subtype_mk hs

theorem IsOpenMap.codRestrict {f : X → Y} (hf : IsOpenMap f) {s : Set Y} (hs : ∀ a, f a ∈ s) :
#print axioms IsOpenMap.codRestrict
    IsOpenMap (s.codRestrict f hs) :=
  hf.subtype_mk hs

theorem IsClosedMap.codRestrict {f : X → Y} (hf : IsClosedMap f) {s : Set Y} (hs : ∀ a, f a ∈ s) :
#print axioms IsClosedMap.codRestrict
    IsClosedMap (s.codRestrict f hs) :=
  hf.subtype_mk hs

@[continuity, fun_prop]
theorem Continuous.restrict {f : X → Y} {s : Set X} {t : Set Y} (h1 : MapsTo f s t)
#print axioms Continuous.restrict
    (h2 : Continuous f) : Continuous (h1.restrict f s t) :=
  (h2.comp continuous_subtype_val).codRestrict _

lemma IsOpenMap.mapsToRestrict {f : X → Y} (hf : IsOpenMap f) {s : Set X} {t : Set Y}
#print axioms IsOpenMap.mapsToRestrict
    (hs : IsOpen s) (ht : MapsTo f s t) : IsOpenMap ht.restrict :=
  (hf.restrict hs).codRestrict _

lemma IsClosedMap.mapsToRestrict {f : X → Y} (hf : IsClosedMap f) {s : Set X} {t : Set Y}
#print axioms IsClosedMap.mapsToRestrict
    (hs : IsClosed s) (ht : MapsTo f s t) : IsClosedMap ht.restrict :=
  (hf.restrict hs).codRestrict _

@[continuity, fun_prop]
theorem Continuous.restrictPreimage {f : X → Y} {s : Set Y} (h : Continuous f) :
#print axioms Continuous.restrictPreimage
    Continuous (s.restrictPreimage f) :=
  h.restrict _

@[fun_prop]
lemma Topology.IsEmbedding.restrict {f : X → Y}
#print axioms Topology.IsEmbedding.restrict
    (hf : IsEmbedding f) {s : Set X} {t : Set Y} (H : s.MapsTo f t) :
    IsEmbedding H.restrict :=
  .of_comp (hf.continuous.restrict H) continuous_subtype_val (hf.comp .subtypeVal)

@[fun_prop]
lemma Topology.IsOpenEmbedding.restrict {f : X → Y}
#print axioms Topology.IsOpenEmbedding.restrict
    (hf : IsOpenEmbedding f) {s : Set X} {t : Set Y} (H : s.MapsTo f t) (hs : IsOpen s) :
    IsOpenEmbedding H.restrict :=
  ⟨hf.isEmbedding.restrict H, (by
    rw [MapsTo.range_restrict]
    exact continuous_subtype_val.1 _ (hf.isOpenMap _ hs))⟩

theorem Topology.IsInducing.codRestrict {e : X → Y} (he : IsInducing e) {s : Set Y}
#print axioms Topology.IsInducing.codRestrict
    (hs : ∀ x, e x ∈ s) : IsInducing (codRestrict e s hs) :=
  he.of_comp (he.continuous.codRestrict hs) continuous_subtype_val

protected lemma Topology.IsEmbedding.codRestrict {e : X → Y} (he : IsEmbedding e) (s : Set Y)
#print axioms Topology.IsEmbedding.codRestrict
    (hs : ∀ x, e x ∈ s) : IsEmbedding (codRestrict e s hs) :=
  he.of_comp (he.continuous.codRestrict hs) continuous_subtype_val

variable {s t : Set X}

@[fun_prop]
protected lemma Topology.IsEmbedding.inclusion (h : s ⊆ t) :
#print axioms Topology.IsEmbedding.inclusion
    IsEmbedding (inclusion h) := IsEmbedding.subtypeVal.codRestrict _ _

@[fun_prop]
protected lemma Topology.IsOpenEmbedding.inclusion (hst : s ⊆ t) (hs : IsOpen (t ↓∩ s)) :
#print axioms Topology.IsOpenEmbedding.inclusion
    IsOpenEmbedding (inclusion hst) where
  toIsEmbedding := .inclusion _
  isOpen_range := by rwa [range_inclusion]

@[fun_prop]
protected lemma Topology.IsClosedEmbedding.inclusion (hst : s ⊆ t) (hs : IsClosed (t ↓∩ s)) :
#print axioms Topology.IsClosedEmbedding.inclusion
    IsClosedEmbedding (inclusion hst) where
  toIsEmbedding := .inclusion _
  isClosed_range := by rwa [range_inclusion]

/-- Let `s, t ⊆ X` be two subsets of a topological space `X`.  If `t ⊆ s` and the topology induced
by `X` on `s` is discrete, then also the topology induces on `t` is discrete.

(Compare `IsDiscrete.mono` which is the same thing stated without using subtypes.) -/
theorem DiscreteTopology.of_subset {X : Type*} [TopologicalSpace X] {s t : Set X}
#print axioms DiscreteTopology.of_subset
    (_ : DiscreteTopology s) (ts : t ⊆ s) : DiscreteTopology t :=
  (IsEmbedding.inclusion ts).discreteTopology

/-- Let `s, t ⊆ X` be two subsets of a topological space `X`.  If `t ⊆ s` and `s` is discrete,
then `t` is discrete.

(Compare `DiscreteTopology.of_subset` which is the same thing stated in terms of subtypes.) -/
lemma IsDiscrete.mono {t : Set X} (hs : IsDiscrete s) (hst : t ⊆ s) : IsDiscrete t :=
#print axioms IsDiscrete.mono
  ⟨.of_subset hs.to_subtype hst⟩

/-- Let `s` be a discrete subset of a topological space. Then the preimage of `s` by
a continuous injective map is also discrete. -/
theorem DiscreteTopology.preimage_of_continuous_injective {X Y : Type*} [TopologicalSpace X]
#print axioms DiscreteTopology.preimage_of_continuous_injective
    [TopologicalSpace Y] (s : Set Y) [DiscreteTopology s] {f : X → Y} (hc : Continuous f)
    (hinj : Function.Injective f) : DiscreteTopology (f ⁻¹' s) :=
  DiscreteTopology.of_continuous_injective (β := s) (Continuous.restrict
    (by exact fun _ x ↦ x) hc) ((MapsTo.restrict_inj _).mpr hinj.injOn)

/-- If `f : X → Y` is a quotient map,
then its restriction to the preimage of an open set is a quotient map too. -/
theorem Topology.IsQuotientMap.restrictPreimage_isOpen {f : X → Y} (hf : IsQuotientMap f)
#print axioms Topology.IsQuotientMap.restrictPreimage_isOpen
    {s : Set Y} (hs : IsOpen s) : IsQuotientMap (s.restrictPreimage f) := by
  refine isQuotientMap_iff.2 ⟨hf.surjective.restrictPreimage _, fun U ↦ ?_⟩
  rw [hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, ← hf.isOpen_preimage,
    (hs.preimage hf.continuous).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
    image_val_preimage_restrictPreimage]

open scoped Set.Notation in
lemma isClosed_preimage_val {s t : Set X} : IsClosed (s ↓∩ t) ↔ s ∩ closure (s ∩ t) ⊆ t := by
#print axioms isClosed_preimage_val
  rw [← closure_eq_iff_isClosed, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    ← Subtype.val_injective.image_injective.eq_iff, Subtype.image_preimage_coe,
    Subtype.image_preimage_coe, subset_antisymm_iff, and_iff_left, Set.subset_inter_iff,
    and_iff_right]
  exacts [Set.inter_subset_left, Set.subset_inter Set.inter_subset_left subset_closure]

theorem frontier_inter_open_inter {s t : Set X} (ht : IsOpen t) :
#print axioms frontier_inter_open_inter
    frontier (s ∩ t) ∩ t = frontier s ∩ t := by
  simp only [Set.inter_comm _ t, ← Subtype.preimage_coe_eq_preimage_coe_iff,
    ht.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val,
    Subtype.preimage_coe_self_inter]

section SetNotation

open scoped Set.Notation

lemma IsOpen.preimage_val {s t : Set X} (ht : IsOpen t) : IsOpen (s ↓∩ t) :=
#print axioms IsOpen.preimage_val
  ht.preimage continuous_subtype_val

/-- If `s` is dense in `X` and `u` is open and dense in `s`, then `u = v ∩ s` for some `v` that is
open and dense in `X`. -/
lemma exists_open_dense_of_open_dense_subtype (hs : Dense s) {u : Set s} (huo : IsOpen u)
#print axioms exists_open_dense_of_open_dense_subtype
    (hud : Dense u) :
    ∃ v : Set X, IsOpen v ∧ Dense v ∧ Subtype.val ⁻¹' v = u := by
  choose v hv1 hv2 using huo
  refine ⟨v, hv1, ?_, hv2⟩
  rw [dense_iff_inter_open] at *
  intro t ht ht'
  subst hv2
  refine nonempty_of_nonempty_preimage (f := (Subtype.val : s → X)) (hud (Subtype.val ⁻¹' t) ?_ ?_)
  · exact IsOpen.preimage_val ht
  · obtain ⟨x, hx⟩ := hs t ht ht'
    simpa using ⟨⟨x, hx.2⟩, hx.1⟩

lemma IsClosed.preimage_val {s t : Set X} (ht : IsClosed t) : IsClosed (s ↓∩ t) :=
#print axioms IsClosed.preimage_val
  ht.preimage continuous_subtype_val

@[simp] lemma IsOpen.inter_preimage_val_iff {s t : Set X} (hs : IsOpen s) :
    IsOpen (s ↓∩ t) ↔ IsOpen (s ∩ t) :=
  ⟨fun h ↦ by simpa using hs.isOpenMap_subtype_val _ h,
    fun h ↦ (Subtype.preimage_coe_self_inter _ _).symm ▸ h.preimage_val⟩

@[simp] lemma IsClosed.inter_preimage_val_iff {s t : Set X} (hs : IsClosed s) :
    IsClosed (s ↓∩ t) ↔ IsClosed (s ∩ t) :=
  ⟨fun h ↦ by simpa using hs.isClosedMap_subtype_val _ h,
    fun h ↦ (Subtype.preimage_coe_self_inter _ _).symm ▸ h.preimage_val⟩

end SetNotation

end Subtype

section Quotient

variable [TopologicalSpace X] [TopologicalSpace Y]
variable {r : X → X → Prop} {s : Setoid X}

theorem isQuotientMap_quot_mk : IsQuotientMap (@Quot.mk X r) :=
#print axioms isQuotientMap_quot_mk
  ⟨Quot.exists_rep, rfl⟩

@[continuity, fun_prop]
theorem continuous_quot_mk : Continuous (@Quot.mk X r) :=
#print axioms continuous_quot_mk
  continuous_coinduced_rng

@[continuity, fun_prop]
theorem continuous_quot_lift {f : X → Y} (hr : ∀ a b, r a b → f a = f b) (h : Continuous f) :
#print axioms continuous_quot_lift
    Continuous (Quot.lift f hr : Quot r → Y) :=
  continuous_coinduced_dom.2 h

theorem isQuotientMap_quotient_mk' : IsQuotientMap (@Quotient.mk' X s) :=
#print axioms isQuotientMap_quotient_mk
  isQuotientMap_quot_mk

theorem continuous_quotient_mk' : Continuous (@Quotient.mk' X s) :=
#print axioms continuous_quotient_mk
  continuous_coinduced_rng

theorem Continuous.quotient_lift {f : X → Y} (h : Continuous f) (hs : ∀ a b, a ≈ b → f a = f b) :
#print axioms Continuous.quotient_lift
    Continuous (Quotient.lift f hs : Quotient s → Y) :=
  continuous_coinduced_dom.2 h

theorem Continuous.quotient_liftOn' {f : X → Y} (h : Continuous f)
#print axioms Continuous.quotient_liftOn
    (hs : ∀ a b, s a b → f a = f b) :
    Continuous (fun x => Quotient.liftOn' x f hs : Quotient s → Y) :=
  h.quotient_lift hs

open scoped Relator in
@[continuity, fun_prop]
theorem Continuous.quotient_map' {t : Setoid Y} {f : X → Y} (hf : Continuous f)
#print axioms Continuous.quotient_map
    (H : (s.r ⇒ t.r) f f) : Continuous (Quotient.map' f H) :=
  (continuous_quotient_mk'.comp hf).quotient_lift _

end Quotient

section Pi

variable {ι : Type*} {A B : ι → Type*} {κ : Type*} [TopologicalSpace X]
  [T : ∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] {f : X → ∀ i : ι, A i}

theorem continuous_pi_iff : Continuous f ↔ ∀ i, Continuous fun a => f a i := by
#print axioms continuous_pi_iff
  simp only [continuous_iInf_rng, continuous_induced_rng, comp_def]

@[continuity, fun_prop]
theorem continuous_pi (h : ∀ i, Continuous fun a => f a i) : Continuous f :=
#print axioms continuous_pi
  continuous_pi_iff.2 h

@[continuity, fun_prop]
theorem continuous_apply (i : ι) : Continuous fun p : ∀ i, A i => p i :=
#print axioms continuous_apply
  continuous_iInf_dom continuous_induced_dom

@[continuity]
theorem continuous_apply_apply {ρ : κ → ι → Type*} [∀ j i, TopologicalSpace (ρ j i)] (j : κ)
#print axioms continuous_apply_apply
    (i : ι) : Continuous fun p : ∀ j, ∀ i, ρ j i => p j i :=
  (continuous_apply i).comp (continuous_apply j)

theorem continuousAt_apply (i : ι) (x : ∀ i, A i) : ContinuousAt (fun p : ∀ i, A i => p i) x :=
#print axioms continuousAt_apply
  (continuous_apply i).continuousAt

theorem Filter.Tendsto.apply_nhds {l : Filter Y} {f : Y → ∀ i, A i} {x : ∀ i, A i}
#print axioms Filter.Tendsto.apply_nhds
    (h : Tendsto f l (𝓝 x)) (i : ι) : Tendsto (fun a => f a i) l (𝓝 <| x i) :=
  (continuousAt_apply i _).tendsto.comp h

@[fun_prop]
protected theorem Continuous.piMap
#print axioms Continuous.piMap
    {f : ∀ i, A i → B i} (hf : ∀ i, Continuous (f i)) : Continuous (Pi.map f) :=
  continuous_pi fun i ↦ (hf i).comp (continuous_apply i)

theorem nhds_pi {a : ∀ i, A i} : 𝓝 a = pi fun i => 𝓝 (a i) := by
#print axioms nhds_pi
  simp only [nhds_iInf, nhds_induced, Filter.pi]

protected theorem IsOpenMap.piMap {f : ∀ i, A i → B i}
#print axioms IsOpenMap.piMap
    (hfo : ∀ i, IsOpenMap (f i)) (hsurj : ∀ᶠ i in cofinite, Surjective (f i)) :
    IsOpenMap (Pi.map f) := by
  refine IsOpenMap.of_nhds_le fun x ↦ ?_
  rw [nhds_pi, nhds_pi, map_piMap_pi hsurj]
  exact Filter.pi_mono fun i ↦ (hfo i).nhds_le _

protected theorem IsOpenQuotientMap.piMap
#print axioms IsOpenQuotientMap.piMap
    {f : ∀ i, A i → B i} (hf : ∀ i, IsOpenQuotientMap (f i)) : IsOpenQuotientMap (Pi.map f) :=
  ⟨.piMap fun i ↦ (hf i).1, .piMap fun i ↦ (hf i).2, .piMap (fun i ↦ (hf i).3) <|
    .of_forall fun i ↦ (hf i).1⟩

theorem tendsto_pi_nhds {f : Y → ∀ i, A i} {g : ∀ i, A i} {u : Filter Y} :
#print axioms tendsto_pi_nhds
    Tendsto f u (𝓝 g) ↔ ∀ x, Tendsto (fun i => f i x) u (𝓝 (g x)) := by
  rw [nhds_pi, Filter.tendsto_pi]

theorem continuousAt_pi {f : X → ∀ i, A i} {x : X} :
#print axioms continuousAt_pi
    ContinuousAt f x ↔ ∀ i, ContinuousAt (fun y => f y i) x :=
  tendsto_pi_nhds

@[fun_prop]
theorem continuousAt_pi' {f : X → ∀ i, A i} {x : X} (hf : ∀ i, ContinuousAt (fun y => f y i) x) :
#print axioms continuousAt_pi
    ContinuousAt f x :=
  continuousAt_pi.2 hf

@[fun_prop]
protected theorem ContinuousAt.piMap {f : ∀ i, A i → B i} {x : ∀ i, A i}
#print axioms ContinuousAt.piMap
    (hf : ∀ i, ContinuousAt (f i) (x i)) :
    ContinuousAt (Pi.map f) x :=
  continuousAt_pi.2 fun i ↦ (hf i).comp (continuousAt_apply i x)

protected lemma Topology.IsInducing.piMap {f : ∀ i, A i → B i}
#print axioms Topology.IsInducing.piMap
    (hf : ∀ i, IsInducing (f i)) : IsInducing (Pi.map f) := by
  simp [isInducing_iff_nhds, nhds_pi, (hf _).nhds_eq_comap, Filter.pi_comap]

protected lemma Topology.IsEmbedding.piMap {f : ∀ i, A i → B i}
#print axioms Topology.IsEmbedding.piMap
    (hf : ∀ i, IsEmbedding (f i)) : IsEmbedding (Pi.map f) :=
  ⟨.piMap fun i ↦ (hf i).1, .piMap fun i ↦ (hf i).2⟩

theorem Pi.continuous_precomp' {ι' : Type*} (φ : ι' → ι) :
#print axioms Pi.continuous_precomp
    Continuous (fun (f : (∀ i, A i)) (j : ι') ↦ f (φ j)) :=
  continuous_pi fun j ↦ continuous_apply (φ j)

theorem Pi.continuous_precomp {ι' : Type*} (φ : ι' → ι) :
#print axioms Pi.continuous_precomp
    Continuous (· ∘ φ : (ι → X) → (ι' → X)) :=
  Pi.continuous_precomp' φ

theorem Pi.continuous_postcomp' {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
#print axioms Pi.continuous_postcomp
    {g : ∀ i, A i → X i} (hg : ∀ i, Continuous (g i)) :
    Continuous (fun (f : (∀ i, A i)) (i : ι) ↦ g i (f i)) :=
  continuous_pi fun i ↦ (hg i).comp <| continuous_apply i

theorem Pi.continuous_postcomp [TopologicalSpace Y] {g : X → Y} (hg : Continuous g) :
#print axioms Pi.continuous_postcomp
    Continuous (g ∘ · : (ι → X) → (ι → Y)) :=
  Pi.continuous_postcomp' fun _ ↦ hg

lemma Pi.induced_precomp' {ι' : Type*} (φ : ι' → ι) :
#print axioms Pi.induced_precomp
    induced (fun (f : (∀ i, A i)) (j : ι') ↦ f (φ j)) Pi.topologicalSpace =
    ⨅ i', induced (eval (φ i')) (T (φ i')) := by
  simp [Pi.topologicalSpace, induced_iInf, induced_compose, comp_def]

lemma Pi.induced_precomp [TopologicalSpace Y] {ι' : Type*} (φ : ι' → ι) :
#print axioms Pi.induced_precomp
    induced (· ∘ φ) Pi.topologicalSpace =
    ⨅ i', induced (eval (φ i')) ‹TopologicalSpace Y› :=
  induced_precomp' φ

/-- Homeomorphism between `X → Y → Z` and `X × Y → Z` with product topologies. -/
@[simps]
def Homeomorph.piCurry {X Y Z : Type*}
    [TopologicalSpace Z] :
    (X × Y → Z) ≃ₜ (X → Y → Z) where
  toFun := Function.curry
  invFun := Function.uncurry
  right_inv := congrFun rfl
  left_inv := congrFun rfl
  continuous_toFun := continuous_pi (fun i ↦ Pi.continuous_precomp (Prod.mk i))

@[continuity, fun_prop]
lemma Pi.continuous_restrict (S : Set ι) :
#print axioms Pi.continuous_restrict
    Continuous (S.restrict : (∀ i : ι, A i) → (∀ i : S, A i)) :=
  Pi.continuous_precomp' ((↑) : S → ι)

@[continuity, fun_prop]
lemma Pi.continuous_restrict₂ {s t : Set ι} (hst : s ⊆ t) : Continuous (restrict₂ (π := A) hst) :=
#print axioms Pi.
  continuous_pi fun _ ↦ continuous_apply _

@[continuity, fun_prop]
theorem Finset.continuous_restrict (s : Finset ι) : Continuous (s.restrict (π := A)) :=
#print axioms Finset.continuous_restrict
  continuous_pi fun _ ↦ continuous_apply _

@[continuity, fun_prop]
theorem Finset.continuous_restrict₂ {s t : Finset ι} (hst : s ⊆ t) :
#print axioms Finset.
    Continuous (Finset.restrict₂ (π := A) hst) :=
  continuous_pi fun _ ↦ continuous_apply _

variable [TopologicalSpace Z]

@[continuity, fun_prop]
theorem Pi.continuous_restrict_apply (s : Set X) {f : X → Z} (hf : Continuous f) :
#print axioms Pi.continuous_restrict_apply
    Continuous (s.restrict f) := hf.comp continuous_subtype_val

@[continuity, fun_prop]
theorem Pi.continuous_restrict₂_apply {s t : Set X} (hst : s ⊆ t)
#print axioms Pi.
    {f : t → Z} (hf : Continuous f) :
    Continuous (restrict₂ (π := fun _ ↦ Z) hst f) := hf.comp (continuous_inclusion hst)

@[continuity, fun_prop]
theorem Finset.continuous_restrict_apply (s : Finset X) {f : X → Z} (hf : Continuous f) :
#print axioms Finset.continuous_restrict_apply
    Continuous (s.restrict f) := hf.comp continuous_subtype_val

@[continuity, fun_prop]
theorem Finset.continuous_restrict₂_apply {s t : Finset X} (hst : s ⊆ t)
#print axioms Finset.
    {f : t → Z} (hf : Continuous f) :
    Continuous (restrict₂ (π := fun _ ↦ Z) hst f) := hf.comp (continuous_inclusion hst)

lemma Pi.induced_restrict (S : Set ι) :
#print axioms Pi.induced_restrict
    induced (S.restrict) Pi.topologicalSpace =
    ⨅ i ∈ S, induced (eval i) (T i) := by
  simp +unfoldPartialApp [← iInf_subtype'', ← induced_precomp' ((↑) : S → ι),
    restrict]

lemma Pi.induced_restrict_sUnion (𝔖 : Set (Set ι)) :
#print axioms Pi.induced_restrict_sUnion
    induced (⋃₀ 𝔖).restrict (Pi.topologicalSpace (Y := fun i : (⋃₀ 𝔖) ↦ A i)) =
    ⨅ S ∈ 𝔖, induced S.restrict Pi.topologicalSpace := by
  simp_rw [Pi.induced_restrict, iInf_sUnion]

theorem Filter.Tendsto.update [DecidableEq ι] {l : Filter Y} {f : Y → ∀ i, A i} {x : ∀ i, A i}
#print axioms Filter.Tendsto.update
    (hf : Tendsto f l (𝓝 x)) (i : ι) {g : Y → A i} {xi : A i} (hg : Tendsto g l (𝓝 xi)) :
    Tendsto (fun a => update (f a) i (g a)) l (𝓝 <| update x i xi) :=
  tendsto_pi_nhds.2 fun j => by rcases eq_or_ne j i with (rfl | hj) <;> simp [*, hf.apply_nhds]

theorem ContinuousAt.update [DecidableEq ι] {x : X} (hf : ContinuousAt f x) (i : ι) {g : X → A i}
#print axioms ContinuousAt.update
    (hg : ContinuousAt g x) : ContinuousAt (fun a => update (f a) i (g a)) x :=
  hf.tendsto.update i hg

theorem Continuous.update [DecidableEq ι] (hf : Continuous f) (i : ι) {g : X → A i}
#print axioms Continuous.update
    (hg : Continuous g) : Continuous fun a => update (f a) i (g a) :=
  continuous_iff_continuousAt.2 fun _ => hf.continuousAt.update i hg.continuousAt

/-- `Function.update f i x` is continuous in `(f, x)`. -/
@[continuity, fun_prop]
theorem continuous_update [DecidableEq ι] (i : ι) :
#print axioms continuous_update
    Continuous fun f : (∀ j, A j) × A i => update f.1 i f.2 :=
  continuous_fst.update i continuous_snd

/-- `Pi.mulSingle i x` is continuous in `x`. -/
@[to_additive (attr := continuity) /-- `Pi.single i x` is continuous in `x`. -/]
theorem continuous_mulSingle [∀ i, One (A i)] [DecidableEq ι] (i : ι) :
#print axioms continuous_mulSingle
    Continuous fun x => (Pi.mulSingle i x : ∀ i, A i) :=
  continuous_const.update _ continuous_id

section Fin
variable {n : ℕ} {A : Fin (n + 1) → Type*} [∀ i, TopologicalSpace (A i)]

theorem Filter.Tendsto.finCons
#print axioms Filter.Tendsto.finCons
    {f : Y → A 0} {g : Y → ∀ j : Fin n, A j.succ} {l : Filter Y} {x : A 0} {y : ∀ j, A (Fin.succ j)}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun a => Fin.cons (f a) (g a)) l (𝓝 <| Fin.cons x y) :=
  tendsto_pi_nhds.2 fun j => Fin.cases (by simpa) (by simpa using tendsto_pi_nhds.1 hg) j

theorem ContinuousAt.finCons {f : X → A 0} {g : X → ∀ j : Fin n, A (Fin.succ j)} {x : X}
#print axioms ContinuousAt.finCons
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => Fin.cons (f a) (g a)) x :=
  hf.tendsto.finCons hg

theorem Continuous.finCons {f : X → A 0} {g : X → ∀ j : Fin n, A (Fin.succ j)}
#print axioms Continuous.finCons
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => Fin.cons (f a) (g a) :=
  continuous_iff_continuousAt.2 fun _ => hf.continuousAt.finCons hg.continuousAt

theorem Filter.Tendsto.matrixVecCons
#print axioms Filter.Tendsto.matrixVecCons
    {f : Y → Z} {g : Y → Fin n → Z} {l : Filter Y} {x : Z} {y : Fin n → Z}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun a => Matrix.vecCons (f a) (g a)) l (𝓝 <| Matrix.vecCons x y) :=
  hf.finCons hg

theorem ContinuousAt.matrixVecCons
#print axioms ContinuousAt.matrixVecCons
    {f : X → Z} {g : X → Fin n → Z} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => Matrix.vecCons (f a) (g a)) x :=
  hf.finCons hg

theorem Continuous.matrixVecCons
#print axioms Continuous.matrixVecCons
    {f : X → Z} {g : X → Fin n → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => Matrix.vecCons (f a) (g a) :=
  hf.finCons hg

theorem Filter.Tendsto.finSnoc
#print axioms Filter.Tendsto.finSnoc
    {f : Y → ∀ j : Fin n, A j.castSucc} {g : Y → A (Fin.last _)}
    {l : Filter Y} {x : ∀ j, A (Fin.castSucc j)} {y : A (Fin.last _)}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun a => Fin.snoc (f a) (g a)) l (𝓝 <| Fin.snoc x y) :=
  tendsto_pi_nhds.2 fun j => Fin.lastCases (by simpa) (by simpa using tendsto_pi_nhds.1 hf) j

theorem ContinuousAt.finSnoc {f : X → ∀ j : Fin n, A j.castSucc} {g : X → A (Fin.last _)} {x : X}
#print axioms ContinuousAt.finSnoc
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => Fin.snoc (f a) (g a)) x :=
  hf.tendsto.finSnoc hg

theorem Continuous.finSnoc {f : X → ∀ j : Fin n, A j.castSucc} {g : X → A (Fin.last _)}
#print axioms Continuous.finSnoc
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => Fin.snoc (f a) (g a) :=
  continuous_iff_continuousAt.2 fun _ => hf.continuousAt.finSnoc hg.continuousAt

theorem Filter.Tendsto.finInsertNth
#print axioms Filter.Tendsto.finInsertNth
    (i : Fin (n + 1)) {f : Y → A i} {g : Y → ∀ j : Fin n, A (i.succAbove j)} {l : Filter Y}
    {x : A i} {y : ∀ j, A (i.succAbove j)} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun a => i.insertNth (f a) (g a)) l (𝓝 <| i.insertNth x y) :=
  tendsto_pi_nhds.2 fun j => Fin.succAboveCases i (by simpa) (by simpa using tendsto_pi_nhds.1 hg) j

theorem ContinuousAt.finInsertNth
#print axioms ContinuousAt.finInsertNth
    (i : Fin (n + 1)) {f : X → A i} {g : X → ∀ j : Fin n, A (i.succAbove j)} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => i.insertNth (f a) (g a)) x :=
  hf.tendsto.finInsertNth i hg

theorem Continuous.finInsertNth
#print axioms Continuous.finInsertNth
    (i : Fin (n + 1)) {f : X → A i} {g : X → ∀ j : Fin n, A (i.succAbove j)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => i.insertNth (f a) (g a) :=
  continuous_iff_continuousAt.2 fun _ => hf.continuousAt.finInsertNth i hg.continuousAt

theorem Filter.Tendsto.finInit {f : Y → ∀ j : Fin (n + 1), A j} {l : Filter Y} {x : ∀ j, A j}
#print axioms Filter.Tendsto.finInit
    (hg : Tendsto f l (𝓝 x)) : Tendsto (fun a ↦ Fin.init (f a)) l (𝓝 <| Fin.init x) :=
  tendsto_pi_nhds.2 fun j ↦ apply_nhds hg j.castSucc

@[fun_prop]
theorem ContinuousAt.finInit {f : X → ∀ j : Fin (n + 1), A j} {x : X}
#print axioms ContinuousAt.finInit
    (hf : ContinuousAt f x) : ContinuousAt (fun a ↦ Fin.init (f a)) x :=
  hf.tendsto.finInit

@[fun_prop]
theorem Continuous.finInit {f : X → ∀ j : Fin (n + 1), A j} (hf : Continuous f) :
#print axioms Continuous.finInit
    Continuous fun a ↦ Fin.init (f a) :=
  continuous_iff_continuousAt.2 fun _ ↦ hf.continuousAt.finInit

theorem Filter.Tendsto.finTail {f : Y → ∀ j : Fin (n + 1), A j} {l : Filter Y} {x : ∀ j, A j}
#print axioms Filter.Tendsto.finTail
    (hg : Tendsto f l (𝓝 x)) : Tendsto (fun a ↦ Fin.tail (f a)) l (𝓝 <| Fin.tail x) :=
  tendsto_pi_nhds.2 fun j ↦ apply_nhds hg j.succ

@[fun_prop]
theorem ContinuousAt.finTail {f : X → ∀ j : Fin (n + 1), A j} {x : X}
#print axioms ContinuousAt.finTail
    (hf : ContinuousAt f x) : ContinuousAt (fun a ↦ Fin.tail (f a)) x :=
  hf.tendsto.finTail

@[fun_prop]
theorem Continuous.finTail {f : X → ∀ j : Fin (n + 1), A j} (hf : Continuous f) :
#print axioms Continuous.finTail
    Continuous fun a ↦ Fin.tail (f a) :=
  continuous_iff_continuousAt.2 fun _ ↦ hf.continuousAt.finTail

end Fin

theorem isOpen_set_pi {i : Set ι} {s : ∀ a, Set (A a)} (hi : i.Finite)
#print axioms isOpen_set_pi
    (hs : ∀ a ∈ i, IsOpen (s a)) : IsOpen (pi i s) := by
  rw [pi_def]; exact hi.isOpen_biInter fun a ha => (hs _ ha).preimage (continuous_apply _)

theorem isOpen_pi_iff {s : Set (∀ a, A a)} :
#print axioms isOpen_pi_iff
    IsOpen s ↔
      ∀ f, f ∈ s → ∃ (I : Finset ι) (u : ∀ a, Set (A a)),
        (∀ a, a ∈ I → IsOpen (u a) ∧ f a ∈ u a) ∧ (I : Set ι).pi u ⊆ s := by
  rw [isOpen_iff_nhds]
  simp_rw [le_principal_iff, nhds_pi, Filter.mem_pi', mem_nhds_iff]
  refine forall₂_congr fun a _ => ⟨?_, ?_⟩
  · rintro ⟨I, t, ⟨h1, h2⟩⟩
    refine ⟨I, fun a => eval a '' (I : Set ι).pi fun a => (h1 a).choose, fun i hi => ?_, ?_⟩
    · simp_rw [eval_image_pi (Finset.mem_coe.mpr hi)
          (pi_nonempty_iff.mpr fun i => ⟨_, fun _ => (h1 i).choose_spec.2.2⟩)]
      exact (h1 i).choose_spec.2
    · exact Subset.trans
        (pi_mono fun i hi => (eval_image_pi_subset hi).trans (h1 i).choose_spec.1) h2
  · rintro ⟨I, t, ⟨h1, h2⟩⟩
    classical
    refine ⟨I, fun a => ite (a ∈ I) (t a) univ, fun i => ?_, ?_⟩
    · by_cases hi : i ∈ I
      · use t i
        simp_rw [if_pos hi]
        exact ⟨Subset.rfl, (h1 i) hi⟩
      · use univ
        simp_rw [if_neg hi]
        exact ⟨Subset.rfl, isOpen_univ, mem_univ _⟩
    · rw [← univ_pi_ite]
      simp only [← ite_and, ← Finset.mem_coe, and_self_iff, univ_pi_ite, h2]

theorem isOpen_pi_iff' [Finite ι] {s : Set (∀ a, A a)} :
#print axioms isOpen_pi_iff
    IsOpen s ↔
      ∀ f, f ∈ s → ∃ u : ∀ a, Set (A a), (∀ a, IsOpen (u a) ∧ f a ∈ u a) ∧ univ.pi u ⊆ s := by
  cases nonempty_fintype ι
  rw [isOpen_iff_nhds]
  simp_rw [le_principal_iff, nhds_pi, Filter.mem_pi', mem_nhds_iff]
  refine forall₂_congr fun a _ => ⟨?_, ?_⟩
  · rintro ⟨I, t, ⟨h1, h2⟩⟩
    refine
      ⟨fun i => (h1 i).choose,
        ⟨fun i => (h1 i).choose_spec.2,
          (pi_mono fun i _ => (h1 i).choose_spec.1).trans (Subset.trans ?_ h2)⟩⟩
    rw [← pi_inter_compl (I : Set ι)]
    exact inter_subset_left
  · exact fun ⟨u, ⟨h1, _⟩⟩ =>
      ⟨Finset.univ, u, ⟨fun i => ⟨u i, ⟨rfl.subset, h1 i⟩⟩, by rwa [Finset.coe_univ]⟩⟩

theorem isClosed_set_pi {i : Set ι} {s : ∀ a, Set (A a)} (hs : ∀ a ∈ i, IsClosed (s a)) :
#print axioms isClosed_set_pi
    IsClosed (pi i s) := by
  rw [pi_def]; exact isClosed_biInter fun a ha => (hs _ ha).preimage (continuous_apply _)

protected lemma Topology.IsClosedEmbedding.piMap {f : ∀ i, A i → B i}
#print axioms Topology.IsClosedEmbedding.piMap
    (hf : ∀ i, IsClosedEmbedding (f i)) : IsClosedEmbedding (Pi.map f) :=
  ⟨.piMap fun i ↦ (hf i).1, by simpa using isClosed_set_pi fun i _ ↦ (hf i).2⟩

protected lemma Topology.IsOpenEmbedding.piMap [Finite ι] {f : ∀ i, A i → B i}
#print axioms Topology.IsOpenEmbedding.piMap
    (hf : ∀ i, IsOpenEmbedding (f i)) : IsOpenEmbedding (Pi.map f) :=
  ⟨.piMap fun i ↦ (hf i).1, by simpa using isOpen_set_pi Set.finite_univ fun i _ ↦ (hf i).2⟩

theorem mem_nhds_of_pi_mem_nhds {I : Set ι} {s : ∀ i, Set (A i)} (a : ∀ i, A i) (hs : I.pi s ∈ 𝓝 a)
#print axioms mem_nhds_of_pi_mem_nhds
    {i : ι} (hi : i ∈ I) : s i ∈ 𝓝 (a i) := by
  rw [nhds_pi] at hs; exact mem_of_pi_mem_pi hs hi

theorem set_pi_mem_nhds {i : Set ι} {s : ∀ a, Set (A a)} {x : ∀ a, A a} (hi : i.Finite)
#print axioms set_pi_mem_nhds
    (hs : ∀ a ∈ i, s a ∈ 𝓝 (x a)) : pi i s ∈ 𝓝 x := by
  rw [pi_def, biInter_mem hi]
  exact fun a ha => (continuous_apply a).continuousAt (hs a ha)

theorem set_pi_mem_nhds_iff {I : Set ι} (hI : I.Finite) {s : ∀ i, Set (A i)} (a : ∀ i, A i) :
#print axioms set_pi_mem_nhds_iff
    I.pi s ∈ 𝓝 a ↔ ∀ i : ι, i ∈ I → s i ∈ 𝓝 (a i) := by
  rw [nhds_pi, pi_mem_pi_iff hI]

theorem interior_pi_set {I : Set ι} (hI : I.Finite) {s : ∀ i, Set (A i)} :
#print axioms interior_pi_set
    interior (pi I s) = I.pi fun i => interior (s i) := by
  ext a
  simp only [Set.mem_pi, mem_interior_iff_mem_nhds, set_pi_mem_nhds_iff hI]

theorem exists_finset_piecewise_mem_of_mem_nhds [DecidableEq ι] {s : Set (∀ a, A a)} {x : ∀ a, A a}
#print axioms exists_finset_piecewise_mem_of_mem_nhds
    (hs : s ∈ 𝓝 x) (y : ∀ a, A a) : ∃ I : Finset ι, I.piecewise x y ∈ s := by
  simp only [nhds_pi, Filter.mem_pi'] at hs
  rcases hs with ⟨I, t, htx, hts⟩
  refine ⟨I, hts fun i hi => ?_⟩
  simpa [Finset.mem_coe.1 hi] using mem_of_mem_nhds (htx i)

theorem pi_generateFrom_eq {A : ι → Type*} {g : ∀ a, Set (Set (A a))} :
#print axioms pi_generateFrom_eq
    (@Pi.topologicalSpace ι A fun a => generateFrom (g a)) =
      generateFrom
        { t | ∃ (s : ∀ a, Set (A a)) (i : Finset ι), (∀ a ∈ i, s a ∈ g a) ∧ t = pi (↑i) s } := by
  refine le_antisymm ?_ ?_
  · apply le_generateFrom
    rintro _ ⟨s, i, hi, rfl⟩
    letI := fun a => generateFrom (g a)
    exact isOpen_set_pi i.finite_toSet (fun a ha => GenerateOpen.basic _ (hi a ha))
  · classical
    refine le_iInf fun i => coinduced_le_iff_le_induced.1 <| le_generateFrom fun s hs => ?_
    refine GenerateOpen.basic _ ⟨update (fun i => univ) i s, {i}, ?_⟩
    simp [hs]

theorem pi_eq_generateFrom :
#print axioms pi_eq_generateFrom
    Pi.topologicalSpace =
      generateFrom
        { g | ∃ (s : ∀ a, Set (A a)) (i : Finset ι), (∀ a ∈ i, IsOpen (s a)) ∧ g = pi (↑i) s } :=
  calc Pi.topologicalSpace
  _ = @Pi.topologicalSpace ι A fun _ => generateFrom { s | IsOpen s } := by
    simp only [generateFrom_setOf_isOpen]
  _ = _ := pi_generateFrom_eq

theorem pi_generateFrom_eq_finite {X : ι → Type*} {g : ∀ a, Set (Set (X a))} [Finite ι]
#print axioms pi_generateFrom_eq_finite
    (hg : ∀ a, ⋃₀ g a = univ) :
    (@Pi.topologicalSpace ι X fun a => generateFrom (g a)) =
      generateFrom { t | ∃ s : ∀ a, Set (X a), (∀ a, s a ∈ g a) ∧ t = pi univ s } := by
  cases nonempty_fintype ι
  rw [pi_generateFrom_eq]
  refine le_antisymm (generateFrom_anti ?_) (le_generateFrom ?_)
  · exact fun s ⟨t, ht, Eq⟩ => ⟨t, Finset.univ, by simp [ht, Eq]⟩
  · rintro s ⟨t, i, ht, rfl⟩
    letI := generateFrom { t | ∃ s : ∀ a, Set (X a), (∀ a, s a ∈ g a) ∧ t = pi univ s }
    refine isOpen_iff_forall_mem_open.2 fun f hf => ?_
    choose c hcg hfc using fun a => sUnion_eq_univ_iff.1 (hg a) (f a)
    refine ⟨pi i t ∩ pi ((↑i)ᶜ : Set ι) c, inter_subset_left, ?_, ⟨hf, fun a _ => hfc a⟩⟩
    classical
    rw [← univ_pi_piecewise]
    refine GenerateOpen.basic _ ⟨_, fun a => ?_, rfl⟩
    by_cases a ∈ i <;> simp [*]

theorem induced_to_pi {X : Type*} (f : X → ∀ i, A i) :
#print axioms induced_to_pi
    induced f Pi.topologicalSpace = ⨅ i, induced (f · i) inferInstance := by
  simp_rw [Pi.topologicalSpace, induced_iInf, induced_compose, Function.comp_def]

/-- Suppose `A i` is a family of topological spaces indexed by `i : ι`, and `X` is a type
endowed with a family of maps `f i : X → A i` for every `i : ι`, hence inducing a
map `g : X → Π i, A i`. This lemma shows that infimum of the topologies on `X` induced by
the `f i` as `i : ι` varies is simply the topology on `X` induced by `g : X → Π i, A i`
where `Π i, A i` is endowed with the usual product topology. -/
theorem inducing_iInf_to_pi {X : Type*} (f : ∀ i, X → A i) :
#print axioms inducing_iInf_to_pi
    @IsInducing X (∀ i, A i) (⨅ i, induced (f i) inferInstance) _ fun x i => f i x :=
  letI := ⨅ i, induced (f i) inferInstance; ⟨(induced_to_pi _).symm⟩

variable [Finite ι] [∀ i, DiscreteTopology (A i)]

/-- A finite product of discrete spaces is discrete. -/
instance Pi.discreteTopology : DiscreteTopology (∀ i, A i) :=
  discreteTopology_iff_isOpen_singleton.mpr fun x => by
    rw [← univ_pi_singleton]
    exact isOpen_set_pi finite_univ fun i _ => (isOpen_discrete {x i})

lemma Function.Surjective.isEmbedding_comp {n m : Type*} (f : m → n) (hf : Function.Surjective f) :
#print axioms Function.Surjective.isEmbedding_comp
    IsEmbedding ((· ∘ f) : (n → X) → (m → X)) := by
  refine ⟨isInducing_iff_nhds.mpr fun x ↦ ?_, hf.injective_comp_right⟩
  simp only [nhds_pi, Filter.pi, Filter.comap_iInf, ← hf.iInf_congr, Filter.comap_comap,
    Function.comp_def]

end Pi

section Sigma

variable {ι κ : Type*} {σ : ι → Type*} {τ : κ → Type*} [∀ i, TopologicalSpace (σ i)]
  [∀ k, TopologicalSpace (τ k)] [TopologicalSpace X]

@[continuity, fun_prop]
theorem continuous_sigmaMk {i : ι} : Continuous (@Sigma.mk ι σ i) :=
#print axioms continuous_sigmaMk
  continuous_iSup_rng continuous_coinduced_rng

theorem isOpen_sigma_iff {s : Set (Sigma σ)} : IsOpen s ↔ ∀ i, IsOpen (Sigma.mk i ⁻¹' s) := by
#print axioms isOpen_sigma_iff
  rw [isOpen_iSup_iff]
  rfl

theorem isClosed_sigma_iff {s : Set (Sigma σ)} : IsClosed s ↔ ∀ i, IsClosed (Sigma.mk i ⁻¹' s) := by
#print axioms isClosed_sigma_iff
  simp only [← isOpen_compl_iff, isOpen_sigma_iff, preimage_compl]

theorem isOpenMap_sigmaMk {i : ι} : IsOpenMap (@Sigma.mk ι σ i) := by
#print axioms isOpenMap_sigmaMk
  intro s hs
  rw [isOpen_sigma_iff]
  intro j
  rcases eq_or_ne j i with (rfl | hne)
  · rwa [preimage_image_eq _ sigma_mk_injective]
  · rw [preimage_image_sigmaMk_of_ne hne]
    exact isOpen_empty

theorem isOpen_range_sigmaMk {i : ι} : IsOpen (range (@Sigma.mk ι σ i)) :=
#print axioms isOpen_range_sigmaMk
  isOpenMap_sigmaMk.isOpen_range

theorem isClosedMap_sigmaMk {i : ι} : IsClosedMap (@Sigma.mk ι σ i) := by
#print axioms isClosedMap_sigmaMk
  intro s hs
  rw [isClosed_sigma_iff]
  intro j
  rcases eq_or_ne j i with (rfl | hne)
  · rwa [preimage_image_eq _ sigma_mk_injective]
  · rw [preimage_image_sigmaMk_of_ne hne]
    exact isClosed_empty

theorem isClosed_range_sigmaMk {i : ι} : IsClosed (range (@Sigma.mk ι σ i)) :=
#print axioms isClosed_range_sigmaMk
  isClosedMap_sigmaMk.isClosed_range

lemma Topology.IsOpenEmbedding.sigmaMk {i : ι} : IsOpenEmbedding (@Sigma.mk ι σ i) :=
#print axioms Topology.IsOpenEmbedding.sigmaMk
  .of_continuous_injective_isOpenMap continuous_sigmaMk sigma_mk_injective isOpenMap_sigmaMk

lemma Topology.IsClosedEmbedding.sigmaMk {i : ι} : IsClosedEmbedding (@Sigma.mk ι σ i) :=
#print axioms Topology.IsClosedEmbedding.sigmaMk
  .of_continuous_injective_isClosedMap continuous_sigmaMk sigma_mk_injective isClosedMap_sigmaMk

lemma Topology.IsEmbedding.sigmaMk {i : ι} : IsEmbedding (@Sigma.mk ι σ i) :=
#print axioms Topology.IsEmbedding.sigmaMk
  IsClosedEmbedding.sigmaMk.1

theorem Sigma.nhds_mk (i : ι) (x : σ i) : 𝓝 (⟨i, x⟩ : Sigma σ) = Filter.map (Sigma.mk i) (𝓝 x) :=
#print axioms Sigma.nhds_mk
  (IsOpenEmbedding.sigmaMk.map_nhds_eq x).symm

theorem Sigma.nhds_eq (x : Sigma σ) : 𝓝 x = Filter.map (Sigma.mk x.1) (𝓝 x.2) := by
#print axioms Sigma.nhds_eq
  cases x
  apply Sigma.nhds_mk

theorem comap_sigmaMk_nhds (i : ι) (x : σ i) : comap (Sigma.mk i) (𝓝 ⟨i, x⟩) = 𝓝 x :=
#print axioms comap_sigmaMk_nhds
  (IsEmbedding.sigmaMk.nhds_eq_comap _).symm

theorem isOpen_sigma_fst_preimage (s : Set ι) : IsOpen (Sigma.fst ⁻¹' s : Set (Σ a, σ a)) := by
#print axioms isOpen_sigma_fst_preimage
  rw [← biUnion_of_singleton s, preimage_iUnion₂]
  simp only [← range_sigmaMk]
  exact isOpen_biUnion fun _ _ => isOpen_range_sigmaMk

/-- A map out of a sum type is continuous iff its restriction to each summand is. -/
@[simp]
theorem continuous_sigma_iff {f : Sigma σ → X} :
#print axioms continuous_sigma_iff
    Continuous f ↔ ∀ i, Continuous fun a => f ⟨i, a⟩ := by
  delta instTopologicalSpaceSigma
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

/-- A map out of a sum type is continuous if its restriction to each summand is. -/
@[continuity, fun_prop]
theorem continuous_sigma {f : Sigma σ → X} (hf : ∀ i, Continuous fun a => f ⟨i, a⟩) :
#print axioms continuous_sigma
    Continuous f :=
  continuous_sigma_iff.2 hf

/-- A map defined on a sigma type (a.k.a. the disjoint union of an indexed family of topological
spaces) is inducing iff its restriction to each component is inducing and each the image of each
component under `f` can be separated from the images of all other components by an open set. -/
theorem inducing_sigma {f : Sigma σ → X} :
#print axioms inducing_sigma
    IsInducing f ↔ (∀ i, IsInducing (f ∘ Sigma.mk i)) ∧
      (∀ i, ∃ U, IsOpen U ∧ ∀ x, f x ∈ U ↔ x.1 = i) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h.comp IsEmbedding.sigmaMk.1, fun i ↦ ?_⟩, ?_⟩
  · rcases h.isOpen_iff.1 (isOpen_range_sigmaMk (i := i)) with ⟨U, hUo, hU⟩
    refine ⟨U, hUo, ?_⟩
    simpa [Set.ext_iff] using hU
  · refine fun ⟨h₁, h₂⟩ ↦ isInducing_iff_nhds.2 fun ⟨i, x⟩ ↦ ?_
    rw [Sigma.nhds_mk, (h₁ i).nhds_eq_comap, comp_apply, ← comap_comap, map_comap_of_mem]
    rcases h₂ i with ⟨U, hUo, hU⟩
    filter_upwards [preimage_mem_comap <| hUo.mem_nhds <| (hU _).2 rfl] with y hy
    simpa [hU] using hy

@[simp 1100]
theorem continuous_sigma_map {f₁ : ι → κ} {f₂ : ∀ i, σ i → τ (f₁ i)} :
#print axioms continuous_sigma_map
    Continuous (Sigma.map f₁ f₂) ↔ ∀ i, Continuous (f₂ i) :=
  continuous_sigma_iff.trans <| by
    simp only [Sigma.map, IsEmbedding.sigmaMk.continuous_iff, comp_def]

@[continuity, fun_prop]
theorem Continuous.sigma_map {f₁ : ι → κ} {f₂ : ∀ i, σ i → τ (f₁ i)} (hf : ∀ i, Continuous (f₂ i)) :
#print axioms Continuous.sigma_map
    Continuous (Sigma.map f₁ f₂) :=
  continuous_sigma_map.2 hf

theorem isOpenMap_sigma {f : Sigma σ → X} : IsOpenMap f ↔ ∀ i, IsOpenMap fun a => f ⟨i, a⟩ := by
#print axioms isOpenMap_sigma
  simp only [isOpenMap_iff_nhds_le, Sigma.forall, Sigma.nhds_eq, map_map, comp_def]

theorem isOpenMap_sigma_map {f₁ : ι → κ} {f₂ : ∀ i, σ i → τ (f₁ i)} :
#print axioms isOpenMap_sigma_map
    IsOpenMap (Sigma.map f₁ f₂) ↔ ∀ i, IsOpenMap (f₂ i) :=
  isOpenMap_sigma.trans <|
    forall_congr' fun i => (@IsOpenEmbedding.sigmaMk _ _ _ (f₁ i)).isOpenMap_iff.symm

lemma Topology.isInducing_sigmaMap {f₁ : ι → κ} {f₂ : ∀ i, σ i → τ (f₁ i)}
#print axioms Topology.isInducing_sigmaMap
    (h₁ : Injective f₁) : IsInducing (Sigma.map f₁ f₂) ↔ ∀ i, IsInducing (f₂ i) := by
  simp only [isInducing_iff_nhds, Sigma.forall, Sigma.nhds_mk, Sigma.map_mk,
    ← map_sigma_mk_comap h₁, map_inj sigma_mk_injective]

lemma Topology.isEmbedding_sigmaMap {f₁ : ι → κ} {f₂ : ∀ i, σ i → τ (f₁ i)}
#print axioms Topology.isEmbedding_sigmaMap
    (h : Injective f₁) : IsEmbedding (Sigma.map f₁ f₂) ↔ ∀ i, IsEmbedding (f₂ i) := by
  simp only [isEmbedding_iff, isInducing_sigmaMap h, forall_and,
    h.sigma_map_iff]

lemma Topology.isOpenEmbedding_sigmaMap {f₁ : ι → κ} {f₂ : ∀ i, σ i → τ (f₁ i)} (h : Injective f₁) :
#print axioms Topology.isOpenEmbedding_sigmaMap
    IsOpenEmbedding (Sigma.map f₁ f₂) ↔ ∀ i, IsOpenEmbedding (f₂ i) := by
  simp only [isOpenEmbedding_iff_isEmbedding_isOpenMap, isOpenMap_sigma_map, isEmbedding_sigmaMap h,
    forall_and]

end Sigma

section ULift

theorem ULift.isOpen_iff [TopologicalSpace X] {s : Set (ULift.{v} X)} :
#print axioms ULift.isOpen_iff
    IsOpen s ↔ IsOpen (ULift.up ⁻¹' s) := by
  rw [ULift.topologicalSpace, ← Equiv.ulift_apply, ← Equiv.ulift.coinduced_symm, ← isOpen_coinduced]

theorem ULift.isClosed_iff [TopologicalSpace X] {s : Set (ULift.{v} X)} :
#print axioms ULift.isClosed_iff
    IsClosed s ↔ IsClosed (ULift.up ⁻¹' s) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, isOpen_iff, preimage_compl]

@[continuity, fun_prop]
theorem continuous_uliftDown [TopologicalSpace X] : Continuous (ULift.down : ULift.{v, u} X → X) :=
#print axioms continuous_uliftDown
  continuous_induced_dom

@[continuity, fun_prop]
theorem continuous_uliftUp [TopologicalSpace X] : Continuous (ULift.up : X → ULift.{v, u} X) :=
#print axioms continuous_uliftUp
  continuous_induced_rng.2 continuous_id

@[continuity, fun_prop]
theorem continuous_uliftMap [TopologicalSpace X] [TopologicalSpace Y]
#print axioms continuous_uliftMap
    (f : X → Y) (hf : Continuous f) :
    Continuous (ULift.map f : ULift.{u'} X → ULift.{v'} Y) := by
  change Continuous (ULift.up ∘ f ∘ ULift.down)
  fun_prop

@[fun_prop]
lemma Topology.IsEmbedding.uliftDown [TopologicalSpace X] :
#print axioms Topology.IsEmbedding.uliftDown
    IsEmbedding (ULift.down : ULift.{v, u} X → X) := ⟨⟨rfl⟩, ULift.down_injective⟩

@[fun_prop]
lemma Topology.IsClosedEmbedding.uliftDown [TopologicalSpace X] :
#print axioms Topology.IsClosedEmbedding.uliftDown
    IsClosedEmbedding (ULift.down : ULift.{v, u} X → X) :=
  ⟨.uliftDown, by simp only [ULift.down_surjective.range_eq, isClosed_univ]⟩

instance [TopologicalSpace X] [DiscreteTopology X] : DiscreteTopology (ULift X) :=
  IsEmbedding.uliftDown.discreteTopology

end ULift

section Monad

variable [TopologicalSpace X] {s : Set X} {t : Set s}

theorem IsOpen.trans (ht : IsOpen t) (hs : IsOpen s) : IsOpen (t : Set X) := by
#print axioms IsOpen.trans
  rcases isOpen_induced_iff.mp ht with ⟨s', hs', rfl⟩
  rw [Subtype.image_preimage_coe]
  exact hs.inter hs'

theorem IsClosed.trans (ht : IsClosed t) (hs : IsClosed s) : IsClosed (t : Set X) := by
#print axioms IsClosed.trans
  rcases isClosed_induced_iff.mp ht with ⟨s', hs', rfl⟩
  rw [Subtype.image_preimage_coe]
  exact hs.inter hs'

end Monad

section NhdsSet
variable [TopologicalSpace X] [TopologicalSpace Y]
  {s : Set X} {t : Set Y}

/-- The product of a neighborhood of `s` and a neighborhood of `t` is a neighborhood of `s ×ˢ t`,
formulated in terms of a filter inequality. -/
theorem nhdsSet_prod_le (s : Set X) (t : Set Y) : 𝓝ˢ (s ×ˢ t) ≤ 𝓝ˢ s ×ˢ 𝓝ˢ t :=
#print axioms nhdsSet_prod_le
  ((hasBasis_nhdsSet _).prod (hasBasis_nhdsSet _)).ge_iff.2 fun (_u, _v) ⟨⟨huo, hsu⟩, hvo, htv⟩ ↦
    (huo.prod hvo).mem_nhdsSet.2 <| prod_mono hsu htv

theorem Filter.eventually_nhdsSet_prod_iff {p : X × Y → Prop} :
#print axioms Filter.eventually_nhdsSet_prod_iff
    (∀ᶠ q in 𝓝ˢ (s ×ˢ t), p q) ↔
      ∀ x ∈ s, ∀ y ∈ t,
          ∃ px : X → Prop, (∀ᶠ x' in 𝓝 x, px x') ∧ ∃ py : Y → Prop, (∀ᶠ y' in 𝓝 y, py y') ∧
            ∀ {x : X}, px x → ∀ {y : Y}, py y → p (x, y) := by
  simp_rw [eventually_nhdsSet_iff_forall, forall_prod_set, nhds_prod_eq, eventually_prod_iff]

theorem Filter.Eventually.prod_nhdsSet {p : X × Y → Prop} {px : X → Prop} {py : Y → Prop}
#print axioms Filter.Eventually.prod_nhdsSet
    (hp : ∀ {x : X}, px x → ∀ {y : Y}, py y → p (x, y)) (hs : ∀ᶠ x in 𝓝ˢ s, px x)
    (ht : ∀ᶠ y in 𝓝ˢ t, py y) : ∀ᶠ q in 𝓝ˢ (s ×ˢ t), p q :=
  nhdsSet_prod_le _ _ (mem_of_superset (prod_mem_prod hs ht) fun _ ⟨hx, hy⟩ ↦ hp hx hy)

end NhdsSet

#print axioms instTopologicalSpaceQuotient
#print axioms instTopologicalSpaceSigma
#print axioms Pi.topologicalSpace
#print axioms ULift.topologicalSpace
#print axioms continuous_ofMul
#print axioms continuous_toMul
#print axioms continuous_ofAdd
#print axioms continuous_toAdd
#print axioms isOpenMap_ofMul
#print axioms isOpenMap_toMul
#print axioms isOpenMap_ofAdd
#print axioms isOpenMap_toAdd
#print axioms isClosedMap_ofMul
#print axioms isClosedMap_toMul
#print axioms isClosedMap_ofAdd
#print axioms isClosedMap_toAdd
#print axioms nhds_ofMul
#print axioms nhds_ofAdd
#print axioms nhds_toMul
#print axioms nhds_toAdd
#print axioms OrderDual.instTopologicalSpace
#print axioms OrderDual.instDiscreteTopology
#print axioms continuous_toDual
#print axioms continuous_ofDual
#print axioms isOpenMap_toDual
#print axioms isOpenMap_ofDual
#print axioms isClosedMap_toDual
#print axioms isClosedMap_ofDual
#print axioms nhds_toDual
#print axioms nhds_ofDual
#print axioms OrderDual.instNeBotNhdsWithinIoi
#print axioms OrderDual.instNeBotNhdsWithinIio
#print axioms Quotient.preimage_mem_nhds
#print axioms Dense.quotient
#print axioms DenseRange.quotient
#print axioms continuous_map_of_le
#print axioms continuous_map_sInf
#print axioms Sum.discreteTopology
#print axioms Sigma.discreteTopology
#print axioms mem_nhds_subtype
#print axioms nhds_subtype
#print axioms nhds_subtype_eq_comap_nhdsWithin
#print axioms nhdsWithin_subtype_eq_bot_iff
#print axioms nhds_ne_subtype_eq_bot_iff
#print axioms nhds_ne_subtype_neBot_iff
#print axioms IsDiscrete
#print axioms isDiscrete_iff_discreteTopology
#print axioms SetLike.isDiscrete_iff_discreteTopology
#print axioms DiscreteTopology.isDiscrete
#print axioms CofiniteTopology
#print axioms of
#print axioms isOpen_iff
#print axioms isOpen_iff'
#print axioms isClosed_iff
#print axioms nhds_eq
#print axioms mem_nhds_iff
#print axioms MapClusterPt.curry_prodMap
#print axioms MapClusterPt.prodMap
#print axioms continuous_bool_rng
#print axioms Topology.IsInducing.subtypeVal
#print axioms Topology.IsInducing.of_codRestrict
#print axioms Topology.IsEmbedding.subtypeVal
#print axioms Topology.IsClosedEmbedding.subtypeVal
#print axioms continuous_subtype_val
#print axioms Continuous.subtype_val
#print axioms IsOpen.isOpenEmbedding_subtypeVal
#print axioms IsOpen.isOpenMap_subtype_val
#print axioms IsOpenMap.restrict
#print axioms IsClosed.isClosedEmbedding_subtypeVal
#print axioms IsClosed.isClosedMap_subtype_val
#print axioms IsClosedMap.restrict
#print axioms Continuous.subtype_mk
#print axioms IsOpenMap.subtype_mk
#print axioms IsClosedMap.subtype_mk
#print axioms Continuous.subtype_coind
#print axioms IsOpenMap.subtype_coind
#print axioms IsClosedMap.subtype_coind
#print axioms Continuous.subtype_map
#print axioms IsOpenMap.subtype_map
#print axioms IsClosedMap.subtype_map
#print axioms continuous_inclusion
#print axioms IsOpen.isOpenMap_inclusion
#print axioms IsClosed.isClosedMap_inclusion
#print axioms continuous_rangeFactorization_iff
#print axioms Continuous.rangeFactorization
#print axioms continuousAt_subtype_val
#print axioms Homeomorph.ofEqSubtypes
#print axioms Homeomorph.ofEqSubtypes_toEquiv
#print axioms Subtype.dense_iff
#print axioms denseRange_inclusion_iff
#print axioms map_nhds_subtype_val
#print axioms map_nhds_subtype_coe_eq_nhds
#print axioms nhds_subtype_eq_comap
#print axioms tendsto_subtype_rng
#print axioms closure_subtype
#print axioms continuousAt_codRestrict_iff
#print axioms ContinuousAt.restrict
#print axioms ContinuousAt.restrictPreimage
#print axioms Continuous.codRestrict
#print axioms IsOpenMap.codRestrict
#print axioms IsClosedMap.codRestrict
#print axioms Continuous.restrict
#print axioms IsOpenMap.mapsToRestrict
#print axioms IsClosedMap.mapsToRestrict
#print axioms Continuous.restrictPreimage
#print axioms Topology.IsEmbedding.restrict
#print axioms Topology.IsOpenEmbedding.restrict
#print axioms Topology.IsInducing.codRestrict
#print axioms Topology.IsEmbedding.codRestrict
#print axioms Topology.IsEmbedding.inclusion
#print axioms Topology.IsOpenEmbedding.inclusion
#print axioms Topology.IsClosedEmbedding.inclusion
#print axioms DiscreteTopology.of_subset
#print axioms IsDiscrete.mono
#print axioms DiscreteTopology.preimage_of_continuous_injective
#print axioms Topology.IsQuotientMap.restrictPreimage_isOpen
#print axioms isClosed_preimage_val
#print axioms frontier_inter_open_inter
#print axioms IsOpen.preimage_val
#print axioms exists_open_dense_of_open_dense_subtype
#print axioms IsClosed.preimage_val
#print axioms isQuotientMap_quot_mk
#print axioms continuous_quot_mk
#print axioms continuous_quot_lift
#print axioms isQuotientMap_quotient_mk'
#print axioms continuous_quotient_mk'
#print axioms Continuous.quotient_lift
#print axioms Continuous.quotient_liftOn'
#print axioms Continuous.quotient_map'
#print axioms continuous_pi_iff
#print axioms continuous_pi
#print axioms continuous_apply
#print axioms continuous_apply_apply
#print axioms continuousAt_apply
#print axioms Filter.Tendsto.apply_nhds
#print axioms Continuous.piMap
#print axioms nhds_pi
#print axioms IsOpenMap.piMap
#print axioms IsOpenQuotientMap.piMap
#print axioms tendsto_pi_nhds
#print axioms continuousAt_pi
#print axioms continuousAt_pi'
#print axioms ContinuousAt.piMap
#print axioms Topology.IsInducing.piMap
#print axioms Topology.IsEmbedding.piMap
#print axioms Pi.continuous_precomp'
#print axioms Pi.continuous_precomp
#print axioms Pi.continuous_postcomp'
#print axioms Pi.continuous_postcomp
#print axioms Pi.induced_precomp'
#print axioms Pi.induced_precomp
#print axioms Homeomorph.piCurry
#print axioms Pi.continuous_restrict
#print axioms Pi.continuous_restrict
#print axioms Finset.continuous_restrict
#print axioms Finset.continuous_restrict
#print axioms Pi.continuous_restrict_apply
#print axioms Pi.continuous_restrict
#print axioms Finset.continuous_restrict_apply
#print axioms Finset.continuous_restrict
#print axioms Pi.induced_restrict
#print axioms Pi.induced_restrict_sUnion
#print axioms Filter.Tendsto.update
#print axioms ContinuousAt.update
#print axioms Continuous.update
#print axioms continuous_update
#print axioms continuous_mulSingle
#print axioms Filter.Tendsto.finCons
#print axioms ContinuousAt.finCons
#print axioms Continuous.finCons
#print axioms Filter.Tendsto.matrixVecCons
#print axioms ContinuousAt.matrixVecCons
#print axioms Continuous.matrixVecCons
#print axioms Filter.Tendsto.finSnoc
#print axioms ContinuousAt.finSnoc
#print axioms Continuous.finSnoc
#print axioms Filter.Tendsto.finInsertNth
#print axioms ContinuousAt.finInsertNth
#print axioms Continuous.finInsertNth
#print axioms Filter.Tendsto.finInit
#print axioms ContinuousAt.finInit
#print axioms Continuous.finInit
#print axioms Filter.Tendsto.finTail
#print axioms ContinuousAt.finTail
#print axioms Continuous.finTail
#print axioms isOpen_set_pi
#print axioms isOpen_pi_iff
#print axioms isOpen_pi_iff'
#print axioms isClosed_set_pi
#print axioms Topology.IsClosedEmbedding.piMap
#print axioms Topology.IsOpenEmbedding.piMap
#print axioms mem_nhds_of_pi_mem_nhds
#print axioms set_pi_mem_nhds
#print axioms set_pi_mem_nhds_iff
#print axioms interior_pi_set
#print axioms exists_finset_piecewise_mem_of_mem_nhds
#print axioms pi_generateFrom_eq
#print axioms pi_eq_generateFrom
#print axioms pi_generateFrom_eq_finite
#print axioms induced_to_pi
#print axioms inducing_iInf_to_pi
#print axioms Pi.discreteTopology
#print axioms Function.Surjective.isEmbedding_comp
#print axioms continuous_sigmaMk
#print axioms isOpen_sigma_iff
#print axioms isClosed_sigma_iff
#print axioms isOpenMap_sigmaMk
#print axioms isOpen_range_sigmaMk
#print axioms isClosedMap_sigmaMk
#print axioms isClosed_range_sigmaMk
#print axioms Topology.IsOpenEmbedding.sigmaMk
#print axioms Topology.IsClosedEmbedding.sigmaMk
#print axioms Topology.IsEmbedding.sigmaMk
#print axioms Sigma.nhds_mk
#print axioms Sigma.nhds_eq
#print axioms comap_sigmaMk_nhds
#print axioms isOpen_sigma_fst_preimage
#print axioms continuous_sigma_iff
#print axioms continuous_sigma
#print axioms inducing_sigma
#print axioms continuous_sigma_map
#print axioms Continuous.sigma_map
#print axioms isOpenMap_sigma
#print axioms isOpenMap_sigma_map
#print axioms Topology.isInducing_sigmaMap
#print axioms Topology.isEmbedding_sigmaMap
#print axioms Topology.isOpenEmbedding_sigmaMap
#print axioms ULift.isOpen_iff
#print axioms ULift.isClosed_iff
#print axioms continuous_uliftDown
#print axioms continuous_uliftUp
#print axioms continuous_uliftMap
#print axioms Topology.IsEmbedding.uliftDown
#print axioms Topology.IsClosedEmbedding.uliftDown
#print axioms IsOpen.trans
#print axioms IsClosed.trans
#print axioms nhdsSet_prod_le
#print axioms Filter.eventually_nhdsSet_prod_iff
#print axioms Filter.Eventually.prod_nhdsSet
