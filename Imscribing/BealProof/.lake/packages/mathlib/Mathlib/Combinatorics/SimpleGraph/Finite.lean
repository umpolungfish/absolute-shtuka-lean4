/-
Copyright (c) 2020 Aaron Anderson, Jalex Stark, Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson, Jalex Stark, Kyle Miller, Alena Gusakov
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Sym.Card

/-!
# Definitions for finite and locally finite graphs

This file defines finite versions of `edgeSet`, `neighborSet` and `incidenceSet` and proves some
of their basic properties. It also defines the notion of a locally finite graph, which is one
whose vertices have finite degree.

The design for finiteness is that each definition takes the smallest finiteness assumption
necessary. For example, `SimpleGraph.neighborFinset v` only requires that `v` have
finitely many neighbors.

## Main definitions

* `SimpleGraph.edgeFinset` is the `Finset` of edges in a graph, if `edgeSet` is finite
* `SimpleGraph.neighborFinset` is the `Finset` of vertices adjacent to a given vertex,
  if `neighborSet` is finite
* `SimpleGraph.incidenceFinset` is the `Finset` of edges containing a given vertex,
  if `incidenceSet` is finite

## Naming conventions

If the vertex type of a graph is finite, we refer to its cardinality as `CardVerts`
or `card_verts`.

## Implementation notes

* A locally finite graph is one with instances `Π v, Fintype (G.neighborSet v)`.
* Given instances `DecidableRel G.Adj` and `Fintype V`, then the graph
  is locally finite, too.
-/

@[expose] public section


open Finset Function

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) {e : Sym2 V}

section EdgeFinset

variable {G₁ G₂ : SimpleGraph V} [Fintype G.edgeSet] [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]

/-- The `edgeSet` of the graph as a `Finset`. -/
def edgeFinset : Finset (Sym2 V) :=
  Set.toFinset G.edgeSet

@[simp, norm_cast]
theorem coe_edgeFinset : (G.edgeFinset : Set (Sym2 V)) = G.edgeSet :=
#print axioms coe_edgeFinset
  Set.coe_toFinset _

variable {G}

@[simp]
theorem mem_edgeFinset : e ∈ G.edgeFinset ↔ e ∈ G.edgeSet :=
#print axioms mem_edgeFinset
  Set.mem_toFinset

theorem not_isDiag_of_mem_edgeFinset : e ∈ G.edgeFinset → ¬e.IsDiag :=
#print axioms not_isDiag_of_mem_edgeFinset
  not_isDiag_of_mem_edgeSet _ ∘ mem_edgeFinset.1

/-- Mapping an edge to a finite set produces a finset of size `2`. -/
theorem card_toFinset_mem_edgeFinset [DecidableEq V] (e : G.edgeFinset) :
#print axioms card_toFinset_mem_edgeFinset
    (e : Sym2 V).toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeFinset e.prop)

@[simp]
theorem edgeFinset_inj : G₁.edgeFinset = G₂.edgeFinset ↔ G₁ = G₂ := by simp [edgeFinset]
#print axioms edgeFinset_inj

@[simp]
theorem edgeFinset_subset_edgeFinset : G₁.edgeFinset ⊆ G₂.edgeFinset ↔ G₁ ≤ G₂ := by
#print axioms edgeFinset_subset_edgeFinset
  simp [edgeFinset]

@[simp]
theorem edgeFinset_ssubset_edgeFinset : G₁.edgeFinset ⊂ G₂.edgeFinset ↔ G₁ < G₂ := by
#print axioms edgeFinset_ssubset_edgeFinset
  simp [edgeFinset]

@[mono, gcongr] alias ⟨_, edgeFinset_mono⟩ := edgeFinset_subset_edgeFinset

@[mono, gcongr]
alias ⟨_, edgeFinset_strict_mono⟩ := edgeFinset_ssubset_edgeFinset

@[simp]
theorem edgeFinset_bot : (⊥ : SimpleGraph V).edgeFinset = ∅ := by simp [edgeFinset]
#print axioms edgeFinset_bot

@[simp]
theorem edgeFinset_sup [Fintype (edgeSet (G₁ ⊔ G₂))] [DecidableEq V] :
#print axioms edgeFinset_sup
    (G₁ ⊔ G₂).edgeFinset = G₁.edgeFinset ∪ G₂.edgeFinset := by simp [edgeFinset]

@[simp]
theorem edgeFinset_inf [DecidableEq V] : (G₁ ⊓ G₂).edgeFinset = G₁.edgeFinset ∩ G₂.edgeFinset := by
#print axioms edgeFinset_inf
  simp [edgeFinset]

@[simp]
theorem edgeFinset_sdiff [DecidableEq V] :
#print axioms edgeFinset_sdiff
    (G₁ \ G₂).edgeFinset = G₁.edgeFinset \ G₂.edgeFinset := by simp [edgeFinset]

@[simp]
lemma disjoint_edgeFinset : Disjoint G₁.edgeFinset G₂.edgeFinset ↔ Disjoint G₁ G₂ := by
#print axioms disjoint_edgeFinset
  simp_rw [← Finset.disjoint_coe, coe_edgeFinset, disjoint_edgeSet]

@[simp]
lemma edgeFinset_eq_empty : G.edgeFinset = ∅ ↔ G = ⊥ := by
#print axioms edgeFinset_eq_empty
  rw [← edgeFinset_bot, edgeFinset_inj]

@[simp]
lemma edgeFinset_nonempty : G.edgeFinset.Nonempty ↔ G ≠ ⊥ := by
#print axioms edgeFinset_nonempty
  rw [Finset.nonempty_iff_ne_empty, edgeFinset_eq_empty.ne]

theorem edgeFinset_card : #G.edgeFinset = Fintype.card G.edgeSet :=
#print axioms edgeFinset_card
  Set.toFinset_card _

@[simp]
theorem card_edgeSet : Fintype.card G.edgeSet = #G.edgeFinset :=
#print axioms card_edgeSet
  .symm <| Set.toFinset_card _

theorem edgeSet_univ_card : #(univ : Finset G.edgeSet) = #G.edgeFinset := by
#print axioms edgeSet_univ_card
  simp

variable [Fintype V]

@[simp]
theorem edgeFinset_top [DecidableEq V] :
#print axioms edgeFinset_top
    (⊤ : SimpleGraph V).edgeFinset = Sym2.diagSetᶜ.toFinset := by simp [← coe_inj]

/-- The complete graph on `n` vertices has `n.choose 2` edges. -/
theorem card_edgeFinset_top_eq_card_choose_two [DecidableEq V] :
#print axioms card_edgeFinset_top_eq_card_choose_two
    #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
  simp_rw [edgeFinset, Set.toFinset_card, edgeSet_top, ← Sym2.card_diagSet_compl]

/-- Any graph on `n` vertices has at most `n.choose 2` edges. -/
theorem card_edgeFinset_le_card_choose_two : #G.edgeFinset ≤ (Fintype.card V).choose 2 := by
#print axioms card_edgeFinset_le_card_choose_two
  classical
  rw [← card_edgeFinset_top_eq_card_choose_two]
  exact card_le_card (edgeFinset_mono le_top)

end EdgeFinset

section FiniteAt

/-!
## Finiteness at a vertex

This section contains definitions and lemmas concerning vertices that
have finitely many adjacent vertices.  We denote this condition by
`Fintype (G.neighborSet v)`.

We define `G.neighborFinset v` to be the `Finset` version of `G.neighborSet v`.
Use `neighborFinset_eq_filter` to rewrite this definition as a `Finset.filter` expression.
-/

variable (v) [Fintype (G.neighborSet v)]

/-- `G.neighborFinset v` is the `Finset` version of `G.neighborSet v` in case `G` is
locally finite at `v`. -/
def neighborFinset : Finset V :=
  (G.neighborSet v).toFinset

theorem neighborFinset_def : G.neighborFinset v = (G.neighborSet v).toFinset :=
#print axioms neighborFinset_def
  rfl

@[simp, norm_cast]
theorem coe_neighborFinset : (G.neighborFinset v : Set V) = G.neighborSet v :=
#print axioms coe_neighborFinset
  Set.coe_toFinset _

@[simp]
theorem mem_neighborFinset (w : V) : w ∈ G.neighborFinset v ↔ G.Adj v w :=
#print axioms mem_neighborFinset
  Set.mem_toFinset

theorem notMem_neighborFinset_self : v ∉ G.neighborFinset v := by simp
#print axioms notMem_neighborFinset_self

theorem neighborFinset_disjoint_singleton : Disjoint (G.neighborFinset v) {v} :=
#print axioms neighborFinset_disjoint_singleton
  Finset.disjoint_singleton_right.mpr <| notMem_neighborFinset_self _ _

theorem singleton_disjoint_neighborFinset : Disjoint {v} (G.neighborFinset v) :=
#print axioms singleton_disjoint_neighborFinset
  Finset.disjoint_singleton_left.mpr <| notMem_neighborFinset_self _ _

/-- `G.degree v` is the number of vertices adjacent to `v`. -/
def degree : ℕ := #(G.neighborFinset v)

@[simp]
theorem card_neighborFinset_eq_degree : #(G.neighborFinset v) = G.degree v := rfl
#print axioms card_neighborFinset_eq_degree

@[simp]
theorem card_neighborSet_eq_degree : Fintype.card (G.neighborSet v) = G.degree v :=
#print axioms card_neighborSet_eq_degree
  (Set.toFinset_card _).symm

theorem degree_pos_iff_exists_adj : 0 < G.degree v ↔ ∃ w, G.Adj v w := by
#print axioms degree_pos_iff_exists_adj
  simp only [degree, card_pos, Finset.Nonempty, mem_neighborFinset]

variable {G v} in
theorem degree_pos_iff_nonempty : 0 < G.degree v ↔ (G.neighborSet v).Nonempty :=
#print axioms degree_pos_iff_nonempty
  G.degree_pos_iff_exists_adj v

variable {G v} in
theorem Adj.degree_pos_left {w : V} (h : G.Adj v w) : 0 < G.degree v :=
#print axioms Adj.degree_pos_left
  G.degree_pos_iff_nonempty.mpr ⟨_, h⟩

variable {G v} in
theorem Adj.degree_pos_right {w : V} (h : G.Adj w v) : 0 < G.degree v :=
#print axioms Adj.degree_pos_right
  h.symm.degree_pos_left

theorem degree_pos_iff_mem_support : 0 < G.degree v ↔ v ∈ G.support := by
#print axioms degree_pos_iff_mem_support
  rw [G.degree_pos_iff_exists_adj v, mem_support]

theorem degree_eq_zero_iff_notMem_support : G.degree v = 0 ↔ v ∉ G.support := by
#print axioms degree_eq_zero_iff_notMem_support
  rw [← G.degree_pos_iff_mem_support v, Nat.pos_iff_ne_zero, not_ne_iff]

@[simp]
theorem degree_eq_zero_of_subsingleton {G : SimpleGraph V} (v : V) [Fintype (G.neighborSet v)]
#print axioms degree_eq_zero_of_subsingleton
    [Subsingleton V] : G.degree v = 0 := by
  have := G.degree_pos_iff_exists_adj v
  simp_all [subsingleton_iff_forall_eq v]

theorem degree_eq_one_iff_existsUnique_adj {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)] :
#print axioms degree_eq_one_iff_existsUnique_adj
    G.degree v = 1 ↔ ∃! w : V, G.Adj v w := by
  rw [degree, Finset.card_eq_one, Finset.singleton_iff_unique_mem]
  simp only [mem_neighborFinset]

theorem nontrivial_of_degree_ne_zero {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)]
#print axioms nontrivial_of_degree_ne_zero
    (h : G.degree v ≠ 0) : Nontrivial V := by
  by_contra!
  simp_all [degree_eq_zero_of_subsingleton]

theorem degree_compl [Fintype (Gᶜ.neighborSet v)] [Fintype V] :
#print axioms degree_compl
    Gᶜ.degree v = Fintype.card V - 1 - G.degree v := by
  classical
    rw [← card_neighborSet_union_compl_neighborSet G v, Set.toFinset_union]
    simp [card_union_of_disjoint (Set.disjoint_toFinset.mpr (compl_neighborSet_disjoint G v))]

instance incidenceSetFintype [DecidableEq V] : Fintype (G.incidenceSet v) :=
  Fintype.ofEquiv (G.neighborSet v) (G.incidenceSetEquivNeighborSet v).symm

/-- This is the `Finset` version of `incidenceSet`. -/
def incidenceFinset [DecidableEq V] : Finset (Sym2 V) :=
  (G.incidenceSet v).toFinset

@[simp]
theorem card_incidenceSet_eq_degree [DecidableEq V] :
#print axioms card_incidenceSet_eq_degree
    Fintype.card (G.incidenceSet v) = G.degree v := by
  rw [Fintype.card_congr (G.incidenceSetEquivNeighborSet v)]
  simp

@[simp, norm_cast]
theorem coe_incidenceFinset [DecidableEq V] :
#print axioms coe_incidenceFinset
    (G.incidenceFinset v : Set (Sym2 V)) = G.incidenceSet v := by
  simp [incidenceFinset]

@[simp]
theorem card_incidenceFinset_eq_degree [DecidableEq V] : #(G.incidenceFinset v) = G.degree v := by
#print axioms card_incidenceFinset_eq_degree
  rw [← G.card_incidenceSet_eq_degree]
  apply Set.toFinset_card

@[simp]
theorem mem_incidenceFinset [DecidableEq V] (e : Sym2 V) :
#print axioms mem_incidenceFinset
    e ∈ G.incidenceFinset v ↔ e ∈ G.incidenceSet v :=
  Set.mem_toFinset

theorem incidenceFinset_eq_filter [DecidableEq V] [Fintype G.edgeSet] :
#print axioms incidenceFinset_eq_filter
    G.incidenceFinset v = {e ∈ G.edgeFinset | v ∈ e} := by
  ext e
  induction e
  simp [mk'_mem_incidenceSet_iff]

theorem incidenceFinset_subset [DecidableEq V] [Fintype G.edgeSet] :
#print axioms incidenceFinset_subset
    G.incidenceFinset v ⊆ G.edgeFinset :=
  Set.toFinset_subset_toFinset.mpr (G.incidenceSet_subset v)

/-- The degree of a vertex is at most the number of edges. -/
theorem degree_le_card_edgeFinset [Fintype G.edgeSet] :
#print axioms degree_le_card_edgeFinset
    G.degree v ≤ #G.edgeFinset := by
  classical
  rw [← card_incidenceFinset_eq_degree]
  exact card_le_card (G.incidenceFinset_subset v)

variable {G v}

/-- If `G ≤ H` then `G.degree v ≤ H.degree v` for any vertex `v`. -/
lemma degree_le_of_le {H : SimpleGraph V} [Fintype (H.neighborSet v)] (hle : G ≤ H) :
#print axioms degree_le_of_le
    G.degree v ≤ H.degree v := by
  simp_rw [← card_neighborSet_eq_degree]
  exact Set.card_le_card fun v hv => hle hv

end FiniteAt

section LocallyFinite

/-- A graph is locally finite if every vertex has a finite neighbor set. -/
abbrev LocallyFinite :=
  ∀ v : V, Fintype (G.neighborSet v)

variable [LocallyFinite G]

/-- A locally finite simple graph is regular of degree `d` if every vertex has degree `d`. -/
def IsRegularOfDegree (d : ℕ) : Prop :=
  ∀ v : V, G.degree v = d

variable {G}

theorem IsRegularOfDegree.degree_eq {d : ℕ} (h : G.IsRegularOfDegree d) (v : V) : G.degree v = d :=
#print axioms IsRegularOfDegree.degree_eq
  h v

theorem IsRegularOfDegree.compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
#print axioms IsRegularOfDegree.compl
    {k : ℕ} (h : G.IsRegularOfDegree k) : Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - k) := by
  intro v
  rw [degree_compl, h v]

end LocallyFinite

section Finite

variable [Fintype V]

instance neighborSetFintype [DecidableRel G.Adj] (v : V) : Fintype (G.neighborSet v) :=
  @Subtype.fintype _ (· ∈ G.neighborSet v)
    (by
      simp_rw [mem_neighborSet]
      infer_instance)
    _

theorem neighborFinset_eq_filter {v : V} [DecidableRel G.Adj] :
#print axioms neighborFinset_eq_filter
    G.neighborFinset v = ({w | G.Adj v w} : Finset _) := by ext; simp

theorem neighborFinset_compl [DecidableEq V] [DecidableRel G.Adj] (v : V) :
#print axioms neighborFinset_compl
    Gᶜ.neighborFinset v = (G.neighborFinset v)ᶜ \ {v} := by
  simp only [neighborFinset, neighborSet_compl, Set.toFinset_diff, Set.toFinset_compl,
    Set.toFinset_singleton]

@[simp]
theorem complete_graph_degree [DecidableEq V] (v : V) :
#print axioms complete_graph_degree
    (completeGraph V).degree v = Fintype.card V - 1 := by
  simp_rw [degree, neighborFinset_eq_filter, top_adj, filter_ne]
  rw [card_erase_of_mem (mem_univ v), card_univ]

@[simp]
theorem bot_degree (v : V) : (⊥ : SimpleGraph V).degree v = 0 := by
#print axioms bot_degree
  simp_rw [degree, neighborFinset_eq_filter, bot_adj, filter_false]
  exact Finset.card_empty

theorem IsRegularOfDegree.top [DecidableEq V] :
#print axioms IsRegularOfDegree.top
    (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := by
  intro v
  simp

/-- The minimum degree of all vertices (and `0` if there are no vertices).
The key properties of this are given in `exists_minimal_degree_vertex`, `minDegree_le_degree`
and `le_minDegree_of_forall_le_degree`. -/
def minDegree [DecidableRel G.Adj] : ℕ :=
  WithTop.untopD 0 (univ.image fun v => G.degree v).min

/-- There exists a vertex of minimal degree. Note the assumption of being nonempty is necessary, as
the lemma implies there exists a vertex. -/
theorem exists_minimal_degree_vertex [DecidableRel G.Adj] [Nonempty V] :
#print axioms exists_minimal_degree_vertex
    ∃ v, G.minDegree = G.degree v := by
  obtain ⟨t, ht : _ = _⟩ := min_of_nonempty (univ_nonempty.image fun v => G.degree v)
  obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_of_min ht)
  exact ⟨v, by simp [minDegree, ht]⟩

/-- The minimum degree in the graph is at most the degree of any particular vertex. -/
theorem minDegree_le_degree [DecidableRel G.Adj] (v : V) : G.minDegree ≤ G.degree v := by
#print axioms minDegree_le_degree
  obtain ⟨t, ht⟩ := Finset.min_of_mem (mem_image_of_mem (fun v => G.degree v) (mem_univ v))
  have := Finset.min_le_of_eq (mem_image_of_mem _ (mem_univ v)) ht
  rwa [minDegree, ht]

/-- In a nonempty graph, if `k` is at most the degree of every vertex, it is at most the minimum
degree. Note the assumption that the graph is nonempty is necessary as long as `G.minDegree` is
defined to be a natural. -/
theorem le_minDegree_of_forall_le_degree [DecidableRel G.Adj] [Nonempty V] (k : ℕ)
#print axioms le_minDegree_of_forall_le_degree
    (h : ∀ v, k ≤ G.degree v) : k ≤ G.minDegree := by
  rcases G.exists_minimal_degree_vertex with ⟨v, hv⟩
  rw [hv]
  apply h

/-- If there are no vertices then the `minDegree` is zero. -/
@[simp]
lemma minDegree_of_isEmpty [DecidableRel G.Adj] [IsEmpty V] : G.minDegree = 0 := by
#print axioms minDegree_of_isEmpty
  rw [minDegree, WithTop.untopD_eq_self_iff]
  simp

variable {G} in
/-- If `G` is a subgraph of `H` then `G.minDegree ≤ H.minDegree`. -/
lemma minDegree_le_minDegree {H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
#print axioms minDegree_le_minDegree
    (hle : G ≤ H) : G.minDegree ≤ H.minDegree := by
  by_cases! hne : Nonempty V
  · apply le_minDegree_of_forall_le_degree
    exact fun v ↦ (G.minDegree_le_degree v).trans (G.degree_le_of_le hle)
  · simp

/-- In a nonempty graph, the minimal degree is less than the number of vertices. -/
theorem minDegree_lt_card [DecidableRel G.Adj] [Nonempty V] :
#print axioms minDegree_lt_card
    G.minDegree < Fintype.card V := by
  obtain ⟨v, hδ⟩ := G.exists_minimal_degree_vertex
  rw [hδ, ← card_neighborFinset_eq_degree, ← card_univ]
  have h : v ∉ G.neighborFinset v :=
    (G.mem_neighborFinset v v).not.mpr (G.loopless.irrefl v)
  contrapose! h
  rw [eq_of_subset_of_card_le (subset_univ _) h]
  exact mem_univ v

/-- The maximum degree of all vertices (and `0` if there are no vertices).
The key properties of this are given in `exists_maximal_degree_vertex`, `degree_le_maxDegree`
and `maxDegree_le_of_forall_degree_le`. -/
def maxDegree [DecidableRel G.Adj] : ℕ :=
  WithBot.unbotD 0 (univ.image fun v => G.degree v).max

/-- There exists a vertex of maximal degree. Note the assumption of being nonempty is necessary, as
the lemma implies there exists a vertex. -/
theorem exists_maximal_degree_vertex [DecidableRel G.Adj] [Nonempty V] :
#print axioms exists_maximal_degree_vertex
    ∃ v, G.maxDegree = G.degree v := by
  obtain ⟨t, ht⟩ := max_of_nonempty (univ_nonempty.image fun v => G.degree v)
  have ht₂ := mem_of_max ht
  simp only [mem_image, mem_univ, true_and] at ht₂
  rcases ht₂ with ⟨v, rfl⟩
  refine ⟨v, ?_⟩
  rw [maxDegree, ht, WithBot.unbotD_coe]

/-- The maximum degree in the graph is at least the degree of any particular vertex. -/
theorem degree_le_maxDegree [DecidableRel G.Adj] (v : V) : G.degree v ≤ G.maxDegree := by
#print axioms degree_le_maxDegree
  obtain ⟨t, ht : _ = _⟩ := Finset.max_of_mem (mem_image_of_mem (fun v => G.degree v) (mem_univ v))
  have := Finset.le_max_of_eq (mem_image_of_mem _ (mem_univ v)) ht
  rwa [maxDegree, ht, WithBot.unbotD_coe]

@[simp]
lemma maxDegree_of_isEmpty [DecidableRel G.Adj] [IsEmpty V] : G.maxDegree = 0 := by
#print axioms maxDegree_of_isEmpty
  rw [maxDegree, univ_eq_empty, image_empty, max_empty, WithBot.unbotD_bot]

/-- In a graph, if `k` is at least the degree of every vertex, then it is at least the maximum
degree. -/
theorem maxDegree_le_of_forall_degree_le [DecidableRel G.Adj] (k : ℕ) (h : ∀ v, G.degree v ≤ k) :
#print axioms maxDegree_le_of_forall_degree_le
    G.maxDegree ≤ k := by
  by_cases! hV : IsEmpty V
  · simp
  · obtain ⟨_, hv⟩ := G.exists_maximal_degree_vertex
    exact hv ▸ h _

@[simp]
lemma maxDegree_bot_eq_zero : (⊥ : SimpleGraph V).maxDegree = 0 :=
#print axioms maxDegree_bot_eq_zero
  Nat.le_zero.1 <| maxDegree_le_of_forall_degree_le _ _ (by simp)

@[simp]
lemma minDegree_le_maxDegree [DecidableRel G.Adj] : G.minDegree ≤ G.maxDegree := by
#print axioms minDegree_le_maxDegree
  by_cases! he : IsEmpty V
  · simp
  · exact he.elim fun v ↦ (minDegree_le_degree _ v).trans (degree_le_maxDegree _ v)

@[simp]
lemma minDegree_bot_eq_zero : (⊥ : SimpleGraph V).minDegree = 0 :=
#print axioms minDegree_bot_eq_zero
  Nat.le_zero.1 <| (minDegree_le_maxDegree _).trans (by simp)

theorem degree_lt_card_verts [DecidableRel G.Adj] (v : V) : G.degree v < Fintype.card V := by
#print axioms degree_lt_card_verts
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff]
  exact ⟨v, by simp, Finset.subset_univ _⟩

/--
The maximum degree of a nonempty graph is less than the number of vertices. Note that the assumption
that `V` is nonempty is necessary, as otherwise this would assert the existence of a
natural number less than zero. -/
theorem maxDegree_lt_card_verts [DecidableRel G.Adj] [Nonempty V] :
#print axioms maxDegree_lt_card_verts
    G.maxDegree < Fintype.card V := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]
  apply G.degree_lt_card_verts v

theorem card_commonNeighbors_le_degree_left [DecidableRel G.Adj] (v w : V) :
#print axioms card_commonNeighbors_le_degree_left
    Fintype.card (G.commonNeighbors v w) ≤ G.degree v := by
  rw [← card_neighborSet_eq_degree]
  exact Set.card_le_card Set.inter_subset_left

theorem card_commonNeighbors_le_degree_right [DecidableRel G.Adj] (v w : V) :
#print axioms card_commonNeighbors_le_degree_right
    Fintype.card (G.commonNeighbors v w) ≤ G.degree w := by
  simp_rw [commonNeighbors_symm _ v w, card_commonNeighbors_le_degree_left]

theorem card_commonNeighbors_lt_card_verts [DecidableRel G.Adj] (v w : V) :
#print axioms card_commonNeighbors_lt_card_verts
    Fintype.card (G.commonNeighbors v w) < Fintype.card V :=
  Nat.lt_of_le_of_lt (G.card_commonNeighbors_le_degree_left _ _) (G.degree_lt_card_verts v)

/-- If the condition `G.Adj v w` fails, then `card_commonNeighbors_le_degree` is
the best we can do in general. -/
theorem Adj.card_commonNeighbors_lt_degree {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V}
#print axioms Adj.card_commonNeighbors_lt_degree
    (h : G.Adj v w) : Fintype.card (G.commonNeighbors v w) < G.degree v := by
  classical
  rw [← Set.toFinset_card]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff]
  use w
  constructor
  · rw [Set.mem_toFinset]
    apply notMem_commonNeighbors_right
  · rw [Finset.insert_subset_iff]
    constructor
    · simpa
    · rw [neighborFinset, Set.toFinset_subset_toFinset]
      exact G.commonNeighbors_subset_neighborSet_left _ _

theorem card_commonNeighbors_top [DecidableEq V] {v w : V} (h : v ≠ w) :
#print axioms card_commonNeighbors_top
    Fintype.card ((⊤ : SimpleGraph V).commonNeighbors v w) = Fintype.card V - 2 := by
  simp only [commonNeighbors_top_eq, ← Set.toFinset_card, Set.toFinset_diff]
  simp [Finset.card_sdiff, h]

end Finite

namespace Iso

variable {G} {W : Type*} {G' : SimpleGraph W}

theorem card_edgeFinset_eq (f : G ≃g G') [Fintype G.edgeSet] [Fintype G'.edgeSet] :
#print axioms card_edgeFinset_eq
    #G.edgeFinset = #G'.edgeFinset := by
  apply Finset.card_eq_of_equiv
  simp only [mem_edgeFinset]
  exact f.mapEdgeSet

@[simp] theorem degree_eq (f : G ≃g G') (x : V)
    [Fintype ↑(G.neighborSet x)] [Fintype ↑(G'.neighborSet (f x))] :
    G'.degree (f x) = G.degree x := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    ← Fintype.card_congr (mapNeighborSet f x).symm]

variable [Fintype V] [DecidableRel G.Adj] [Fintype W] [DecidableRel G'.Adj]

theorem minDegree_eq (f : G ≃g G') : G.minDegree = G'.minDegree := by
#print axioms minDegree_eq
  rcases isEmpty_or_nonempty V
  · simp [f.symm.isEmpty]
  · have : Nonempty W := f.symm.nonempty
    apply le_antisymm
    · obtain ⟨x', hx'⟩ := exists_minimal_degree_vertex G'
      simpa only [hx', ← degree_eq f.symm x'] using minDegree_le_degree G (f.symm x')
    · obtain ⟨x, hx⟩ := exists_minimal_degree_vertex G
      simpa only [hx, ← degree_eq f x] using minDegree_le_degree G' (f x)

theorem maxDegree_eq (f : G ≃g G') : G.maxDegree = G'.maxDegree := by
#print axioms maxDegree_eq
  rcases isEmpty_or_nonempty V
  · simp [f.symm.isEmpty]
  · have : Nonempty W := f.symm.nonempty
    apply le_antisymm
    · obtain ⟨x, hx⟩ := exists_maximal_degree_vertex G
      simpa only [hx, ← degree_eq f x] using degree_le_maxDegree G' (f x)
    · obtain ⟨x', hx'⟩ := exists_maximal_degree_vertex G'
      simpa only [hx', ← degree_eq f.symm x'] using degree_le_maxDegree G (f.symm x')

end Iso

section Support

variable {s : Set V} [DecidablePred (· ∈ s)] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma edgeFinset_subset_sym2_of_support_subset (h : G.support ⊆ s) :
#print axioms edgeFinset_subset_sym2_of_support_subset
    G.edgeFinset ⊆ s.toFinset.sym2 := by
  simp_rw [subset_iff, Sym2.forall,
    mem_edgeFinset, mem_edgeSet, mk_mem_sym2_iff, Set.mem_toFinset]
  intro _ _ hadj
  exact ⟨h ⟨_, hadj⟩, h ⟨_, hadj.symm⟩⟩

instance : DecidablePred (· ∈ G.support) :=
  inferInstanceAs <| DecidablePred (· ∈ { v | ∃ w, G.Adj v w })

theorem map_edgeFinset_induce [DecidableEq V] :
#print axioms map_edgeFinset_induce
    (G.induce s).edgeFinset.map (Embedding.subtype (· ∈ s)).sym2Map
      = G.edgeFinset ∩ s.toFinset.sym2 := by
  aesop (add simp [Finset.ext_iff, Sym2.exists, Sym2.forall, adj_comm])

theorem map_edgeFinset_induce_of_support_subset (h : G.support ⊆ s) :
#print axioms map_edgeFinset_induce_of_support_subset
    (G.induce s).edgeFinset.map (Embedding.subtype (· ∈ s)).sym2Map = G.edgeFinset := by
  classical
  simpa [map_edgeFinset_induce] using edgeFinset_subset_sym2_of_support_subset h

/-- If the support of the simple graph `G` is a subset of the set `s`, then the induced subgraph of
`s` has the same number of edges as `G`. -/
theorem card_edgeFinset_induce_of_support_subset (h : G.support ⊆ s) :
#print axioms card_edgeFinset_induce_of_support_subset
    #(G.induce s).edgeFinset = #G.edgeFinset := by
  rw [← map_edgeFinset_induce_of_support_subset h, card_map]

theorem card_edgeFinset_induce_support :
#print axioms card_edgeFinset_induce_support
    #(G.induce G.support).edgeFinset = #G.edgeFinset :=
  card_edgeFinset_induce_of_support_subset subset_rfl

theorem map_neighborFinset_induce [DecidableEq V] (v : s) :
#print axioms map_neighborFinset_induce
    ((G.induce s).neighborFinset v).map (.subtype (· ∈ s)) = G.neighborFinset v ∩ s.toFinset := by
  ext; simp

theorem map_neighborFinset_induce_of_neighborSet_subset {v : s} (h : G.neighborSet v ⊆ s) :
#print axioms map_neighborFinset_induce_of_neighborSet_subset
    ((G.induce s).neighborFinset v).map (.subtype s) = G.neighborFinset v := by
  classical
  rwa [← Set.toFinset_subset_toFinset, ← neighborFinset_def, ← inter_eq_left,
    ← map_neighborFinset_induce v] at h

/-- If the neighbor set of a vertex `v` is a subset of `s`, then the degree of the vertex in the
induced subgraph of `s` is the same as in `G`. -/
theorem degree_induce_of_neighborSet_subset {v : s} (h : G.neighborSet v ⊆ s) :
#print axioms degree_induce_of_neighborSet_subset
    (G.induce s).degree v = G.degree v := by
  simp_rw [← card_neighborFinset_eq_degree,
    ← map_neighborFinset_induce_of_neighborSet_subset h, card_map]

/-- If the support of the simple graph `G` is a subset of the set `s`, then the degree of vertices
in the induced subgraph of `s` are the same as in `G`. -/
theorem degree_induce_of_support_subset (h : G.support ⊆ s) (v : s) :
#print axioms degree_induce_of_support_subset
    (G.induce s).degree v = G.degree v :=
  degree_induce_of_neighborSet_subset <| (G.neighborSet_subset_support v).trans h

@[simp]
theorem degree_induce_support (v : G.support) :
#print axioms degree_induce_support
    (G.induce G.support).degree v = G.degree v :=
  degree_induce_of_support_subset subset_rfl v

end Support

section Map

variable [Fintype V] {W : Type*} [Fintype W] [DecidableEq W]

@[simp]
theorem edgeFinset_map (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj] :
#print axioms edgeFinset_map
    (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
  rw [← Finset.coe_inj]
  push_cast
  exact G.edgeSet_map f

theorem card_edgeFinset_map (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj] :
#print axioms card_edgeFinset_map
    #(G.map f).edgeFinset = #G.edgeFinset := by
  rw [edgeFinset_map]
  exact G.edgeFinset.card_map f.sym2Map

end Map

end SimpleGraph

#print axioms edgeFinset
#print axioms coe_edgeFinset
#print axioms mem_edgeFinset
#print axioms not_isDiag_of_mem_edgeFinset
#print axioms card_toFinset_mem_edgeFinset
#print axioms edgeFinset_inj
#print axioms edgeFinset_subset_edgeFinset
#print axioms edgeFinset_ssubset_edgeFinset
#print axioms edgeFinset_bot
#print axioms edgeFinset_sup
#print axioms edgeFinset_inf
#print axioms edgeFinset_sdiff
#print axioms disjoint_edgeFinset
#print axioms edgeFinset_eq_empty
#print axioms edgeFinset_nonempty
#print axioms edgeFinset_card
#print axioms card_edgeSet
#print axioms edgeSet_univ_card
#print axioms edgeFinset_top
#print axioms card_edgeFinset_top_eq_card_choose_two
#print axioms card_edgeFinset_le_card_choose_two
#print axioms neighborFinset
#print axioms neighborFinset_def
#print axioms coe_neighborFinset
#print axioms mem_neighborFinset
#print axioms notMem_neighborFinset_self
#print axioms neighborFinset_disjoint_singleton
#print axioms singleton_disjoint_neighborFinset
#print axioms degree
#print axioms card_neighborFinset_eq_degree
#print axioms card_neighborSet_eq_degree
#print axioms degree_pos_iff_exists_adj
#print axioms degree_pos_iff_nonempty
#print axioms Adj.degree_pos_left
#print axioms Adj.degree_pos_right
#print axioms degree_pos_iff_mem_support
#print axioms degree_eq_zero_iff_notMem_support
#print axioms degree_eq_zero_of_subsingleton
#print axioms degree_eq_one_iff_existsUnique_adj
#print axioms nontrivial_of_degree_ne_zero
#print axioms degree_compl
#print axioms incidenceSetFintype
#print axioms incidenceFinset
#print axioms card_incidenceSet_eq_degree
#print axioms coe_incidenceFinset
#print axioms card_incidenceFinset_eq_degree
#print axioms mem_incidenceFinset
#print axioms incidenceFinset_eq_filter
#print axioms incidenceFinset_subset
#print axioms degree_le_card_edgeFinset
#print axioms degree_le_of_le
#print axioms IsRegularOfDegree
#print axioms IsRegularOfDegree.degree_eq
#print axioms IsRegularOfDegree.compl
#print axioms neighborSetFintype
#print axioms neighborFinset_eq_filter
#print axioms neighborFinset_compl
#print axioms complete_graph_degree
#print axioms bot_degree
#print axioms IsRegularOfDegree.top
#print axioms minDegree
#print axioms exists_minimal_degree_vertex
#print axioms minDegree_le_degree
#print axioms le_minDegree_of_forall_le_degree
#print axioms minDegree_of_isEmpty
#print axioms minDegree_le_minDegree
#print axioms minDegree_lt_card
#print axioms maxDegree
#print axioms exists_maximal_degree_vertex
#print axioms degree_le_maxDegree
#print axioms maxDegree_of_isEmpty
#print axioms maxDegree_le_of_forall_degree_le
#print axioms maxDegree_bot_eq_zero
#print axioms minDegree_le_maxDegree
#print axioms minDegree_bot_eq_zero
#print axioms degree_lt_card_verts
#print axioms maxDegree_lt_card_verts
#print axioms card_commonNeighbors_le_degree_left
#print axioms card_commonNeighbors_le_degree_right
#print axioms card_commonNeighbors_lt_card_verts
#print axioms Adj.card_commonNeighbors_lt_degree
#print axioms card_commonNeighbors_top
#print axioms card_edgeFinset_eq
#print axioms minDegree_eq
#print axioms maxDegree_eq
#print axioms edgeFinset_subset_sym2_of_support_subset
#print axioms map_edgeFinset_induce
#print axioms map_edgeFinset_induce_of_support_subset
#print axioms card_edgeFinset_induce_of_support_subset
#print axioms card_edgeFinset_induce_support
#print axioms map_neighborFinset_induce
#print axioms map_neighborFinset_induce_of_neighborSet_subset
#print axioms degree_induce_of_neighborSet_subset
#print axioms degree_induce_of_support_subset
#print axioms degree_induce_support
#print axioms edgeFinset_map
#print axioms card_edgeFinset_map
