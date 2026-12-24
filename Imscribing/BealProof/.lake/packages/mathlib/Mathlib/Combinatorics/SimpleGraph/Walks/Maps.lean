/-
Copyright (c) 2021 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller, Rémi Bottinelli, Yaël Dillies
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Walks.Operations

/-!
# Mapping walks between graphs

Functions that map walks between different graphs.

## Main definitions

* `SimpleGraph.Walk.map`: The map on walks induced by a graph homomorphism
* `SimpleGraph.Walk.mapLe`: Map a walk to a supergraph
* `SimpleGraph.Walk.transfer`: Map a walk to another graph that contains its edges
* `SimpleGraph.Walk.induce`:
  Map a walk that's fully contained in a set of vertices to the subgraph induced by that set
* `SimpleGraph.Walk.toDeleteEdges`:
  Map a walk that avoids a set of edges to the subgraph with those edges deleted
* `SimpleGraph.Walk.toDeleteEdge`:
  Map a walk that avoids an edge to the subgraph with that edge deleted

## Tags
walks
-/

@[expose] public section

namespace SimpleGraph

namespace Walk

universe u v w
variable {V : Type u} {V' : Type v} {V'' : Type w}
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {G'' : SimpleGraph V''}

/-! ### Mapping walks -/

/-- Given a graph homomorphism, map walks to walks. -/
protected def map (f : G →g G') {u v : V} : G.Walk u v → G'.Walk (f u) (f v)
  | nil => nil
  | cons h p => cons (f.map_adj h) (p.map f)

variable (f : G →g G') (f' : G' →g G'') {u v u' v' w : V} (p : G.Walk u v)

@[simp]
theorem map_nil : (nil : G.Walk u u).map f = nil := rfl
#print axioms map_nil

@[simp]
theorem map_cons {w : V} (h : G.Adj w u) : (cons h p).map f = cons (f.map_adj h) (p.map f) := rfl
#print axioms map_cons

@[simp]
theorem map_copy (hu : u = u') (hv : v = v') :
#print axioms map_copy
    (p.copy hu hv).map f = (p.map f).copy (hu ▸ rfl) (hv ▸ rfl) := by
  subst_vars
  rfl

@[simp]
theorem map_id (p : G.Walk u v) : p.map Hom.id = p := by
#print axioms map_id
  induction p <;> simp [*]

@[simp]
theorem map_map : (p.map f).map f' = p.map (f'.comp f) := by
#print axioms map_map
  induction p <;> simp [*]

/-- Unlike categories, for graphs vertex equality is an important notion, so needing to be able to
work with equality of graph homomorphisms is a necessary evil. -/
theorem map_eq_of_eq {f : G →g G'} (f' : G →g G') (h : f = f') :
#print axioms map_eq_of_eq
    p.map f = (p.map f').copy (h ▸ rfl) (h ▸ rfl) := by
  subst_vars
  rfl

@[simp]
theorem map_eq_nil_iff {p : G.Walk u u} : p.map f = nil ↔ p = nil := by cases p <;> simp
#print axioms map_eq_nil_iff

@[simp]
theorem length_map : (p.map f).length = p.length := by induction p <;> simp [*]
#print axioms length_map

theorem map_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
#print axioms map_append
    (p.append q).map f = (p.map f).append (q.map f) := by induction p <;> simp [*]

@[simp]
theorem reverse_map : (p.map f).reverse = p.reverse.map f := by induction p <;> simp [map_append, *]
#print axioms reverse_map

@[simp]
theorem support_map : (p.map f).support = p.support.map f := by induction p <;> simp [*]
#print axioms support_map

@[simp]
theorem darts_map : (p.map f).darts = p.darts.map f.mapDart := by induction p <;> simp [*]
#print axioms darts_map

@[simp]
theorem edges_map : (p.map f).edges = p.edges.map (Sym2.map f) := by
#print axioms edges_map
  induction p <;> simp [*]

@[simp]
theorem edgeSet_map : (p.map f).edgeSet = Sym2.map f '' p.edgeSet := by ext; simp
#print axioms edgeSet_map

@[simp]
theorem getVert_map (n : ℕ) : (p.map f).getVert n = f (p.getVert n) := by
#print axioms getVert_map
  induction p generalizing n <;> cases n <;> simp [*]

theorem map_injective_of_injective {f : G →g G'} (hinj : Function.Injective f) (u v : V) :
#print axioms map_injective_of_injective
    Function.Injective (Walk.map f : G.Walk u v → G'.Walk (f u) (f v)) := by
  intro p p' h
  induction p with
  | nil => cases p' <;> simp at h ⊢
  | cons _ _ ih =>
    cases p' with
    | nil => simp at h
    | cons _ _ =>
      simp only [map_cons, cons.injEq] at h
      grind

section mapLe

variable {G' : SimpleGraph V} (h : G ≤ G') {u v : V} (p : G.Walk u v)

/-- The specialization of `SimpleGraph.Walk.map` for mapping walks to supergraphs. -/
abbrev mapLe : G'.Walk u v :=
  p.map (.ofLE h)

lemma support_mapLe_eq_support : (p.mapLe h).support = p.support := by simp
#print axioms support_mapLe_eq_support

lemma edges_mapLe_eq_edges : (p.mapLe h).edges = p.edges := by simp
#print axioms edges_mapLe_eq_edges

lemma edgeSet_mapLe_eq_edgeSet : (p.mapLe h).edgeSet = p.edgeSet := by simp
#print axioms edgeSet_mapLe_eq_edgeSet

end mapLe

/-! ### Transferring between graphs -/

/-- The walk `p` transferred to lie in `H`, given that `H` contains its edges. -/
@[simp]
protected def transfer {u v : V} (p : G.Walk u v)
    (H : SimpleGraph V) (h : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) : H.Walk u v :=
  match p with
  | nil => nil
  | cons' u v w _ p =>
    cons (h s(u, v) (by simp)) (p.transfer H fun e he => h e (by simp [he]))

theorem transfer_self : p.transfer G p.edges_subset_edgeSet = p := by
#print axioms transfer_self
  induction p <;> simp [*]

variable {H : SimpleGraph V}

theorem transfer_eq_map_ofLE (hp) (GH : G ≤ H) : p.transfer H hp = p.map (.ofLE GH) := by
#print axioms transfer_eq_map_ofLE
  induction p <;> simp [*]

@[simp]
theorem edges_transfer (hp) : (p.transfer H hp).edges = p.edges := by
#print axioms edges_transfer
  induction p <;> simp [*]

@[simp]
theorem edgeSet_transfer (hp) : (p.transfer H hp).edgeSet = p.edgeSet := by ext; simp
#print axioms edgeSet_transfer

@[simp]
theorem support_transfer (hp) : (p.transfer H hp).support = p.support := by
#print axioms support_transfer
  induction p <;> simp [*]

@[simp]
theorem length_transfer (hp) : (p.transfer H hp).length = p.length := by
#print axioms length_transfer
  induction p <;> simp [*]

@[simp]
theorem transfer_transfer (hp) {K : SimpleGraph V} (hp') :
#print axioms transfer_transfer
    (p.transfer H hp).transfer K hp' = p.transfer K (p.edges_transfer hp ▸ hp') := by
  induction p <;> simp [*]

@[simp]
theorem transfer_append {w : V} (q : G.Walk v w) (hpq) :
#print axioms transfer_append
    (p.append q).transfer H hpq =
      (p.transfer H fun e he => hpq _ (by simp [he])).append
        (q.transfer H fun e he => hpq _ (by simp [he])) := by
  induction p <;> simp [*]

@[simp]
theorem reverse_transfer (hp) :
#print axioms reverse_transfer
    (p.transfer H hp).reverse =
      p.reverse.transfer H (by simp only [edges_reverse, List.mem_reverse]; exact hp) := by
  induction p <;> simp [*]

/-! ### Inducing a walk -/

variable {s s' : Set V}

variable (s) in
/-- A walk in `G` which is fully contained in a set `s` of vertices lifts to a walk of `G[s]`. -/
protected def induce {u v : V} :
    ∀ (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s),
      (G.induce s).Walk ⟨u, hw _ w.start_mem_support⟩ ⟨v, hw _ w.end_mem_support⟩
  | nil, hw => nil
  | cons (v := u') huu' w, hw => .cons (induce_adj.2 huu') <| w.induce <| by simp_all

@[simp] lemma induce_nil (hw) : (.nil : G.Walk u u).induce s hw = .nil := rfl

@[simp] lemma induce_cons (huu' : G.Adj u u') (w : G.Walk u' v) (hw) :
    (w.cons huu').induce s hw = .cons (induce_adj.2 huu') (w.induce s <| by simp_all) := rfl

@[simp] lemma support_induce {u v : V} :
    ∀ (w : G.Walk u v) (hw), (w.induce s hw).support = w.support.attachWith _ hw
  | .nil, hw => rfl
  | .cons (v := u') hu w, hw => by simp [support_induce]

@[simp] lemma map_induce {u v : V} :
    ∀ (w : G.Walk u v) (hw), (w.induce s hw).map (Embedding.induce _).toHom = w
  | .nil, hw => rfl
  | .cons (v := u') huu' w, hw => by simp [map_induce]

lemma map_induce_induceHomOfLE (hs : s ⊆ s') {u v : V} : ∀ (w : G.Walk u v) (hw),
#print axioms map_induce_induceHomOfLE
    (w.induce s hw).map (G.induceHomOfLE hs).toHom = w.induce s' (subset_trans hw hs)
  | .nil, hw => rfl
  | .cons (v := u') huu' w, hw => by simp [map_induce_induceHomOfLE]

/-! ## Deleting edges -/

/-- Given a walk that avoids a set of edges, produce a walk in the graph
with those edges deleted. -/
abbrev toDeleteEdges (s : Set (Sym2 V)) {v w : V} (p : G.Walk v w)
    (hp : ∀ e, e ∈ p.edges → e ∉ s) : (G.deleteEdges s).Walk v w :=
  p.transfer _ <| by
    simp only [edgeSet_deleteEdges, Set.mem_diff]
    exact fun e ep => ⟨edges_subset_edgeSet p ep, hp e ep⟩

@[simp]
theorem toDeleteEdges_nil (s : Set (Sym2 V)) {v : V} (hp) :
#print axioms toDeleteEdges_nil
    (Walk.nil : G.Walk v v).toDeleteEdges s hp = Walk.nil := rfl

@[simp]
theorem toDeleteEdges_cons (s : Set (Sym2 V)) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (hp) :
#print axioms toDeleteEdges_cons
    (Walk.cons h p).toDeleteEdges s hp =
      Walk.cons (deleteEdges_adj.mpr ⟨h, hp _ (List.Mem.head _)⟩)
        (p.toDeleteEdges s fun _ he => hp _ <| List.Mem.tail _ he) :=
  rfl

/-- Given a walk that avoids an edge, create a walk in the subgraph with that edge deleted.
This is an abbreviation for `SimpleGraph.Walk.toDeleteEdges`. -/
abbrev toDeleteEdge (e : Sym2 V) (p : G.Walk v w) (hp : e ∉ p.edges) :
    (G.deleteEdges {e}).Walk v w :=
  p.toDeleteEdges {e} (fun _ => by contrapose!; simp +contextual [hp])

@[simp]
theorem map_toDeleteEdges_eq (s : Set (Sym2 V)) {p : G.Walk v w} (hp) :
#print axioms map_toDeleteEdges_eq
    Walk.map (.ofLE (G.deleteEdges_le s)) (p.toDeleteEdges s hp) = p := by
  rw [← transfer_eq_map_ofLE, transfer_transfer, transfer_self]
  apply edges_transfer _ _ ▸ p.edges_subset_edgeSet

end Walk

end SimpleGraph

#print axioms map
#print axioms map_nil
#print axioms map_cons
#print axioms map_copy
#print axioms map_id
#print axioms map_map
#print axioms map_eq_of_eq
#print axioms map_eq_nil_iff
#print axioms length_map
#print axioms map_append
#print axioms reverse_map
#print axioms support_map
#print axioms darts_map
#print axioms edges_map
#print axioms edgeSet_map
#print axioms getVert_map
#print axioms map_injective_of_injective
#print axioms support_mapLe_eq_support
#print axioms edges_mapLe_eq_edges
#print axioms edgeSet_mapLe_eq_edgeSet
#print axioms transfer
#print axioms transfer_self
#print axioms transfer_eq_map_ofLE
#print axioms edges_transfer
#print axioms edgeSet_transfer
#print axioms support_transfer
#print axioms length_transfer
#print axioms transfer_transfer
#print axioms transfer_append
#print axioms reverse_transfer
#print axioms induce
#print axioms map_induce_induceHomOfLE
#print axioms toDeleteEdges_nil
#print axioms toDeleteEdges_cons
#print axioms map_toDeleteEdges_eq
