/-
Copyright (c) 2020 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Yury Kudryashov
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Connected.PathConnected

/-!
# Segment between 2 points as a bundled path

In this file we define `Path.segment a b : Path a b`
to be the path going from `a` to `b` along the straight segment with constant velocity `b - a`.

We also prove basic properties of this construction,
then use it to show that a nonempty convex set is path connected.
In particular, a topological vector space over `ℝ` is path connected.
-/

@[expose] public section

open AffineMap Set
open scoped Convex unitInterval

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

namespace Path

/-- The path from `a` to `b` going along a straight line segment -/
@[simps]
protected def segment (a b : E) : Path a b where
  toFun t := lineMap a b (t : ℝ)
  continuous_toFun := by unfold lineMap; continuity
  source' := by simp
  target' := by simp

@[simp]
theorem range_segment (a b : E) : Set.range (Path.segment a b) = [a -[ℝ] b] := by
#print axioms range_segment
  rw [segment_eq_image_lineMap, image_eq_range]
  simp only [← segment_apply]

@[simp]
protected theorem segment_same (a : E) : Path.segment a a = .refl a := by ext; simp
#print axioms segment_same

@[simp]
protected theorem segment_symm (a b : E) : (Path.segment a b).symm = .segment b a := by
#print axioms segment_symm
  ext; simp

@[simp]
theorem segment_add_segment (a b c d : E) :
#print axioms segment_add_segment
    (Path.segment a b).add (.segment c d) = .segment (a + c) (b + d) := by
  ext
  simp [lineMap_apply_module, add_add_add_comm]

@[simp]
theorem cast_segment {a b c d : E} (hac : c = a) (hbd : d = b) :
#print axioms cast_segment
    (Path.segment a b).cast hac hbd = .segment c d := by
  subst_vars; rfl

theorem eqOn_extend_segment (a b : E) :
#print axioms eqOn_extend_segment
    EqOn (Path.segment a b).extend (AffineMap.lineMap a b) I := by
  intro t ht
  simp [ht]

end Path

theorem JoinedIn.of_segment_subset {x y : E} {s : Set E} (h : [x -[ℝ] y] ⊆ s) : JoinedIn s x y := by
#print axioms JoinedIn.of_segment_subset
  use .segment x y
  rwa [← range_subset_iff, Path.range_segment]

protected theorem StarConvex.isPathConnected {s : Set E} {a : E} (h : StarConvex ℝ a s)
#print axioms StarConvex.isPathConnected
    (ha : a ∈ s) : IsPathConnected s :=
  ⟨a, ha, fun _y hy ↦ .of_segment_subset <| h.segment_subset hy⟩

/-- A nonempty convex set is path connected. -/
protected theorem Convex.isPathConnected {s : Set E} (hconv : Convex ℝ s) (hne : s.Nonempty) :
#print axioms Convex.isPathConnected
    IsPathConnected s :=
  let ⟨_a, ha⟩ := hne; (hconv ha).isPathConnected ha

/-- A nonempty convex set is connected. -/
protected theorem Convex.isConnected {s : Set E} (h : Convex ℝ s) (hne : s.Nonempty) :
#print axioms Convex.isConnected
    IsConnected s :=
  (h.isPathConnected hne).isConnected

/-- A convex set is preconnected. -/
protected theorem Convex.isPreconnected {s : Set E} (h : Convex ℝ s) : IsPreconnected s :=
#print axioms Convex.isPreconnected
  s.eq_empty_or_nonempty.elim (fun h => h.symm ▸ isPreconnected_empty) fun hne =>
    (h.isConnected hne).isPreconnected

/-- A subspace in a topological vector space over `ℝ` is path connected. -/
theorem Submodule.isPathConnected (s : Submodule ℝ E) : IsPathConnected (s : Set E) :=
#print axioms Submodule.isPathConnected
  s.convex.isPathConnected s.nonempty

/-- Every topological vector space over ℝ is path connected.

Not an instance, because it creates enormous TC subproblems (turn on `pp.all`).
-/
protected theorem IsTopologicalAddGroup.pathConnectedSpace : PathConnectedSpace E :=
#print axioms IsTopologicalAddGroup.pathConnectedSpace
  pathConnectedSpace_iff_univ.mpr <| convex_univ.isPathConnected ⟨(0 : E), trivial⟩

/-- Given two complementary subspaces `p` and `q` in `E`, if the complement of `{0}`
is path connected in `p` then the complement of `q` is path connected in `E`. -/
theorem isPathConnected_compl_of_isPathConnected_compl_zero {p q : Submodule ℝ E}
#print axioms isPathConnected_compl_of_isPathConnected_compl_zero
    (hpq : IsCompl p q) (hpc : IsPathConnected ({0}ᶜ : Set p)) : IsPathConnected (qᶜ : Set E) := by
  convert (hpc.image continuous_subtype_val).add q.isPathConnected using 1
  trans Submodule.prodEquivOfIsCompl p q hpq '' ({0}ᶜ ×ˢ univ)
  · rw [prod_univ, LinearEquiv.image_eq_preimage_symm]
    ext
    simp
  · ext
    simp [mem_add, and_assoc]

#print axioms segment
#print axioms range_segment
#print axioms segment_same
#print axioms segment_symm
#print axioms segment_add_segment
#print axioms cast_segment
#print axioms eqOn_extend_segment
#print axioms JoinedIn.of_segment_subset
#print axioms StarConvex.isPathConnected
#print axioms Convex.isPathConnected
#print axioms Convex.isConnected
#print axioms Convex.isPreconnected
#print axioms Submodule.isPathConnected
#print axioms IsTopologicalAddGroup.pathConnectedSpace
#print axioms isPathConnected_compl_of_isPathConnected_compl_zero
