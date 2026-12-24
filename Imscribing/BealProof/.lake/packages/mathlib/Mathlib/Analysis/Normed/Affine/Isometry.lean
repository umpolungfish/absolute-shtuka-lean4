/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.AffineSpace.Restrict
public import Mathlib.Topology.Algebra.AffineSubspace
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-!
# Affine isometries

In this file we define `AffineIsometry 𝕜 P P₂` to be an affine isometric embedding of normed
add-torsors `P` into `P₂` over normed `𝕜`-spaces and `AffineIsometryEquiv` to be an affine
isometric equivalence between `P` and `P₂`.

We also prove basic lemmas and provide convenience constructors.  The choice of these lemmas and
constructors is closely modelled on those for the `LinearIsometry` and `AffineMap` theories.

Since many elementary properties don't require `‖x‖ = 0 → x = 0` we initially set up the theory for
`SeminormedAddCommGroup` and specialize to `NormedAddCommGroup` only when needed.

## Notation

We introduce the notation `P →ᵃⁱ[𝕜] P₂` for `AffineIsometry 𝕜 P P₂`, and `P ≃ᵃⁱ[𝕜] P₂` for
`AffineIsometryEquiv 𝕜 P P₂`.  In contrast with the notation `→ₗᵢ` for linear isometries, `≃ᵢ`
for isometric equivalences, etc., the "i" here is a superscript.  This is for aesthetic reasons to
match the superscript "a" (note that in mathlib `→ᵃ` is an affine map, since `→ₐ` has been taken by
algebra-homomorphisms.)

-/

@[expose] public section

open Function Set Metric

variable (𝕜 : Type*) {V V₁ V₁' V₂ V₃ V₄ : Type*} {P₁ P₁' : Type*} (P P₂ : Type*) {P₃ P₄ : Type*}
  [NormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P]
  [SeminormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [PseudoMetricSpace P₁] [NormedAddTorsor V₁ P₁]
  [SeminormedAddCommGroup V₁'] [NormedSpace 𝕜 V₁'] [MetricSpace P₁'] [NormedAddTorsor V₁' P₁']
  [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂]
  [SeminormedAddCommGroup V₃] [NormedSpace 𝕜 V₃] [PseudoMetricSpace P₃] [NormedAddTorsor V₃ P₃]
  [SeminormedAddCommGroup V₄] [NormedSpace 𝕜 V₄] [PseudoMetricSpace P₄] [NormedAddTorsor V₄ P₄]

/-- A `𝕜`-affine isometric embedding of one normed add-torsor over a normed `𝕜`-space into
another, denoted as `f : P →ᵃⁱ[𝕜] P₂`. -/
structure AffineIsometry extends P →ᵃ[𝕜] P₂ where
  norm_map : ∀ x : V, ‖linear x‖ = ‖x‖

variable {𝕜 P P₂}

@[inherit_doc]
notation:25 -- `→ᵃᵢ` would be more consistent with the linear isometry notation, but it is uglier
P " →ᵃⁱ[" 𝕜:25 "] " P₂:0 => AffineIsometry 𝕜 P P₂

namespace AffineIsometry

variable (f : P →ᵃⁱ[𝕜] P₂)

/-- The underlying linear map of an affine isometry is in fact a linear isometry. -/
protected def linearIsometry : V →ₗᵢ[𝕜] V₂ :=
  { f.linear with norm_map' := f.norm_map }

@[simp]
theorem linear_eq_linearIsometry : f.linear = f.linearIsometry.toLinearMap := by
#print axioms linear_eq_linearIsometry
  ext
  rfl

instance : FunLike (P →ᵃⁱ[𝕜] P₂) P P₂ where
  coe f := f.toFun
  coe_injective' f g := by cases f; cases g; simp

@[simp]
theorem coe_toAffineMap : ⇑f.toAffineMap = f := by
#print axioms coe_toAffineMap
  rfl

theorem toAffineMap_injective : Injective (toAffineMap : (P →ᵃⁱ[𝕜] P₂) → P →ᵃ[𝕜] P₂) := by
#print axioms toAffineMap_injective
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl

theorem coeFn_injective : @Injective (P →ᵃⁱ[𝕜] P₂) (P → P₂) (↑) :=
#print axioms coeFn_injective
  AffineMap.coeFn_injective.comp toAffineMap_injective

@[ext]
theorem ext {f g : P →ᵃⁱ[𝕜] P₂} (h : ∀ x, f x = g x) : f = g :=
#print axioms ext
  coeFn_injective <| funext h

end AffineIsometry

namespace LinearIsometry

variable (f : V →ₗᵢ[𝕜] V₂)

/-- Reinterpret a linear isometry as an affine isometry. -/
def toAffineIsometry : V →ᵃⁱ[𝕜] V₂ :=
  { f.toLinearMap.toAffineMap with norm_map := f.norm_map }

@[simp]
theorem coe_toAffineIsometry : ⇑(f.toAffineIsometry : V →ᵃⁱ[𝕜] V₂) = f :=
#print axioms coe_toAffineIsometry
  rfl

@[simp]
theorem toAffineIsometry_linearIsometry : f.toAffineIsometry.linearIsometry = f := by
#print axioms toAffineIsometry_linearIsometry
  ext
  rfl

-- somewhat arbitrary choice of simp direction
@[simp]
theorem toAffineIsometry_toAffineMap : f.toAffineIsometry.toAffineMap = f.toLinearMap.toAffineMap :=
#print axioms toAffineIsometry_toAffineMap
  rfl

end LinearIsometry

namespace AffineIsometry

variable (f : P →ᵃⁱ[𝕜] P₂) (f₁ : P₁' →ᵃⁱ[𝕜] P₂)

@[simp]
theorem map_vadd (p : P) (v : V) : f (v +ᵥ p) = f.linearIsometry v +ᵥ f p :=
#print axioms map_vadd
  f.toAffineMap.map_vadd p v

@[simp]
theorem map_vsub (p1 p2 : P) : f.linearIsometry (p1 -ᵥ p2) = f p1 -ᵥ f p2 :=
#print axioms map_vsub
  f.toAffineMap.linearMap_vsub p1 p2

@[simp]
theorem dist_map (x y : P) : dist (f x) (f y) = dist x y := by
#print axioms dist_map
  rw [dist_eq_norm_vsub V₂, dist_eq_norm_vsub V, ← map_vsub, f.linearIsometry.norm_map]

@[simp]
theorem nndist_map (x y : P) : nndist (f x) (f y) = nndist x y := by simp [nndist_dist]
#print axioms nndist_map

@[simp]
theorem edist_map (x y : P) : edist (f x) (f y) = edist x y := by simp [edist_dist]
#print axioms edist_map

protected theorem isometry : Isometry f :=
#print axioms isometry
  f.edist_map

protected theorem injective : Injective f₁ :=
#print axioms injective
  f₁.isometry.injective

@[simp]
theorem map_eq_iff {x y : P₁'} : f₁ x = f₁ y ↔ x = y :=
#print axioms map_eq_iff
  f₁.injective.eq_iff

theorem map_ne {x y : P₁'} (h : x ≠ y) : f₁ x ≠ f₁ y :=
#print axioms map_ne
  f₁.injective.ne h

protected theorem lipschitz : LipschitzWith 1 f :=
#print axioms lipschitz
  f.isometry.lipschitz

protected theorem antilipschitz : AntilipschitzWith 1 f :=
#print axioms antilipschitz
  f.isometry.antilipschitz

@[continuity]
protected theorem continuous : Continuous f :=
#print axioms continuous
  f.isometry.continuous

theorem ediam_image (s : Set P) : ediam (f '' s) = ediam s :=
#print axioms ediam_image
  f.isometry.ediam_image s

theorem ediam_range : ediam (range f) = ediam (univ : Set P) :=
#print axioms ediam_range
  f.isometry.ediam_range

theorem diam_image (s : Set P) : Metric.diam (f '' s) = Metric.diam s :=
#print axioms diam_image
  f.isometry.diam_image s

theorem diam_range : Metric.diam (range f) = Metric.diam (univ : Set P) :=
#print axioms diam_range
  f.isometry.diam_range

/-- Interpret an affine isometry as a continuous affine map. -/
def toContinuousAffineMap : P →ᴬ[𝕜] P₂ := { f with cont := f.continuous }

theorem toContinuousAffineMap_injective :
#print axioms toContinuousAffineMap_injective
    Function.Injective (toContinuousAffineMap : _ → P →ᴬ[𝕜] P₂) := fun x _ h =>
  coeFn_injective (congr_arg _ h : ⇑x.toContinuousAffineMap = _)

@[simp]
theorem toContinuousAffineMap_inj {f g : P →ᵃⁱ[𝕜] P₂} :
#print axioms toContinuousAffineMap_inj
    f.toContinuousAffineMap = g.toContinuousAffineMap ↔ f = g :=
  toContinuousAffineMap_injective.eq_iff

@[simp]
theorem coe_toContinuousAffineMap : ⇑f.toContinuousAffineMap = f := rfl
#print axioms coe_toContinuousAffineMap

@[simp]
theorem comp_continuous_iff {α : Type*} [TopologicalSpace α] {g : α → P} :
#print axioms comp_continuous_iff
    Continuous (f ∘ g) ↔ Continuous g :=
  f.isometry.comp_continuous_iff

/-- The identity affine isometry. -/
def id : P →ᵃⁱ[𝕜] P :=
  ⟨AffineMap.id 𝕜 P, fun _ => rfl⟩

@[simp, norm_cast]
theorem coe_id : ⇑(id : P →ᵃⁱ[𝕜] P) = _root_.id :=
#print axioms coe_id
  rfl

@[simp]
theorem id_apply (x : P) : (AffineIsometry.id : P →ᵃⁱ[𝕜] P) x = x :=
#print axioms id_apply
  rfl

@[simp]
theorem id_toAffineMap : (id.toAffineMap : P →ᵃ[𝕜] P) = AffineMap.id 𝕜 P :=
#print axioms id_toAffineMap
  rfl

@[simp]
theorem toContinuousAffineMap_id : id.toContinuousAffineMap = ContinuousAffineMap.id 𝕜 P :=
#print axioms toContinuousAffineMap_id
  rfl

instance : Inhabited (P →ᵃⁱ[𝕜] P) :=
  ⟨id⟩

/-- Composition of affine isometries. -/
def comp (g : P₂ →ᵃⁱ[𝕜] P₃) (f : P →ᵃⁱ[𝕜] P₂) : P →ᵃⁱ[𝕜] P₃ :=
  ⟨g.toAffineMap.comp f.toAffineMap, fun _ => (g.norm_map _).trans (f.norm_map _)⟩

@[simp]
theorem coe_comp (g : P₂ →ᵃⁱ[𝕜] P₃) (f : P →ᵃⁱ[𝕜] P₂) : ⇑(g.comp f) = g ∘ f :=
#print axioms coe_comp
  rfl

@[simp]
theorem id_comp : (id : P₂ →ᵃⁱ[𝕜] P₂).comp f = f :=
#print axioms id_comp
  ext fun _ => rfl

@[simp]
theorem comp_id : f.comp id = f :=
#print axioms comp_id
  ext fun _ => rfl

theorem comp_assoc (f : P₃ →ᵃⁱ[𝕜] P₄) (g : P₂ →ᵃⁱ[𝕜] P₃) (h : P →ᵃⁱ[𝕜] P₂) :
#print axioms comp_assoc
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

instance : Monoid (P →ᵃⁱ[𝕜] P) where
  one := id
  mul := comp
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id

@[simp]
theorem coe_one : ⇑(1 : P →ᵃⁱ[𝕜] P) = _root_.id :=
#print axioms coe_one
  rfl

@[simp]
theorem coe_mul (f g : P →ᵃⁱ[𝕜] P) : ⇑(f * g) = f ∘ g :=
#print axioms coe_mul
  rfl

end AffineIsometry

namespace AffineSubspace

/-- `AffineSubspace.subtype` as an `AffineIsometry`. -/
def subtypeₐᵢ (s : AffineSubspace 𝕜 P) [Nonempty s] : s →ᵃⁱ[𝕜] P :=
  { s.subtype with norm_map := s.direction.subtypeₗᵢ.norm_map }

theorem subtypeₐᵢ_linear (s : AffineSubspace 𝕜 P) [Nonempty s] :
    s.subtypeₐᵢ.linear = s.direction.subtype :=
  rfl

@[simp]
theorem subtypeₐᵢ_linearIsometry (s : AffineSubspace 𝕜 P) [Nonempty s] :
    s.subtypeₐᵢ.linearIsometry = s.direction.subtypeₗᵢ :=
  rfl

@[simp]
theorem coe_subtypeₐᵢ (s : AffineSubspace 𝕜 P) [Nonempty s] : ⇑s.subtypeₐᵢ = s.subtype :=
  rfl

@[simp]
theorem subtypeₐᵢ_toAffineMap (s : AffineSubspace 𝕜 P) [Nonempty s] :
    s.subtypeₐᵢ.toAffineMap = s.subtype :=
  rfl

@[simp]
theorem toContinuousAffineMap_subtypeₐᵢ (s : AffineSubspace 𝕜 P) [Nonempty s] :
    s.subtypeₐᵢ.toContinuousAffineMap = s.subtypeA :=
  rfl

end AffineSubspace

variable (𝕜 P P₂)

/-- An affine isometric equivalence between two normed vector spaces,
denoted `f : P ≃ᵃⁱ[𝕜] P₂`. -/
structure AffineIsometryEquiv extends P ≃ᵃ[𝕜] P₂ where
  norm_map : ∀ x, ‖linear x‖ = ‖x‖

variable {𝕜 P P₂}

-- `≃ᵃᵢ` would be more consistent with the linear isometry equiv notation, but it is uglier
@[inherit_doc] notation:25 P " ≃ᵃⁱ[" 𝕜:25 "] " P₂:0 => AffineIsometryEquiv 𝕜 P P₂

namespace AffineIsometryEquiv

variable (e : P ≃ᵃⁱ[𝕜] P₂)

/-- The underlying linear equiv of an affine isometry equiv is in fact a linear isometry equiv. -/
protected def linearIsometryEquiv : V ≃ₗᵢ[𝕜] V₂ :=
  { e.linear with norm_map' := e.norm_map }

@[simp]
theorem linear_eq_linear_isometry : e.linear = e.linearIsometryEquiv.toLinearEquiv := by
#print axioms linear_eq_linear_isometry
  ext
  rfl

instance : EquivLike (P ≃ᵃⁱ[𝕜] P₂) P P₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr
    simpa [DFunLike.coe_injective.eq_iff] using h

@[simp]
theorem coe_mk (e : P ≃ᵃ[𝕜] P₂) (he : ∀ x, ‖e.linear x‖ = ‖x‖) : ⇑(mk e he) = e :=
#print axioms coe_mk
  rfl

@[simp]
theorem coe_toAffineEquiv (e : P ≃ᵃⁱ[𝕜] P₂) : ⇑e.toAffineEquiv = e :=
#print axioms coe_toAffineEquiv
  rfl

theorem toAffineEquiv_injective : Injective (toAffineEquiv : (P ≃ᵃⁱ[𝕜] P₂) → P ≃ᵃ[𝕜] P₂)
#print axioms toAffineEquiv_injective
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[ext]
theorem ext {e e' : P ≃ᵃⁱ[𝕜] P₂} (h : ∀ x, e x = e' x) : e = e' :=
#print axioms ext
  toAffineEquiv_injective <| AffineEquiv.ext h

theorem coeFn_injective : @Injective (P ≃ᵃⁱ[𝕜] P₂) (P → P₂) (fun f => f) :=
#print axioms coeFn_injective
  DFunLike.coe_injective

/-- Reinterpret an `AffineIsometryEquiv` as an `AffineIsometry`. -/
def toAffineIsometry : P →ᵃⁱ[𝕜] P₂ :=
  ⟨e.1.toAffineMap, e.2⟩

@[simp]
theorem coe_toAffineIsometry : ⇑e.toAffineIsometry = e :=
#print axioms coe_toAffineIsometry
  rfl

/-- Construct an affine isometry equivalence by verifying the relation between the map and its
linear part at one base point. Namely, this function takes a map `e : P₁ → P₂`, a linear isometry
equivalence `e' : V₁ ≃ᵢₗ[k] V₂`, and a point `p` such that for any other point `p'` we have
`e p' = e' (p' -ᵥ p) +ᵥ e p`. -/
def mk' (e : P₁ → P₂) (e' : V₁ ≃ₗᵢ[𝕜] V₂) (p : P₁) (h : ∀ p' : P₁, e p' = e' (p' -ᵥ p) +ᵥ e p) :
    P₁ ≃ᵃⁱ[𝕜] P₂ :=
  { AffineEquiv.mk' e e'.toLinearEquiv p h with norm_map := e'.norm_map }

@[simp]
theorem coe_mk' (e : P₁ → P₂) (e' : V₁ ≃ₗᵢ[𝕜] V₂) (p h) : ⇑(mk' e e' p h) = e :=
#print axioms coe_mk
  rfl

@[simp]
theorem linearIsometryEquiv_mk' (e : P₁ → P₂) (e' : V₁ ≃ₗᵢ[𝕜] V₂) (p h) :
#print axioms linearIsometryEquiv_mk
    (mk' e e' p h).linearIsometryEquiv = e' := by
  ext
  rfl

end AffineIsometryEquiv

namespace LinearIsometryEquiv

variable (e : V ≃ₗᵢ[𝕜] V₂)

/-- Reinterpret a linear isometry equiv as an affine isometry equiv. -/
def toAffineIsometryEquiv : V ≃ᵃⁱ[𝕜] V₂ :=
  { e.toLinearEquiv.toAffineEquiv with norm_map := e.norm_map }

@[simp]
theorem coe_toAffineIsometryEquiv : ⇑(e.toAffineIsometryEquiv : V ≃ᵃⁱ[𝕜] V₂) = e := by
#print axioms coe_toAffineIsometryEquiv
  rfl

@[simp]
theorem toAffineIsometryEquiv_linearIsometryEquiv :
#print axioms toAffineIsometryEquiv_linearIsometryEquiv
    e.toAffineIsometryEquiv.linearIsometryEquiv = e := by
  ext
  rfl

-- somewhat arbitrary choice of simp direction
@[simp]
theorem toAffineIsometryEquiv_toAffineEquiv :
#print axioms toAffineIsometryEquiv_toAffineEquiv
    e.toAffineIsometryEquiv.toAffineEquiv = e.toLinearEquiv.toAffineEquiv :=
  rfl

-- somewhat arbitrary choice of simp direction
@[simp]
theorem toAffineIsometryEquiv_toAffineIsometry :
#print axioms toAffineIsometryEquiv_toAffineIsometry
    e.toAffineIsometryEquiv.toAffineIsometry = e.toLinearIsometry.toAffineIsometry :=
  rfl

end LinearIsometryEquiv

namespace AffineIsometryEquiv

variable (e : P ≃ᵃⁱ[𝕜] P₂)

protected theorem isometry : Isometry e :=
#print axioms isometry
  e.toAffineIsometry.isometry

/-- Reinterpret an `AffineIsometryEquiv` as an `IsometryEquiv`. -/
def toIsometryEquiv : P ≃ᵢ P₂ :=
  ⟨e.toAffineEquiv.toEquiv, e.isometry⟩

@[simp]
theorem coe_toIsometryEquiv : ⇑e.toIsometryEquiv = e :=
#print axioms coe_toIsometryEquiv
  rfl

theorem range_eq_univ (e : P ≃ᵃⁱ[𝕜] P₂) : Set.range e = Set.univ := by
#print axioms range_eq_univ
  rw [← coe_toIsometryEquiv]
  exact IsometryEquiv.range_eq_univ _

/-- Reinterpret an `AffineIsometryEquiv` as a `Homeomorph`. -/
def toHomeomorph : P ≃ₜ P₂ :=
  e.toIsometryEquiv.toHomeomorph

@[simp]
theorem coe_toHomeomorph : ⇑e.toHomeomorph = e :=
#print axioms coe_toHomeomorph
  rfl

protected theorem continuous : Continuous e :=
#print axioms continuous
  e.isometry.continuous

protected theorem continuousAt {x} : ContinuousAt e x :=
#print axioms continuousAt
  e.continuous.continuousAt

protected theorem continuousOn {s} : ContinuousOn e s :=
#print axioms continuousOn
  e.continuous.continuousOn

protected theorem continuousWithinAt {s x} : ContinuousWithinAt e s x :=
#print axioms continuousWithinAt
  e.continuous.continuousWithinAt

/-- Interpret a `AffineIsometryEquiv` as a `ContinuousAffineEquiv`. -/
def toContinuousAffineEquiv : P ≃ᴬ[𝕜] P₂ :=
  { e.toAffineEquiv, e.toHomeomorph with }

theorem toContinuousAffineEquiv_injective :
#print axioms toContinuousAffineEquiv_injective
    Function.Injective (toContinuousAffineEquiv : _ → P ≃ᴬ[𝕜] P₂) := fun x _ h =>
  coeFn_injective (congr_arg _ h : ⇑x.toContinuousAffineEquiv = _)

@[simp]
theorem toContinuousAffineEquiv_inj {f g : P ≃ᵃⁱ[𝕜] P₂} :
#print axioms toContinuousAffineEquiv_inj
    f.toContinuousAffineEquiv = g.toContinuousAffineEquiv ↔ f = g :=
  toContinuousAffineEquiv_injective.eq_iff

@[simp]
theorem coe_toContinuousAffineEquiv : ⇑e.toContinuousAffineEquiv = e :=
#print axioms coe_toContinuousAffineEquiv
  rfl

/-- Reinterpret a `AffineIsometryEquiv` as a `ContinuousAffineEquiv`. -/
instance : Coe (P ≃ᵃⁱ[𝕜] P₂) (P ≃ᴬ[𝕜] P₂) :=
  ⟨fun e => e.toContinuousAffineEquiv⟩

variable (𝕜 P)

/-- Identity map as an `AffineIsometryEquiv`. -/
def refl : P ≃ᵃⁱ[𝕜] P :=
  ⟨AffineEquiv.refl 𝕜 P, fun _ => rfl⟩

variable {𝕜 P}

instance : Inhabited (P ≃ᵃⁱ[𝕜] P) :=
  ⟨refl 𝕜 P⟩

@[simp]
theorem coe_refl : ⇑(refl 𝕜 P) = id :=
#print axioms coe_refl
  rfl

@[simp]
theorem toAffineEquiv_refl : (refl 𝕜 P).toAffineEquiv = AffineEquiv.refl 𝕜 P :=
#print axioms toAffineEquiv_refl
  rfl

@[simp]
theorem toContinuousAffineEquiv_refl : (refl 𝕜 P).toContinuousAffineEquiv = .refl 𝕜 P := rfl
#print axioms toContinuousAffineEquiv_refl

@[simp]
theorem toIsometryEquiv_refl : (refl 𝕜 P).toIsometryEquiv = IsometryEquiv.refl P :=
#print axioms toIsometryEquiv_refl
  rfl

@[simp]
theorem toHomeomorph_refl : (refl 𝕜 P).toHomeomorph = Homeomorph.refl P :=
#print axioms toHomeomorph_refl
  rfl

/-- The inverse `AffineIsometryEquiv`. -/
def symm : P₂ ≃ᵃⁱ[𝕜] P :=
  { e.toAffineEquiv.symm with norm_map := e.linearIsometryEquiv.symm.norm_map }

@[simp]
theorem apply_symm_apply (x : P₂) : e (e.symm x) = x :=
#print axioms apply_symm_apply
  e.toAffineEquiv.apply_symm_apply x

@[simp]
theorem symm_apply_apply (x : P) : e.symm (e x) = x :=
#print axioms symm_apply_apply
  e.toAffineEquiv.symm_apply_apply x

@[simp]
theorem symm_symm : e.symm.symm = e := rfl
#print axioms symm_symm

theorem symm_bijective : Bijective (AffineIsometryEquiv.symm : (P₂ ≃ᵃⁱ[𝕜] P) → _) :=
#print axioms symm_bijective
  Function.bijective_iff_has_inverse.mpr ⟨_, symm_symm, symm_symm⟩

@[simp]
theorem toAffineEquiv_symm : e.symm.toAffineEquiv = e.toAffineEquiv.symm :=
#print axioms toAffineEquiv_symm
  rfl

@[simp]
theorem coe_symm_toAffineEquiv : ⇑e.toAffineEquiv.symm = e.symm :=
#print axioms coe_symm_toAffineEquiv
  rfl

@[simp]
theorem toContinuousAffineEquiv_symm :
#print axioms toContinuousAffineEquiv_symm
    e.symm.toContinuousAffineEquiv = e.toContinuousAffineEquiv.symm := rfl

@[simp]
theorem coe_symm_toContinuousAffineEquiv : ⇑e.toContinuousAffineEquiv.symm = e.symm :=
#print axioms coe_symm_toContinuousAffineEquiv
  rfl

@[simp]
theorem toIsometryEquiv_symm : e.symm.toIsometryEquiv = e.toIsometryEquiv.symm :=
#print axioms toIsometryEquiv_symm
  rfl

@[simp]
theorem coe_symm_toIsometryEquiv : ⇑e.toIsometryEquiv.symm = e.symm :=
#print axioms coe_symm_toIsometryEquiv
  rfl

@[simp]
theorem toHomeomorph_symm : e.symm.toHomeomorph = e.toHomeomorph.symm :=
#print axioms toHomeomorph_symm
  rfl

@[simp]
theorem coe_symm_toHomeomorph : ⇑e.toHomeomorph.symm = e.symm :=
#print axioms coe_symm_toHomeomorph
  rfl

/-- Composition of `AffineIsometryEquiv`s as an `AffineIsometryEquiv`. -/
def trans (e' : P₂ ≃ᵃⁱ[𝕜] P₃) : P ≃ᵃⁱ[𝕜] P₃ :=
  ⟨e.toAffineEquiv.trans e'.toAffineEquiv, fun _ => (e'.norm_map _).trans (e.norm_map _)⟩

@[simp]
theorem coe_trans (e₁ : P ≃ᵃⁱ[𝕜] P₂) (e₂ : P₂ ≃ᵃⁱ[𝕜] P₃) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ :=
#print axioms coe_trans
  rfl

@[simp]
theorem trans_refl : e.trans (refl 𝕜 P₂) = e :=
#print axioms trans_refl
  ext fun _ => rfl

@[simp]
theorem refl_trans : (refl 𝕜 P).trans e = e :=
#print axioms refl_trans
  ext fun _ => rfl

@[simp]
theorem self_trans_symm : e.trans e.symm = refl 𝕜 P :=
#print axioms self_trans_symm
  ext e.symm_apply_apply

@[simp]
theorem symm_trans_self : e.symm.trans e = refl 𝕜 P₂ :=
#print axioms symm_trans_self
  ext e.apply_symm_apply

@[simp]
theorem coe_symm_trans (e₁ : P ≃ᵃⁱ[𝕜] P₂) (e₂ : P₂ ≃ᵃⁱ[𝕜] P₃) :
#print axioms coe_symm_trans
    ⇑(e₁.trans e₂).symm = e₁.symm ∘ e₂.symm :=
  rfl

theorem trans_assoc (ePP₂ : P ≃ᵃⁱ[𝕜] P₂) (eP₂G : P₂ ≃ᵃⁱ[𝕜] P₃) (eGG' : P₃ ≃ᵃⁱ[𝕜] P₄) :
#print axioms trans_assoc
    ePP₂.trans (eP₂G.trans eGG') = (ePP₂.trans eP₂G).trans eGG' :=
  rfl

/-- The group of affine isometries of a `NormedAddTorsor`, `P`. -/
instance instGroup : Group (P ≃ᵃⁱ[𝕜] P) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl _ _
  inv := symm
  one_mul := trans_refl
  mul_one := refl_trans
  mul_assoc _ _ _ := trans_assoc _ _ _
  inv_mul_cancel := self_trans_symm

@[simp]
theorem coe_one : ⇑(1 : P ≃ᵃⁱ[𝕜] P) = id :=
#print axioms coe_one
  rfl

@[simp]
theorem coe_mul (e e' : P ≃ᵃⁱ[𝕜] P) : ⇑(e * e') = e ∘ e' :=
#print axioms coe_mul
  rfl

@[simp]
theorem coe_inv (e : P ≃ᵃⁱ[𝕜] P) : ⇑e⁻¹ = e.symm :=
#print axioms coe_inv
  rfl

@[simp]
theorem map_vadd (p : P) (v : V) : e (v +ᵥ p) = e.linearIsometryEquiv v +ᵥ e p :=
#print axioms map_vadd
  e.toAffineIsometry.map_vadd p v

@[simp]
theorem map_vsub (p1 p2 : P) : e.linearIsometryEquiv (p1 -ᵥ p2) = e p1 -ᵥ e p2 :=
#print axioms map_vsub
  e.toAffineIsometry.map_vsub p1 p2

@[simp]
theorem dist_map (x y : P) : dist (e x) (e y) = dist x y :=
#print axioms dist_map
  e.toAffineIsometry.dist_map x y

@[simp]
theorem edist_map (x y : P) : edist (e x) (e y) = edist x y :=
#print axioms edist_map
  e.toAffineIsometry.edist_map x y

protected theorem bijective : Bijective e :=
#print axioms bijective
  e.1.bijective

protected theorem injective : Injective e :=
#print axioms injective
  e.1.injective

protected theorem surjective : Surjective e :=
#print axioms surjective
  e.1.surjective

theorem map_eq_iff {x y : P} : e x = e y ↔ x = y :=
#print axioms map_eq_iff
  e.injective.eq_iff

theorem map_ne {x y : P} (h : x ≠ y) : e x ≠ e y :=
#print axioms map_ne
  e.injective.ne h

protected theorem lipschitz : LipschitzWith 1 e :=
#print axioms lipschitz
  e.isometry.lipschitz

protected theorem antilipschitz : AntilipschitzWith 1 e :=
#print axioms antilipschitz
  e.isometry.antilipschitz

@[simp]
theorem ediam_image (s : Set P) : ediam (e '' s) = ediam s :=
#print axioms ediam_image
  e.isometry.ediam_image s

@[simp]
theorem diam_image (s : Set P) : Metric.diam (e '' s) = Metric.diam s :=
#print axioms diam_image
  e.isometry.diam_image s

variable {α : Type*} [TopologicalSpace α]

@[simp]
theorem comp_continuousOn_iff {f : α → P} {s : Set α} : ContinuousOn (e ∘ f) s ↔ ContinuousOn f s :=
#print axioms comp_continuousOn_iff
  e.isometry.comp_continuousOn_iff

@[simp]
theorem comp_continuous_iff {f : α → P} : Continuous (e ∘ f) ↔ Continuous f :=
#print axioms comp_continuous_iff
  e.isometry.comp_continuous_iff

section Constructions

variable (s₁ s₂ : AffineSubspace 𝕜 P) [Nonempty s₁] [Nonempty s₂]

/-- The identity equivalence of an affine subspace equal to `⊤` to the whole space. -/
def ofTop (h : s₁ = ⊤) : s₁ ≃ᵃⁱ[𝕜] P :=
  { (AffineEquiv.ofEq s₁ ⊤ h).trans (AffineSubspace.topEquiv 𝕜 V P) with norm_map := fun _ ↦ rfl }

variable {s₁}

@[simp]
lemma ofTop_apply (h : s₁ = ⊤) (x : s₁) : (ofTop s₁ h x : P) = x :=
#print axioms ofTop_apply
  rfl

@[simp]
lemma ofTop_symm_apply_coe (h : s₁ = ⊤) (x : P) : (ofTop s₁ h).symm x = x :=
#print axioms ofTop_symm_apply_coe
  rfl

variable (s₁)

/-- `AffineEquiv.ofEq` as an `AffineIsometryEquiv`. -/
def ofEq (h : s₁ = s₂) : s₁ ≃ᵃⁱ[𝕜] s₂ :=
  { AffineEquiv.ofEq s₁ s₂ h with norm_map := fun _ ↦ rfl }

variable {s₁ s₂}

@[simp]
lemma coe_ofEq_apply (h : s₁ = s₂) (x : s₁) : (ofEq s₁ s₂ h x : P) = x :=
#print axioms coe_ofEq_apply
  rfl

@[simp]
lemma ofEq_symm (h : s₁ = s₂) : (ofEq s₁ s₂ h).symm = ofEq s₂ s₁ h.symm :=
#print axioms ofEq_symm
  rfl

@[simp]
lemma ofEq_rfl : ofEq s₁ s₁ rfl = refl 𝕜 s₁ :=
#print axioms ofEq_rfl
  rfl

variable (𝕜) in
/-- The map `v ↦ v +ᵥ p` as an affine isometric equivalence between `V` and `P`. -/
def vaddConst (p : P) : V ≃ᵃⁱ[𝕜] P :=
  { AffineEquiv.vaddConst 𝕜 p with norm_map := fun _ => rfl }

@[simp]
theorem coe_vaddConst (p : P) : ⇑(vaddConst 𝕜 p) = fun v => v +ᵥ p :=
#print axioms coe_vaddConst
  rfl

@[simp]
theorem coe_vaddConst' (p : P) : ↑(AffineEquiv.vaddConst 𝕜 p) = fun v => v +ᵥ p :=
#print axioms coe_vaddConst
  rfl

@[simp]
theorem coe_vaddConst_symm (p : P) : ⇑(vaddConst 𝕜 p).symm = fun p' => p' -ᵥ p :=
#print axioms coe_vaddConst_symm
  rfl

@[simp]
theorem vaddConst_toAffineEquiv (p : P) :
#print axioms vaddConst_toAffineEquiv
    (vaddConst 𝕜 p).toAffineEquiv = AffineEquiv.vaddConst 𝕜 p :=
  rfl

variable (𝕜) in
/-- `p' ↦ p -ᵥ p'` as an affine isometric equivalence. -/
def constVSub (p : P) : P ≃ᵃⁱ[𝕜] V :=
  { AffineEquiv.constVSub 𝕜 p with norm_map := norm_neg }

@[simp]
theorem coe_constVSub (p : P) : ⇑(constVSub 𝕜 p) = (p -ᵥ ·) :=
#print axioms coe_constVSub
  rfl

@[simp]
theorem symm_constVSub (p : P) :
#print axioms symm_constVSub
    (constVSub 𝕜 p).symm =
      (LinearIsometryEquiv.neg 𝕜).toAffineIsometryEquiv.trans (vaddConst 𝕜 p) := by
  ext
  rfl

variable (𝕜 P) in
/-- Translation by `v` (that is, the map `p ↦ v +ᵥ p`) as an affine isometric automorphism of `P`.
-/
def constVAdd (v : V) : P ≃ᵃⁱ[𝕜] P :=
  { AffineEquiv.constVAdd 𝕜 P v with norm_map := fun _ => rfl }

@[simp]
theorem coe_constVAdd (v : V) : ⇑(constVAdd 𝕜 P v : P ≃ᵃⁱ[𝕜] P) = (v +ᵥ ·) :=
#print axioms coe_constVAdd
  rfl

@[simp]
theorem constVAdd_zero : constVAdd 𝕜 P (0 : V) = refl 𝕜 P :=
#print axioms constVAdd_zero
  ext <| zero_vadd V

include 𝕜 in
/-- The map `g` from `V` to `V₂` corresponding to a map `f` from `P` to `P₂`, at a base point `p`,
is an isometry if `f` is one. -/
theorem vadd_vsub {f : P → P₂} (hf : Isometry f) {p : P} {g : V → V₂}
#print axioms vadd_vsub
    (hg : ∀ v, g v = f (v +ᵥ p) -ᵥ f p) : Isometry g := by
  convert (vaddConst 𝕜 (f p)).symm.isometry.comp (hf.comp (vaddConst 𝕜 p).isometry)
  exact funext hg

variable (𝕜) in
/-- Point reflection in `x` as an affine isometric automorphism. -/
def pointReflection (x : P) : P ≃ᵃⁱ[𝕜] P :=
  (constVSub 𝕜 x).trans (vaddConst 𝕜 x)

theorem pointReflection_apply (x y : P) : (pointReflection 𝕜 x) y = (x -ᵥ y) +ᵥ x :=
#print axioms pointReflection_apply
  rfl

@[simp]
theorem pointReflection_toAffineEquiv (x : P) :
#print axioms pointReflection_toAffineEquiv
    (pointReflection 𝕜 x).toAffineEquiv = AffineEquiv.pointReflection 𝕜 x :=
  rfl

@[simp]
theorem pointReflection_self (x : P) : pointReflection 𝕜 x x = x :=
#print axioms pointReflection_self
  AffineEquiv.pointReflection_self 𝕜 x

theorem pointReflection_involutive (x : P) : Function.Involutive (pointReflection 𝕜 x) :=
#print axioms pointReflection_involutive
  Equiv.pointReflection_involutive x

@[simp]
theorem pointReflection_symm (x : P) : (pointReflection 𝕜 x).symm = pointReflection 𝕜 x :=
#print axioms pointReflection_symm
  toAffineEquiv_injective <| AffineEquiv.pointReflection_symm 𝕜 x

@[simp]
theorem dist_pointReflection_fixed (x y : P) : dist (pointReflection 𝕜 x y) x = dist y x := by
#print axioms dist_pointReflection_fixed
  rw [← (pointReflection 𝕜 x).dist_map y x, pointReflection_self]

theorem dist_pointReflection_self' (x y : P) :
#print axioms dist_pointReflection_self
    dist (pointReflection 𝕜 x y) y = ‖2 • (x -ᵥ y)‖ := by
  rw [pointReflection_apply, dist_eq_norm_vsub V, vadd_vsub_assoc, two_nsmul]

theorem dist_pointReflection_self (x y : P) :
#print axioms dist_pointReflection_self
    dist (pointReflection 𝕜 x y) y = ‖(2 : 𝕜)‖ * dist x y := by
  rw [dist_pointReflection_self', two_nsmul, ← two_smul 𝕜, norm_smul, ← dist_eq_norm_vsub V]

theorem pointReflection_fixed_iff [Invertible (2 : 𝕜)] {x y : P} :
#print axioms pointReflection_fixed_iff
    pointReflection 𝕜 x y = y ↔ y = x :=
  AffineEquiv.pointReflection_fixed_iff_of_module 𝕜

variable [NormedSpace ℝ V]

theorem dist_pointReflection_self_real (x y : P) :
#print axioms dist_pointReflection_self_real
    dist (pointReflection ℝ x y) y = 2 * dist x y := by
  rw [dist_pointReflection_self, Real.norm_two]

@[simp]
theorem pointReflection_midpoint_left (x y : P) : pointReflection ℝ (midpoint ℝ x y) x = y :=
#print axioms pointReflection_midpoint_left
  AffineEquiv.pointReflection_midpoint_left x y

@[simp]
theorem pointReflection_midpoint_right (x y : P) : pointReflection ℝ (midpoint ℝ x y) y = x :=
#print axioms pointReflection_midpoint_right
  AffineEquiv.pointReflection_midpoint_right x y

end Constructions

end AffineIsometryEquiv

namespace AffineSubspace

/-- An affine subspace is isomorphic to its image under an injective affine map.
This is the affine version of `Submodule.equivMapOfInjective`.
-/
@[simps linear, simps! toFun]
noncomputable def equivMapOfInjective (E : AffineSubspace 𝕜 P₁) [Nonempty E] (φ : P₁ →ᵃ[𝕜] P₂)
    (hφ : Function.Injective φ) : E ≃ᵃ[𝕜] E.map φ :=
  { Equiv.Set.image _ (E : Set P₁) hφ with
    linear :=
      (E.direction.equivMapOfInjective φ.linear (φ.linear_injective_iff.mpr hφ)).trans
        (LinearEquiv.ofEq _ _ (AffineSubspace.map_direction _ _).symm)
    map_vadd' := fun p v => Subtype.ext <| φ.map_vadd p v }

/-- Restricts an affine isometry to an affine isometry equivalence between a nonempty affine
subspace `E` and its image.

This is an isometry version of `AffineSubspace.equivMap`, having a stronger premise and a stronger
conclusion.
-/
noncomputable def isometryEquivMap (φ : P₁' →ᵃⁱ[𝕜] P₂) (E : AffineSubspace 𝕜 P₁') [Nonempty E] :
    E ≃ᵃⁱ[𝕜] E.map φ.toAffineMap :=
  ⟨E.equivMapOfInjective φ.toAffineMap φ.injective, fun _ => φ.norm_map _⟩

@[simp]
theorem isometryEquivMap.apply_symm_apply {E : AffineSubspace 𝕜 P₁'} [Nonempty E]
#print axioms isometryEquivMap.apply_symm_apply
    {φ : P₁' →ᵃⁱ[𝕜] P₂} (x : E.map φ.toAffineMap) : φ ((E.isometryEquivMap φ).symm x) = x :=
  congr_arg Subtype.val <| (E.isometryEquivMap φ).apply_symm_apply _

@[simp]
theorem isometryEquivMap.coe_apply (φ : P₁' →ᵃⁱ[𝕜] P₂) (E : AffineSubspace 𝕜 P₁') [Nonempty E]
#print axioms isometryEquivMap.coe_apply
    (g : E) : ↑(E.isometryEquivMap φ g) = φ g :=
  rfl

@[simp]
theorem isometryEquivMap.toAffineMap_eq (φ : P₁' →ᵃⁱ[𝕜] P₂) (E : AffineSubspace 𝕜 P₁')
#print axioms isometryEquivMap.toAffineMap_eq
    [Nonempty E] :
    (E.isometryEquivMap φ).toAffineMap = E.equivMapOfInjective φ.toAffineMap φ.injective :=
  rfl

end AffineSubspace

#print axioms AffineIsometry
#print axioms linearIsometry
#print axioms linear_eq_linearIsometry
#print axioms coe_toAffineMap
#print axioms toAffineMap_injective
#print axioms coeFn_injective
#print axioms ext
#print axioms toAffineIsometry
#print axioms coe_toAffineIsometry
#print axioms toAffineIsometry_linearIsometry
#print axioms toAffineIsometry_toAffineMap
#print axioms map_vadd
#print axioms map_vsub
#print axioms dist_map
#print axioms nndist_map
#print axioms edist_map
#print axioms isometry
#print axioms injective
#print axioms map_eq_iff
#print axioms map_ne
#print axioms lipschitz
#print axioms antilipschitz
#print axioms continuous
#print axioms ediam_image
#print axioms ediam_range
#print axioms diam_image
#print axioms diam_range
#print axioms toContinuousAffineMap
#print axioms toContinuousAffineMap_injective
#print axioms toContinuousAffineMap_inj
#print axioms coe_toContinuousAffineMap
#print axioms comp_continuous_iff
#print axioms id
#print axioms coe_id
#print axioms id_apply
#print axioms id_toAffineMap
#print axioms toContinuousAffineMap_id
#print axioms comp
#print axioms coe_comp
#print axioms id_comp
#print axioms comp_id
#print axioms comp_assoc
#print axioms coe_one
#print axioms coe_mul
#print axioms subtype
#print axioms subtype
#print axioms subtype
#print axioms coe_subtype
#print axioms subtype
#print axioms toContinuousAffineMap_subtype
#print axioms AffineIsometryEquiv
#print axioms linearIsometryEquiv
#print axioms linear_eq_linear_isometry
#print axioms coe_mk
#print axioms coe_toAffineEquiv
#print axioms toAffineEquiv_injective
#print axioms ext
#print axioms coeFn_injective
#print axioms toAffineIsometry
#print axioms coe_toAffineIsometry
#print axioms mk'
#print axioms coe_mk'
#print axioms linearIsometryEquiv_mk'
#print axioms toAffineIsometryEquiv
#print axioms coe_toAffineIsometryEquiv
#print axioms toAffineIsometryEquiv_linearIsometryEquiv
#print axioms toAffineIsometryEquiv_toAffineEquiv
#print axioms toAffineIsometryEquiv_toAffineIsometry
#print axioms isometry
#print axioms toIsometryEquiv
#print axioms coe_toIsometryEquiv
#print axioms range_eq_univ
#print axioms toHomeomorph
#print axioms coe_toHomeomorph
#print axioms continuous
#print axioms continuousAt
#print axioms continuousOn
#print axioms continuousWithinAt
#print axioms toContinuousAffineEquiv
#print axioms toContinuousAffineEquiv_injective
#print axioms toContinuousAffineEquiv_inj
#print axioms coe_toContinuousAffineEquiv
#print axioms refl
#print axioms coe_refl
#print axioms toAffineEquiv_refl
#print axioms toContinuousAffineEquiv_refl
#print axioms toIsometryEquiv_refl
#print axioms toHomeomorph_refl
#print axioms symm
#print axioms apply_symm_apply
#print axioms symm_apply_apply
#print axioms symm_symm
#print axioms symm_bijective
#print axioms toAffineEquiv_symm
#print axioms coe_symm_toAffineEquiv
#print axioms toContinuousAffineEquiv_symm
#print axioms coe_symm_toContinuousAffineEquiv
#print axioms toIsometryEquiv_symm
#print axioms coe_symm_toIsometryEquiv
#print axioms toHomeomorph_symm
#print axioms coe_symm_toHomeomorph
#print axioms trans
#print axioms coe_trans
#print axioms trans_refl
#print axioms refl_trans
#print axioms self_trans_symm
#print axioms symm_trans_self
#print axioms coe_symm_trans
#print axioms trans_assoc
#print axioms instGroup
#print axioms coe_one
#print axioms coe_mul
#print axioms coe_inv
#print axioms map_vadd
#print axioms map_vsub
#print axioms dist_map
#print axioms edist_map
#print axioms bijective
#print axioms injective
#print axioms surjective
#print axioms map_eq_iff
#print axioms map_ne
#print axioms lipschitz
#print axioms antilipschitz
#print axioms ediam_image
#print axioms diam_image
#print axioms comp_continuousOn_iff
#print axioms comp_continuous_iff
#print axioms ofTop
#print axioms ofTop_apply
#print axioms ofTop_symm_apply_coe
#print axioms ofEq
#print axioms coe_ofEq_apply
#print axioms ofEq_symm
#print axioms ofEq_rfl
#print axioms vaddConst
#print axioms coe_vaddConst
#print axioms coe_vaddConst'
#print axioms coe_vaddConst_symm
#print axioms vaddConst_toAffineEquiv
#print axioms constVSub
#print axioms coe_constVSub
#print axioms symm_constVSub
#print axioms constVAdd
#print axioms coe_constVAdd
#print axioms constVAdd_zero
#print axioms vadd_vsub
#print axioms pointReflection
#print axioms pointReflection_apply
#print axioms pointReflection_toAffineEquiv
#print axioms pointReflection_self
#print axioms pointReflection_involutive
#print axioms pointReflection_symm
#print axioms dist_pointReflection_fixed
#print axioms dist_pointReflection_self'
#print axioms dist_pointReflection_self
#print axioms pointReflection_fixed_iff
#print axioms dist_pointReflection_self_real
#print axioms pointReflection_midpoint_left
#print axioms pointReflection_midpoint_right
#print axioms equivMapOfInjective
#print axioms isometryEquivMap
#print axioms isometryEquivMap.apply_symm_apply
#print axioms isometryEquivMap.coe_apply
#print axioms isometryEquivMap.toAffineMap_eq
