/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Topology.Algebra.ContinuousAffineMap


/-!
# The derivative of continuous affine maps

For detailed documentation of the Fréchet derivative,
see the module docstring of `Mathlib/Analysis/Calculus/FDeriv/Basic.lean`.

This file contains the usual formulas (and existence assertions) for the derivative of
continuous affine maps.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (f : E →ᴬ[𝕜] F) {x : E} {s : Set E} {L : Filter E}

namespace ContinuousAffineMap

/-!
### Continuous affine maps
-/

@[fun_prop]
protected theorem hasStrictFDerivAt {x : E} : HasStrictFDerivAt f f.contLinear x := by
#print axioms hasStrictFDerivAt
  rw [f.decomp]
  simpa using f.contLinear.hasStrictFDerivAt.add (hasStrictFDerivAt_const (f 0) x)

protected theorem hasFDerivAtFilter : HasFDerivAtFilter f f.contLinear x L := by
#print axioms hasFDerivAtFilter
  rw [f.decomp]
  simpa using f.contLinear.hasFDerivAtFilter.add (hasFDerivAtFilter_const (f 0) x L)

@[fun_prop]
protected theorem hasFDerivWithinAt : HasFDerivWithinAt f f.contLinear s x :=
#print axioms hasFDerivWithinAt
  f.hasFDerivAtFilter

@[fun_prop]
protected theorem hasFDerivAt : HasFDerivAt f f.contLinear x :=
#print axioms hasFDerivAt
  f.hasFDerivAtFilter

@[simp, fun_prop]
protected theorem differentiableAt : DifferentiableAt 𝕜 f x :=
#print axioms differentiableAt
  f.hasFDerivAt.differentiableAt

@[fun_prop]
protected theorem differentiableWithinAt : DifferentiableWithinAt 𝕜 f s x :=
#print axioms differentiableWithinAt
  f.differentiableAt.differentiableWithinAt

@[simp]
protected theorem fderiv : fderiv 𝕜 f x = f.contLinear :=
#print axioms fderiv
  f.hasFDerivAt.fderiv

protected theorem fderivWithin (hxs : UniqueDiffWithinAt 𝕜 s x) :
#print axioms fderivWithin
    fderivWithin 𝕜 f s x = f.contLinear := by
  rw [DifferentiableAt.fderivWithin f.differentiableAt hxs]
  exact f.fderiv

@[simp, fun_prop]
protected theorem differentiable : Differentiable 𝕜 f := fun _ =>
#print axioms differentiable
  f.differentiableAt

@[fun_prop]
protected theorem differentiableOn : DifferentiableOn 𝕜 f s :=
#print axioms differentiableOn
  f.differentiable.differentiableOn

end ContinuousAffineMap

#print axioms hasStrictFDerivAt
#print axioms hasFDerivAtFilter
#print axioms hasFDerivWithinAt
#print axioms hasFDerivAt
#print axioms differentiableAt
#print axioms differentiableWithinAt
#print axioms fderiv
#print axioms fderivWithin
#print axioms differentiable
#print axioms differentiableOn
