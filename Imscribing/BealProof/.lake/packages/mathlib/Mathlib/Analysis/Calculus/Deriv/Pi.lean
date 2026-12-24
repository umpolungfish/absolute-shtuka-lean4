/-
Copyright (c) 2023 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Heather Macbeth
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# One-dimensional derivatives on pi-types.
-/

public section

variable {𝕜 ι : Type*} [DecidableEq ι] [Finite ι] [NontriviallyNormedField 𝕜]

theorem hasDerivAt_update (x : ι → 𝕜) (i : ι) (y : 𝕜) :
#print axioms hasDerivAt_update
    HasDerivAt (Function.update x i) (Pi.single i (1 : 𝕜)) y := by
  have := Fintype.ofFinite ι
  convert (hasFDerivAt_update x y).hasDerivAt
  ext z j
  rw [Pi.single, Function.update_apply]
  split_ifs with h
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

theorem hasDerivAt_single (i : ι) (y : 𝕜) :
#print axioms hasDerivAt_single
    HasDerivAt (Pi.single (M := fun _ ↦ 𝕜) i) (Pi.single i (1 : 𝕜)) y :=
  hasDerivAt_update 0 i y

theorem deriv_update (x : ι → 𝕜) (i : ι) (y : 𝕜) :
#print axioms deriv_update
    deriv (Function.update x i) y = Pi.single i (1 : 𝕜) :=
  have := Fintype.ofFinite ι
  (hasDerivAt_update x i y).deriv

theorem deriv_single (i : ι) (y : 𝕜) :
#print axioms deriv_single
    deriv (Pi.single (M := fun _ ↦ 𝕜) i) y = Pi.single i (1 : 𝕜) :=
  deriv_update 0 i y

#print axioms hasDerivAt_update
#print axioms hasDerivAt_single
#print axioms deriv_update
#print axioms deriv_single
