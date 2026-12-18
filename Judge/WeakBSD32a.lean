module
import Mathlib
import Judge.BSDBridge

/-!
  Judge/WeakBSD32a.lean
  Concrete rank-0 benchmark curve: `E : y^2 = x^3 - x` over `Q` (conductor 32).

  Contents:
  1. `W32a`              : the curve, a `WeierstrassCurve Q`.
  2. `W32a_isElliptic`   : `E` is elliptic, discriminant `Δ = 64` (a unit in `Q`).
  3. `ptOrigin/ptOne/ptNegOne` : the three 2-torsion points `(0,0), (1,0), (-1,0)`.
  4. `deltaPrototype`    : an explicitly labeled Dirichlet-δ prototype for the
                           Hasse-Weil carrier slot. The true modular `L`-function
                           of `E` (weight-2 newform of level 32) is the remaining
                           data supply; the prototype only certifies that the
                           carrier structure is inhabited.
  5. `weak_bsd_32a`      : the rank-0 BSD collapse for `E`: any strong BSD
                           contract on `E` closes
                           `L'(1) ≠ 0 (entire continuations) ↔ Finite E(Q)`.

  Zero sorrys.
-/

namespace Judge.WeakBSD32a

open Judge.BSDBridge ParaconsistentBSD

/-- The rank-0 conductor-32 curve `E : y^2 = x^3 - x` over `Q`. -/
def W32a : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- `E` is elliptic: its discriminant is `64`, a unit in `Q`.
    With `a₁ = a₂ = a₃ = a₆ = 0`, `a₄ = -1`: `b₂ = 0`, `b₄ = -2`, `b₆ = 0`,
    `b₈ = -1`, so `Δ = 0 - 8*(-8) - 0 + 0 = 64`. -/
theorem W32a_isElliptic : W32a.IsElliptic :=
  ⟨by
    have h : W32a.Δ = 64 := by
      simp only [W32a, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [h]
    exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- `(0, 0)` is a nonsingular point of `E`. -/
theorem nonsingular_origin : W32a.toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_zero]
    norm_num [W32a]
  · norm_num [W32a]

/-- `(1, 0)` is a nonsingular point of `E`. -/
theorem nonsingular_one : W32a.toAffine.Nonsingular 1 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [W32a]
  · norm_num [W32a]

/-- `(-1, 0)` is a nonsingular point of `E`. -/
theorem nonsingular_neg_one : W32a.toAffine.Nonsingular (-1) 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [W32a]
  · norm_num [W32a]

/-- The 2-torsion point `(0, 0)` of `E`. -/
def ptOrigin : W32a.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some nonsingular_origin

/-- The 2-torsion point `(1, 0)` of `E`. -/
def ptOne : W32a.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some nonsingular_one

/-- The 2-torsion point `(-1, 0)` of `E`. -/
def ptNegOne : W32a.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some nonsingular_neg_one

/-- Dirichlet-δ prototype for the Hasse-Weil carrier slot. Labeled prototype:
    the coefficients `aₙ` here are the Kronecker-δ, not the Hasse-Weil
    coefficients of `E`; this witness only certifies that the carrier structure
    is inhabited with an entire continuation (`L ≡ 1`) agreeing with its
    Dirichlet series on the right half-plane. The true weight-2 level-32
    modular continuation of `E` is the remaining data supply. -/
def deltaPrototype : ParaconsistentBSD.HasseWeilLFunction where
  aCoeff := LSeries.delta
  L := fun _ => 1
  entire := differentiable_const 1
  agrees_on_halfplane := fun s _ => congrFun LSeries_delta.symm s

instance W32a_instIsElliptic : W32a.IsElliptic := W32a_isElliptic

/-- Rank-0 BSD collapse for the conductor-32 curve `E : y^2 = x^3 - x`:
    given any strong BSD contract on `E` (rank data, positive period, regulator,
    Tamagawa product, Sha order, torsion order, and the Taylor leading formula),
    the weak-BSD central-nonvanishing equivalence
    `L'(1) ≠ 0 (every entire continuation) ↔ Finite E(Q)` holds.

    The contract data itself is the remaining supply, as in the general
    parameter proofs; this theorem closes the collapse conditional on it. -/
theorem weak_bsd_32a (hw : ParaconsistentBSD.HasseWeilLFunction)
    (C : Judge.BSDBridge.StrongBSDContract W32a hw) :
    (∀ L' : ℂ → ℂ,
      (Differentiable ℂ L' ∧
        ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L' s = LSeries (fun n => hw.aCoeff n) s) →
      L' 1 ≠ 0) ↔ Finite W32a.toAffine.Point :=
  Judge.BSDBridge.weakBSD_central_ne_zero_iff_finite hw (Judge.BSDBridge.weakBSDOfStrong C)

end Judge.WeakBSD32a

#print axioms Judge.WeakBSD32a.W32a_isElliptic
#print axioms Judge.WeakBSD32a.ptOrigin
#print axioms Judge.WeakBSD32a.ptOne
#print axioms Judge.WeakBSD32a.ptNegOne
#print axioms Judge.WeakBSD32a.deltaPrototype
#print axioms Judge.WeakBSD32a.weak_bsd_32a
