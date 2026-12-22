import Mathlib.RingTheory.Perfectoid.BDeRham

import Imscribing.Shtuka.ScholzeShtuka

/-!
# Scholze shtukas on the genuine untilt `A_inf = W(R^♭)`

This module lifts the Witt-vector and BKF constructions onto Mathlib's
perfectoid infrastructure (`PreTilt`, `WittVector.fontaineTheta`,
`WittVector.frobenius`, `BDeRhamPlus`):

* affine perfectoid untilt data with pseudo-uniformizer and Fontaine's θ,
* the primitive degree-one leg `ξ = p − [p^♭]` generating `ker θ`, with a
  negative test rejecting the non-primitive `ξ²`,
* a rank-one Breuil–Kisin–Fargues module and one-legged
  mixed-characteristic shtuka over `A_inf = W(R^♭)`, with the
  tilt `R^♭` supplying the perfect characteristic-`p` base.
-/

namespace ScholzePerfectoidAInf

open Ideal Module

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Affine perfectoid untilt data: a `p`-adically complete ring `R` with
    `p` nonunit, Frobenius surjective modulo `p`, and a pseudo-uniformizer
    `ϖ`. Fontaine's θ : W(R^♭) →+* R is then surjective. -/
structure PerfectoidHuberData (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact (¬ IsUnit (p : R))] [IsAdicComplete (span {(p : R)}) R] where
  frobenius_surj_mod_p : Function.Surjective (fun x : ModP R p => x ^ p)
  varpi : R
  varpi_ne_zero : varpi ≠ 0

namespace PerfectoidHuberData

variable [Fact (¬ IsUnit (p : R))] [IsAdicComplete (span {(p : R)}) R]
  {D : PerfectoidHuberData p R}

/-- Fontaine's θ map on the tilt, surjective by `surjective_fontaineTheta`. -/
theorem theta_surjective (D : PerfectoidHuberData p R) :
    Function.Surjective (WittVector.fontaineTheta R p) := by
  apply surjective_fontaineTheta
  intro y
  rcases D.frobenius_surj_mod_p y with ⟨x, hx⟩
  exact ⟨x, by simpa [frobenius_def] using hx⟩

/-- The tilt `R^♭` is perfect of characteristic `p`, hence an affine
    perfectoid space of characteristic `p` in the sense of Definition 11.4.1. -/
noncomputable def tiltPerfectoid (D : PerfectoidHuberData p R) :
    ScholzeShtuka.PerfectoidAffine p (PreTilt R p) where
  perfect := inferInstance

end PerfectoidHuberData

/-- Untilt data with a degree-one primitive `p^♭` satisfying
    `p^♭.untilt = p`, so that `ξ = p − [p^♭]` lies in `ker θ`. -/
structure AInfUntilData (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Fact (¬ IsUnit (p : R))] [IsAdicComplete (span {(p : R)}) R]
    extends PerfectoidHuberData p R where
  pflat : PreTilt R p
  pflat_untilt : pflat.untilt = (p : R)
  xi_ne_zero : ((p : WittVector p (PreTilt R p)) - WittVector.teichmuller p pflat) ≠ 0
  xi_nonunit : ¬ IsUnit ((p : WittVector p (PreTilt R p)) - WittVector.teichmuller p pflat)

namespace AInfUntilData

variable [Fact (¬ IsUnit (p : R))] [IsAdicComplete (span {(p : R)}) R]
  {D : AInfUntilData p R}

/-- The primitive degree-one element `ξ = p − [p^♭]` in `A_inf = W(R^♭)`. -/
noncomputable def xi (D : AInfUntilData p R) : WittVector p (PreTilt R p) :=
  (p : WittVector p (PreTilt R p)) - WittVector.teichmuller p D.pflat

theorem xi_mem_ker_theta (D : AInfUntilData p R) : WittVector.fontaineTheta R p D.xi = 0 := by
  dsimp [xi]
  rw [map_sub, map_natCast, WittVector.fontaineTheta_teichmuller, D.pflat_untilt, sub_self]

/-- The Cartier leg over the tilt `S = Spa(R^♭)`: reduction
    `WittVector.ghostComponent 0 : A_inf →+* R^♭` and the primitive
    uniformizer `ξ = p − [p^♭]` cutting out the untilt divisor `ker θ`. -/
noncomputable def cartierLeg (D : AInfUntilData p R) :
    ScholzeShtuka.CartierLeg (PreTilt R p) (WittVector p (PreTilt R p)) where
  untilt := WittVector.ghostComponent 0
  ξ := D.xi
  ξ_ne_zero := D.xi_ne_zero

/-- Negative test for point 10: a non-primitive `ξ²` cannot generate the
    same Cartier divisor, since `ξ ∉ (ξ²)` when `ξ` is a nonzero nonunit
    in a domain. -/
theorem xi_not_mem_span_square (D : AInfUntilData p R)
    [IsDomain (WittVector p (PreTilt R p))] :
    D.xi ∉ span {D.xi ^ 2} := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  rcases h with ⟨c, hc⟩
  have h1 : D.xi * c = 1 := by
    apply mul_left_cancel₀ D.xi_ne_zero
    calc
      D.xi * (D.xi * c) = D.xi ^ 2 * c := by ring
      _ = D.xi := hc.symm
      _ = D.xi * 1 := (mul_one D.xi).symm
  exact D.xi_nonunit (isUnit_iff_exists_inv.mpr ⟨c, h1⟩)

/-- The rank-one Breuil–Kisin–Fargues module over `A_inf = W(R^♭)` with
    Frobenius lift `φ = WittVector.frobenius` and leg `ξ = p − [p^♭]`. -/
noncomputable def aInfBKFModule (D : AInfUntilData p R) :
    ScholzeShtuka.BKFModule (WittVector p (PreTilt R p))
      (WittVector.frobenius (p := p) (R := PreTilt R p)) D.xi 1
      (WittVector p (PreTilt R p)) where
  basis := Basis.singleton (Fin 1) (WittVector p (PreTilt R p))
  φM :=
    { toFun := fun x => (WittVector.frobenius (p := p) (R := PreTilt R p)) x * D.xi
      map_add' := by intro x y; simp [map_add, add_mul]
      map_smul' := by
        intro r x
        change (WittVector.frobenius (p := p) (R := PreTilt R p)) (r * x) * D.xi =
          (WittVector.frobenius (p := p) (R := PreTilt R p)) r *
            ((WittVector.frobenius (p := p) (R := PreTilt R p)) x * D.xi)
        rw [map_mul]
        ring }
  meromorphic := by
    have hdet : Matrix.det (ScholzeShtuka.frobMatrix
        (WittVector.frobenius (p := p) (R := PreTilt R p))
        (Basis.singleton (Fin 1) (WittVector p (PreTilt R p)))
        { toFun := fun x => (WittVector.frobenius (p := p) (R := PreTilt R p)) x * D.xi
          map_add' := by intro x y; simp [map_add, add_mul]
          map_smul' := by
            intro r x
            change (WittVector.frobenius (p := p) (R := PreTilt R p)) (r * x) * D.xi =
              (WittVector.frobenius (p := p) (R := PreTilt R p)) r *
                ((WittVector.frobenius (p := p) (R := PreTilt R p)) x * D.xi)
            rw [map_mul]
            ring }) =
        (WittVector.frobenius (p := p) (R := PreTilt R p))
          (1 : WittVector p (PreTilt R p)) * D.xi := by
      simp [ScholzeShtuka.frobMatrix, Basis.singleton_apply]
    have hφ1 : (WittVector.frobenius (p := p) (R := PreTilt R p))
        (1 : WittVector p (PreTilt R p)) = 1 := map_one _
    have h1 : (algebraMap (WittVector p (PreTilt R p))
        (Localization.Away D.xi)) (1 : WittVector p (PreTilt R p)) = 1 := map_one _
    rw [hdet, hφ1, map_mul, h1, one_mul]
    exact IsLocalization.Away.algebraMap_isUnit (x := D.xi)

/-- The associated one-legged mixed-characteristic shtuka over the tilt
    `S^♭` of characteristic `p`, in the sense of Definition 11.4.1. -/
noncomputable def aInfMixedCharShtuka (D : AInfUntilData p R) :
    ScholzeShtuka.MixedCharShtuka (p := p) (S := PreTilt R p)
      (T := WittVector p (PreTilt R p))
      (φT := WittVector.frobenius (p := p) (R := PreTilt R p)) (n := 1)
      (M := WittVector p (PreTilt R p)) :=
  ScholzeShtuka.bkfToShtuka (p := p) (S := PreTilt R p)
    (T := WittVector p (PreTilt R p))
    (φT := WittVector.frobenius (p := p) (R := PreTilt R p)) (n := 1)
    (M := WittVector p (PreTilt R p))
    (PerfectoidHuberData.tiltPerfectoid D.toPerfectoidHuberData)
    (cartierLeg D) (aInfBKFModule D)

end AInfUntilData

#print axioms ScholzePerfectoidAInf.PerfectoidHuberData.theta_surjective
#print axioms ScholzePerfectoidAInf.AInfUntilData.xi_mem_ker_theta
#print axioms ScholzePerfectoidAInf.AInfUntilData.xi_not_mem_span_square
#print axioms ScholzePerfectoidAInf.AInfUntilData.aInfMixedCharShtuka

end ScholzePerfectoidAInf
