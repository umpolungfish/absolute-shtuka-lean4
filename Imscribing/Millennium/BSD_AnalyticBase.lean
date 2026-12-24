import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# BSD Analytic Base

Upstream analytic continuation interface for elliptic curve L-functions, placed
before `Imscribing.Millennium.BSD` so `Millennium.BSD.LFunction` uses the
meromorphic/entire continuation rather than raw `LSeries` (which vanishes identically
for `s.re ≤ 1` outside absolute convergence), and so the functional equation is
expressed via an entire completed L-function `completedL` (avoiding the Mathlib
convention `Complex.Gamma 0 = 0`).
-/

namespace Imscribing.Millennium.BSDResolution

open Imscribing.Millennium.TrilatticeBSD
open scoped Classical

/-- Raw uncontinued Dirichlet series of the chosen global minimal model. -/
noncomputable def rawHasseWeilLSeries (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℂ → ℂ :=
  LSeries (unconditionalHasseWeilDirichlet W (Classical.choice (exists_globalMinimalModel W))).coeff

/-- Modular analytic continuation data for an elliptic curve `W / ℚ`.
The functional equation is formulated on the entire completed L-function `completedL`
so Gamma poles at `s ∈ {0, -1, -2, ...}` do not force degeneracy. -/
structure ModularContinuationData (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  L : ℂ → ℂ
  entire : Differentiable ℂ L
  matches_LSeries : ∀ s : ℂ, 3 / 2 < s.re →
    L s = LSeries (unconditionalHasseWeilDirichlet W
      (Classical.choice (exists_globalMinimalModel W))).coeff s
  conductor : ℕ
  conductor_pos : 0 < conductor
  rootNumber : ℂ
  rootNumber_sq : rootNumber = 1 ∨ rootNumber = -1
  completedL : ℂ → ℂ
  completedL_entire : Differentiable ℂ completedL
  completedL_eq : ∀ s : ℂ, 0 < s.re →
    completedL s = (conductor : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * L s
  functional_equation : ∀ s : ℂ, completedL s = rootNumber * completedL (2 - s)

theorem ModularContinuationData.functional_equation_on_strip
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (self : ModularContinuationData W) {s : ℂ} (hs₀ : 0 < s.re) (hs₂ : s.re < 2) :
    (self.conductor : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * self.L s =
      self.rootNumber *
        ((self.conductor : ℂ) ^ ((2 - s) / 2) * (2 * Real.pi : ℂ) ^ (-(2 - s)) *
          Complex.Gamma (2 - s) * self.L (2 - s)) := by
  have h2s : 0 < (2 - s).re := by
    simp only [Complex.sub_re]
    norm_num
    linarith
  rw [← self.completedL_eq s hs₀, ← self.completedL_eq (2 - s) h2s]
  exact self.functional_equation s

/-- Analytically continued Hasse-Weil L-function when `ModularContinuationData W` exists. -/
noncomputable def continuedLFunction (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℂ → ℂ :=
  if h : Nonempty (ModularContinuationData W) then (Classical.choice h).L
  else rawHasseWeilLSeries W

theorem continuedLFunction_eq_LSeries_of_re_gt
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (s : ℂ) (hs : 3 / 2 < s.re) :
    continuedLFunction W s =
      LSeries (unconditionalHasseWeilDirichlet W
        (Classical.choice (exists_globalMinimalModel W))).coeff s := by
  unfold continuedLFunction rawHasseWeilLSeries
  split_ifs with h
  · exact (Classical.choice h).matches_LSeries s hs
  · rfl

/-- The 13 rational CM j-invariants over `ℚ` (class number 1 imaginary quadratic orders). -/
def cmRationalJInvariants : Finset ℚ :=
  { 0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
    16581375, -884736000, -147197952000, -262537412640768000 }

/-- Explicit CM predicate for an elliptic curve over `ℚ`. -/
def HasCM (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop :=
  W.j ∈ cmRationalJInvariants

end Imscribing.Millennium.BSDResolution
