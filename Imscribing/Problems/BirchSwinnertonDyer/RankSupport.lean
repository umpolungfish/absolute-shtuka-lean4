import Mathlib

open scoped Topology

namespace MillenniumBirchSwinnertonDyer

/-- Analytic continuation package for an elliptic curve `W / ℚ`:
    an entire continuation `L` of the Dirichlet series together with a
    Taylor certificate at `s = 1` witnessing that `analyticOrder` is the
    true vanishing order of `L`. -/
structure EllipticCurveBSDData (W : WeierstrassCurve ℚ) (_ : W.IsElliptic) where
  L                 : ℂ → ℂ
  entire            : Differentiable ℂ L
  analyticOrder     : ℕ
  remainder         : ℂ → ℂ
  rem_analytic      : AnalyticAt ℂ remainder 1
  rem_ne_zero       : remainder 1 ≠ 0
  taylor_factor     : ∀ᶠ s in 𝓝 (1 : ℂ),
    L s = (s - 1) ^ analyticOrder * remainder s
  coeff             : ℕ → ℂ
  agrees_on_halfplane : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L s = LSeries coeff s

/-- Analytic rank: `ord_{s=1} L(W, s)`, read off the continuation package. -/
noncomputable def analyticRank (W : WeierstrassCurve ℚ) (h : W.IsElliptic)
    (bsdData : EllipticCurveBSDData W h) : ℕ :=
  bsdData.analyticOrder

/-- Elliptic (Mordell-Weil) rank: `finrank ℚ (W(ℚ) ⊗ ℚ)`. -/
noncomputable def ellipticRank (W : WeierstrassCurve ℚ) (h : W.IsElliptic) : ℕ := by
  letI := h
  exact Module.finrank ℚ (TensorProduct ℤ ℚ W.toAffine.Point)

end MillenniumBirchSwinnertonDyer
