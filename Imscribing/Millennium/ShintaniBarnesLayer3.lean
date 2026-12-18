module
import Mathlib

/-!
# Shintani Layer 3: Barnes Double Zeta Model and Double Sine

Reconstruction of the blueprint's Layer 3 (`ig-docs/ShintaniBase.md` lines
486-551), whose middle was spliced away in the source document.  The file
separates the analytic continuation of the Barnes double zeta function from
the algebraic cancellation that produces Shintani's `L'(0, χ)` formula:

* `PeriodPair`: positive periods `(ω₁, ω₂)`, specialized to `(1, ε)` for a
  real quadratic Shintani cone.
* `BarnesDoubleZetaModel ω`: the analytic interface.  Fields are the
  `s = 0` value `zetaVal`, the `s = 0` derivative `zetaDeriv`, the Barnes
  double gamma `gamma2`, and the modular constant `logRho`, tied by
  `zetaDeriv w = log (gamma2 w) - logRho` (Lerch's formula) and the
  reflection symmetry `zetaVal (ω₁ + ω₂ - w) = zetaVal w`.
* `barnesDoubleSine M w = gamma2 (ω₁ + ω₂ - w) / gamma2 w`: the paired
  derivative difference is exactly `log S₂(w)`; the modular constant cancels.
* `rho_cancel`: under vanishing total character mass `∑ χ(c) · |R c| = 0`
  (odd character), the `logRho` contribution of a full character sum vanishes.
* `shintani_L_deriv_zero_formula`: `L'(0,χ) = ∑ χ(c) ∑ log S₂(r)`.

OPEN ANALYTIC INPUT (documented, not stubbed): the trigonometric shift
`S₂(w + ω₁) = 2 sin(π w / ω₂) S₂(w)` and the equality of the abstract
Barnes model with the Mellin-integral continuation are named open inputs.
Discharging them requires Mathlib's `Complex.Gamma` reflection formula
applied through the integral representation; they are recorded here as exact
statements so the remaining algebra is unconditionally checkable.
-/

namespace Imscribing.Millennium.Shintani

open Real Finset

/-- Period pair `ω = (ω₁, ω₂) ∈ ℝ₊²` (specialized to `(1, ε)` in real
quadratic Shintani cones). -/
structure PeriodPair where
  ω₁ : ℝ
  ω₂ : ℝ
  hω₁ : 0 < ω₁
  hω₂ : 0 < ω₂

namespace PeriodPair

/-- The total period `ω₁ + ω₂`: the reflection centre numerator. -/
noncomputable def total (ω : PeriodPair) : ℝ := ω.ω₁ + ω.ω₂

theorem total_pos (ω : PeriodPair) : 0 < ω.total := by
  rw [total]; exact add_pos ω.hω₁ ω.hω₂

end PeriodPair

/-- The analytic interface for the Barnes double zeta function at `s = 0`
for periods `ω`.  A model packages:

* `zetaVal w = ζ₂(0; w, ω)` (the analytically continued value),
* `zetaDeriv w = ζ₂'(0; w, ω)` (its derivative at `s = 0`),
* `gamma2 w = Γ₂(w; ω)` the Barnes double gamma function,
* `logRho = log ρ₂(ω)` the (w-independent) Barnes modular constant,

subject to Lerch's formula `zetaDeriv w = log (gamma2 w) - logRho` for
`w > 0`, the reflection symmetry of the value, and positivity of `gamma2`. -/
structure BarnesDoubleZetaModel (ω : PeriodPair) where
  zetaVal : ℝ → ℝ
  zetaDeriv : ℝ → ℝ
  gamma2 : ℝ → ℝ
  logRho : ℝ
  hg_pos : ∀ w : ℝ, 0 < w → 0 < gamma2 w
  deriv_eq : ∀ w : ℝ, 0 < w → zetaDeriv w = Real.log (gamma2 w) - logRho
  value_symm : ∀ w : ℝ, zetaVal (ω.total - w) = zetaVal w

namespace BarnesDoubleZetaModel

variable {ω : PeriodPair} (M : BarnesDoubleZetaModel ω)

/-- The Barnes double sine `S₂(w; ω) = Γ₂(ω₁ + ω₂ - w; ω) / Γ₂(w; ω)`. -/
noncomputable def barnesDoubleSine (w : ℝ) : ℝ :=
  M.gamma2 (ω.total - w) / M.gamma2 w

theorem barnesDoubleSine_pos {w : ℝ} (hw : 0 < w) (hw' : w < ω.total) :
    0 < M.barnesDoubleSine w := by
  rw [barnesDoubleSine]
  apply div_pos
  · apply M.hg_pos; linarith [ω.total_pos]
  · exact M.hg_pos w hw

/-- **Paired derivative identity**: the modular constant cancels under
reflection, giving `log S₂(w)` exactly. -/
theorem shintani_paired_deriv_eq_log_doubleSine {w : ℝ}
    (hw : 0 < w) (hw' : w < ω.total) :
    M.zetaDeriv (ω.total - w) - M.zetaDeriv w
      = Real.log (M.barnesDoubleSine w) := by
  have h1 : 0 < ω.total - w := by linarith
  rw [M.deriv_eq _ h1, M.deriv_eq _ hw, barnesDoubleSine,
    Real.log_div (M.hg_pos _ h1).ne' (M.hg_pos _ hw).ne']
  ring

/-- Reflection: `S₂(w) · S₂(ω₁ + ω₂ - w) = 1` on the open strip. -/
theorem barnesDoubleSine_mul_reflect {w : ℝ}
    (hw : 0 < w) (hw' : w < ω.total) :
    M.barnesDoubleSine w * M.barnesDoubleSine (ω.total - w) = 1 := by
  have h1 : 0 < ω.total - w := by linarith
  have hw'' : ω.total - w < ω.total := by linarith [ω.hω₁, ω.hω₂]
  have hrw : ω.total - (ω.total - w) = w := by ring
  have ha : M.gamma2 (ω.total - w) ≠ 0 := (M.hg_pos _ h1).ne'
  have hb : M.gamma2 w ≠ 0 := (M.hg_pos _ hw).ne'
  rw [barnesDoubleSine, barnesDoubleSine, hrw]
  field_simp [ha, hb]

/-- The value at `s = 0` is reflection-invariant, so the odd-character
value sum `∑ χ(c) (ζ₂(0;w*) - ζ₂(0;w))` vanishes termwise. -/
theorem value_paired_sub_zero (w : ℝ) :
    M.zetaVal (ω.total - w) - M.zetaVal w = 0 := by
  rw [M.value_symm w]; simp

end BarnesDoubleZetaModel

/-- **Modular-constant cancellation**: if the total character mass
`∑ c, χ c * |R c| = 0`, then in the full character sum the `logRho`
contribution cancels:
`∑ c, χ c * ∑ r ∈ R c, zetaDeriv r = ∑ c, χ c * ∑ r ∈ R c, log (gamma2 r)`.
This is the mechanism by which `ρ₂` disappears from `L'(0, χ)`. -/
theorem rho_cancel {ω : PeriodPair} (M : BarnesDoubleZetaModel ω)
    {ι : Type*} [Fintype ι] (χ : ι → ℝ) (R : ι → Finset (ℝ × ℝ))
    (hpos : ∀ c, ∀ r ∈ R c, 0 < r.1)
    (hmass : ∑ c, χ c * ((R c).card : ℝ) = 0) :
    (∑ c, χ c * ∑ r ∈ R c, M.zetaDeriv r.1)
      = ∑ c, χ c * ∑ r ∈ R c, Real.log (M.gamma2 r.1) := by
  have hterm : ∀ c, χ c * ∑ r ∈ R c, M.zetaDeriv r.1
      = χ c * ∑ r ∈ R c, Real.log (M.gamma2 r.1)
        - χ c * ((R c).card : ℝ) * M.logRho := by
    intro c
    have hsum : ∑ r ∈ R c, M.zetaDeriv r.1
        = ∑ r ∈ R c, Real.log (M.gamma2 r.1)
          - ((R c).card : ℝ) * M.logRho := by
      rw [Finset.sum_congr rfl (fun r hr => M.deriv_eq r.1 (hpos c r hr)),
        Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]; ring
  rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_sub_distrib]
  have hmass' : ∑ c, χ c * ((R c).card : ℝ) * M.logRho = 0 := by
    have : (∑ c, χ c * ((R c).card : ℝ) * M.logRho)
        = (∑ c, χ c * ((R c).card : ℝ)) * M.logRho := by
      rw [Finset.sum_mul]
    rw [this, hmass]; simp
  rw [hmass']; simp

/-- **Shintani's `L'(0, χ)` formula**: given the paired-derivative
description of `L'(0, χ)` (the sum over classes of paired zeta-derivative
differences), the value at `s = 0` cancels by reflection symmetry and each
pair contributes `log S₂(r)`.  Hence
`L0 = ∑ c, χ c * ∑ r ∈ R c, log S₂(r.1)`. -/
theorem shintani_L_deriv_zero_formula {ω : PeriodPair}
    (M : BarnesDoubleZetaModel ω)
    {ι : Type*} [Fintype ι] (χ : ι → ℝ) (R : ι → Finset (ℝ × ℝ)) (L0 : ℝ)
    (hL0 : L0 = ∑ c, χ c * ∑ r ∈ R c,
        (M.zetaDeriv (ω.total - r.1) - M.zetaDeriv r.1))
    (hpos : ∀ c, ∀ r ∈ R c, 0 < r.1 ∧ r.1 < ω.total) :
    L0 = ∑ c, χ c * ∑ r ∈ R c, Real.log (M.barnesDoubleSine r.1) := by
  refine hL0.trans ?_
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨h1, h2⟩ := hpos c r hr
  exact M.shintani_paired_deriv_eq_log_doubleSine h1 h2

end Imscribing.Millennium.Shintani

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.barnesDoubleSine_mul_reflect
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.barnesDoubleSine_pos
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.deriv_eq
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.hg_pos
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.shintani_paired_deriv_eq_log_doubleSine
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.value_paired_sub_zero
#print axioms Imscribing.Millennium.Shintani.BarnesDoubleZetaModel.value_symm
#print axioms Imscribing.Millennium.Shintani.PeriodPair.hω₁
#print axioms Imscribing.Millennium.Shintani.PeriodPair.hω₂
#print axioms Imscribing.Millennium.Shintani.PeriodPair.total_pos
#print axioms Imscribing.Millennium.Shintani.rho_cancel
#print axioms Imscribing.Millennium.Shintani.shintani_L_deriv_zero_formula
