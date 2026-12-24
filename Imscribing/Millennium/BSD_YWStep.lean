import Imscribing.Millennium.BSD_WardFragments
import Imscribing.Millennium.BSD_DivisionEval

open Polynomial
open Imscribing.Millennium
open Imscribing.Millennium.BSDDivisionEval
open Imscribing.Millennium.BSDEDS
open Imscribing.Millennium.BSDEDS.Ward
open scoped Classical Polynomial.Bivariate

namespace Imscribing.Millennium.BSDYWStep

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {F : Type*} [Field F] (a b : F)

/-- Division polynomials evaluated at a point are `normEDS` with the standard
    initial values. -/
lemma shortψ_eval_normEDS {x y : F} (k : ℤ) :
    ((shortCurve a b).ψ k).evalEval x y =
      normEDS (((shortCurve a b).ψ₂).evalEval x y)
        (((shortCurve a b).Ψ₃).eval x) (((shortCurve a b).preΨ₄).eval x) k := by
  rw [WeierstrassCurve.ψ]
  rw [← Polynomial.coe_evalEvalRingHom x y]
  simpa using (map_normEDS (shortCurve a b).ψ₂ (C (shortCurve a b).Ψ₃)
    (C (shortCurve a b).preΨ₄) (evalEvalRingHom x y) k)

/-- The Ward identity for the evaluated division-polynomial sequence. -/
lemma shortψ_eds {x y : F} (m n : ℤ) :
    ((shortCurve a b).ψ (m + n)).evalEval x y * ((shortCurve a b).ψ (m - n)).evalEval x y =
      ((shortCurve a b).ψ (m + 1)).evalEval x y *
          ((shortCurve a b).ψ (m - 1)).evalEval x y *
            (((shortCurve a b).ψ n).evalEval x y) ^ 2 -
        ((shortCurve a b).ψ (n + 1)).evalEval x y *
          ((shortCurve a b).ψ (n - 1)).evalEval x y *
            (((shortCurve a b).ψ m).evalEval x y) ^ 2 := by
  have h := edsIdentity_normEDS
    (b := ((shortCurve a b).ψ₂).evalEval x y)
    (c := ((shortCurve a b).Ψ₃).eval x)
    (d := ((shortCurve a b).preΨ₄).eval x) m n
  unfold EDSIdentity at h
  simpa only [← shortψ_eval_normEDS a b] using h

/-- The even Ward identity used by the `x`-difference and `y` steps. -/
lemma shortψ_evenWard {x y : F} (n : ℤ) :
    ((shortCurve a b).ψ (2 * n)).evalEval x y * ((shortCurve a b).ψ 2).evalEval x y =
      ((shortCurve a b).ψ (n - 1)).evalEval x y ^ 2 *
          ((shortCurve a b).ψ n).evalEval x y *
            ((shortCurve a b).ψ (n + 2)).evalEval x y -
        ((shortCurve a b).ψ (n - 2)).evalEval x y *
          ((shortCurve a b).ψ n).evalEval x y *
            ((shortCurve a b).ψ (n + 1)).evalEval x y ^ 2 := by
  have h := shortψ_eds a b (x := x) (y := y) (n + 1) (n - 1)
  simp only [show n + 1 + (n - 1) = 2 * n by ring,
    show n + 1 - (n - 1) = 2 by ring,
    show n + 1 + 1 = n + 2 by ring,
    show n + 1 - 1 = n by ring,
    show (n - 1) + 1 = n by ring,
    show (n - 1) - 1 = n - 2 by ring] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

/-- The `x`-difference identity for the evaluated division-polynomial sequence,
    obtained from the even Ward identity just proved. -/
lemma xCand_diff_shortψ {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ)
    (hn : ((shortCurve a b).ψ n).evalEval x y ≠ 0)
    (hn1 : ((shortCurve a b).ψ (n + 1)).evalEval x y ≠ 0)
    (hn_1 : ((shortCurve a b).ψ (n - 1)).evalEval x y ≠ 0) :
    xCand a b x (n + 1) - xCand a b x (n - 1) =
      -((((shortCurve a b).ψ (2 * n)).evalEval x y) *
          (((shortCurve a b).ψ 2).evalEval x y)) /
        ((((shortCurve a b).ψ (n + 1)).evalEval x y) ^ 2 *
          (((shortCurve a b).ψ (n - 1)).evalEval x y) ^ 2) := by
  exact xCand_diff_w a b heq n hn hn1 hn_1 (shortψ_evenWard a b (x := x) (y := y) n)

/-- `x_n - x` for the evaluated division-polynomial sequence. -/
lemma xCand_sub_shortψ {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ)
    (hn : ((shortCurve a b).ψ n).evalEval x y ≠ 0) :
    xCand a b x n - x =
      -((((shortCurve a b).ψ (n + 1)).evalEval x y) *
          (((shortCurve a b).ψ (n - 1)).evalEval x y)) /
        (((shortCurve a b).ψ n).evalEval x y) ^ 2 := by
  rw [xCand_eq_xW a b heq n hn]
  exact xW_sub_x (fun k => ((shortCurve a b).ψ k).evalEval x y) n

/-- The `y` step, instantiated at the division polynomials: the `y`-coordinate
    recovered from the `x`-difference is exactly `ψ_{2n} / (2 ψ_n^4)`. -/
lemma yCand_eq_yW_shortψ {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ)
    (h2y : (2 : F) * y ≠ 0)
    (hn : ((shortCurve a b).ψ n).evalEval x y ≠ 0)
    (hn1 : ((shortCurve a b).ψ (n + 1)).evalEval x y ≠ 0)
    (hn_1 : ((shortCurve a b).ψ (n - 1)).evalEval x y ≠ 0) :
    yCand a b x y n =
      ((shortCurve a b).ψ (2 * n)).evalEval x y /
        (2 * (((shortCurve a b).ψ n).evalEval x y) ^ 4) := by
  apply Imscribing.Millennium.BSDDivisionEval.yCand_eq_yW_of_xCand_diff a b
    (fun k => ((shortCurve a b).ψ k).evalEval x y) n
  · simp
  · simp
  · exact shortCurve_ψ₂_evalEval a b x y
  · exact hn
  · exact hn1
  · exact hn_1
  · exact h2y
  · exact xCand_diff_shortψ a b heq n hn hn1 hn_1
  · exact xCand_sub_shortψ a b heq n hn

/-- At `n = 2` the recovered Ward `y` and the actual group-law `y` agree. -/
lemma yCand_two_eq_shortXS_two {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y) (h2 : (2 : F) * y ≠ 0)
    (h3 : ((shortCurve a b).ψ 3).evalEval x y ≠ 0) :
    yCand a b x y 2 = yCoord a b (2 • shortP a b x y h) := by
  rw [shortXS_two_y a b h h2]
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  apply yCand_eq_yW_shortψ a b heq 2 h2
  · rw [shortCurve_ψ₂_evalEval a b x y]
    exact h2
  · exact h3
  · simp

end Imscribing.Millennium.BSDYWStep
