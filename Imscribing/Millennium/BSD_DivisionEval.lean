import Imscribing.Millennium.BSD_DualFrameClosure

open Polynomial
open Imscribing.Millennium
open scoped Classical Polynomial.Bivariate

namespace Imscribing.Millennium.BSDDivisionEval

open WeierstrassCurve
open WeierstrassCurve.Affine

variable {F : Type*} [Field F] (a b : F)

/-- Short Weierstrass model `y² = x³ + a x + b`. -/
noncomputable def shortCurve : WeierstrassCurve F := ⟨0, 0, 0, a, b⟩

lemma shortCurve_Ψ₂Sq_eval (x : F) :
    ((shortCurve a b).Ψ₂Sq).eval x = 4 * (x ^ 3 + a * x + b) := by
  simp [Ψ₂Sq, b₂, b₄, b₆, shortCurve]
  ring

lemma shortCurve_ψ₂_evalEval (x y : F) :
    ((shortCurve a b).ψ 2).evalEval x y = 2 * y := by
  have h : (shortCurve a b).ψ 2 = (shortCurve a b).ψ₂ := by simp [ψ_two]
  rw [h]
  simp [ψ₂, Affine.evalEval_polynomialY, shortCurve]

lemma shortCurve_φ₂_evalEval (x y : F) (heq : y ^ 2 = x ^ 3 + a * x + b) :
    ((shortCurve a b).φ 2).evalEval x y = ((shortCurve a b).Φ 2).eval x := by
  have hψ : ((shortCurve a b).ψ₂).evalEval x y = 2 * y := by
    simp [ψ₂, Affine.evalEval_polynomialY, shortCurve]
  rw [φ_two]
  simp only [evalEval, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  have hψ' : (((shortCurve a b).ψ₂).eval (C y)).eval x = 2 * y := hψ
  rw [hψ']
  simp [Φ_two, Ψ₃, b₂, b₄, b₆, b₈, shortCurve]
  linear_combination 4 * x * heq

/-- Duplication formula in the short model, in univariate division-polynomial
    terms. -/
theorem short_x_add_self {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2 : (2 : F) * y ≠ 0) :
    (shortCurve a b).toAffine.addX x x
        ((shortCurve a b).toAffine.slope x x y y) =
      ((shortCurve a b).Φ 2).eval x / ((shortCurve a b).Ψ₂Sq).eval x := by
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simp [shortCurve] at h1
    exact h1
  have hmain := BSDDualFrameClosure.x_add_self (shortCurve a b) h (by
    dsimp only [shortCurve]
    simpa using h2)
  rw [hmain, shortCurve_φ₂_evalEval a b x y heq, shortCurve_ψ₂_evalEval a b x y,
    shortCurve_Ψ₂Sq_eval a b x]
  rw [← heq]
  field_simp
  ring

/-- Evaluation at a point on the curve descends through the coordinate ring:
    if two bivariate polynomials agree in `CoordinateRing`, they have the same
    value at every point of the curve. -/
lemma evalEval_eq_of_mk_eq {W' : Affine F} {x y : F} (heq : W'.Equation x y)
    {p q : F[X][Y]} (h : CoordinateRing.mk W' p = CoordinateRing.mk W' q) :
    p.evalEval x y = q.evalEval x y := by
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_mk.mp h
  have h0 : (p - q).evalEval x y = 0 := by
    rw [hc]
    have hpoly : W'.polynomial.evalEval x y = 0 := by
      rw [Affine.evalEval_polynomial]
      exact sub_eq_zero.mpr ((Affine.equation_iff x y).mp heq)
    simp only [evalEval, eval_mul, hpoly, zero_mul]
  have h1 : p.evalEval x y - q.evalEval x y = 0 := by
    simpa only [evalEval, eval_sub] using h0
  exact sub_eq_zero.mp h1

lemma ψ_evalEval_eq_Ψ {W : WeierstrassCurve F} {x y : F} (heq : W.toAffine.Equation x y)
    (n : ℤ) :
    (W.ψ n).evalEval x y = (W.Ψ n).evalEval x y :=
  evalEval_eq_of_mk_eq heq (Affine.CoordinateRing.mk_ψ W n)

lemma φ_evalEval_eq_Φ_eval {W : WeierstrassCurve F} {x y : F}
    (heq : W.toAffine.Equation x y) (n : ℤ) :
    (W.φ n).evalEval x y = (W.Φ n).eval x := by
  have h := evalEval_eq_of_mk_eq heq (Affine.CoordinateRing.mk_φ W n)
  simpa only [evalEval, eval_C] using h

lemma ψ_sq_evalEval_eq_ΨSq_eval {W : WeierstrassCurve F} {x y : F}
    (heq : W.toAffine.Equation x y) (n : ℤ) :
    ((W.ψ n).evalEval x y) ^ 2 = (W.ΨSq n).eval x := by
  have hmk : CoordinateRing.mk W.toAffine ((W.ψ n) ^ 2) =
      CoordinateRing.mk W.toAffine (C (W.ΨSq n)) := by
    rw [map_pow, Affine.CoordinateRing.mk_ψ W n, Affine.CoordinateRing.mk_Ψ_sq W n]
  have h := evalEval_eq_of_mk_eq heq hmk
  simpa only [evalEval, eval_pow, eval_C] using h

lemma short_ψ_evalEval {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ) :
    ((shortCurve a b).ψ n).evalEval x y =
      ((shortCurve a b).preΨ n).eval x * (if Even n then 2 * y else 1) := by
  have heq' : (shortCurve a b).toAffine.Equation x y := by
    rw [Affine.equation_iff]
    simp [shortCurve, heq]
  rw [ψ_evalEval_eq_Ψ heq']
  by_cases hEven : Even n
  · simp [WeierstrassCurve.Ψ, hEven, ψ₂, Affine.evalEval_polynomialY, shortCurve, evalEval]
  · simp [WeierstrassCurve.Ψ, hEven, evalEval]

lemma short_ΨSq_eval (x : F) (n : ℤ) :
    ((shortCurve a b).ΨSq n).eval x =
      (((shortCurve a b).preΨ n).eval x) ^ 2 *
        (if Even n then 4 * (x ^ 3 + a * x + b) else 1) := by
  by_cases hEven : Even n
  · simp [ΨSq, hEven, shortCurve_Ψ₂Sq_eval a b x]
  · simp [ΨSq, hEven]

/-- Candidate `x`-coordinate of `n • P` for `P = (x, y)` on the short model. -/
noncomputable def xCand (x : F) (n : ℤ) : F :=
  ((shortCurve a b).Φ n).eval x / ((shortCurve a b).ΨSq n).eval x

/-- Candidate `y`-coordinate of `n • P`, recovered from the `x`-coordinates of
    `(n−1) • P` and `(n+1) • P` via
    `x_{n+1} − x_{n−1} = −4y·y_n / (x_n − x)²`. -/
noncomputable def yCand (x y : F) (n : ℤ) : F :=
  if n = 1 then y
  else if n = 0 then 0
  else -(xCand a b x (n + 1) - xCand a b x (n - 1)) * (xCand a b x n - x) ^ 2 / (4 * y)

lemma short_Φ_eval {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ) :
    ((shortCurve a b).Φ n).eval x =
      x * (((shortCurve a b).ψ n).evalEval x y) ^ 2 -
        ((shortCurve a b).ψ (n + 1)).evalEval x y *
          ((shortCurve a b).ψ (n - 1)).evalEval x y := by
  have heq' : (shortCurve a b).toAffine.Equation x y := by
    rw [Affine.equation_iff]
    simp [shortCurve, heq]
  have hΨ : ((shortCurve a b).ΨSq n).eval x =
      (((shortCurve a b).ψ n).evalEval x y) ^ 2 :=
    (ψ_sq_evalEval_eq_ΨSq_eval heq' n).symm
  rw [WeierstrassCurve.Φ, eval_sub, eval_mul, eval_mul, eval_X, hΨ,
    short_ψ_evalEval a b heq (n + 1), short_ψ_evalEval a b heq (n - 1)]
  by_cases hEven : Even n
  · have h1 : Even (n + 1) ↔ False := by simp [hEven]
    have h2 : ¬ Even (n + 1 : ℤ) := by
      rw [Int.even_add_one]
      simp [hEven]
    have h3 : ¬ Even (n - 1 : ℤ) := by
      obtain ⟨k, hk⟩ := hEven
      rintro ⟨j, hj⟩
      omega
    simp [hEven, h2, h3]
  · have h2 : Even (n + 1 : ℤ) := by
      rw [Int.even_add_one]
      simp [hEven]
    have h3 : Even (n - 1 : ℤ) := by
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hEven
      exact ⟨k, by omega⟩
    simp [hEven, h2, h3, shortCurve_Ψ₂Sq_eval a b x, ← heq]
    ring

lemma xCand_eq {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ)
    (hW : ((shortCurve a b).ψ n).evalEval x y ≠ 0) :
    xCand a b x n = x - ((shortCurve a b).ψ (n + 1)).evalEval x y *
        ((shortCurve a b).ψ (n - 1)).evalEval x y /
        (((shortCurve a b).ψ n).evalEval x y) ^ 2 := by
  have heq' : (shortCurve a b).toAffine.Equation x y := by
    rw [Affine.equation_iff]
    simp [shortCurve, heq]
  have hΨ : ((shortCurve a b).ΨSq n).eval x =
      (((shortCurve a b).ψ n).evalEval x y) ^ 2 :=
    (ψ_sq_evalEval_eq_ΨSq_eval heq' n).symm
  unfold xCand
  rw [short_Φ_eval a b heq n, hΨ]
  field_simp

/-! ### Pointwise recurrences on the short curve -/

section Pointwise

open WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- `x_{n+1} − x_{n-1} = −4 y_n y / (x_n − x)²` for `P_n + P`, `P_n − P`. -/
theorem short_addX_diff (a b : F) {x y xn yn : F}
    (heq : y ^ 2 = x ^ 3 + a * x + b) (heqn : yn ^ 2 = xn ^ 3 + a * xn + b)
    (hxnx : xn ≠ x) :
    ((shortCurve a b).toAffine.addX xn x ((shortCurve a b).toAffine.slope xn x yn y)) -
        ((shortCurve a b).toAffine.addX xn x
            ((shortCurve a b).toAffine.slope xn x yn (-y))) =
      -4 * yn * y / (xn - x) ^ 2 := by
  have hxnx' : xn - x ≠ 0 := sub_ne_zero.mpr hxnx
  have hxnx2 : (xn - x) ^ 2 ≠ 0 := pow_ne_zero 2 hxnx'
  rw [slope_of_X_ne hxnx, slope_of_X_ne hxnx]
  simp only [Affine.addX, shortCurve]
  field_simp
  ring_nf

/-- `x_{n+1} + x_{n-1}` for `P_n + P`, `P_n − P`. -/
theorem short_addX_sum (a b : F) {x y xn yn : F}
    (heq : y ^ 2 = x ^ 3 + a * x + b) (heqn : yn ^ 2 = xn ^ 3 + a * xn + b)
    (hxnx : xn ≠ x) :
    ((shortCurve a b).toAffine.addX xn x ((shortCurve a b).toAffine.slope xn x yn y)) +
        ((shortCurve a b).toAffine.addX xn x
            ((shortCurve a b).toAffine.slope xn x yn (-y))) =
      4 * (xn ^ 3 + a * xn + b) / (xn - x) ^ 2 -
        2 * (xn ^ 2 + xn * x + x ^ 2 + a) / (xn - x) - 2 * xn - 2 * x := by
  have hxnx' : xn - x ≠ 0 := sub_ne_zero.mpr hxnx
  have hxnx2 : (xn - x) ^ 2 ≠ 0 := pow_ne_zero 2 hxnx'
  rw [slope_of_X_ne hxnx, slope_of_X_ne hxnx]
  simp only [Affine.addX, shortCurve]
  field_simp
  ring_nf
  have hcurve : y ^ 2 = x ^ 3 + a * x + b := heq
  have hcurven : yn ^ 2 = xn ^ 3 + a * xn + b := heqn
  linear_combination (2) * hcurven + (2) * hcurve

end Pointwise



/-! ### Ward-sequence `x`-recurrence -/

noncomputable def xW {x : F} (W : ℤ → F) (n : ℤ) : F :=
  x - W (n + 1) * W (n - 1) / (W n) ^ 2

/-- `x_{n+1} − x_{n-1}` for `x_n = x - W_{n+1}W_{n-1}/W_n²`, using
    `W_{2n} W_2 = W_{n-1}² W_n W_{n+2} - W_{n-2} W_n W_{n+1}²`. -/
theorem xW_diff {x : F} (W : ℤ → F) (n : ℤ)
    (hn : W n ≠ 0) (hn1 : W (n + 1) ≠ 0) (hn_1 : W (n - 1) ≠ 0)
    (hE : W (2 * n) * W 2 = W (n - 1) ^ 2 * W n * W (n + 2) -
      W (n - 2) * W n * W (n + 1) ^ 2) :
    xW (x := x) W (n + 1) - xW (x := x) W (n - 1) = -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2) := by
  unfold xW
  field_simp
  simp only [show (n - 1) + 1 = n by ring, show n - 1 - 1 = n - 2 by ring,
    show (n + 1) - 1 = n by ring, show (n + 1) + 1 = n + 2 by ring,
    show (n - 1) + 1 = n by ring, show n - 1 + 1 = n by ring]
  linear_combination hE

lemma xCand_eq_xW {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ)
    (hW : ((shortCurve a b).ψ n).evalEval x y ≠ 0) :
    xCand a b x n = xW (x := x) (fun k => ((shortCurve a b).ψ k).evalEval x y) n := by
  have h := xCand_eq a b heq n hW
  unfold xW
  simpa [xCand] using h





lemma xW_sub_x {x : F} (W : ℤ → F) (n : ℤ) :
    xW W (x := x) n - x = -(W (n + 1) * W (n - 1)) / (W n) ^ 2 := by
  unfold xW
  ring

lemma xW_one {x : F} (W : ℤ → F) (hW0 : W 0 = 0) (hW1 : W 1 = 1) :
    xW W (x := x) 1 = x := by
  unfold xW
  norm_num [hW0, hW1]

lemma xW_neg_one {x : F} (W : ℤ → F) (hW0 : W 0 = 0) (hW1 : W 1 = 1) :
    xW W (x := x) (-1) = x := by
  unfold xW
  norm_num [hW0, hW1]

lemma pointwise_diff_to_xW_diff {x yn y xn : F} (W : ℤ → F) (n : ℤ)
    (hn : W n ≠ 0) (hn1 : W (n + 1) ≠ 0) (hn_1 : W (n - 1) ≠ 0)
    (hxn : xn = xW W (x := x) n)
    (hyn : yn = W (2 * n) / (2 * (W n) ^ 4))
    (hW2 : W 2 = 2 * y)
    (hxnx : xn - x ≠ 0) :
    -4 * yn * y / (xn - x) ^ 2 =
      -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2) := by
  have hxnx' : xn - x = -(W (n + 1) * W (n - 1)) / (W n) ^ 2 := by
    rw [hxn]
    exact Imscribing.Millennium.BSDDivisionEval.xW_sub_x W n
  rw [hxnx', hyn, hW2]
  field_simp
  rw [show (4 : F) = 2 * 2 by norm_num]
  field_simp

theorem xW_match_pos {x : F} (W : ℤ → F) (XS : ℤ → F)
    (hXS : ∀ n : ℤ,
      XS (n + 1) - XS (n - 1) = -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2))
    (hW : ∀ n : ℤ,
      xW W (x := x) (n + 1) - xW W (x := x) (n - 1) =
        -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2))
    (hXS1 : XS 1 = xW W (x := x) 1)
    (hXS2 : XS 2 = xW W (x := x) 2) (n : ℕ) :
    XS ((n : ℤ) + 1) = xW W (x := x) ((n : ℤ) + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hXS1
  | one => simpa using hXS2
  | more k ih0 ih1 =>
      have hxs := hXS ((k : ℤ) + 1 + 1)
      have hwx := hW ((k : ℤ) + 1 + 1)
      -- goal at k+3
      have hmatch1 : XS ((k : ℤ) + 1) = xW W (x := x) ((k : ℤ) + 1) := by simpa using ih0
      have hxsc : XS ((k : ℤ) + 1 + 1 + 1) - XS ((k : ℤ) + 1 + 1 - 1) =
          -(W (2 * ((k : ℤ) + 1 + 1)) * W 2) / (W (((k : ℤ) + 1 + 1) + 1) ^ 2 *
            W (((k : ℤ) + 1 + 1) - 1) ^ 2) := by simpa using hxs
      have hwxc : xW W (x := x) ((k : ℤ) + 1 + 1 + 1) -
          xW W (x := x) ((k : ℤ) + 1 + 1 - 1) =
          -(W (2 * ((k : ℤ) + 1 + 1)) * W 2) / (W (((k : ℤ) + 1 + 1) + 1) ^ 2 *
            W (((k : ℤ) + 1 + 1) - 1) ^ 2) := by simpa using hwx
      -- use hXS at n=k+1 instead, relating XS(k+2)-XS(k) not; use hXS at k+2 printed above relates k+3,k+1
      have hXSk : XS (((k : ℤ) + 2) + 1) - XS (((k : ℤ) + 2) - 1) =
          -(W (2 * ((k : ℤ) + 2)) * W 2) / (W (((k : ℤ) + 2) + 1) ^ 2 * W (((k : ℤ) + 2) - 1) ^ 2) := hXS _
      have hWk : xW W (x := x) (((k : ℤ) + 2) + 1) - xW W (x := x) (((k : ℤ) + 2) - 1) =
          -(W (2 * ((k : ℤ) + 2)) * W 2) / (W (((k : ℤ) + 2) + 1) ^ 2 * W (((k : ℤ) + 2) - 1) ^ 2) := hW _
      have hm : XS (((k : ℤ) + 2) - 1) = xW W (x := x) (((k : ℤ) + 2) - 1) := by
        have heq : ((k : ℤ) + 2 - 1) = k + 1 := by ring
        rw [heq]
        simpa using hmatch1
      have hxsdiff : XS (((k : ℤ) + 2) + 1) - XS (((k : ℤ) + 2) - 1) =
          xW W (x := x) (((k : ℤ) + 2) + 1) - xW W (x := x) (((k : ℤ) + 2) - 1) := by
        rw [hXSk, hWk]
      have hfinal : XS (((k : ℤ) + 2) + 1) = xW W (x := x) (((k : ℤ) + 2) + 1) := by
        have hXSkm := hxsdiff
        rw [hm] at hXSkm
        exact sub_left_inj.mp hXSkm
      simpa [add_assoc, add_comm, add_left_comm] using hfinal

lemma xCand_diff_w {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b) (n : ℤ)
    (hn : ((shortCurve a b).ψ n).evalEval x y ≠ 0)
    (hn1 : ((shortCurve a b).ψ (n + 1)).evalEval x y ≠ 0)
    (hn_1 : ((shortCurve a b).ψ (n - 1)).evalEval x y ≠ 0)
    (hE : ((shortCurve a b).ψ (2 * n)).evalEval x y *
          (((shortCurve a b).ψ 2).evalEval x y) =
        (((shortCurve a b).ψ (n - 1)).evalEval x y) ^ 2 *
          (((shortCurve a b).ψ n).evalEval x y) *
            (((shortCurve a b).ψ (n + 2)).evalEval x y) -
        (((shortCurve a b).ψ (n - 2)).evalEval x y) *
          (((shortCurve a b).ψ n).evalEval x y) *
            (((shortCurve a b).ψ (n + 1)).evalEval x y) ^ 2) :
    xCand a b x (n + 1) - xCand a b x (n - 1) =
      -((((shortCurve a b).ψ (2 * n)).evalEval x y) *
          (((shortCurve a b).ψ 2).evalEval x y)) /
        ((((shortCurve a b).ψ (n + 1)).evalEval x y) ^ 2 *
          ((((shortCurve a b).ψ (n - 1)).evalEval x y) ^ 2)) := by
  rw [xCand_eq_xW a b heq (n + 1) hn1, xCand_eq_xW a b heq (n - 1) hn_1]
  exact xW_diff (x := x) (fun k => ((shortCurve a b).ψ k).evalEval x y) n hn hn1 hn_1 hE

noncomputable def xCoord (Q : ((shortCurve a b).toAffine).Point) : F :=
  match Q with
  | .zero => 0
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ => x

lemma xCoord_some {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y) :
    xCoord a b (WeierstrassCurve.Affine.Point.some h) = x := rfl


lemma short_point_addX_diff {xn yn x y : F}
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (hxnx : xn ≠ x) :
    xCoord a b (WeierstrassCurve.Affine.Point.some hn + WeierstrassCurve.Affine.Point.some h) -
      xCoord a b (WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h) =
      -4 * yn * y / (xn - x) ^ 2 := by
  let Ws := (shortCurve a b).toAffine
  have hxy1 : ¬(xn = x ∧ yn = Ws.negY x y) := fun hp => hxnx hp.1
  have hxy2 : ¬(xn = x ∧ yn = Ws.negY x (Ws.negY x y)) := fun hp => hxnx hp.1
  rw [Affine.Point.add_some hxy1]
  rw [show WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h =
      WeierstrassCurve.Affine.Point.some hn + -WeierstrassCurve.Affine.Point.some h from
        sub_eq_add_neg _ _, Affine.Point.neg_some, Affine.Point.add_some hxy2]
  change Ws.addX xn x (Ws.slope xn x yn y) - Ws.addX xn x (Ws.slope xn x yn (Ws.negY x y)) = _
  simpa [Ws, shortCurve, negY] using short_addX_diff a b
    (x := x) (y := y) (xn := xn) (yn := yn)
    (by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [shortCurve] using h1)
    (by
      have h1 := (Affine.equation_iff xn yn).mp hn.1
      simpa [shortCurve] using h1)
    hxnx


noncomputable def shortP (x y : F) (h : (shortCurve a b).toAffine.Nonsingular x y) :
    ((shortCurve a b).toAffine).Point := WeierstrassCurve.Affine.Point.some h

noncomputable def shortXS (x y : F) (h : (shortCurve a b).toAffine.Nonsingular x y) (n : ℤ) : F :=
  xCoord a b (n • shortP a b x y h)

lemma shortXS_one {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y) :
    shortXS a b x y h 1 = x := by
  unfold shortXS shortP
  norm_num [xCoord]

lemma shortXS_two {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2 : (2 : F) * y ≠ 0) :
    shortXS a b x y h 2 =
      (shortCurve a b).toAffine.addX x x ((shortCurve a b).toAffine.slope x x y y) := by
  unfold shortXS shortP
  rw [show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul]
  simp only [one_zsmul]
  have hxy1 : ¬(x = x ∧ y = (shortCurve a b).toAffine.negY x y) := by
    intro hp
    apply h2
    have hyy : y = -y := by simpa [shortCurve, negY] using hp.2
    linear_combination hyy
  rw [Affine.Point.add_some hxy1]
  rfl

lemma short_point_addX_diff_xW {xn yn x y : F}
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (W : ℤ → F) (n : ℤ)
    (hxnx0 : xn - x ≠ 0)
    (hn0 : W n ≠ 0) (hn1 : W (n + 1) ≠ 0) (hn_1 : W (n - 1) ≠ 0)
    (hxn : xn = xW W (x := x) n)
    (hyn : yn = W (2 * n) / (2 * (W n) ^ 4))
    (hW2 : W 2 = 2 * y) :
    xCoord a b (WeierstrassCurve.Affine.Point.some hn + WeierstrassCurve.Affine.Point.some h) -
      xCoord a b (WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h) =
      -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2) := by
  calc
    xCoord a b (WeierstrassCurve.Affine.Point.some hn + WeierstrassCurve.Affine.Point.some h) -
        xCoord a b (WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h)
        = -4 * yn * y / (xn - x) ^ 2 := short_point_addX_diff a b hn h (sub_ne_zero.mp hxnx0)
    _ = -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2) :=
      pointwise_diff_to_xW_diff W n hn0 hn1 hn_1 hxn hyn hW2 hxnx0

lemma shortXS_diff {xn yn x y : F}
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (W : ℤ → F) (n : ℤ)
    (hPn : n • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn)
    (hxnx0 : xn - x ≠ 0)
    (hn0 : W n ≠ 0) (hn1 : W (n + 1) ≠ 0) (hn_1 : W (n - 1) ≠ 0)
    (hxn : xn = xW W (x := x) n)
    (hyn : yn = W (2 * n) / (2 * (W n) ^ 4))
    (hW2 : W 2 = 2 * y) :
    shortXS a b x y h (n + 1) - shortXS a b x y h (n - 1) =
      -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2) := by
  have hPn' : n • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn := hPn
  have hxnx : xn ≠ x := sub_ne_zero.mp hxnx0
  have hXS1 : shortXS a b x y h (n + 1) =
      xCoord a b (WeierstrassCurve.Affine.Point.some hn + WeierstrassCurve.Affine.Point.some h) := by
    unfold shortXS
    rw [add_zsmul, one_zsmul, hPn', show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
  have hXS_1 : shortXS a b x y h (n - 1) =
      xCoord a b (WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h) := by
    unfold shortXS
    rw [sub_zsmul, one_zsmul, hPn', show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
    simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
  rw [hXS1, hXS_1]
  exact short_point_addX_diff_xW a b hn h W n hxnx0 hn0 hn1 hn_1 hxn hyn hW2


lemma shortXS_one_xW {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b)
    (h : (shortCurve a b).toAffine.Nonsingular x y) :
    shortXS a b x y h 1 = xW (x := x) (fun k => ((shortCurve a b).ψ k).evalEval x y) 1 := by
  rw [shortXS_one]
  symm
  apply xW_one
  · simp
  · simp

lemma shortXS_two_xW {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b)
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2 : (2 : F) * y ≠ 0) :
    shortXS a b x y h 2 = xW (x := x) (fun k => ((shortCurve a b).ψ k).evalEval x y) 2 := by
  rw [shortXS_two a b h h2]
  rw [short_x_add_self a b h h2]
  have hcand : xCand a b x 2 = ((shortCurve a b).Φ 2).eval x / ((shortCurve a b).Ψ₂Sq).eval x := by
    unfold xCand
    rw [ΨSq_two]
  rw [← hcand]
  exact xCand_eq_xW a b heq 2 (by rw [shortCurve_ψ₂_evalEval a b x y]; exact h2)

/-- The pointwise `x_{n+1} + x_{n-1}` formula, rewritten with the Ward
    `x_n - x` and `y_n` expressions. This is the algebraic certificate for the
    sum recurrence: the left side is exactly the right side of `short_addX_sum`,
    the right side depends only on the Ward sequence values and `x`. -/
lemma pointwise_sum_to_xW_sum {x y xn yn : F} (W : ℤ → F) (n : ℤ)
    (heq : y ^ 2 = x ^ 3 + a * x + b) (heqn : yn ^ 2 = xn ^ 3 + a * xn + b)
    (hxn : xn = xW W (x := x) n)
    (hyn : yn = W (2 * n) / (2 * (W n) ^ 4))
    (hW2 : W 2 = 2 * y)
    (hn : W n ≠ 0) (hn1 : W (n + 1) ≠ 0) (hn_1 : W (n - 1) ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    4 * yn ^ 2 / (xn - x) ^ 2 - 2 * (xn ^ 2 + xn * x + x ^ 2 + a) / (xn - x) - 2 * xn - 2 * x =
      (W (2 * n) ^ 2 + (W 2) ^ 2 * (W n) ^ 8) /
          (2 * (W n) ^ 4 * W (n + 1) ^ 2 * W (n - 1) ^ 2) -
        4 * x + 2 * W (n + 1) * W (n - 1) / (W n) ^ 2 := by
  have hxnsub : xn - x = -(W (n + 1) * W (n - 1)) / (W n) ^ 2 := by
    rw [hxn]
    exact xW_sub_x W n
  have hxnsub_ne : xn - x ≠ 0 := by
    rw [hxnsub]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn1 hn_1)) (pow_ne_zero 2 hn)
  have hquad : xn ^ 2 + xn * x + x ^ 2 + a = (yn ^ 2 - y ^ 2) / (xn - x) := by
    field_simp [hxnsub_ne]
    linear_combination heq - heqn
  have hxnexpr : xn = x - W (n + 1) * W (n - 1) / (W n) ^ 2 := by
    calc
      xn = (xn - x) + x := by ring
      _ = -(W (n + 1) * W (n - 1)) / (W n) ^ 2 + x := by rw [hxnsub]
      _ = x - W (n + 1) * W (n - 1) / (W n) ^ 2 := by ring
  rw [hquad, hxnexpr, hyn, hW2]
  field_simp [hn, hn1, hn_1, h2]
  ring_nf

/-- Recover the Ward `y`-coordinate `W_{2n} / (2 W_n^4)` from the `x`-difference
    `x_{n+1} - x_{n-1}` and `x_n - x`. The inputs are the two `xCand` identities
    already proved, so this isolates the `y`-step. -/
lemma yCand_eq_yW_of_xCand_diff {x y : F} (W : ℤ → F) (n : ℤ)
    (hW0 : W 0 = 0) (hW1 : W 1 = 1) (hW2 : W 2 = 2 * y)
    (hn : W n ≠ 0) (hn1 : W (n + 1) ≠ 0) (hn_1 : W (n - 1) ≠ 0)
    (h2y : 2 * y ≠ 0)
    (hdiff : xCand a b x (n + 1) - xCand a b x (n - 1) =
        -(W (2 * n) * W 2) / (W (n + 1) ^ 2 * W (n - 1) ^ 2))
    (hsub : xCand a b x n - x = -(W (n + 1) * W (n - 1)) / (W n) ^ 2) :
    yCand a b x y n = W (2 * n) / (2 * (W n) ^ 4) := by
  have htwo : (2 : F) ≠ 0 := by
    intro h
    apply h2y
    rw [h]
    simp
  have hy : y ≠ 0 := by
    intro h
    apply h2y
    rw [h]
    simp
  have hfour : (4 : F) ≠ 0 := by
    intro h
    apply htwo
    exact mul_self_eq_zero.mp (by simpa [show (4 : F) = 2 * 2 by norm_num] using h)
  by_cases h1 : n = 1
  · subst n
    simp [yCand, hW2, hW1]
    field_simp [htwo]
  · by_cases h0 : n = 0
    · subst n
      simp [yCand, hW0]
    · rw [yCand]
      simp only [h1, ↓reduceIte, h0]
      rw [hdiff, hsub, hW2]
      field_simp [hn, hn1, hn_1, h2y, hy, htwo, hfour]
      ring_nf

/-- The group-law `x_{n+1} + x_{n-1}` identity for the actual scalar-multiplication
    `x`-coordinate, with `n•P = (x_n, y_n)`. This is the left-hand side that the
    Ward sum certificate evaluates. -/
lemma shortXS_sum_of_point {xn yn x y : F}
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (n : ℤ)
    (hPn : n • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn)
    (hxnx : xn ≠ x) :
    shortXS a b x y h (n + 1) + shortXS a b x y h (n - 1) =
      4 * (xn ^ 3 + a * xn + b) / (xn - x) ^ 2 -
        2 * (xn ^ 2 + xn * x + x ^ 2 + a) / (xn - x) - 2 * xn - 2 * x := by
  let Ws := (shortCurve a b).toAffine
  have hXS1 : shortXS a b x y h (n + 1) =
      xCoord a b (WeierstrassCurve.Affine.Point.some hn + WeierstrassCurve.Affine.Point.some h) := by
    unfold shortXS
    rw [add_zsmul, one_zsmul, hPn, show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
  have hXS_1 : shortXS a b x y h (n - 1) =
      xCoord a b (WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h) := by
    unfold shortXS
    rw [sub_zsmul, one_zsmul, hPn, show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
    simp only [← sub_eq_add_neg]
  rw [hXS1, hXS_1]
  have hxy1 : ¬(xn = x ∧ yn = Ws.negY x y) := fun hp => hxnx hp.1
  have hxy2 : ¬(xn = x ∧ yn = Ws.negY x (Ws.negY x y)) := fun hp => hxnx hp.1
  rw [Affine.Point.add_some hxy1]
  rw [show WeierstrassCurve.Affine.Point.some hn - WeierstrassCurve.Affine.Point.some h =
      WeierstrassCurve.Affine.Point.some hn + -WeierstrassCurve.Affine.Point.some h from
        sub_eq_add_neg _ _, Affine.Point.neg_some, Affine.Point.add_some hxy2]
  change Ws.addX xn x (Ws.slope xn x yn y) + Ws.addX xn x (Ws.slope xn x yn (Ws.negY x y)) = _
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  have heqn : yn ^ 2 = xn ^ 3 + a * xn + b := by
    have h1 := (Affine.equation_iff xn yn).mp hn.1
    simpa [shortCurve] using h1
  simpa [Ws, shortCurve, negY] using short_addX_sum a b
    (x := x) (y := y) (xn := xn) (yn := yn) heq heqn hxnx

noncomputable def yCoord (Q : ((shortCurve a b).toAffine).Point) : F :=
  match Q with
  | .zero => 0
  | @WeierstrassCurve.Affine.Point.some _ _ _ _ y _ => y

lemma short_y_add_self {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2 : (2 : F) * y ≠ 0) :
    yCoord a b (WeierstrassCurve.Affine.Point.some h + WeierstrassCurve.Affine.Point.some h) =
      ((shortCurve a b).ψ 4).evalEval x y / (2 * (((shortCurve a b).ψ 2).evalEval x y) ^ 4) := by
  have hyneg : y ≠ -y := by
    intro hy
    apply h2
    linear_combination hy
  have hxy1 : ¬(x = x ∧ y = (shortCurve a b).toAffine.negY x y) := by
    intro hp
    apply hyneg
    simpa [shortCurve, negY] using hp.2
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  have hslope : (shortCurve a b).toAffine.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
    simp [Affine.slope, shortCurve, negY, hyneg]
    ring
  have hpre : ((shortCurve a b).preΨ₄).eval x =
      2 * x ^ 6 + 10 * a * x ^ 4 + 40 * b * x ^ 3 - 10 * a ^ 2 * x ^ 2 -
        8 * a * b * x - 2 * a ^ 3 - 16 * b ^ 2 := by
    simp [preΨ₄, b₂, b₄, b₆, b₈, shortCurve]
    ring
  have hψ2 : Polynomial.eval x (Polynomial.eval (C y) ((shortCurve a b).ψ 2)) = 2 * y := by
    simpa only [evalEval] using shortCurve_ψ₂_evalEval a b x y
  have hψ2' : Polynomial.eval x (Polynomial.eval (C y) (shortCurve a b).ψ₂) = 2 * y := by
    simpa only [ψ_two] using hψ2
  have hψ4 : ((shortCurve a b).ψ 4).evalEval x y =
      (2 * y) * (2 * x ^ 6 + 10 * a * x ^ 4 + 40 * b * x ^ 3 - 10 * a ^ 2 * x ^ 2 -
        8 * a * b * x - 2 * a ^ 3 - 16 * b ^ 2) := by
    rw [ψ_four]
    simp only [evalEval, eval_mul, eval_C]
    rw [hpre, hψ2']
    ring
  have hy : y ≠ 0 := by
    intro hy0
    apply h2
    rw [hy0]
    ring
  have htwo : (2 : F) ≠ 0 := by
    intro hz
    apply h2
    rw [hz]
    simp
  have hfour : (4 : F) ≠ 0 := by
    intro hz
    apply htwo
    exact mul_self_eq_zero.mp (by simpa [show (4 : F) = 2 * 2 by norm_num] using hz)
  have hsixteen : (16 : F) ≠ 0 := by
    intro hz
    apply hfour
    exact mul_self_eq_zero.mp (by simpa [show (16 : F) = 4 * 4 by norm_num] using hz)
  rw [Affine.Point.add_some hxy1]
  change (shortCurve a b).toAffine.addY x x y ((shortCurve a b).toAffine.slope x x y y) =
    ((shortCurve a b).ψ 4).evalEval x y / (2 * (((shortCurve a b).ψ 2).evalEval x y) ^ 4)
  rw [hψ4, shortCurve_ψ₂_evalEval a b x y, hslope]
  simp [addY, negAddY, negY, shortCurve]
  field_simp [h2, hy, htwo, hfour, hsixteen]
  ring_nf
  linear_combination (8 * (a * x - 2 * b + 7 * x ^ 3 - 2 * y ^ 2)) * heq


theorem shortXS_sum_Ward {x y xn yn : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h2y : (2 : F) * y ≠ 0) (n : ℤ)
    (hPn : n • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn)
    (hxn : xn = xW (x := x) (fun k => ((shortCurve a b).ψ k).evalEval x y) n)
    (hyn : yn = ((shortCurve a b).ψ (2 * n)).evalEval x y /
        (2 * (((shortCurve a b).ψ n).evalEval x y) ^ 4))
    (hn0 : ((shortCurve a b).ψ n).evalEval x y ≠ 0)
    (hn1 : ((shortCurve a b).ψ (n + 1)).evalEval x y ≠ 0)
    (hn_1 : ((shortCurve a b).ψ (n - 1)).evalEval x y ≠ 0) :
    shortXS a b x y h (n + 1) + shortXS a b x y h (n - 1) =
      ((((shortCurve a b).ψ (2 * n)).evalEval x y) ^ 2 +
        (((shortCurve a b).ψ 2).evalEval x y) ^ 2 *
          (((shortCurve a b).ψ n).evalEval x y) ^ 8) /
        (2 * (((shortCurve a b).ψ n).evalEval x y) ^ 4 *
          (((shortCurve a b).ψ (n + 1)).evalEval x y) ^ 2 *
            (((shortCurve a b).ψ (n - 1)).evalEval x y) ^ 2) -
        4 * x + 2 * (((shortCurve a b).ψ (n + 1)).evalEval x y) *
          (((shortCurve a b).ψ (n - 1)).evalEval x y) /
          (((shortCurve a b).ψ n).evalEval x y) ^ 2 := by
  have hxnsub : xn - x =
      -((((shortCurve a b).ψ (n + 1)).evalEval x y) *
          (((shortCurve a b).ψ (n - 1)).evalEval x y)) /
        (((shortCurve a b).ψ n).evalEval x y) ^ 2 := by
    rw [hxn]
    exact xW_sub_x (fun k => ((shortCurve a b).ψ k).evalEval x y) n
  have hxnx : xn ≠ x := by
    intro hxx
    apply div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn1 hn_1)) (pow_ne_zero 2 hn0)
    rw [← hxnsub, hxx, sub_self]
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  have heqn : yn ^ 2 = xn ^ 3 + a * xn + b := by
    have h1 := (Affine.equation_iff xn yn).mp hn.1
    simpa [shortCurve] using h1
  have htwo : (2 : F) ≠ 0 := by
    intro hz
    apply h2y
    rw [hz]
    simp
  rw [shortXS_sum_of_point a b hn h n hPn hxnx]
  rw [← heqn]
  exact pointwise_sum_to_xW_sum a b (fun k => ((shortCurve a b).ψ k).evalEval x y) n
    heq heqn hxn hyn (shortCurve_ψ₂_evalEval a b x y) hn0 hn1 hn_1 htwo


/-- The `n = 2` anchor: the actual `y`-coordinate of `2P` is the Ward value. -/
lemma shortXS_two_y {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2 : (2 : F) * y ≠ 0) :
    yCoord a b (2 • shortP a b x y h) =
      ((shortCurve a b).ψ 4).evalEval x y /
        (2 * (((shortCurve a b).ψ 2).evalEval x y) ^ 4) := by
  change yCoord a b (((1 : ℤ) + 1) • shortP a b x y h) = _
  rw [add_zsmul, one_zsmul]
  exact short_y_add_self a b h h2

/-- The `n = 2` anchor for `x`: the actual `x`-coordinate of `2P` is the Ward value. -/
lemma shortXS_two_xW_anchor {x y : F} (heq : y ^ 2 = x ^ 3 + a * x + b)
    (h : (shortCurve a b).toAffine.Nonsingular x y) (h2 : (2 : F) * y ≠ 0) :
    shortXS a b x y h 2 =
      xW (x := x) (fun k => ((shortCurve a b).ψ k).evalEval x y) 2 :=
  shortXS_two_xW a b heq h h2


lemma xCand_one : xCand a b x 1 = x := by
  simp [xCand]

lemma xCand_neg (n : ℤ) : xCand a b x (-n) = xCand a b x n := by
  simp [xCand]

lemma xW_neg {x : F} (W : ℤ → F) (hodd : ∀ n : ℤ, W (-n) = -W n) (n : ℤ) :
    xW (x := x) W (-n) = xW (x := x) W n := by
  unfold xW
  have h1 : -n + 1 = -(n - 1) := by ring
  have h2 : -n - 1 = -(n + 1) := by ring
  rw [h1, h2, hodd (n - 1), hodd (n + 1), hodd n]
  ring

lemma xCand_odd_eval {x y : F} (n : ℤ) :
    ((shortCurve a b).ψ (-n)).evalEval x y = -((shortCurve a b).ψ n).evalEval x y := by
  simp


end Imscribing.Millennium.BSDDivisionEval
