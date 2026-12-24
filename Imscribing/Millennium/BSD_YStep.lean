import Imscribing.Millennium.BSD_DivisionEval
import Imscribing.Millennium.BSD_YWStep

open Polynomial
open WeierstrassCurve
open WeierstrassCurve.Affine
open scoped Classical Polynomial.Bivariate

namespace Imscribing.Millennium.BSDDivisionEval

variable {F : Type*} [Field F] (a b : F)

/-- Candidate y-coordinate `yW(n) = ψ_{2n} / (2 ψ_n⁴)`. -/
noncomputable def yW (W : ℤ → F) (n : ℤ) : F :=
  W (2 * n) / (2 * (W n) ^ 4)

/-- **Y-coordinate induction step (point form).** If `(k+1) • P = (xn, yn)` with
    `xn = xW(k+1)`, the `x`-coordinates of `k • P` and `(k+2) • P` agree with
    `xW`, and `ψ_k, ψ_{k+1}, ψ_{k+2}` are nonzero at `P`, then
    `yn = ψ_{2(k+1)} / (2 ψ_{k+1}⁴)`. The proof applies the pointwise
    `x`-difference identity at index `k+1`, which expresses `yn` through the
    candidate `x`-coordinates; that expression is `yCand(k+1)`, and the Ward
    identity identifies it with the displayed quotient. -/
lemma yW_step {x y xn yn : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h2y : (2 : F) * y ≠ 0) (k : ℤ)
    (hPk1 : (k + 1) • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn)
    (hxn : xn = xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (k + 1))
    (hxW_k : xCoord a b (k • shortP a b x y h) =
      xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) k)
    (hxW_k2 : xCoord a b ((k + 2) • shortP a b x y h) =
      xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (k + 2))
    (hk : ((shortCurve a b).ψ k).evalEval x y ≠ 0)
    (hk1 : ((shortCurve a b).ψ (k + 1)).evalEval x y ≠ 0)
    (hk2 : ((shortCurve a b).ψ (k + 2)).evalEval x y ≠ 0) :
    yn = ((shortCurve a b).ψ (2 * (k + 1))).evalEval x y /
        (2 * (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 4) := by
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  have hy : y ≠ 0 := by
    intro hy0
    apply h2y
    rw [hy0]
    simp
  have h2ne : (2 : F) ≠ 0 := by
    intro hz
    apply h2y
    rw [hz]
    simp
  have h4y : (4 : F) * y ≠ 0 := by
    intro h4
    apply h2y
    have hz : (2 : F) * (2 * y) = 0 := by linear_combination h4
    exact (mul_eq_zero.mp hz).resolve_left h2ne
  have hxnsub : xn - x =
      -((((shortCurve a b).ψ (k + 2)).evalEval x y) *
          (((shortCurve a b).ψ k).evalEval x y)) /
        (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 2 := by
    rw [hxn]
    have h1 := xW_sub_x (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (k + 1)
    simp only [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring] at h1
    exact h1
  have hxnx : xn ≠ x := by
    intro hxx
    have hne := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hk2 hk)) (pow_ne_zero 2 hk1)
    rw [← hxnsub, hxx, sub_self] at hne
    exact hne rfl
  have hXS1 : xCoord a b ((k + 2) • shortP a b x y h) =
      xCoord a b (WeierstrassCurve.Affine.Point.some hn +
        WeierstrassCurve.Affine.Point.some h) := by
    rw [show k + 2 = (k + 1) + 1 by ring, add_zsmul, one_zsmul, hPk1,
      show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
  have hXS_1 : xCoord a b (k • shortP a b x y h) =
      xCoord a b (WeierstrassCurve.Affine.Point.some hn -
        WeierstrassCurve.Affine.Point.some h) := by
    rw [show k = (k + 1) - 1 by ring, sub_zsmul, one_zsmul, hPk1,
      show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl, sub_eq_add_neg]
  have hdiff := short_point_addX_diff a b hn h hxnx
  rw [← hXS1, ← hXS_1, hxW_k2, hxW_k, ← xCand_eq_xW a b heq (k + 2) hk2,
    ← xCand_eq_xW a b heq k hk, hxn, ← xCand_eq_xW a b heq (k + 1) hk1] at hdiff
  have hXcand1 : xCand a b x (k + 1) = xn := by
    rw [xCand_eq_xW a b heq (k + 1) hk1, ← hxn]
  have hXsub_ne : xCand a b x (k + 1) - x ≠ 0 := by
    rw [hXcand1]
    exact sub_ne_zero.mpr hxnx
  have hdiff2 : (xCand a b x (k + 2) - xCand a b x k) *
      (xCand a b x (k + 1) - x) ^ 2 = -4 * yn * y := by
    rw [hdiff]
    field_simp [hXsub_ne]
  have hyn_eq : yn = yCand a b x y (k + 1) := by
    by_cases hk0 : k + 1 = 0
    · rw [hk0] at hPk1
      simp only [zero_zsmul] at hPk1
      cases hPk1
    · by_cases hk1' : k + 1 = 1
      · have hyn_y : yn = y := by
          have h1 : yCoord a b ((k + 1) • shortP a b x y h) = yn :=
            (congrArg (yCoord a b) hPk1).trans rfl
          rw [hk1', one_zsmul] at h1
          exact h1.symm
        simp only [yCand, hk1', ↓reduceIte]
        exact hyn_y
      · rw [yCand]
        simp only [hk1', ↓reduceIte, hk0]
        simp only [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring]
        rw [eq_div_iff h4y]
        linear_combination hdiff2
  rw [hyn_eq]
  have hk2' : ((shortCurve a b).ψ (k + 1 + 1)).evalEval x y ≠ 0 := by
    rw [show k + 1 + 1 = k + 2 by ring]
    exact hk2
  have hk0' : ((shortCurve a b).ψ (k + 1 - 1)).evalEval x y ≠ 0 := by
    rw [show k + 1 - 1 = k by ring]
    exact hk
  exact Imscribing.Millennium.BSDYWStep.yCand_eq_yW_shortψ a b heq (k + 1) h2y hk1 hk2' hk0'

/-- Chord form of the `y`-coordinate of a sum of two nonsingular points on the
    short model: with `ℓ = (yn − y)/(xn − x)`,
    `y(P_n + P) = ℓ (x − x(P_n + P)) − y`. -/
lemma short_yCoord_add_chord {xn yn x y : F}
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (hxnx : xn ≠ x) :
    yCoord a b (WeierstrassCurve.Affine.Point.some hn +
        WeierstrassCurve.Affine.Point.some h) =
      ((yn - y) / (xn - x)) *
        (x - xCoord a b (WeierstrassCurve.Affine.Point.some hn +
          WeierstrassCurve.Affine.Point.some h)) - y := by
  have hxy1 : ¬(xn = x ∧ yn = (shortCurve a b).toAffine.negY x y) :=
    fun hp => hxnx hp.1
  rw [Affine.Point.add_some hxy1]
  change (shortCurve a b).toAffine.addY xn x yn
        ((shortCurve a b).toAffine.slope xn x yn y) =
      ((yn - y) / (xn - x)) *
        (x - (shortCurve a b).toAffine.addX xn x
          ((shortCurve a b).toAffine.slope xn x yn y)) - y
  have hne : xn - x ≠ 0 := sub_ne_zero.mpr hxnx
  simp only [Affine.slope_of_X_ne hxnx, addY, negAddY, negY, shortCurve, addX]
  field_simp
  ring

/-- Abstract chord-algebra step: the chord `y`-value at index `k+1`, expressed
    through `ψ_k, ψ_{k±1}, ψ_{k+2}, ψ_{2k}`, equals `ψ_{2(k+1)} / (2 ψ_{k+1}⁴)`
    given the two even Ward identities and the two `EDS(k,2)`, `EDS(k+1,2)`
    identities. The certificate is
    `w₂·T′ = −A·C·r₂′ − B·F·r₁ + A·B³·r₃ − A³·B·r₄`. -/
lemma yW_chord_algebra {A B C Fv G H D E psi3 y : F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h2y : 2 * y ≠ 0) (h2 : (2 : F) ≠ 0)
    (hr1 : D * (2 * y) = C ^ 2 * A * Fv - G * A * B ^ 2)
    (hr2 : E * (2 * y) = A ^ 2 * B * H - C * B * Fv ^ 2)
    (hr3 : Fv * G = B * C * (2 * y) ^ 2 - psi3 * A ^ 2)
    (hr4 : H * C = Fv * A * (2 * y) ^ 2 - psi3 * B ^ 2) :
    ((D / (2 * A ^ 4) - y) / (-(B * C) / A ^ 2)) * (Fv * A / B ^ 2) - y =
      E / (2 * B ^ 4) := by
  have hT : (2 * y) * (A ^ 4 * B * Fv * (2 * y) - A * B ^ 4 * C * (2 * y) - A * C * E -
      B * D * Fv) = 0 := by
    linear_combination -A * C * hr2 - B * Fv * hr1 + A * B ^ 3 * hr3 - A ^ 3 * B * hr4
  have hT0 : A ^ 4 * B * Fv * (2 * y) - A * B ^ 4 * C * (2 * y) - A * C * E - B * D * Fv = 0 :=
    (mul_eq_zero.mp hT).resolve_left h2y
  field_simp
  linear_combination hT0

/-- **Y-coordinate successor step (point form).** If `k • P = (xn, yn)` with
    Ward coordinates at `k`, and `(k+1) • P = (xn1, yn1)` with `xn1` the Ward
    `x`-coordinate at `k+1`, then `yn1` is the Ward `y`-coordinate at `k+1`.
    The proof uses the chord formula at `k` and the Ward/EDS polynomial
    certificate (`yW_chord_algebra`). -/
lemma yW_succ {x y xn yn xn1 yn1 : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (hn : (shortCurve a b).toAffine.Nonsingular xn yn)
    (hn1 : (shortCurve a b).toAffine.Nonsingular xn1 yn1)
    (h2y : (2 : F) * y ≠ 0) (k : ℤ)
    (hPk : k • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn)
    (hPk1 : (k + 1) • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn1)
    (hxn : xn = xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) k)
    (hyn : yn = ((shortCurve a b).ψ (2 * k)).evalEval x y /
        (2 * (((shortCurve a b).ψ k).evalEval x y) ^ 4))
    (hxn1 : xn1 = xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (k + 1))
    (hk_1 : ((shortCurve a b).ψ (k - 1)).evalEval x y ≠ 0)
    (hk : ((shortCurve a b).ψ k).evalEval x y ≠ 0)
    (hk1 : ((shortCurve a b).ψ (k + 1)).evalEval x y ≠ 0) :
    yn1 = ((shortCurve a b).ψ (2 * (k + 1))).evalEval x y /
        (2 * (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 4) := by
  have hw2 : ((shortCurve a b).ψ 2).evalEval x y = 2 * y :=
    shortCurve_ψ₂_evalEval a b x y
  have hψ1 : ((shortCurve a b).ψ 1).evalEval x y = 1 := by simp
  have h2ne : (2 : F) ≠ 0 := by
    intro hz
    apply h2y
    rw [hz]
    simp
  have hsubk : xn - x =
      -((((shortCurve a b).ψ (k + 1)).evalEval x y) *
          (((shortCurve a b).ψ (k - 1)).evalEval x y)) /
        (((shortCurve a b).ψ k).evalEval x y) ^ 2 := by
    rw [hxn]
    exact xW_sub_x (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) k
  have hxnx : xn ≠ x := by
    refine sub_ne_zero.mp ?_
    rw [hsubk]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hk1 hk_1)) (pow_ne_zero 2 hk)
  have hsubk1 : xn1 - x =
      -((((shortCurve a b).ψ (k + 2)).evalEval x y) *
          (((shortCurve a b).ψ k).evalEval x y)) /
        (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 2 := by
    rw [hxn1]
    have h1 := xW_sub_x (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (k + 1)
    simp only [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring] at h1
    exact h1
  have hxsubk1 : x - xn1 =
      (((shortCurve a b).ψ (k + 2)).evalEval x y *
          ((shortCurve a b).ψ k).evalEval x y) /
        (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 2 := by
    linear_combination -hsubk1
  have hsum : (k + 1) • shortP a b x y h =
      WeierstrassCurve.Affine.Point.some hn + WeierstrassCurve.Affine.Point.some h := by
    rw [add_zsmul, one_zsmul, hPk,
      show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
  have hchord := short_yCoord_add_chord a b hn h hxnx
  have hx1 : xCoord a b ((k + 1) • shortP a b x y h) = xn1 :=
    (congrArg (xCoord a b) hPk1).trans rfl
  rw [hsum] at hx1
  rw [hx1] at hchord
  rw [← hsum] at hchord
  have hyn1 : yn1 = yCoord a b ((k + 1) • shortP a b x y h) :=
    ((congrArg (yCoord a b) hPk1).trans rfl).symm
  have hr1 := Imscribing.Millennium.BSDYWStep.shortψ_evenWard a b (x := x) (y := y) k
  rw [hw2] at hr1
  have hr2 := Imscribing.Millennium.BSDYWStep.shortψ_evenWard a b (x := x) (y := y) (k + 1)
  simp only [show k + 1 - 1 = k by ring, show k + 1 + 2 = k + 3 by ring,
    show k + 1 - 2 = k - 1 by ring, show k + 1 + 1 = k + 2 by ring] at hr2
  rw [hw2] at hr2
  have hr3 := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x) (y := y) k 2
  simp only [show (2 : ℤ) - 1 = 1 by ring] at hr3
  rw [hw2, hψ1, mul_one] at hr3
  have hr4 := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x) (y := y) (k + 1) 2
  simp only [show k + 1 + 2 = k + 3 by ring, show k + 1 - 2 = k - 1 by ring,
    show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring,
    show (2 : ℤ) - 1 = 1 by ring] at hr4
  rw [hw2, hψ1, mul_one] at hr4
  calc yn1 = yCoord a b ((k + 1) • shortP a b x y h) := hyn1
    _ = ((yn - y) / (xn - x)) * (x - xn1) - y := hchord
    _ = ((((shortCurve a b).ψ (2 * k)).evalEval x y /
            (2 * (((shortCurve a b).ψ k).evalEval x y) ^ 4) - y) /
          (-((((shortCurve a b).ψ (k + 1)).evalEval x y) *
              (((shortCurve a b).ψ (k - 1)).evalEval x y)) /
            (((shortCurve a b).ψ k).evalEval x y) ^ 2)) *
          ((((shortCurve a b).ψ (k + 2)).evalEval x y *
              ((shortCurve a b).ψ k).evalEval x y) /
            (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 2) - y := by
        rw [hyn, hsubk, hxsubk1]
    _ = ((shortCurve a b).ψ (2 * (k + 1))).evalEval x y /
          (2 * (((shortCurve a b).ψ (k + 1)).evalEval x y) ^ 4) :=
        yW_chord_algebra hk hk1 hk_1 h2y h2ne hr1 hr2 hr3 hr4

/-- Bundled induction state at `n ≥ 1`: `n • P` is an affine point whose
    coordinates are the Ward values `xW(n)` and `yW(n)`. -/
def BSDState {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y) (n : ℕ) : Prop :=
  ∃ (xn yn : F) (hn : (shortCurve a b).toAffine.Nonsingular xn yn),
    (n : ℤ) • shortP a b x y h = WeierstrassCurve.Affine.Point.some hn ∧
    xn = xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (n : ℤ) ∧
    yn = yW (fun m => ((shortCurve a b).ψ m).evalEval x y) (n : ℤ)

/-- **All `n ≥ 1`: `n • P` has Ward coordinates.** Two-step induction on `n`,
    seeded at `1` and `2`. The step uses the `x`-difference recurrence
    (`shortXS_diff` against `xW_diff`) for the `x`-coordinate and `yW_succ`
    for the `y`-coordinate. -/
theorem BSDState_succ_all {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) (n : ℕ)
    (hψb : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
      ((shortCurve a b).ψ (j : ℤ)).evalEval x y ≠ 0) :
    BSDState a b h (n + 1) := by
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  have hw2 : ((shortCurve a b).ψ 2).evalEval x y = 2 * y :=
    shortCurve_ψ₂_evalEval a b x y
  have hψ1 : ((shortCurve a b).ψ 1).evalEval x y = 1 := by simp
  have h2ne : (2 : F) ≠ 0 := by
    intro hz
    apply h2y
    rw [hz]
    simp
  revert hψb
  induction n using Nat.twoStepInduction with
  | zero =>
      intro _hψb
      unfold BSDState
      simp only [Nat.cast_one, zero_add]
      refine ⟨x, y, h, ?_, ?_, ?_⟩
      · rw [one_zsmul]
        rfl
      · exact (xW_one (fun m => ((shortCurve a b).ψ m).evalEval x y) (by simp) (by simp)).symm
      · show y = ((shortCurve a b).ψ (2 * 1)).evalEval x y /
            (2 * (((shortCurve a b).ψ 1).evalEval x y) ^ 4)
        rw [show (2 : ℤ) * 1 = 2 by ring, hw2, hψ1]
        simp [h2ne]
  | one =>
      intro _hψb
      unfold BSDState
      simp only [Nat.cast_add, Nat.cast_one, show (1 : ℤ) + 1 = 2 by ring]
      have hxy : ¬(x = x ∧ y = (shortCurve a b).toAffine.negY x y) := by
        intro hp
        apply h2y
        have hyy : y = -y := by simpa [shortCurve, negY] using hp.2
        linear_combination hyy
      have h2Psum : (2 : ℤ) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some h + WeierstrassCurve.Affine.Point.some h := by
        rw [show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul,
          show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
      have h2P : (2 : ℤ) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some (nonsingular_add h h hxy) := by
        rw [h2Psum, Affine.Point.add_some hxy]
      refine ⟨(shortCurve a b).toAffine.addX x x
          ((shortCurve a b).toAffine.slope x x y y),
        (shortCurve a b).toAffine.addY x x y
          ((shortCurve a b).toAffine.slope x x y y),
        nonsingular_add h h hxy, h2P, ?_, ?_⟩
      · have e1 : xCoord a b ((2 : ℤ) • shortP a b x y h) =
            (shortCurve a b).toAffine.addX x x
              ((shortCurve a b).toAffine.slope x x y y) :=
          (congrArg (xCoord a b) h2P).trans rfl
        have e2 : xCoord a b ((2 : ℤ) • shortP a b x y h) =
            xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) 2 :=
          shortXS_two_xW a b heq h h2y
        rw [e1] at e2
        exact e2
      · have e1 : yCoord a b ((2 : ℤ) • shortP a b x y h) =
            (shortCurve a b).toAffine.addY x x y
              ((shortCurve a b).toAffine.slope x x y y) :=
          (congrArg (yCoord a b) h2P).trans rfl
        have e2 : yCoord a b ((2 : ℤ) • shortP a b x y h) =
            ((shortCurve a b).ψ 4).evalEval x y /
              (2 * (((shortCurve a b).ψ 2).evalEval x y) ^ 4) := by
          have h3 := short_y_add_self a b h h2y
          rw [← h2Psum] at h3
          exact h3
        rw [e1] at e2
        have e3 : (shortCurve a b).toAffine.addY x x y
              ((shortCurve a b).toAffine.slope x x y y) =
            ((shortCurve a b).ψ (2 * 2)).evalEval x y /
              (2 * (((shortCurve a b).ψ 2).evalEval x y) ^ 4) := by
          rw [show (2 : ℤ) * 2 = 4 by ring]
          exact e2
        exact e3
  | more k ih0 ih1 =>
      intro hψall
      obtain ⟨xa, ya, ha, hPa, hxa, hya⟩ :=
        ih0 (fun j hj1 hj2 => hψall j hj1 (by omega))
      obtain ⟨xb, yb, hb, hPb, hxb, hyb⟩ :=
        ih1 (fun j hj1 hj2 => hψall j hj1 (by omega))
      simp only [Nat.cast_add, Nat.cast_one] at hPa hPb hxa hxb hya hyb
      simp only [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring] at hPb hxb hyb
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      have hψa : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x y ≠ 0 := by
        exact_mod_cast hψall (k + 1) (by omega) (by omega)
      have hψb : ((shortCurve a b).ψ ((k : ℤ) + 2)).evalEval x y ≠ 0 := by
        exact_mod_cast hψall (k + 2) (by omega) (by omega)
      have hψc : ((shortCurve a b).ψ ((k : ℤ) + 3)).evalEval x y ≠ 0 := by
        exact_mod_cast hψall (k + 3) (by omega) (by omega)
      have hsubb : xb - x =
          -((((shortCurve a b).ψ ((k : ℤ) + 3)).evalEval x y) *
              (((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x y)) /
            (((shortCurve a b).ψ ((k : ℤ) + 2)).evalEval x y) ^ 2 := by
        rw [hxb]
        have h1 := xW_sub_x (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y)
          ((k : ℤ) + 2)
        simp only [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring,
          show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at h1
        exact h1
      have hbne : xb - x ≠ 0 := by
        rw [hsubb]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hψc hψa)) (pow_ne_zero 2 hψb)
      have hxy : ¬(xb = x ∧ yb = (shortCurve a b).toAffine.negY x y) :=
        fun hp => hbne (sub_eq_zero.mpr hp.1)
      have hcsum : ((k : ℤ) + 3) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some hb +
            WeierstrassCurve.Affine.Point.some h := by
        rw [show (k : ℤ) + 3 = ((k : ℤ) + 2) + 1 by ring, add_zsmul, one_zsmul, hPb,
          show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
      have hcP : ((k : ℤ) + 3) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some (nonsingular_add hb h hxy) := by
        rw [hcsum, Affine.Point.add_some hxy]
      have hyb' : yb = ((shortCurve a b).ψ (2 * ((k : ℤ) + 2))).evalEval x y /
          (2 * (((shortCurve a b).ψ ((k : ℤ) + 2)).evalEval x y) ^ 4) := hyb
      have hdiffXS := shortXS_diff a b hb h
        (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 2) hPb hbne
        hψb (by
          rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring]
          exact hψc)
        (by
          rw [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring]
          exact hψa)
        hxb hyb' hw2
      have hdiffW := xW_diff (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y)
        ((k : ℤ) + 2) hψb
        (by
          rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring]
          exact hψc)
        (by
          rw [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring]
          exact hψa)
        (Imscribing.Millennium.BSDYWStep.shortψ_evenWard a b (x := x) (y := y)
          ((k : ℤ) + 2))
      simp only [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring,
        show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at hdiffXS hdiffW
      have hxaXS : shortXS a b x y h ((k : ℤ) + 1) =
          xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 1) := by
        show xCoord a b (((k : ℤ) + 1) • shortP a b x y h) = _
        rw [hPa]
        exact hxa
      have hxcXS : shortXS a b x y h ((k : ℤ) + 3) =
          xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 3) := by
        have h1 : shortXS a b x y h ((k : ℤ) + 3) - shortXS a b x y h ((k : ℤ) + 1) =
            xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 3) -
              xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 1) := by
          rw [hdiffXS, hdiffW]
        rw [hxaXS] at h1
        exact sub_left_inj.mp h1
      have hxc : (shortCurve a b).toAffine.addX xb x
            ((shortCurve a b).toAffine.slope xb x yb y) =
          xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 3) := by
        have e1 : xCoord a b (((k : ℤ) + 3) • shortP a b x y h) =
            (shortCurve a b).toAffine.addX xb x
              ((shortCurve a b).toAffine.slope xb x yb y) :=
          (congrArg (xCoord a b) hcP).trans rfl
        have e2 : xCoord a b (((k : ℤ) + 3) • shortP a b x y h) =
            xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) ((k : ℤ) + 3) :=
          hxcXS
        rw [e1] at e2
        exact e2
      have hcP1 : (((k : ℤ) + 2) + 1) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some (nonsingular_add hb h hxy) := by
        rw [show ((k : ℤ) + 2) + 1 = (k : ℤ) + 3 by ring]
        exact hcP
      have hxc1 : (shortCurve a b).toAffine.addX xb x
            ((shortCurve a b).toAffine.slope xb x yb y) =
          xW (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (((k : ℤ) + 2) + 1) := by
        rw [show ((k : ℤ) + 2) + 1 = (k : ℤ) + 3 by ring]
        exact hxc
      have hyc := yW_succ a b h hb (nonsingular_add hb h hxy) h2y ((k : ℤ) + 2)
        hPb hcP1 hxb hyb' hxc1
        (by
          rw [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring]
          exact hψa)
        hψb
        (by
          rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring]
          exact hψc)
      unfold BSDState
      simp only [Nat.cast_add, Nat.cast_one]
      refine ⟨(shortCurve a b).toAffine.addX xb x
          ((shortCurve a b).toAffine.slope xb x yb y),
        (shortCurve a b).toAffine.addY xb x yb
          ((shortCurve a b).toAffine.slope xb x yb y),
        nonsingular_add hb h hxy, hcP, hxc, ?_⟩
      rw [show ((k : ℤ) + 2) + 1 = (k : ℤ) + 3 by ring] at hyc
      exact hyc

/-- **Ward coordinates of `n • P` for `1 ≤ n`, using only `ψ_j(P) ≠ 0` for
    `1 ≤ j ≤ n`.** -/
theorem BSDState_bounded {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hψ : ∀ k : ℕ, 1 ≤ k → k ≤ n → ((shortCurve a b).ψ (k : ℤ)).evalEval x y ≠ 0) :
    BSDState a b h n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k]
  exact BSDState_succ_all a b h h2y k (fun j hj1 hj2 => hψ j hj1 (by omega))

/-- Minimal-root step of the bridge: if `n ≥ 1` is the smallest positive
    index with `ψ_n(P) = 0`, then `n • P = 0`. For `n ≥ 3`, bounded Ward
    coordinates at `n − 1` give `x_{n−1} = x` (from `ψ_n = 0` in
    `xW_sub_x`); `y_{n−1} = y` would force `(n−2) • P = 0`, contradicting
    the bounded state at `n − 2`; hence `y_{n−1} = −y` and
    `n • P = (n−1) • P + P = 0` by `add_of_Y_eq`. -/
lemma zsmul_eq_zero_of_minimal_root {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {n : ℕ} (hn1 : 1 ≤ n)
    (hn0 : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < n → ((shortCurve a b).ψ (k : ℤ)).evalEval x y ≠ 0) :
    (n : ℤ) • shortP a b x y h = 0 := by
  have hψ1 : ((shortCurve a b).ψ 1).evalEval x y = 1 := by simp
  have hw2 : ((shortCurve a b).ψ 2).evalEval x y = 2 * y :=
    shortCurve_ψ₂_evalEval a b x y
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  by_cases hn1' : n = 1
  · subst hn1'
    simp at hn0
  by_cases hn2' : n = 2
  · subst hn2'
    have hn0' : ((shortCurve a b).ψ 2).evalEval x y = 0 := by simpa using hn0
    rw [hw2] at hn0'
    have hyy : y = -y := by linear_combination hn0'
    have hyy2 : y = (shortCurve a b).toAffine.negY x y := by
      simpa [shortCurve, negY] using hyy
    rw [show ((2 : ℕ) : ℤ) = 1 + 1 by norm_num, add_zsmul, one_zsmul,
      show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
    exact Affine.Point.add_of_Y_eq rfl hyy2
  have hn3 : 3 ≤ n := by omega
  obtain ⟨xnm1, ynm1, hnm1, hPnm1, hxnm1, -⟩ :=
    BSDState_bounded a b h h2y (n := n - 1) (by omega)
      (fun j hj1 hj2 => hmin j hj1 (by omega))
  obtain ⟨xnm2, ynm2, hnm2, hPnm2, -, -⟩ :=
    BSDState_bounded a b h h2y (n := n - 2) (by omega)
      (fun j hj1 hj2 => hmin j hj1 (by omega))
  have hxeq : xnm1 = x := by
    have hsub := xW_sub_x (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y)
      (((n - 1 : ℕ)) : ℤ)
    have hcast : (((n - 1 : ℕ)) : ℤ) + 1 = (n : ℤ) := by omega
    rw [hcast, hn0, zero_mul, neg_zero, zero_div] at hsub
    have h3 : xnm1 - x = 0 := by
      rw [hxnm1]
      exact hsub
    exact sub_eq_zero.mp h3
  have hynm1_ne : ynm1 ≠ y := by
    intro hy
    have hPm1 : (((n - 1 : ℕ)) : ℤ) • shortP a b x y h = shortP a b x y h := by
      rw [hPnm1, show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
      congr
    have hcast : (((n - 1 : ℕ)) : ℤ) = (((n - 2 : ℕ)) : ℤ) + 1 := by omega
    rw [hcast, add_zsmul, one_zsmul] at hPm1
    have hcontra : (((n - 2 : ℕ)) : ℤ) • shortP a b x y h = 0 := by
      simpa using hPm1
    rw [hPnm2] at hcontra
    exact Point.some_ne_zero _ hcontra
  have hynm1_neg : ynm1 = -y := by
    have heqnm1 : ynm1 ^ 2 = xnm1 ^ 3 + a * xnm1 + b := by
      have h1 := (Affine.equation_iff xnm1 ynm1).mp hnm1.1
      simpa [shortCurve] using h1
    rw [hxeq, ← heq] at heqnm1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heqnm1 with h1 | h1
    · exact absurd h1 hynm1_ne
    · exact h1
  have hnP : (n : ℤ) • shortP a b x y h =
      WeierstrassCurve.Affine.Point.some hnm1 +
        WeierstrassCurve.Affine.Point.some h := by
    rw [show (n : ℤ) = (((n - 1 : ℕ)) : ℤ) + 1 by omega, add_zsmul, one_zsmul, hPnm1,
      show shortP a b x y h = WeierstrassCurve.Affine.Point.some h from rfl]
  rw [hnP]
  exact Affine.Point.add_of_Y_eq hxeq (by simpa [shortCurve, negY] using hynm1_neg)

/-- At a minimal root `n ≥ 3`, `ψ_{n+1}(P) ≠ 0`. For `n > 3` this is
    `EDS(2, n−1)`: vanishing of both `ψ_n` and `ψ_{n+1}` would force
    `ψ_3 = 0`, contradicting minimality. For `n = 3`, the bounded state at
    `2` gives `y₂ = ψ₄/(2ψ₂⁴)` while `y₂ = −y ≠ 0`. -/
lemma ψ_succ_ne_zero_of_minimal {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {n : ℕ} (hn3 : 3 ≤ n)
    (hn0 : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < n →
      ((shortCurve a b).ψ (k : ℤ)).evalEval x y ≠ 0) :
    ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y ≠ 0 := by
  have hψ1 : ((shortCurve a b).ψ 1).evalEval x y = 1 := by simp
  have heq : y ^ 2 = x ^ 3 + a * x + b := by
    have h1 := (Affine.equation_iff x y).mp h.1
    simpa [shortCurve] using h1
  intro h4
  by_cases hn3' : n = 3
  · subst hn3'
    have hn0' : ((shortCurve a b).ψ 3).evalEval x y = 0 := by simpa using hn0
    obtain ⟨x2, y2, h2n, hP2, hx2, hy2⟩ :=
      BSDState_bounded a b h h2y (n := 2) (by norm_num)
        (fun j hj1 hj2 => hmin j hj1 (by omega))
    have hx2eq : x2 = x := by
      have hsub := xW_sub_x (x := x) (fun m => ((shortCurve a b).ψ m).evalEval x y) (2 : ℤ)
      simp only [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring] at hsub
      rw [hn0', hψ1, zero_mul, neg_zero, zero_div] at hsub
      have h3 : x2 - x = 0 := by
        rw [hx2]
        simpa using hsub
      exact sub_eq_zero.mp h3
    have hy2ne : y2 ≠ y := by
      intro hy
      obtain ⟨x1, y1, h1n, hP1, -, -⟩ :=
        BSDState_bounded a b h h2y (n := 1) (by norm_num)
          (fun j hj1 hj2 => hmin j hj1 (by omega))
      have hP2' : (2 : ℤ) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some h2n := by simpa using hP2
      have hP1' : (1 : ℤ) • shortP a b x y h =
          WeierstrassCurve.Affine.Point.some h1n := by simpa using hP1
      have hPm1 : (2 : ℤ) • shortP a b x y h = shortP a b x y h := by
        rw [hP2', show shortP a b x y h =
          WeierstrassCurve.Affine.Point.some h from rfl]
        congr
      have h10 : (1 : ℤ) • shortP a b x y h = 0 := by
        have h21 : (2 : ℤ) • shortP a b x y h = (1 : ℤ) • shortP a b x y h := by
          rw [hPm1, one_zsmul]
        have h2 := h21
        rw [show (2 : ℤ) = (1 : ℤ) + 1 by ring, add_zsmul, one_zsmul] at h2
        simpa using h2
      rw [h10] at hP1'
      exact Point.some_ne_zero h1n hP1'.symm
    have hy2neg : y2 = -y := by
      have heq2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b := by
        have h1 := (Affine.equation_iff x2 y2).mp h2n.1
        simpa [shortCurve] using h1
      rw [hx2eq, ← heq] at heq2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq2 with h1 | h1
      · exact absurd h1 hy2ne
      · exact h1
    have hy2' : y2 = ((shortCurve a b).ψ 4).evalEval x y /
        (2 * (((shortCurve a b).ψ 2).evalEval x y) ^ 4) := by
      have h5 := hy2
      simp only [Nat.cast_ofNat] at h5
      unfold yW at h5
      rw [show (2 : ℤ) * 2 = 4 by ring] at h5
      exact h5
    have hψ4 : ((shortCurve a b).ψ 4).evalEval x y ≠ 0 := by
      intro h40
      rw [h40] at hy2'
      simp at hy2'
      rw [hy2neg] at hy2'
      have hy0 : y = 0 := neg_eq_zero.mp hy2'
      apply h2y
      rw [hy0, mul_zero]
    have h4' : ((shortCurve a b).ψ 4).evalEval x y = 0 := by
      have h6 := h4
      simp only [Nat.cast_ofNat] at h6
      rwa [show (3 : ℤ) + 1 = 4 by ring] at h6
    exact hψ4 h4'
  · have hn4 : 4 ≤ n := by omega
    have hEDS := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x) (y := y)
      2 ((n : ℤ) - 1)
    simp only [show (2 : ℤ) + ((n : ℤ) - 1) = (n : ℤ) + 1 by ring,
      show (2 : ℤ) - ((n : ℤ) - 1) = 3 - (n : ℤ) by ring,
      show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring,
      show ((n : ℤ) - 1) + 1 = (n : ℤ) by ring] at hEDS
    rw [hn0, hψ1, h4] at hEDS
    have hψnm1 : ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y ≠ 0 := by
      have hcast : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by omega
      rw [← hcast]
      exact hmin (n - 1) (by omega) (by omega)
    have h3 : ((shortCurve a b).ψ 3).evalEval x y *
        (((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y) ^ 2 = 0 := by
      linear_combination -hEDS
    have hψ3 : ((shortCurve a b).ψ 3).evalEval x y = 0 :=
      (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hψnm1)
    exact hmin 3 (by norm_num) (by omega) (by simpa using hψ3)

/-- Reduction modulo a root: if `ψ_n(P) = 0` with `ψ_{n+1}(P) ≠ 0` and
    `ψ_{n−1}(P) ≠ 0`, then `ψ_k(P) = 0` implies `ψ_{k % n}(P) = 0`,
    by strong induction on `k` using `EDS(k − n, n)`. -/
lemma ψ_nat_mod_eq_zero_of_root {x y : F} {n : ℕ} (hnpos : 0 < n)
    (hn0 : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0)
    (hψsucc : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y ≠ 0)
    (hψpred : ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y ≠ 0) :
    ∀ k : ℕ, ((shortCurve a b).ψ (k : ℤ)).evalEval x y = 0 →
      ((shortCurve a b).ψ ((k % n : ℕ) : ℤ)).evalEval x y = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro hk0
      by_cases hkn : k < n
      · rwa [Nat.mod_eq_of_lt hkn]
      · have hkn' : n ≤ k := Nat.le_of_not_lt hkn
        have hkm : (((k - n : ℕ)) : ℤ) = (k : ℤ) - (n : ℤ) := by omega
        have hEDS := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x) (y := y)
          (((k - n : ℕ)) : ℤ) (n : ℤ)
        simp only [hkm, show (k : ℤ) - (n : ℤ) + (n : ℤ) = (k : ℤ) by ring] at hEDS
        rw [hk0, hn0] at hEDS
        have hprod : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y *
            ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y *
            (((shortCurve a b).ψ ((k : ℤ) - (n : ℤ))).evalEval x y) ^ 2 = 0 := by
          linear_combination hEDS
        have hkm0 : ((shortCurve a b).ψ (((k - n : ℕ)) : ℤ)).evalEval x y = 0 := by
          rw [hkm]
          rcases mul_eq_zero.mp hprod with h | h
          · exact absurd h (mul_ne_zero hψsucc hψpred)
          · exact eq_zero_of_pow_eq_zero h
        have hrec := ih (k - n) (by omega) hkm0
        have hmod : (k - n) % n = k % n := by
          conv_rhs => rw [show k = (k - n) + n by omega]
          rw [Nat.add_mod_right]
        rwa [hmod] at hrec

/-- Multiples of a root vanish: if `ψ_n(P) = 0` with `ψ_{n+1}(P) ≠ 0` and
    `ψ_{n−1}(P) ≠ 0`, then `ψ_{qn}(P) = 0` for all `q : ℕ`, by induction
    on `q` using `EDS((q+1)n, n)`. -/
lemma ψ_nat_mul_eq_zero_of_root {x y : F} {n : ℕ}
    (hn0 : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0)
    (hψsucc : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y ≠ 0)
    (hψpred : ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y ≠ 0)
    (q : ℕ) :
    ((shortCurve a b).ψ (((q * n : ℕ)) : ℤ)).evalEval x y = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hcastm : ((((q + 1) * n : ℕ)) : ℤ) = ((q : ℤ) + 1) * (n : ℤ) := by
        push_cast
        ring
      have hcastq : (((q * n : ℕ)) : ℤ) = (q : ℤ) * (n : ℤ) := by
        push_cast
        ring
      have ih' : ((shortCurve a b).ψ ((q : ℤ) * (n : ℤ))).evalEval x y = 0 := by
        rw [← hcastq]
        exact ih
      have hEDS := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x) (y := y)
        (((q : ℤ) + 1) * (n : ℤ)) (n : ℤ)
      simp only [show ((q : ℤ) + 1) * (n : ℤ) + (n : ℤ) = ((q : ℤ) + 2) * (n : ℤ) by ring,
        show ((q : ℤ) + 1) * (n : ℤ) - (n : ℤ) = (q : ℤ) * (n : ℤ) by ring] at hEDS
      rw [hn0, ih'] at hEDS
      have hprod : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y *
          ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y *
          (((shortCurve a b).ψ (((q : ℤ) + 1) * (n : ℤ))).evalEval x y) ^ 2 = 0 := by
        linear_combination hEDS
      rw [hcastm]
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h (mul_ne_zero hψsucc hψpred)
      · exact eq_zero_of_pow_eq_zero h

/-- **Bridge lemma:** `m • P ≠ 0` implies `ψ_m(P) ≠ 0`.
 Contrapositive:
    if `ψ_m(P) = 0`, take the minimal positive root `n` (from
    `xCand_odd_eval` for the sign of `m`); then `n • P = 0` by
    `zsmul_eq_zero_of_minimal_root`. The cases `n = 1` (`ψ₁ = 1`) and
    `n = 2` (`ψ₂ = 2y ≠ 0`) are excluded, so `n ≥ 3`; then
    `ψ_nat_mod_eq_zero_of_root` reduces `ψ_{|m|} = 0` to
    `ψ_{|m| % n} = 0`. If `|m| % n = 0` then `n ∣ m` and
    `m • P = 0`; if `1 ≤ |m| % n < n` minimality is contradicted. -/
lemma ψ_ne_zero_of_zsmul_ne_zero {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {m : ℤ}
    (hm : m • shortP a b x y h ≠ 0) :
    ((shortCurve a b).ψ m).evalEval x y ≠ 0 := by
  intro hψm0
  have hm0 : m ≠ 0 := by
    intro h0
    apply hm
    rw [h0, zero_zsmul]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ((shortCurve a b).ψ (k : ℤ)).evalEval x y = 0 := by
    refine ⟨m.natAbs, Int.natAbs_pos.mpr hm0, ?_⟩
    have hcast : ((m.natAbs : ℤ)) = |m| := by simp
    rcases abs_choice m with habs | habs
    · rw [hcast, habs]
      exact hψm0
    · rw [hcast, habs, xCand_odd_eval a b m, hψm0, neg_zero]
  set n := Nat.find hex with hn_def
  obtain ⟨hn1, hn0⟩ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 1 ≤ k → k < n →
      ((shortCurve a b).ψ (k : ℤ)).evalEval x y ≠ 0 := by
    intro k hk1 hkn hk0
    exact Nat.find_min hex hkn ⟨hk1, hk0⟩
  have hnP0 : (n : ℤ) • shortP a b x y h = 0 :=
    zsmul_eq_zero_of_minimal_root a b h h2y hn1 hn0 hmin
  have hnne1 : n ≠ 1 := by
    intro h1
    have hn0' : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0 := hn0
    rw [h1] at hn0'
    simp at hn0'
  have hnne2 : n ≠ 2 := by
    intro h2eq
    have hn0'' : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0 := hn0
    rw [h2eq] at hn0''
    have hn0' : ((shortCurve a b).ψ 2).evalEval x y = 0 := by simpa using hn0''
    rw [shortCurve_ψ₂_evalEval] at hn0'
    exact h2y hn0'
  have hn3 : 3 ≤ n := by omega
  have hψsucc : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y ≠ 0 :=
    ψ_succ_ne_zero_of_minimal a b h h2y hn3 hn0 hmin
  have hψpred : ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y ≠ 0 := by
    have hcast : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← hcast]
    exact hmin (n - 1) (by omega) (by omega)
  have hψnat : ((shortCurve a b).ψ ((m.natAbs : ℤ))).evalEval x y = 0 := by
    have hcast : ((m.natAbs : ℤ)) = |m| := by simp
    rcases abs_choice m with habs | habs
    · rw [hcast, habs]
      exact hψm0
    · rw [hcast, habs, xCand_odd_eval a b m, hψm0, neg_zero]
  have hψr : ((shortCurve a b).ψ (((m.natAbs % n : ℕ)) : ℤ)).evalEval x y = 0 :=
    ψ_nat_mod_eq_zero_of_root a b (by omega) hn0 hψsucc hψpred m.natAbs hψnat
  by_cases hr0 : m.natAbs % n = 0
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hr0
    have hdvd : ∃ c : ℤ, m = c * (n : ℤ) := by
      have hcast : ((m.natAbs : ℤ)) = |m| := by simp
      have h2 : (m.natAbs : ℤ) = (n : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [hcast] at h2
      rcases abs_choice m with habs | habs
      · rw [habs] at h2
        refine ⟨(q : ℤ), ?_⟩
        linear_combination h2
      · rw [habs] at h2
        refine ⟨-(q : ℤ), ?_⟩
        linear_combination -h2
    obtain ⟨c, hc⟩ := hdvd
    apply hm
    rw [hc, mul_zsmul, hnP0, smul_zero]
  · exact hmin (m.natAbs % n) (by omega) (Nat.mod_lt _ (by omega)) hψr

/-- Contrapositive form of the bridge: `ψ_m(P) = 0` implies `m • P = 0`. -/
lemma zsmul_eq_zero_of_ψ_eq_zero {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {m : ℤ}
    (hmψ : ((shortCurve a b).ψ m).evalEval x y = 0) :
    m • shortP a b x y h = 0 := by
  by_contra hne
  exact ψ_ne_zero_of_zsmul_ne_zero a b h h2y hne hmψ

/-- Converse of `zsmul_eq_zero_of_ψ_eq_zero`: if `m • P = 0` then
    `ψ_m(P) = 0`. Let `n` be the least positive integer with `n • P = 0`.
    Then `ψ_n(P) = 0` (else `BSDState_bounded` at `n` applies), `n ≥ 3`,
    and `ψ_{qn}(P) = 0` for all `q` by `ψ_nat_mul_eq_zero_of_root`.
    Writing `|m| = qn + r` forces `r = 0`, so `|m| = qn` and
    `ψ_m(P) = 0` by oddness. -/
lemma ψ_eq_zero_of_zsmul_eq_zero {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {m : ℤ}
    (hm : m • shortP a b x y h = 0) :
    ((shortCurve a b).ψ m).evalEval x y = 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hM : ((m.natAbs : ℤ)) • shortP a b x y h = 0 := by
    have hcast : ((m.natAbs : ℤ)) = |m| := by simp
    rw [hcast]
    rcases abs_choice m with habs | habs
    · rw [habs]
      exact hm
    · rw [habs, neg_zsmul, hm, neg_zero]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ((k : ℤ)) • shortP a b x y h = 0 :=
    ⟨m.natAbs, Int.natAbs_pos.mpr hm0, hM⟩
  set n := Nat.find hex with hn_def
  obtain ⟨hn1, hnP⟩ := Nat.find_spec hex
  have hnP' : ((n : ℤ)) • shortP a b x y h = 0 := hnP
  have hminOrd : ∀ k : ℕ, 1 ≤ k → ((k : ℤ)) • shortP a b x y h = 0 → n ≤ k := by
    intro k hk1 hk0
    by_contra hlt
    push_neg at hlt
    exact Nat.find_min hex hlt ⟨hk1, hk0⟩
  have hminψ : ∀ j : ℕ, 1 ≤ j → j < n →
      ((shortCurve a b).ψ (j : ℤ)).evalEval x y ≠ 0 := by
    intro j hj1 hjn hj0
    have hjP : ((j : ℤ)) • shortP a b x y h = 0 :=
      zsmul_eq_zero_of_ψ_eq_zero a b h h2y hj0
    have hnj : n ≤ j := hminOrd j hj1 hjP
    omega
  have hnψ : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0 := by
    by_contra hne
    obtain ⟨xn, yn, hn, hPn, -, -⟩ :=
      BSDState_bounded a b h h2y (n := n) hn1 (by
        intro j hj1 hjn
        rcases eq_or_lt_of_le hjn with rfl | hlt
        · exact hne
        · exact hminψ j hj1 hlt)
    rw [hnP'] at hPn
    exact Point.some_ne_zero hn hPn.symm
  have hnne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hnψ
    simp at hnψ
  have hnne2 : n ≠ 2 := by
    intro h2eq
    rw [h2eq] at hnψ
    have hnψ' : ((shortCurve a b).ψ 2).evalEval x y = 0 := by simpa using hnψ
    rw [shortCurve_ψ₂_evalEval] at hnψ'
    exact h2y hnψ'
  have hn3 : 3 ≤ n := by omega
  have hψsucc : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y ≠ 0 :=
    ψ_succ_ne_zero_of_minimal a b h h2y hn3 hnψ hminψ
  have hψpred : ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y ≠ 0 := by
    have hcast : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← hcast]
    exact hminψ (n - 1) (by omega) (by omega)
  obtain ⟨q, r, hrlt, hMqr⟩ : ∃ q r : ℕ, r < n ∧ m.natAbs = n * q + r :=
    ⟨m.natAbs / n, m.natAbs % n, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  have hrP : ((r : ℤ)) • shortP a b x y h = 0 := by
    have hcast : ((m.natAbs : ℤ)) = (q : ℤ) * (n : ℤ) + (r : ℤ) := by
      have h3 : (m.natAbs : ℤ) = ((n * q + r : ℕ) : ℤ) := by
        rw [hMqr]
      rw [h3]
      push_cast
      ring
    rw [hcast, add_zsmul, mul_zsmul, hnP', smul_zero, zero_add] at hM
    exact hM
  have hr0 : r = 0 := by
    by_contra hr0
    obtain ⟨xr, yr, hr, hPr, -, -⟩ :=
      BSDState_bounded a b h h2y (n := r) (Nat.one_le_iff_ne_zero.mpr hr0)
        (fun j hj1 hjr => hminψ j hj1 (lt_of_le_of_lt hjr hrlt))
    rw [hrP] at hPr
    exact Point.some_ne_zero hr hPr.symm
  have hMq : m.natAbs = q * n := by
    rw [hr0, add_zero] at hMqr
    rw [mul_comm n q] at hMqr
    exact hMqr
  have hψM : ((shortCurve a b).ψ ((m.natAbs : ℤ))).evalEval x y = 0 := by
    have h1 := ψ_nat_mul_eq_zero_of_root a b hnψ hψsucc hψpred q
    rw [hMq]
    exact h1
  have hcast : ((m.natAbs : ℤ)) = |m| := by simp
  rcases abs_choice m with habs | habs
  · rw [hcast, habs] at hψM
    exact hψM
  · rw [hcast, habs, xCand_odd_eval a b m] at hψM
    simpa using hψM

/-- **Division-polynomial criterion:** `ψ_m(P) = 0 ↔ m • P = 0`. -/
lemma ψ_eq_zero_iff_zsmul_eq_zero {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {m : ℤ} :
    ((shortCurve a b).ψ m).evalEval x y = 0 ↔ m • shortP a b x y h = 0 :=
  ⟨zsmul_eq_zero_of_ψ_eq_zero a b h h2y,
    ψ_eq_zero_of_zsmul_eq_zero a b h h2y⟩

/-- The order of `P` equals its least positive division-polynomial
    root: if `n ≥ 1` is minimal with `ψ_n(P) = 0`, then
    `addOrderOf P = n`. -/
lemma orderOf_eq_of_minimal_ψ_root {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0) {n : ℕ} (hn1 : 1 ≤ n)
    (hn0 : ((shortCurve a b).ψ (n : ℤ)).evalEval x y = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < n →
      ((shortCurve a b).ψ (k : ℤ)).evalEval x y ≠ 0) :
    addOrderOf (shortP a b x y h) = n := by
  have hnP : ((n : ℤ)) • shortP a b x y h = 0 :=
    zsmul_eq_zero_of_minimal_root a b h h2y hn1 hn0 hmin
  have hdvd1 : addOrderOf (shortP a b x y h) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have hcast : ((n : ℤ)) • shortP a b x y h = n • shortP a b x y h := by simp
    rw [← hcast]
    exact hnP
  have hordpos : 0 < addOrderOf (shortP a b x y h) := by
    rcases Nat.eq_zero_or_pos (addOrderOf (shortP a b x y h)) with h0 | hpos
    · rw [h0] at hdvd1
      simp at hdvd1
      omega
    · exact hpos
  have hordP : ((addOrderOf (shortP a b x y h) : ℤ)) • shortP a b x y h = 0 := by
    have hcast : ((addOrderOf (shortP a b x y h) : ℤ)) • shortP a b x y h =
        addOrderOf (shortP a b x y h) • shortP a b x y h := by simp
    rw [hcast]
    exact addOrderOf_nsmul_eq_zero _
  have hψord : ((shortCurve a b).ψ ((addOrderOf (shortP a b x y h) : ℤ))).evalEval x y = 0 :=
    ψ_eq_zero_of_zsmul_eq_zero a b h h2y hordP
  have hnne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hn0
    simp at hn0
  have hnne2 : n ≠ 2 := by
    intro h2eq
    rw [h2eq] at hn0
    have hn0' : ((shortCurve a b).ψ 2).evalEval x y = 0 := by simpa using hn0
    rw [shortCurve_ψ₂_evalEval] at hn0'
    exact h2y hn0'
  have hn3 : 3 ≤ n := by omega
  have hψsucc : ((shortCurve a b).ψ ((n : ℤ) + 1)).evalEval x y ≠ 0 :=
    ψ_succ_ne_zero_of_minimal a b h h2y hn3 hn0 hmin
  have hψpred : ((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x y ≠ 0 := by
    have hcast : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← hcast]
    exact hmin (n - 1) (by omega) (by omega)
  have hred := ψ_nat_mod_eq_zero_of_root a b (by omega) hn0 hψsucc hψpred
    (addOrderOf (shortP a b x y h)) hψord
  have hmod0 : addOrderOf (shortP a b x y h) % n = 0 := by
    by_contra hne
    exact hmin (addOrderOf (shortP a b x y h) % n) (Nat.one_le_iff_ne_zero.mpr hne)
      (Nat.mod_lt _ (by omega)) hred
  have hdvd2 : n ∣ addOrderOf (shortP a b x y h) := Nat.dvd_of_mod_eq_zero hmod0
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- **Ward coordinates of `n • P` for all `n ≥ 1`, unconditionally given
    `m • P ≠ 0` for all `m ≠ 0`.** The bridge lemma
    `ψ_ne_zero_of_zsmul_ne_zero` supplies `ψ_k(P) ≠ 0` for every
    `1 ≤ k ≤ n`. -/
theorem BSDState_all {x y : F}
    (h : (shortCurve a b).toAffine.Nonsingular x y)
    (h2y : (2 : F) * y ≠ 0)
    (hord : ∀ m : ℤ, m ≠ 0 → m • shortP a b x y h ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    BSDState a b h n :=
  BSDState_bounded a b h h2y hn
    (fun k hk1 _ => ψ_ne_zero_of_zsmul_ne_zero a b h h2y (hord (k : ℤ) (by omega)))

end Imscribing.Millennium.BSDDivisionEval
