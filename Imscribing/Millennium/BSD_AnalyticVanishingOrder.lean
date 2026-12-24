import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Imscribing.Problems.BirchSwinnertonDyer.RankSupport

namespace ParaconsistentBSD

open Complex Filter Topology

/- 1. Hasse-Weil L-Function Package with Analytic Continuation & Taylor Normal Form -/

/-- Represents the Hasse-Weil L-function `L(W, s)` of an elliptic curve `W / ℚ`,
    defined for `Re(s) > 3/2` by its Euler product / Dirichlet series `∑ a_n n^{-s}`,
    and extended via modularity (Wiles / BCDT) to an entire function on `ℂ`. -/
structure HasseWeilLFunction where
  /-- The Dirichlet coefficients `a_n` of `L(W, s)` -/
  aCoeff           : ℕ → ℂ
  /-- Entire analytic continuation of `L(W, s)` across all of `ℂ` -/
  L                : ℂ → ℂ
  /-- Entirety witness: `L` is complex-differentiable everywhere -/
  entire           : Differentiable ℂ L
  /-- Agreement with the Dirichlet series in the right half-plane `Re(s) > 3/2` -/
  agrees_on_halfplane : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L s = LSeries (fun n => aCoeff n) s

/-- The `EllipticCurveBSDData` certificate bundling the local Taylor normal form
    `L(s) = (s - 1)^r * g(s)` at `s = 1` with `g` analytic at `1` and `g(1) ≠ 0`. -/
structure EllipticCurveBSDData (hw : HasseWeilLFunction) where
  analyticOrder : ℕ
  remainder     : ℂ → ℂ
  rem_analytic  : AnalyticAt ℂ remainder 1
  rem_ne_zero   : remainder 1 ≠ 0
  taylor_factor : ∀ᶠ s in 𝓝 (1 : ℂ),
    hw.L s = (s - 1) ^ analyticOrder * remainder s

/-- 2. True Analytic Vanishing Order Definition (`ord_{s=1} L(W, s)`) -/
noncomputable def trueVanishingOrderAtOne (f : ℂ → ℂ) : ℕ :=
  ((meromorphicOrderAt f 1).untopD (0 : ℤ)).toNat

/-- Helper: the meromorphic order at `1` of `(s - 1)^k * g(s)` is `k`
    when `g` is analytic at `1` and `g 1 ≠ 0`. -/
lemma meromorphicOrderAt_pow_sub_one_mul {k : ℕ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 1) (hg0 : g 1 ≠ 0) :
    meromorphicOrderAt (fun s : ℂ => (s - 1) ^ k * g s) 1 = ((k : ℤ) : WithTop ℤ) := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ k) 1 := by fun_prop
  have hm : MeromorphicAt (fun s : ℂ => (s - 1) ^ k * g s) 1 :=
    h1.meromorphicAt.mul hg.meromorphicAt
  rw [meromorphicOrderAt_eq_int_iff hm]
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards with s
  simp [zpow_natCast, smul_eq_mul]

/- 3. Core Uniqueness & Identity Theorem:
    `bsdData.analyticOrder = trueVanishingOrderAtOne hw.L` -/

/-- Helper Lemma: If `(s - 1)^m * g(s) = (s - 1)^n * h(s)` on a neighborhood of `1`
    with `g, h` analytic at `1` and `g(1) ≠ 0`, `h(1) ≠ 0`, then `m = n`. -/
lemma unique_taylor_multiplicity
    {m n : ℕ} {g h : ℂ → ℂ}
    (hg_an : AnalyticAt ℂ g 1) (hh_an : AnalyticAt ℂ h 1)
    (hg_nz : g 1 ≠ 0) (hh_nz : h 1 ≠ 0)
    (h_eq : ∀ᶠ s in 𝓝 (1 : ℂ), (s - 1) ^ m * g s = (s - 1) ^ n * h s) :
    m = n := by
  have h_eq_ne : (fun s : ℂ => (s - 1) ^ m * g s) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s : ℂ => (s - 1) ^ n * h s) :=
    h_eq.filter_mono nhdsWithin_le_nhds
  have h_ord_eq :
      meromorphicOrderAt (fun s => (s - 1) ^ m * g s) 1 =
      meromorphicOrderAt (fun s => (s - 1) ^ n * h s) 1 :=
    meromorphicOrderAt_congr h_eq_ne
  rw [meromorphicOrderAt_pow_sub_one_mul hg_an hg_nz,
    meromorphicOrderAt_pow_sub_one_mul hh_an hh_nz] at h_ord_eq
  exact_mod_cast WithTop.coe_inj.mp h_ord_eq

/-- Main Theorem: `bsdData.analyticOrder` is rigorously equal to the true analytic
    vanishing order `ord_{s=1} L(W, s)` of the Hasse-Weil L-function `hw.L` at `s = 1`. -/
theorem bsdData_analyticOrder_eq_trueVanishingOrder
    (hw : HasseWeilLFunction)
    (bsdData : EllipticCurveBSDData hw) :
    bsdData.analyticOrder = trueVanishingOrderAtOne hw.L := by
  have h_eq_ne : hw.L =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s : ℂ => (s - 1) ^ bsdData.analyticOrder * bsdData.remainder s) :=
    bsdData.taylor_factor.filter_mono nhdsWithin_le_nhds
  have h_congr :
      meromorphicOrderAt hw.L 1 =
      meromorphicOrderAt (fun s => (s - 1) ^ bsdData.analyticOrder * bsdData.remainder s) 1 :=
    meromorphicOrderAt_congr h_eq_ne
  unfold trueVanishingOrderAtOne
  rw [h_congr, meromorphicOrderAt_pow_sub_one_mul bsdData.rem_analytic bsdData.rem_ne_zero,
    WithTop.untopD_coe, Int.toNat_natCast]

/-- Corollary (Iterated Derivative Characterization):
    For all `k < bsdData.analyticOrder`, the `k`-th complex derivative `iteratedDeriv k hw.L 1 = 0`,
    and at `k = bsdData.analyticOrder`, `iteratedDeriv bsdData.analyticOrder hw.L 1 ≠ 0`. -/
theorem bsdData_analyticOrder_iff_iteratedDeriv
    (hw : HasseWeilLFunction)
    (bsdData : EllipticCurveBSDData hw) :
    (∀ k < bsdData.analyticOrder, iteratedDeriv k hw.L 1 = 0) ∧
    iteratedDeriv bsdData.analyticOrder hw.L 1 ≠ 0 := by
  have h_an : AnalyticAt ℂ hw.L 1 := hw.entire.analyticAt 1
  have hord_nat : analyticOrderAt hw.L 1 = (bsdData.analyticOrder : ℕ∞) := by
    rw [h_an.analyticOrderAt_eq_natCast]
    refine ⟨bsdData.remainder, bsdData.rem_analytic, bsdData.rem_ne_zero, ?_⟩
    filter_upwards [bsdData.taylor_factor] with s hs
    rw [hs, smul_eq_mul]
  constructor
  · intro k hk
    have hle : (bsdData.analyticOrder : ℕ∞) ≤ analyticOrderAt hw.L 1 :=
      le_of_eq hord_nat.symm
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h_an).mp hle k hk
  · intro h0
    have hle : ((bsdData.analyticOrder + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt hw.L 1 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h_an]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · have hle' : (bsdData.analyticOrder : ℕ∞) ≤ analyticOrderAt hw.L 1 :=
          le_of_eq hord_nat.symm
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h_an).mp hle' i h
      · rw [h]; exact h0
    rw [hord_nat] at hle
    have hle' : bsdData.analyticOrder + 1 ≤ bsdData.analyticOrder := by
      exact_mod_cast hle
    omega

/- 4. Binding to `MillenniumBirchSwinnertonDyer` Interface -/

/-- Convert a Taylor certificate into `MillenniumBirchSwinnertonDyer` data. -/
def toMillenniumBSDData (hw : HasseWeilLFunction) (d : EllipticCurveBSDData hw)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) :
    MillenniumBirchSwinnertonDyer.EllipticCurveBSDData W hW :=
  ⟨hw.L, hw.entire, d.analyticOrder, d.remainder, d.rem_analytic, d.rem_ne_zero,
    d.taylor_factor, hw.aCoeff, hw.agrees_on_halfplane⟩

/-- The Millennium analytic rank of the converted data is the true vanishing order. -/
theorem millennium_analyticRank_eq_trueVanishingOrder
    (hw : HasseWeilLFunction) (d : EllipticCurveBSDData hw)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) :
    MillenniumBirchSwinnertonDyer.analyticRank W hW (toMillenniumBSDData hw d W hW) =
      trueVanishingOrderAtOne hw.L :=
  bsdData_analyticOrder_eq_trueVanishingOrder hw d

/-- Given `MillenniumBirchSwinnertonDyer` data whose continued function agrees
    with `hw.L`, its analytic rank is the true vanishing order of `hw.L`. -/
theorem millennium_analyticRank_eq_trueVanishingOrder_of_taylor
    (hw : HasseWeilLFunction) (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (md : MillenniumBirchSwinnertonDyer.EllipticCurveBSDData W hW)
    (hL : md.L = hw.L) :
    MillenniumBirchSwinnertonDyer.analyticRank W hW md =
      trueVanishingOrderAtOne hw.L := by
  unfold MillenniumBirchSwinnertonDyer.analyticRank
  exact bsdData_analyticOrder_eq_trueVanishingOrder hw
    ⟨md.analyticOrder, md.remainder, md.rem_analytic, md.rem_ne_zero, by
      filter_upwards [md.taylor_factor] with s hs
      rw [hL] at hs
      exact hs⟩

end ParaconsistentBSD
