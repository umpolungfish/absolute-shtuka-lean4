module
public import Mathlib
public import Imscribing.Millennium.StarkClassNumberField
public import Imscribing.Millennium.StarkClassNumberCertificate
public import Imscribing.Millennium.StarkZetaFacAux

@[expose] public section

open scoped NumberField nonZeroDivisors
open NumberField
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkCharacterD2048
open Imscribing.Millennium.StarkZetaFacAux
open Imscribing.Millennium.StarkIdealCountCore
open scoped LSeries.notation
open scoped ArithmeticFunction.zeta

/-!
# Zeta factorization for quadratic fields

Proves ζ_F(s) = ζ(s) · L(s, χ) for F = ℚ(√D) with D squarefree and D ≡ 1 mod 4.

Key steps:
1. The ideal counting function `a_n = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}`
   satisfies `a_n = ∑_{d|n} χ(d)` where χ is the Kronecker symbol `(D/·)`.
2. Dirichlet series convolution: `∑ a_n/n^s = (∑ 1/n^s)(∑ χ(d)/d^s) = ζ(s)·L(s,χ)`.
3. Taking residues at s=1: `res(ζ_F,1) = res(ζ,1)·L(1,χ) = L(1,χ)`.
-/

noncomputable section

namespace Imscribing.Millennium.StarkZetaFactorization

open Filter Complex
open scoped Topology

/-- The ideal-counting function for a number field K. -/
def idealCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- For F = ℚ(√4190205), the ideal counting function satisfies
    a_n = ∑_{d|n} χ(d) where χ is the Kronecker symbol (4190205/·), for n > 0. -/
theorem idealCount_quadratic {n : ℕ} (hn : 0 < n) :
    (idealCount F n : ℤ) = ∑ d ∈ n.divisors, jacobiSym ((d : ℕ) : ℤ) con := by
  rw [show ((idealCount F n : ℕ) : ℤ) = (idealCnt F n : ℤ) from rfl]
  exact idealCnt_divisors hn

/-- The quadratic character on ZMod con equals the Kronecker symbol. -/
theorem qchar_eq_kronecker (j : ZMod con) :
    (qchar j : ℂ) = (jacobiSym (j.val : ℤ) con : ℂ) := by
  rfl

/-- `qchar` of the residue class of `d` agrees with the Kronecker character `chiF d`. -/
theorem qchar_eq_chiF (d : ℕ) :
    qchar ((d : ℕ) : ZMod con) = ((chiF d : ℤ) : ℂ) := by
  have hval : (((d : ZMod con).val : ℕ) : ℤ) = ((d : ℕ) : ℤ) % con := by
    rw [ZMod.val_natCast, Int.natCast_mod]
  simp only [qchar, chiF, hval]
  rw [jacobiSym.mod_left ((d : ℕ) : ℤ) con]

/-- Dirichlet series convolution for the coefficient 1 * χ, for n > 0. -/
theorem convolution_one_chi {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (qchar ((d : ℕ) : ZMod con) : ℂ) =
      (idealCount F n : ℂ) := by
  calc ∑ d ∈ n.divisors, (qchar ((d : ℕ) : ZMod con) : ℂ)
      = ∑ d ∈ n.divisors, ((jacobiSym ((d : ℕ) : ℤ) con : ℤ) : ℂ) :=
        Finset.sum_congr rfl fun d _ => qchar_eq_chiF d
    _ = ((∑ d ∈ n.divisors, jacobiSym ((d : ℕ) : ℤ) con : ℤ) : ℂ) :=
        (map_sum (Int.castRingHom ℂ) (fun d => jacobiSym ((d : ℕ) : ℤ) con)
          n.divisors).symm
    _ = ((idealCount F n : ℤ) : ℂ) := by rw [← idealCount_quadratic hn]
    _ = (idealCount F n : ℂ) := by rw [Int.cast_natCast]

/-- The quadratic character packaged as a ℂ-valued arithmetic function. -/
noncomputable def chiFc : ArithmeticFunction ℂ :=
  ⟨fun n => ((chiF n : ℤ) : ℂ), by simp [chiF_zero]⟩

/-- The L-series of the ideal counting function factors as ζ(s) · L(s, χ). -/
theorem LSeries_idealCount_factorization {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (idealCount F n : ℂ)) s =
      riemannZeta s * ZMod.LFunction qchar s := by
  rw [ZMod.LFunction_eq_LSeries qchar hs]
  have hbound : ∀ n : ℕ, n ≠ 0 → ‖chiFc n‖ ≤ (1 : ℝ) := by
    intro n hn
    have hval : chiFc n = ((jacobiSym ((n : ℕ) : ℤ) con : ℤ) : ℂ) := rfl
    rw [hval]
    rcases jacobiSym.trichotomy ((n : ℕ) : ℤ) con with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hsumχ : LSeriesSummable (↗chiFc) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hbound hs
  have hsumζ : LSeriesSummable ↗((ζ : ArithmeticFunction ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => by
      show ‖(((ζ n : ℕ) : ℤ) : ℂ)‖ ≤ (1 : ℝ)
      rw [ArithmeticFunction.zeta_apply, if_neg hn]
      norm_num) hs
  have hstep1 : LSeries ↗(chiFc * ζ) s = LSeries ↗chiFc s * riemannZeta s := by
    rw [ArithmeticFunction.LSeries_mul' hsumχ hsumζ]
    congr 1
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  have hstep2 : LSeries ↗chiFc s = LSeries (fun n : ℕ => qchar ((n : ℕ) : ZMod con)) s :=
    LSeries_congr (fun {n} _ => (qchar_eq_chiF n).symm) s
  have hstep3 : LSeries (fun n : ℕ => (idealCount F n : ℂ)) s
      = LSeries ↗(chiFc * (ζ : ArithmeticFunction ℂ)) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    have h2 : ∑ d ∈ n.divisors, chiFc d = (idealCount F n : ℂ) := by
      rw [← convolution_one_chi (n := n) (Nat.pos_of_ne_zero hn)]
      exact Finset.sum_congr rfl fun d _ => (qchar_eq_chiF d).symm
    rw [ArithmeticFunction.coe_mul_zeta_apply, h2]
  rw [hstep3, hstep1, hstep2]
  ring

/-- **Main theorem**: Dedekind zeta of F factors as ζ(s) · L(s, χ), in the
half-plane of absolute convergence. -/
theorem dedekindZeta_eq_zeta_mul_LFunction {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta F s = riemannZeta s * ZMod.LFunction qchar s := by
  have h := LSeries_idealCount_factorization hs
  show LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) s = _
  exact h

/-- The Riemann zeta function has a simple pole at s=1 with residue 1. -/
theorem riemannZeta_residue_one :
    Tendsto (fun s : ℝ => (s - 1) * riemannZeta (s : ℂ)) (𝓝[>] 1) (𝓝 1) := by
  have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[{s : ℂ | 1 < s.re}] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun _ _ => by simp_all)
  refine Tendsto.congr' ?_ (tendsto_sub_mul_tsum_nat_cpow.comp hof)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hsre : 1 < (s : ℂ).re := by simpa using hs
  rw [Function.comp_apply, zeta_eq_tsum_one_div_nat_cpow hsre]

/-- The L-function of `qchar` is entire: `qchar` sums to zero, so the pole at 1 cancels. -/
theorem differentiable_LFunction_qchar : Differentiable ℂ (ZMod.LFunction qchar) :=
  ZMod.differentiable_LFunction_of_sum_zero sum_qchar_eq_zero

/-- **Residue equality**: res(ζ_F, 1) = L(1, χ). -/
theorem residue_eq_LFunction_one :
    NumberField.dedekindZeta_residue F = (ZMod.LFunction qchar 1).re := by
  have h_res_ζ := riemannZeta_residue_one
  have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    ((continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
  have hcont : Tendsto (fun s : ℝ => ZMod.LFunction qchar (s : ℂ)) (𝓝[>] 1)
      (𝓝 (ZMod.LFunction qchar 1)) :=
    differentiable_LFunction_qchar.continuous.continuousAt.tendsto.comp hof
  have hmul : Tendsto (fun s : ℝ => (s - 1) * riemannZeta (s : ℂ)
      * ZMod.LFunction qchar (s : ℂ)) (𝓝[>] 1) (𝓝 (ZMod.LFunction qchar 1)) := by
    simpa [mul_assoc] using h_res_ζ.mul hcont
  have hcongr : ∀ s : ℝ, 1 < s → (s - 1) * NumberField.dedekindZeta F (s : ℂ)
      = (s - 1) * riemannZeta (s : ℂ) * ZMod.LFunction qchar (s : ℂ) := by
    intro s hs
    rw [dedekindZeta_eq_zeta_mul_LFunction (by simpa using hs)]
    ring
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F
  have hreal : Tendsto (fun s : ℝ => (s - 1) * riemannZeta (s : ℂ)
      * ZMod.LFunction qchar (s : ℂ)) (𝓝[>] 1)
      (𝓝 ((NumberField.dedekindZeta_residue F : ℝ) : ℂ)) := by
    refine Tendsto.congr' ?_ hres
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have h1 : 1 < s := by simpa using hs
    rw [hcongr s h1]
  have heq : (NumberField.dedekindZeta_residue F : ℂ) = ZMod.LFunction qchar 1 :=
    tendsto_nhds_unique hreal hmul
  have hre : (NumberField.dedekindZeta_residue F : ℝ)
      = (ZMod.LFunction qchar 1).re := by
    rw [← heq]
    simp
  exact hre

/-- **Kronecker class-number relation** from the class number formula. -/
theorem knr_from_class_number_formula (h : NumberField.classNumber F = 64) :
    (Real.sqrt (con : ℝ)) * (ZMod.LFunction qchar 1).re = 2 * 64 * Real.log (Imscribing.Millennium.ClinkStarkBridge.epsilonReal 2048) := by
  have h_residue := residue_eq_LFunction_one
  have h_cnf := NumberField.dedekindZeta_residue_def F
  rw [Imscribing.Millennium.StarkClassNumberField.nrRealPlaces_F, Imscribing.Millennium.StarkClassNumberField.nrComplexPlaces_F, Imscribing.Millennium.StarkClassNumberField.torsionOrder_F,
      h, Imscribing.Millennium.StarkClassNumberField.regulator_F, Imscribing.Millennium.StarkClassNumberField.discr_F_eq_4190205] at h_cnf
  norm_num at h_cnf
  -- residue = 4 * log ε * 64 / (2 * √4190205) = 2 * 64 * log ε / √4190205
  -- With h_residue: L(1,χ) = 2 * 64 * log ε / √4190205
  -- So √4190205 * L(1,χ) = 2 * 64 * log ε
  have h_sqrt : (0 : ℝ) < Real.sqrt 4190205 := Real.sqrt_pos.2 (by norm_num)
  field_simp [ne_of_gt h_sqrt] at h_cnf ⊢
  have heps : Imscribing.Millennium.ClinkStarkBridge.epsilonReal 2048
      = ((2047 : ℝ) + Real.sqrt 4190205) / 2 := by
    unfold Imscribing.Millennium.ClinkStarkBridge.epsilonReal
    norm_num
  have hcon : (con : ℝ) = 4190205 := by norm_num [con]
  rw [hcon, heps]
  rw [h_residue] at h_cnf
  linear_combination h_cnf / 2

end Imscribing.Millennium.StarkZetaFactorization

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkZetaFactorization.LSeries_idealCount_factorization
#print axioms Imscribing.Millennium.StarkZetaFactorization.convolution_one_chi
#print axioms Imscribing.Millennium.StarkZetaFactorization.dedekindZeta_eq_zeta_mul_LFunction
#print axioms Imscribing.Millennium.StarkZetaFactorization.differentiable_LFunction_qchar
#print axioms Imscribing.Millennium.StarkZetaFactorization.idealCount_quadratic
#print axioms Imscribing.Millennium.StarkZetaFactorization.knr_from_class_number_formula
#print axioms Imscribing.Millennium.StarkZetaFactorization.qchar_eq_chiF
#print axioms Imscribing.Millennium.StarkZetaFactorization.qchar_eq_kronecker
#print axioms Imscribing.Millennium.StarkZetaFactorization.residue_eq_LFunction_one
#print axioms Imscribing.Millennium.StarkZetaFactorization.riemannZeta_residue_one
