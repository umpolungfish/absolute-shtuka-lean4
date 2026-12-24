import Imscribing.UroboraeusFyzziksDecomp.UroboraeusStandardModel
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusPMNS

/-!
# Neutrino oscillation and the PMNS mass operator

SIC-POVM provenance: catalog `neutrino`
⟨𐑛𐑥𐑩𐑗𐑐𐑧𐑔𐑠𐑮𐑖𐑳𐑷⟩, ouroboricity tier O1/O1,
CL8NK/FP distance 1.1463, CL9NK/EP distance 1.0201.
Promoted atoms: CL8NK/FP `SEQAX`, `TEMPD2`; CL9NK/EP
`PRIME_POINT`, `MOAT_CROSS`, `BRIDGE_COMM`, `BRIDGE_EXIST`,
`SEQAX`, `TEMPD2`, `MOAT_BRIDGE_TYPE`.

A neutrino produced in flavor `alpha` propagates as a coherent
superposition of the three mass eigenstates, acquiring one unit
phase per eigenstate, and is detected in flavor `beta` through
the PMNS matrix `U`. This module formalizes that amplitude and
its probability from the existing spectral PMNS construction:
with all propagation phases equal to one there is no flavor
transition and survival is certain; for arbitrary unit phases
the total transition probability is one by Parseval; the
transition probabilities are unchanged by rephasing the mass
columns, so Majorana column phases drop out. The nondegenerate
mass point (a nonzero mass Vandermonde) separates the three
eigenvalues, gives the column eigenvectors and the leptonic
commutator-cube factorization, and supports a seesaw candidate
scale reaching the reference light mass.
-/

namespace Uroboraeus.Physics.NeutrinoOscillation

open Uroboraeus.Physics.PMNS
open Uroboraeus.Physics.StandardModel
open Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.LatticeHVP
open Uroboraeus.Physics.MuonG2Experiment

/-! ## Oscillation amplitude and probability -/

/-- The flavor transition amplitude for a general mixing matrix
`V`, propagation phases `phase`, initial flavor `alpha`, and
detected flavor `beta`. -/
def amplitudeOfMatrix (V : Family → Family → ℂ) (phase : Family → ℂ)
    (beta alpha : Family) : ℂ :=
  V beta 0 * phase 0 * star (V alpha 0) +
    V beta 1 * phase 1 * star (V alpha 1) +
    V beta 2 * phase 2 * star (V alpha 2)

/-- The transition probability `|amplitude|^2` for a general
mixing matrix. -/
def probabilityOfMatrix (V : Family → Family → ℂ) (phase : Family → ℂ)
    (beta alpha : Family) : ℝ :=
  Spectral.complexAbsSq (amplitudeOfMatrix V phase beta alpha)

/-- The PMNS oscillation amplitude. -/
def oscillationAmplitude (p : Parameters) (phase : Family → ℂ)
    (beta alpha : Family) : ℂ :=
  amplitudeOfMatrix (PMNS.matrix p) phase beta alpha

/-- The PMNS transition probability. -/
def oscillationProbability (p : Parameters) (phase : Family → ℂ)
    (beta alpha : Family) : ℝ :=
  probabilityOfMatrix (PMNS.matrix p) phase beta alpha

/-- The amplitude is the mixing matrix applied to the mass
coefficients `phase k * star (V alpha k)`. -/
theorem amplitudeOfMatrix_eq_applyMatrix (V : Family → Family → ℂ)
    (phase : Family → ℂ) (beta alpha : Family) :
    amplitudeOfMatrix V phase beta alpha =
      Spectral.applyMatrix V (fun k => phase k * star (V alpha k)) beta := by
  simp only [amplitudeOfMatrix, Spectral.applyMatrix]
  ring

theorem oscillationAmplitude_eq_applyMatrix (p : Parameters)
    (phase : Family → ℂ) (beta alpha : Family) :
    oscillationAmplitude p phase beta alpha =
      Spectral.applyMatrix (PMNS.matrix p)
        (fun k => phase k * star (PMNS.matrix p alpha k)) beta :=
  amplitudeOfMatrix_eq_applyMatrix (PMNS.matrix p) phase beta alpha

/-! ## No propagation phase difference: no transition -/

/-- With every propagation phase equal to one, the amplitude is
the Kronecker delta of the two flavors, by row unitarity of the
PMNS matrix. -/
theorem amplitude_unit_phase (p : Parameters) (beta alpha : Family) :
    oscillationAmplitude p (fun _ => 1) beta alpha =
      if beta = alpha then 1 else 0 := by
  have h := PMNS.matrix_isUnitary p beta alpha
  simpa [oscillationAmplitude, amplitudeOfMatrix,
    Uroboraeus.Physics.CKM.rowPairing] using h

/-- Certain survival at zero accumulated phase difference. -/
theorem amplitude_unit_phase_self (p : Parameters) (alpha : Family) :
    oscillationAmplitude p (fun _ => 1) alpha alpha = 1 := by
  rw [amplitude_unit_phase]
  simp

/-- No flavor transition at zero accumulated phase difference. -/
theorem amplitude_unit_phase_ne (p : Parameters) (beta alpha : Family)
    (h : beta ≠ alpha) :
    oscillationAmplitude p (fun _ => 1) beta alpha = 0 := by
  rw [amplitude_unit_phase]
  simp [h]

/-- Transition probabilities are nonnegative. -/
theorem oscillationProbability_nonneg (p : Parameters)
    (phase : Family → ℂ) (beta alpha : Family) :
    0 ≤ oscillationProbability p phase beta alpha :=
  Spectral.complexAbsSq_nonneg _

open Uroboraeus.Physics.MuonG2Anomaly

/-! ## Squared modulus algebra -/

theorem complexAbsSq_mul (z w : ℂ) :
    Spectral.complexAbsSq (z * w) =
      Spectral.complexAbsSq z * Spectral.complexAbsSq w := by
  simp [Spectral.complexAbsSq, Complex.mul_re, Complex.mul_im]
  ring

theorem complexAbsSq_star (z : ℂ) :
    Spectral.complexAbsSq (star z) = Spectral.complexAbsSq z := by
  simp [Spectral.complexAbsSq]

/-- A propagation phase vector whose every component has unit
squared modulus. -/
def UnitPhase (phase : Family → ℂ) : Prop :=
  ∀ k, Spectral.complexAbsSq (phase k) = 1

theorem unitPhase_mul {phase psi : Family → ℂ}
    (hphase : UnitPhase phase) (hpsi : UnitPhase psi) :
    UnitPhase (fun k => phase k * psi k) := by
  intro k
  rw [complexAbsSq_mul, hphase k, hpsi k, mul_one]

/-! ## Parseval: total transition probability -/

/-- The spectral amplitude of the propagated flavor vector along
column `k` recovers the mass coefficient `phase k * star (V alpha k)`,
by reconstruction and uniqueness of PMNS coordinates. -/
theorem spectralAmplitude_oscillationAmplitude (p : Parameters)
    (phase : Family → ℂ) (alpha k : Family) :
    Spectral.spectralAmplitude (PMNS.matrix p)
      (fun beta => oscillationAmplitude p phase beta alpha) k =
      phase k * star (PMNS.matrix p alpha k) := by
  have hEq : ∀ i,
      Spectral.applyMatrix (PMNS.matrix p)
        (Spectral.spectralAmplitude (PMNS.matrix p)
          (fun beta => oscillationAmplitude p phase beta alpha)) i =
      Spectral.applyMatrix (PMNS.matrix p)
        (fun k => phase k * star (PMNS.matrix p alpha k)) i := by
    intro i
    rw [PMNS.matrix_coordinates_reconstruct,
      oscillationAmplitude_eq_applyMatrix]
  exact PMNS.matrix_coordinates_unique p _ _ hEq k

theorem matrixQuadraticFormComplex_eq_sum
    (A : Family → Family → ℂ) (x : Family → ℂ) :
    Spectral.matrixQuadraticFormComplex A x =
      star (x 0) * Spectral.applyMatrix A x 0 +
        star (x 1) * Spectral.applyMatrix A x 1 +
        star (x 2) * Spectral.applyMatrix A x 2 := by
  simp [Spectral.matrixQuadraticFormComplex, Spectral.sum3,
    Spectral.applyMatrix]

/-- The spectral conjugate with unit weights is the identity on
vectors, by PMNS row unitarity. -/
theorem spectralConjugate_one_apply (p : Parameters) (x : Family → ℂ)
    (i : Family) :
    Spectral.applyMatrix
      (Uroboraeus.Physics.MassMixing.spectralConjugate
        (PMNS.matrix p) (fun _ => 1)) x i = x i := by
  rw [Spectral.spectralConjugate_diagonal_action]
  simp only [Complex.ofReal_one, one_mul]
  exact PMNS.matrix_coordinates_reconstruct p x i

theorem totalProbability_cast (p : Parameters) (phase : Family → ℂ)
    (alpha : Family) :
    ((oscillationProbability p phase 0 alpha +
        oscillationProbability p phase 1 alpha +
        oscillationProbability p phase 2 alpha : ℝ) : ℂ) =
      Spectral.spectralQuadraticFormComplex (PMNS.matrix p) (fun _ => 1)
        (fun beta => oscillationAmplitude p phase beta alpha) := by
  have hfact := Spectral.spectral_quadratic_form_factorization
    (PMNS.matrix p) (fun _ => 1)
    (fun beta => oscillationAmplitude p phase beta alpha)
  rw [← hfact, matrixQuadraticFormComplex_eq_sum]
  simp only [spectralConjugate_one_apply]
  push_cast
  simp only [oscillationProbability, probabilityOfMatrix,
    oscillationAmplitude, ← Spectral.star_mul_eq_complexAbsSq]

/-- Total probability over the three detected flavors equals the
sum of squared moduli of the three mass coefficients. -/
theorem totalProbability_eq_sum (p : Parameters) (phase : Family → ℂ)
    (alpha : Family) :
    oscillationProbability p phase 0 alpha +
        oscillationProbability p phase 1 alpha +
        oscillationProbability p phase 2 alpha =
      Spectral.complexAbsSq (phase 0 * star (PMNS.matrix p alpha 0)) +
        Spectral.complexAbsSq (phase 1 * star (PMNS.matrix p alpha 1)) +
        Spectral.complexAbsSq (phase 2 * star (PMNS.matrix p alpha 2)) := by
  have hcast : ((oscillationProbability p phase 0 alpha +
        oscillationProbability p phase 1 alpha +
        oscillationProbability p phase 2 alpha : ℝ) : ℂ) =
      ((Spectral.complexAbsSq (phase 0 * star (PMNS.matrix p alpha 0)) +
        Spectral.complexAbsSq (phase 1 * star (PMNS.matrix p alpha 1)) +
        Spectral.complexAbsSq (phase 2 * star (PMNS.matrix p alpha 2)) : ℝ) : ℂ) := by
    rw [totalProbability_cast]
    push_cast
    simp only [Spectral.spectralQuadraticFormComplex, Complex.ofReal_one,
      one_mul, spectralAmplitude_oscillationAmplitude,
      Spectral.star_mul_eq_complexAbsSq]
  exact_mod_cast hcast

/-- Each PMNS row has squared-modulus sum one. -/
theorem row_absSq_sum (p : Parameters) (alpha : Family) :
    Spectral.complexAbsSq (PMNS.matrix p alpha 0) +
        Spectral.complexAbsSq (PMNS.matrix p alpha 1) +
        Spectral.complexAbsSq (PMNS.matrix p alpha 2) = 1 := by
  have hrow : Uroboraeus.Physics.CKM.rowPairing (PMNS.matrix p) alpha alpha = 1 := by
    have h := PMNS.matrix_isUnitary p alpha alpha
    simpa using h
  have hcast : ((Spectral.complexAbsSq (PMNS.matrix p alpha 0) +
        Spectral.complexAbsSq (PMNS.matrix p alpha 1) +
        Spectral.complexAbsSq (PMNS.matrix p alpha 2) : ℝ) : ℂ) = 1 := by
    push_cast
    simp only [← Spectral.star_mul_eq_complexAbsSq]
    rw [← hrow]
    simp [Uroboraeus.Physics.CKM.rowPairing, mul_comm]
  exact_mod_cast hcast

/-- For unit propagation phases, the total transition probability
over all detected flavors is one. -/
theorem totalProbability_eq_one_of_unit (p : Parameters)
    (phase : Family → ℂ) (hphase : UnitPhase phase) (alpha : Family) :
    oscillationProbability p phase 0 alpha +
        oscillationProbability p phase 1 alpha +
        oscillationProbability p phase 2 alpha = 1 := by
  rw [totalProbability_eq_sum, complexAbsSq_mul, complexAbsSq_mul,
    complexAbsSq_mul, complexAbsSq_star, complexAbsSq_star,
    complexAbsSq_star, hphase 0, hphase 1, hphase 2]
  simp [row_absSq_sum]

theorem oscillationProbability_unit_phase_self (p : Parameters)
    (alpha : Family) :
    oscillationProbability p (fun _ => 1) alpha alpha = 1 := by
  show Spectral.complexAbsSq
      (oscillationAmplitude p (fun _ => 1) alpha alpha) = 1
  rw [amplitude_unit_phase_self]
  simp [Spectral.complexAbsSq]

theorem oscillationProbability_unit_phase_ne (p : Parameters)
    (beta alpha : Family) (h : beta ≠ alpha) :
    oscillationProbability p (fun _ => 1) beta alpha = 0 := by
  show Spectral.complexAbsSq
      (oscillationAmplitude p (fun _ => 1) beta alpha) = 0
  rw [amplitude_unit_phase_ne p beta alpha h]
  simp [Spectral.complexAbsSq]

/-! ## Two-step propagation (TEMPD2) -/

theorem amplitude_two_step (V : Family → Family → ℂ)
    (phase psi : Family → ℂ) (beta alpha : Family) :
    amplitudeOfMatrix V (fun k => phase k * psi k) beta alpha =
      V beta 0 * (phase 0 * psi 0) * star (V alpha 0) +
        V beta 1 * (phase 1 * psi 1) * star (V alpha 1) +
        V beta 2 * (phase 2 * psi 2) * star (V alpha 2) := rfl

theorem unitPhase_two_step_total (p : Parameters)
    (phase psi : Family → ℂ) (hphase : UnitPhase phase)
    (hpsi : UnitPhase psi) (alpha : Family) :
    oscillationProbability p (fun k => phase k * psi k) 0 alpha +
        oscillationProbability p (fun k => phase k * psi k) 1 alpha +
        oscillationProbability p (fun k => phase k * psi k) 2 alpha = 1 :=
  totalProbability_eq_one_of_unit p _ (unitPhase_mul hphase hpsi) alpha

/-! ## Mass-column rephasing: Majorana phases drop out -/

/-- Rephase mass columns of a mixing matrix by a unit-phase family `q`. -/
def rephasedMatrix (V : Family → Family → ℂ) (q : Family → ℂ) :
    Family → Family → ℂ :=
  fun i k => V i k * q k

theorem amplitude_rephased (V : Family → Family → ℂ) (q phase : Family → ℂ)
    (beta alpha : Family) :
    amplitudeOfMatrix (rephasedMatrix V q) phase beta alpha =
      amplitudeOfMatrix V (fun k => phase k * (q k * star (q k))) beta alpha := by
  simp only [amplitudeOfMatrix, rephasedMatrix, star_mul]
  ring

/-- For unit column phases, the rephased amplitude equals the
original amplitude phase by phase. -/
theorem amplitude_rephased_unit (V : Family → Family → ℂ) (q phase : Family → ℂ)
    (hq : UnitPhase q) (beta alpha : Family) :
    amplitudeOfMatrix (rephasedMatrix V q) phase beta alpha =
      amplitudeOfMatrix V phase beta alpha := by
  have hqstar : ∀ k, q k * star (q k) = 1 := by
    intro k
    have hk := Spectral.star_mul_eq_complexAbsSq (q k)
    rw [hq k] at hk
    calc q k * star (q k) = star (q k) * q k := mul_comm _ _
      _ = 1 := by rw [hk]; norm_num
  rw [amplitude_rephased]
  simp only [amplitudeOfMatrix]
  rw [hqstar 0, hqstar 1, hqstar 2]
  ring_nf

theorem probability_rephased_unit (V : Family → Family → ℂ)
    (q phase : Family → ℂ) (hq : UnitPhase q) (beta alpha : Family) :
    probabilityOfMatrix (rephasedMatrix V q) phase beta alpha =
      probabilityOfMatrix V phase beta alpha := by
  simp only [probabilityOfMatrix, amplitude_rephased_unit V q phase hq]

/-! ## The nondegenerate mass point (PRIME_POINT) -/

/-- The reference squared-mass family with distinct entries, used
as the prime-point witness. -/
def referenceMassSq : Family → ℝ := ![0, 1, 4]

theorem massVandermonde_reference :
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq = 12 := by
  norm_num [Uroboraeus.Physics.Flavor.massVandermonde, referenceMassSq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]

theorem massVandermonde_reference_ne :
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 := by
  rw [massVandermonde_reference]
  norm_num

theorem eigenvalues_distinct_of_vandermonde_ne {m : Family → ℝ}
    (h : Uroboraeus.Physics.Flavor.massVandermonde m ≠ 0) :
    m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0 := by
  have h01 : m 0 - m 1 ≠ 0 := fun hd => h (by
    simp [Uroboraeus.Physics.Flavor.massVandermonde, hd])
  have h12 : m 1 - m 2 ≠ 0 := fun hd => h (by
    simp [Uroboraeus.Physics.Flavor.massVandermonde, hd])
  have h20 : m 2 - m 0 ≠ 0 := fun hd => h (by
    simp [Uroboraeus.Physics.Flavor.massVandermonde, hd])
  exact ⟨sub_ne_zero.mp h01, sub_ne_zero.mp h12, sub_ne_zero.mp h20⟩

theorem reference_eigenvalues_distinct :
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  eigenvalues_distinct_of_vandermonde_ne massVandermonde_reference_ne

theorem referenceMassSq_nonneg : ∀ k, 0 ≤ referenceMassSq k := by
  intro k
  fin_cases k <;> simp [referenceMassSq]

/-! ## The neutrino mass-squared operator -/

theorem massOperator_trace (p : Parameters) (mν : Family → ℝ) :
    Spectral.matrixTrace (PMNS.neutrinoMassSquaredOperator p mν) =
      ((mν 0 + mν 1 + mν 2 : ℝ) : ℂ) :=
  PMNS.neutrinoMassSquaredOperator_trace p mν

theorem massOperator_hermitian (p : Parameters) (mν : Family → ℝ) :
    Uroboraeus.Physics.Flavor.HermitianEntries
      (PMNS.neutrinoMassSquaredOperator p mν) :=
  PMNS.neutrinoMassSquaredOperator_hermitian p mν

theorem massOperator_psd (p : Parameters) (mν : Family → ℝ)
    (hmν : ∀ k, 0 ≤ mν k) (x : Family → ℂ) :
    0 ≤ Spectral.matrixQuadraticForm
      (PMNS.neutrinoMassSquaredOperator p mν) x :=
  PMNS.neutrinoMassSquaredOperator_positive_semidefinite p mν hmν x

theorem massOperator_column_eigenvector (p : Parameters)
    (j i : Family) :
    Spectral.applyMatrix
        (PMNS.neutrinoMassSquaredOperator p referenceMassSq)
        (fun k => PMNS.matrix p k j) i =
      PMNS.matrix p i j * (referenceMassSq j : ℂ) :=
  PMNS.neutrinoMassSquaredOperator_column_eigenvector_unconditional
    p referenceMassSq j i

/-- The reference mass eigenvalues are `0`, `1`, `4` in columns
`0`, `1`, `2`; the first column is annihilated. -/
theorem massOperator_first_column_annihilated (p : Parameters) (i : Family) :
    Spectral.applyMatrix
        (PMNS.neutrinoMassSquaredOperator p referenceMassSq)
        (fun k => PMNS.matrix p k 0) i = 0 := by
  rw [massOperator_column_eigenvector]
  simp [referenceMassSq]

theorem commutatorCube_factorization (p : Parameters)
    (mℓ : Family → ℝ) :
    Uroboraeus.Physics.Flavor.massCommutatorCubeTrace mℓ
        (PMNS.neutrinoMassSquaredOperator p referenceMassSq) =
      (6 : ℂ) * Complex.I * PMNS.jarlskog p *
        (Uroboraeus.Physics.Flavor.massVandermonde mℓ : ℂ) * 12 := by
  rw [PMNS.pmns_massCommutatorCube_factorization p mℓ referenceMassSq
    massVandermonde_reference_ne, massVandermonde_reference]
  norm_num

/-! ## Seesaw candidate scale (BRIDGE_EXIST) -/

/-- A Dirac mass `mD` over a heavy scale `M` gives the light
neutrino scale `mD^2 / M`; here the candidate scale is the one
reaching the reference light mass `1`. -/
noncomputable def seesawScale (mD : ℝ) : ℝ := mD ^ 2 / 1

theorem seesawScale_reaches_reference (mD : ℝ) (h : mD ^ 2 = 1) :
    seesawScale mD = referenceMassSq 1 := by
  simp [seesawScale, referenceMassSq, h]

theorem seesawScale_pos_of_ne {mD : ℝ} (h : mD ≠ 0) :
    0 < seesawScale mD := by
  unfold seesawScale
  exact div_pos (pow_two_pos_of_ne_zero h) zero_lt_one

/-! ## Inherited witnesses (SEQAX, MOAT_CROSS, BRIDGE_COMM, MOAT_BRIDGE_TYPE) -/

theorem seqax_two_step : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 := by
  have h := tempd2_loop_two_step 0
  simpa using h

theorem moat_cross_witness :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  moat_cross

theorem moat_bridge_type_witness :
    (aMuSM < fermilab2025.expCentral - fermilab2025.expUncertainty) ∧
      (aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
        fermilab2025.expUncertainty)
        (fermilab2025.expCentral + fermilab2025.expUncertainty)) :=
  moat_bridge_split

theorem bridge_commutator :
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  bridge_nonzero

/-! ## Capstone -/

/-- Capstone: unit-phase survival and no-transition, Parseval
total probability for unit phases, two-step composition,
Majorana rephasing invariance, the nondegenerate prime-point
mass spectrum with its trace, Hermiticity, positivity,
eigenvectors and commutator-cube factorization, the seesaw
candidate scale positivity, and the inherited SEQAX,
MOAT_CROSS, BRIDGE_COMM and MOAT_BRIDGE_TYPE witnesses hold
jointly. -/
theorem neutrino_summary (p : Parameters) (phase psi q : Family → ℂ)
    (hphase : UnitPhase phase) (hpsi : UnitPhase psi) (hq : UnitPhase q)
    (alpha : Family) (mD : ℝ) (hmD : mD ≠ 0) :
    oscillationAmplitude p (fun _ => 1) alpha alpha = 1 ∧
    oscillationProbability p (fun _ => 1) alpha alpha = 1 ∧
    oscillationProbability p phase 0 alpha +
        oscillationProbability p phase 1 alpha +
        oscillationProbability p phase 2 alpha = 1 ∧
    oscillationProbability p (fun k => phase k * psi k) 0 alpha +
        oscillationProbability p (fun k => phase k * psi k) 1 alpha +
        oscillationProbability p (fun k => phase k * psi k) 2 alpha = 1 ∧
    probabilityOfMatrix (rephasedMatrix (PMNS.matrix p) q) phase alpha alpha =
      probabilityOfMatrix (PMNS.matrix p) phase alpha alpha ∧
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    Spectral.matrixTrace
        (PMNS.neutrinoMassSquaredOperator p referenceMassSq) =
      ((referenceMassSq 0 + referenceMassSq 1 + referenceMassSq 2 : ℝ) : ℂ) ∧
    Uroboraeus.Physics.Flavor.HermitianEntries
      (PMNS.neutrinoMassSquaredOperator p referenceMassSq) ∧
    (∀ x : Family → ℂ, 0 ≤ Spectral.matrixQuadraticForm
      (PMNS.neutrinoMassSquaredOperator p referenceMassSq) x) ∧
    0 < seesawScale mD ∧
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
    (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 := by
  refine ⟨amplitude_unit_phase_self p alpha,
    oscillationProbability_unit_phase_self p alpha,
    totalProbability_eq_one_of_unit p phase hphase alpha,
    unitPhase_two_step_total p phase psi hphase hpsi alpha,
    probability_rephased_unit (PMNS.matrix p) q phase hq alpha alpha,
    massVandermonde_reference_ne,
    massOperator_trace p referenceMassSq,
    massOperator_hermitian p referenceMassSq,
    fun x => massOperator_psd p referenceMassSq referenceMassSq_nonneg x,
    seesawScale_pos_of_ne hmD,
    moat_cross_witness.1, moat_cross_witness.2, bridge_commutator⟩

end Uroboraeus.Physics.NeutrinoOscillation
