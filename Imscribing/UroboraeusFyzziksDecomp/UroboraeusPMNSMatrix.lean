import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNeutrino

/-!
# The horn torus PMNS point

SIC-POVM provenance: catalog `pmns_matrix`
⟨𐑨𐑥𐑩𐑗𐑐𐑧𐑔𐑠𐑮𐑖𐑳𐑷⟩, ouroboricity tier O1/O1,
CL8NK/FP distance 0.9123, CL9NK/EP distance 1.0663.
Promoted atoms: CL8NK/FP `SEQAX`, `TEMPD2`; CL9NK/EP
`MOAT_CROSS`, `BRIDGE_COMM`, `BRIDGE_EXIST`, `SEQAX`,
`TEMPD2`, `MOAT_BRIDGE_TYPE`.

The catalog description of the PMNS matrix gives three mixing
fractions: sin squared theta12 = 4/13 from the tetrahedral
partition, sin squared theta23 = 128/221 with the tilt
correction cos squared (arctan (1/4)) = 16/17, and sin squared
theta13 = 1/48, d squared suppressed. This module realizes
those fractions at an exact point of the existing three angle
one phase PMNS parameters: the cosines are the square roots of
the complementary fractions 9/13, 93/221 and 47/48, the sines
are the square roots of 4/13, 128/221 and 1/48, and the Dirac
phase is the quarter turn I with sinDelta = 1. At this point
the entry probabilities that are a single real factor, or a
single real factor times a unit phase, take the rational values
141/208, 47/156, 1/48, 376/663 and 1457/3536, the first row
sums to one, the Jarlskog invariant is nonzero, survival at
trivial propagation phases is certain, total probability is
one for every unit propagation phase including after a two step
descent, and the leptonic commutator cube at the reference
mass point is nonzero.
-/

namespace Uroboraeus.Physics.PMNSMatrix

open Uroboraeus.Physics.PMNS
open Uroboraeus.Physics.NeutrinoOscillation
open Uroboraeus.Physics.StandardModel
open Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.LatticeHVP
open Uroboraeus.Physics.MuonG2Experiment
open Uroboraeus.Physics.MuonG2Anomaly

/-- The exact horn torus PMNS parameter point. -/
noncomputable def hornParameters : Parameters where
  c12 := Real.sqrt (9 / 13)
  s12 := Real.sqrt (4 / 13)
  c23 := Real.sqrt (93 / 221)
  s23 := Real.sqrt (128 / 221)
  c13 := Real.sqrt (47 / 48)
  s13 := Real.sqrt (1 / 48)
  phase := Complex.I
  sinDelta := 1
  norm12 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 13),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 13)]
    norm_num
  norm23 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 93 / 221),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 128 / 221)]
    norm_num
  norm13 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 47 / 48),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 48)]
    norm_num
  phaseUnit := by simp
  phaseImag := by
    have h : star Complex.I = -Complex.I := by simp
    rw [h]
    push_cast
    ring

theorem horn_cosSq12 : hornParameters.c12 ^ 2 = 9 / 13 := by
  show (Real.sqrt (9 / 13 : ℝ)) ^ 2 = 9 / 13
  rw [Real.sq_sqrt (by norm_num)]

theorem horn_sinSq12 : hornParameters.s12 ^ 2 = 4 / 13 := by
  show (Real.sqrt (4 / 13 : ℝ)) ^ 2 = 4 / 13
  rw [Real.sq_sqrt (by norm_num)]

theorem horn_cosSq23 : hornParameters.c23 ^ 2 = 93 / 221 := by
  show (Real.sqrt (93 / 221 : ℝ)) ^ 2 = 93 / 221
  rw [Real.sq_sqrt (by norm_num)]

theorem horn_sinSq23 : hornParameters.s23 ^ 2 = 128 / 221 := by
  show (Real.sqrt (128 / 221 : ℝ)) ^ 2 = 128 / 221
  rw [Real.sq_sqrt (by norm_num)]

theorem horn_cosSq13 : hornParameters.c13 ^ 2 = 47 / 48 := by
  show (Real.sqrt (47 / 48 : ℝ)) ^ 2 = 47 / 48
  rw [Real.sq_sqrt (by norm_num)]

theorem horn_phase : hornParameters.phase = Complex.I := rfl

theorem horn_sinDelta : hornParameters.sinDelta = 1 := rfl

theorem complexAbsSq_ofReal (r : ℝ) :
    Spectral.complexAbsSq (r : ℂ) = r ^ 2 := by
  simp [Spectral.complexAbsSq]

/-! ## The Jarlskog invariant at the horn point -/

theorem horn_sinSq13 : hornParameters.s13 ^ 2 = 1 / 48 := by
  show (Real.sqrt (1 / 48 : ℝ)) ^ 2 = 1 / 48
  rw [Real.sq_sqrt (by norm_num)]

theorem horn_jarlskog_ne_zero : PMNS.jarlskog hornParameters ≠ 0 := by
  have hc12 : hornParameters.c12 ≠ 0 := by
    intro h
    have h12 := horn_cosSq12
    rw [h] at h12
    norm_num at h12
  have hs12 : hornParameters.s12 ≠ 0 := by
    intro h
    have h12 := horn_sinSq12
    rw [h] at h12
    norm_num at h12
  have hc23 : hornParameters.c23 ≠ 0 := by
    intro h
    have h23 := horn_cosSq23
    rw [h] at h23
    norm_num at h23
  have hs23 : hornParameters.s23 ≠ 0 := by
    intro h
    have h23 := horn_sinSq23
    rw [h] at h23
    norm_num at h23
  have hc13 : hornParameters.c13 ≠ 0 := by
    intro h
    have h13 := horn_cosSq13
    rw [h] at h13
    norm_num at h13
  have hs13 : hornParameters.s13 ≠ 0 := by
    intro h
    have h13 := horn_sinSq13
    rw [h] at h13
    norm_num at h13
  have hsin : hornParameters.sinDelta ≠ 0 := by
    rw [horn_sinDelta]
    norm_num
  have hprod : hornParameters.c12 * hornParameters.s12 *
      hornParameters.c23 * hornParameters.s23 * hornParameters.c13 ^ 2 *
      hornParameters.s13 * hornParameters.sinDelta ≠ 0 := by
    refine mul_ne_zero ?_ hsin
    refine mul_ne_zero ?_ hs13
    refine mul_ne_zero ?_ (pow_ne_zero 2 hc13)
    refine mul_ne_zero ?_ hs23
    refine mul_ne_zero ?_ hc23
    exact mul_ne_zero hc12 hs12
  intro hj
  exact hprod ((pmns_jarlskog_zero_of_vanishing_factor hornParameters).mp hj)

/-! ## Entry modulus squares at the horn point -/

/-- The entry modulus squared `|U beta alpha|^2` at the horn point. -/
noncomputable def entryProb (beta alpha : Family) : ℝ :=
  Spectral.complexAbsSq (PMNS.matrix hornParameters beta alpha)

theorem entryProb_00 : entryProb 0 0 = 141 / 208 := by
  have hentry : PMNS.matrix hornParameters 0 0 =
      ((hornParameters.c12 : ℂ) * (hornParameters.c13 : ℂ)) := by
    simp [PMNS.matrix, Uroboraeus.Physics.CKM.matrix]
  rw [entryProb, hentry, complexAbsSq_mul, complexAbsSq_ofReal,
    complexAbsSq_ofReal, horn_cosSq12, horn_cosSq13]
  norm_num

theorem entryProb_01 : entryProb 0 1 = 47 / 156 := by
  have hentry : PMNS.matrix hornParameters 0 1 =
      ((hornParameters.s12 : ℂ) * (hornParameters.c13 : ℂ)) := by
    simp [PMNS.matrix, Uroboraeus.Physics.CKM.matrix]
  rw [entryProb, hentry, complexAbsSq_mul, complexAbsSq_ofReal,
    complexAbsSq_ofReal, horn_sinSq12, horn_cosSq13]
  norm_num

theorem entryProb_02 : entryProb 0 2 = 1 / 48 := by
  have hentry : PMNS.matrix hornParameters 0 2 =
      (hornParameters.s13 : ℂ) * star Complex.I := by
    simp [PMNS.matrix, Uroboraeus.Physics.CKM.matrix, horn_phase]
  simp only [entryProb, hentry, complexAbsSq_mul, complexAbsSq_ofReal,
    horn_sinSq13]
  simp [Spectral.complexAbsSq]

theorem entryProb_12 : entryProb 1 2 = 376 / 663 := by
  have hentry : PMNS.matrix hornParameters 1 2 =
      ((hornParameters.s23 : ℂ) * (hornParameters.c13 : ℂ)) := by
    simp [PMNS.matrix, Uroboraeus.Physics.CKM.matrix]
  rw [entryProb, hentry, complexAbsSq_mul, complexAbsSq_ofReal,
    complexAbsSq_ofReal, horn_sinSq23, horn_cosSq13]
  norm_num

theorem entryProb_22 : entryProb 2 2 = 1457 / 3536 := by
  have hentry : PMNS.matrix hornParameters 2 2 =
      ((hornParameters.c23 : ℂ) * (hornParameters.c13 : ℂ)) := by
    simp [PMNS.matrix, Uroboraeus.Physics.CKM.matrix]
  rw [entryProb, hentry, complexAbsSq_mul, complexAbsSq_ofReal,
    complexAbsSq_ofReal, horn_cosSq23, horn_cosSq13]
  norm_num

theorem entryProb_first_row_sum :
    entryProb 0 0 + entryProb 0 1 + entryProb 0 2 = 1 := by
  rw [entryProb_00, entryProb_01, entryProb_02]
  norm_num

/-! ## Unitarity and oscillation at the horn point -/

theorem horn_matrix_isUnitary :
    Uroboraeus.Physics.CKM.IsUnitary (PMNS.matrix hornParameters) :=
  PMNS.matrix_isUnitary hornParameters

theorem horn_matrix_columns_orthonormal :
    Spectral.ColumnOrthonormal (PMNS.matrix hornParameters) :=
  PMNS.matrix_columns_orthonormal hornParameters

theorem horn_survival_probability :
    oscillationProbability hornParameters (fun _ => 1) 0 0 = 1 :=
  oscillationProbability_unit_phase_self hornParameters 0

theorem horn_total_probability (phase : Family → ℂ)
    (hphase : UnitPhase phase) :
    oscillationProbability hornParameters phase 0 0 +
        oscillationProbability hornParameters phase 1 0 +
        oscillationProbability hornParameters phase 2 0 = 1 :=
  totalProbability_eq_one_of_unit hornParameters phase hphase 0

theorem horn_unit_phase_one : UnitPhase (fun _ => (1 : ℂ)) := by
  intro k
  simp [Spectral.complexAbsSq]

theorem horn_two_step_total (phase psi : Family → ℂ)
    (hphase : UnitPhase phase) (hpsi : UnitPhase psi) :
    oscillationProbability hornParameters (fun k => phase k * psi k) 0 0 +
        oscillationProbability hornParameters (fun k => phase k * psi k) 1 0 +
        oscillationProbability hornParameters (fun k => phase k * psi k) 2 0 = 1 :=
  unitPhase_two_step_total hornParameters phase psi hphase hpsi 0

theorem horn_commutatorCube_ne_zero :
    Uroboraeus.Physics.Flavor.massCommutatorCubeTrace referenceMassSq
      (PMNS.neutrinoMassSquaredOperator hornParameters referenceMassSq) ≠ 0 := by
  rw [commutatorCube_factorization hornParameters referenceMassSq,
    massVandermonde_reference]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    Complex.I_ne_zero) horn_jarlskog_ne_zero) (by norm_num)) (by norm_num)

theorem horn_seesaw_pos : 0 < seesawScale 1 :=
  seesawScale_pos_of_ne one_ne_zero

theorem horn_seesaw_reaches : seesawScale 1 = referenceMassSq 1 :=
  seesawScale_reaches_reference 1 (by norm_num)

/-! ## Capstone -/

theorem pmns_matrix_summary :
    hornParameters.s12 ^ 2 = 4 / 13 ∧
    hornParameters.s23 ^ 2 = 128 / 221 ∧
    hornParameters.s13 ^ 2 = 1 / 48 ∧
    entryProb 0 0 = 141 / 208 ∧
    entryProb 0 1 = 47 / 156 ∧
    entryProb 0 2 = 1 / 48 ∧
    entryProb 1 2 = 376 / 663 ∧
    entryProb 2 2 = 1457 / 3536 ∧
    entryProb 0 0 + entryProb 0 1 + entryProb 0 2 = 1 ∧
    oscillationProbability hornParameters (fun _ => 1) 0 0 = 1 ∧
    (∀ phase : Family → ℂ, UnitPhase phase →
      oscillationProbability hornParameters phase 0 0 +
        oscillationProbability hornParameters phase 1 0 +
        oscillationProbability hornParameters phase 2 0 = 1) ∧
    (∀ phase psi : Family → ℂ, UnitPhase phase → UnitPhase psi →
      oscillationProbability hornParameters (fun k => phase k * psi k) 0 0 +
        oscillationProbability hornParameters (fun k => phase k * psi k) 1 0 +
        oscillationProbability hornParameters (fun k => phase k * psi k) 2 0 = 1) ∧
    PMNS.jarlskog hornParameters ≠ 0 ∧
    Uroboraeus.Physics.Flavor.massCommutatorCubeTrace referenceMassSq
      (PMNS.neutrinoMassSquaredOperator hornParameters referenceMassSq) ≠ 0 ∧
    0 < seesawScale 1 ∧
    seesawScale 1 = referenceMassSq 1 ∧
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
    (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 := by
  exact ⟨horn_sinSq12, horn_sinSq23, horn_sinSq13,
    entryProb_00, entryProb_01, entryProb_02, entryProb_12, entryProb_22,
    entryProb_first_row_sum, horn_survival_probability,
    fun phase hphase => horn_total_probability phase hphase,
    fun phase psi hphase hpsi => horn_two_step_total phase psi hphase hpsi,
    horn_jarlskog_ne_zero, horn_commutatorCube_ne_zero,
    horn_seesaw_pos, horn_seesaw_reaches,
    moat_cross_witness.1, moat_cross_witness.2,
    bridge_commutator, seqax_two_step⟩

end Uroboraeus.Physics.PMNSMatrix
