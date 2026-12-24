import Imscribing.UroboraeusFyzziksDecomp.UroboraeusDarkPhotonG2
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusQCD
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMathematicalPhysics

/-!
# The Standard Model assembly audit

SIC-POVM provenance: catalog `standard_model`
⟨𐑼𐑡𐑩𐑗𐑐𐑧𐑲𐑠𐑮𐑖𐑳𐑷⟩, ouroboricity tier O1/O1,
CL8NK/FP distance 1.2074, CL9NK/EP distance 1.3567.
Promoted atoms: CL8NK/FP `SEQAX`, `TEMPD2`;
CL9NK/EP `BRIDGE_COMM`, `SEQAX`, `TEMPD2`, `MOAT_BRIDGE_TYPE`.

The assembly audit: the 17-particle census (12 fermions,
4 gauge-boson types, 1 Higgs) against the 12 gauge generators
(8 SU(3) gluons plus the 4 electroweak generators), the
anomaly cancellation audit over one generation, confinement
as the QCD sector statement, electroweak breaking with its
Goldstone accounting, mass scaling from the VEV, and the
two-step (TEMPD2) and sequential (SEQAX) witnesses inherited
from the muon g-2 chain, closed by the moat-bridge split.
-/

namespace Uroboraeus.Physics.StandardModel

open Uroboraeus.Physics.ElectroweakBreaking
open Uroboraeus.Physics.QCD
open Uroboraeus.Physics.YukawaMatrices
open Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.LatticeHVP
open Uroboraeus.Physics.MuonG2Experiment
open Uroboraeus.Physics.MuonG2Anomaly

/-! ## Particle census: the 17 fundamental types -/

/-- The six quark flavors. -/
inductive QuarkKind where
  | u | d | c | s | t | b
deriving DecidableEq, Fintype

/-- The six lepton flavors. -/
inductive LeptonKind where
  | e | mu | tau | nuE | nuMu | nuTau
deriving DecidableEq, Fintype

/-- The twelve fermions: six quarks and six leptons. -/
abbrev FermionKind := QuarkKind ⊕ LeptonKind

/-- The four gauge-boson types: photon, W, Z, gluon. -/
inductive GaugeKind where
  | photon | w | z | gluon
deriving DecidableEq, Fintype

/-- The seventeen fundamental particle types: twelve fermions,
four gauge-boson types, and the Higgs. -/
abbrev ParticleKind := FermionKind ⊕ GaugeKind ⊕ Unit

theorem card_quarkKind : Fintype.card QuarkKind = 6 := by decide

theorem card_leptonKind : Fintype.card LeptonKind = 6 := by decide

theorem card_gaugeKind : Fintype.card GaugeKind = 4 := by decide

theorem card_fermionKind : Fintype.card FermionKind = 12 := by decide

theorem card_particleKind : Fintype.card ParticleKind = 17 := by decide

/-! ## Gauge algebra census -/

/-- The eight SU(3) generators, from the Gell-Mann matrices
`lambda1` through `lambda8` of the QCD module. -/
def su3Generators : ℕ := 8

/-- Total gauge generators: 8 colored plus 4 electroweak. -/
def totalGaugeGenerators : ℕ := su3Generators + gaugeDimension

theorem totalGaugeGenerators_eq_twelve : totalGaugeGenerators = 12 := rfl

/-- The generator census equals the fermion census. -/
theorem gaugeGenerators_eq_fermions :
    totalGaugeGenerators = Fintype.card FermionKind := by
  rw [card_fermionKind]; rfl

theorem broken_eq_three : brokenGenerators = 3 := brokenGenerators_eq_three

theorem goldstone_eq_longitudinal :
    goldstoneModes = longitudinalPolarizations := rfl

theorem residual_eq_one : residualDimension = 1 := rfl

/-! ## Anomaly audit: one generation cancels -/

theorem anomaly_hypercharge_trace :
    (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) +
      2 * (-1/2) + 1 * 1 + 1 * 0 = 0 :=
  Uroboraeus.hypercharge_trace_zero

theorem anomaly_hypercharge_cubic :
    (6 : ℚ) * (1/6)^3 + 3 * (-2/3)^3 + 3 * (1/3)^3 +
      2 * (-1/2)^3 + 1^3 + 1 * (0 : ℚ)^3 = 0 :=
  Uroboraeus.hypercharge_cubic_anomaly_zero

theorem anomaly_color_cubic : (2 : ℤ) - 1 - 1 = 0 :=
  Uroboraeus.color_cubic_anomaly_zero

theorem anomaly_mixed_color_hypercharge : (1/6 : ℚ) - 1/3 + 1/6 = 0 :=
  Uroboraeus.mixed_color_hypercharge_zero

theorem anomaly_mixed_weak_hypercharge :
    (3 : ℚ) * (1/6) * (1/2) + (-1/2) * (1/2) = 0 :=
  Uroboraeus.mixed_weak_hypercharge_zero

theorem anomaly_weak_doublet_even : (3 + 1 : Nat) % 2 = 0 :=
  Uroboraeus.weak_doublet_count_even

theorem matter_one_generation : Uroboraeus.matterDimensions.sum = 16 :=
  Uroboraeus.one_generation_has_sixteen_components

theorem matter_three_generations : 3 * Uroboraeus.matterDimensions.sum = 48 :=
  Uroboraeus.three_generations_have_48_components

/-! ## QCD sector: confinement and asymptotic freedom -/

theorem confinement_mono (cp : ConfinementPotential) :
    StrictMonoOn (staticPotential cp) (Set.Ioi 0) :=
  staticPotential_strictMonoOn cp

theorem confinement_unbounded (cp : ConfinementPotential) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ M < staticPotential cp r :=
  staticPotential_unbounded cp M

theorem beta_function_six : beta0 6 = 7 ∧ 0 < beta0 6 :=
  ⟨beta0_six, by rw [beta0_six]; norm_num⟩

theorem asymptotic_freedom_witness : 0 < alphaS 7 1 2 :=
  alphaS_pos (by norm_num) (by norm_num) (by norm_num)

theorem su3_nonabelian : lambda1 * lambda3 - lambda3 * lambda1 ≠ 0 :=
  lambda_commutator_ne_zero

/-! ## Electroweak sector: breaking and mass scaling -/

theorem vev_nonzero (p : HiggsPotential) : vev p ≠ 0 :=
  vev_ne_zero p

theorem mass_scaling_mu (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Mu m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hu m i j :=
  massSquared_mu m v i j

theorem mass_scaling_md (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Md m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hd m i j :=
  massSquared_md m v i j

theorem mass_scaling_me (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Me m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * He m i j :=
  massSquared_me m v i j

theorem mass_scaling_mnu (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Mnu m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hnu m i j :=
  massSquared_mnu m v i j

/-! ## Two-step and sequential witnesses (`TEMPD2`, `SEQAX`) -/

theorem tempd2_loop_two_step (n : ℕ) :
    loopScale (n + 2) = loopScale n * schwingerTerm ^ 2 :=
  loopScale_two_steps n

theorem seqax_generation_two_step :
    generationUncertainty .Fermilab =
      generationUncertainty .CERN *
        (generationUncertainty .BNL / generationUncertainty .CERN) *
        (generationUncertainty .Fermilab /
          generationUncertainty .BNL) :=
  generation_two_steps

theorem seqax_three_way_ordering :
    threeWaySM < threeWayLattice ∧ threeWayLattice < threeWayExp :=
  ordering_three_way

/-! ## Moat-bridge split (`MOAT_BRIDGE_TYPE`) and bridge commutator -/

theorem moat_bridge_split :
    (aMuSM < fermilab2025.expCentral - fermilab2025.expUncertainty) ∧
      (aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
        fermilab2025.expUncertainty)
        (fermilab2025.expCentral + fermilab2025.expUncertainty)) :=
  moat_bridge_type

theorem bridge_nonzero :
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  Uroboraeus.Physics.MuonG2Experiment.bridge_commutator_ne_zero

/-! ## Capstone: the assembly audit -/

/-- Capstone: the 17-particle census, the 12-generator gauge
census with its 8+4 split, the anomaly audit, the 16 and 48
matter counts, inversion-broken Goldstone accounting,
confinement, asymptotic freedom, nonzero VEV with mass
scaling, the TEMPD2 and SEQAX witnesses, the moat-bridge
split, and the nonzero bridge commutator hold jointly. -/
theorem standard_model_summary (p : HiggsPotential)
    (cp : ConfinementPotential) (m : FourSectorYukawaData) (v : ℝ)
    (i j : Family) (n : ℕ) :
    Fintype.card ParticleKind = 17 ∧
    Fintype.card FermionKind = 12 ∧
    totalGaugeGenerators = 12 ∧
    totalGaugeGenerators = Fintype.card FermionKind ∧
    brokenGenerators = 3 ∧
    goldstoneModes = longitudinalPolarizations ∧
    (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) +
      2 * (-1/2) + 1 * 1 + 1 * 0 = 0 ∧
    (6 : ℚ) * (1/6)^3 + 3 * (-2/3)^3 + 3 * (1/3)^3 +
      2 * (-1/2)^3 + 1^3 + 1 * (0 : ℚ)^3 = 0 ∧
    (2 : ℤ) - 1 - 1 = 0 ∧
    (1/6 : ℚ) - 1/3 + 1/6 = 0 ∧
    (3 : ℚ) * (1/6) * (1/2) + (-1/2) * (1/2) = 0 ∧
    (3 + 1 : Nat) % 2 = 0 ∧
    Uroboraeus.matterDimensions.sum = 16 ∧
    3 * Uroboraeus.matterDimensions.sum = 48 ∧
    StrictMonoOn (staticPotential cp) (Set.Ioi 0) ∧
    (∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ M < staticPotential cp r) ∧
    beta0 6 = 7 ∧ 0 < beta0 6 ∧
    0 < alphaS 7 1 2 ∧
    lambda1 * lambda3 - lambda3 * lambda1 ≠ 0 ∧
    vev p ≠ 0 ∧
    massSquared (Mu m v) i j =
      (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hu m i j ∧
    loopScale (n + 2) = loopScale n * schwingerTerm ^ 2 ∧
    (aMuSM < fermilab2025.expCentral - fermilab2025.expUncertainty) ∧
    (aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
      fermilab2025.expUncertainty)
      (fermilab2025.expCentral + fermilab2025.expUncertainty)) ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 := by
  refine ⟨card_particleKind, card_fermionKind,
    totalGaugeGenerators_eq_twelve, gaugeGenerators_eq_fermions,
    brokenGenerators_eq_three, goldstone_eq_longitudinal,
    anomaly_hypercharge_trace, anomaly_hypercharge_cubic,
    anomaly_color_cubic, anomaly_mixed_color_hypercharge,
    anomaly_mixed_weak_hypercharge, anomaly_weak_doublet_even,
    matter_one_generation, matter_three_generations,
    confinement_mono cp, confinement_unbounded cp,
    beta_function_six.1, beta_function_six.2,
    asymptotic_freedom_witness, su3_nonabelian,
    vev_nonzero p, mass_scaling_mu m v i j,
    tempd2_loop_two_step n, moat_bridge_split.1, moat_bridge_split.2,
    bridge_nonzero⟩

end Uroboraeus.Physics.StandardModel
