import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectroweakPhaseTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uroboraeus: Higgs vacuum stability and metastability

This module continues the Standard Model decomposition at the Higgs
vacuum itself.  The catalog `higgs_boson` entry records the measured
fact that the quartic coupling `lam` runs to near zero at the Planck
scale: the top-quark loop drives `lam` downward, so at sufficiently
large field value the effective quartic turns negative and the
electroweak vacuum becomes metastable, separated from the true,
deeper vacuum by a moat barrier.

The model here is the linearized renormalization group flow.  With
`t = log(phi)` the running quartic is

`lam(t) = lam0 + beta * t`,

with `beta < 0` in the metastable regime (top dominance), and the
large-field effective potential is

`V(phi) = lam(log phi) * phi^4 / 4`.

The instability scale is the unique point where the running quartic
vanishes, `t* = -lam0/beta`, `phi* = exp(t*)`.  Below `phi*` the
potential is positive (the barrier side, our vacuum's side); at
`phi*` it crosses zero; above `phi*` it is negative and unbounded
below, so a deeper vacuum exists beyond the moat.  With `beta >= 0`
the quartic stays positive and the vacuum is absolutely stable.

## SIC-POVM readout (catalog `higgs_boson`)

Tuple: ⟨𐑛𐑥𐑩𐑗𐑐𐑧𐑔𐑠⊙𐑖𐑕𐑷⟩, tier O₁/O₁ at both faces,
distances FP 1.2156 / EP 1.0975 (live `clink_decompose` readout).

* `PHI_C` at ⊙-⊙ (both faces): `mu o delta = id` is the RG round
  trip.  `delta` splits `(lam0, beta)` to the running value
  `lam(t)`; `mu` removes the flow `beta*t` and returns `lam0`
  exactly (`lambda_roundtrip`), and the field/coupling split-fuse
  pair commutes: `lam_at_field (exp t) = lam_running t`
  (`lambdaAtField_exp`), `exp (log phi) = phi` (`exp_log_roundtrip`).
* `TEMPD2` at ⊥-𐑖 (both faces): the two-step scale descent
  `lam(t1) > lam(t*) = 0 > lam(t2)` for `t1 < t* < t2`
  (`scale_descent`), with ranks read off the sign of the running
  quartic.
* `SEQAX` at ∋-𐑠 (FP, close): the one-way RG sequence
  `lam(t2) = lam(t1) + beta*(t2-t1)` with strict decrease for
  `beta < 0`, `t1 < t2` (`lambda_flow_down`): the flow runs forward
  in scale and never returns upward.
* `PRIME_POINT` at ⊢-𐑛 (EP): the instability scale is a single
  point: `lam(t) = 0` iff `t = t*` (`lambdaRunning_unique_zero`),
  a finite positive point of the scale line.
* `MOAT_CROSS` at ⊣-𐑥 (EP): the moat crossing at `phi*`:
  `V(phi*) = 0`, strictly positive below `phi*`, strictly negative
  above (`moat_cross`).
* `BRIDGE_EXIST` at ∈-𐑔 (EP): a deeper vacuum exists beyond the
  moat (`exists_deeper_vacuum`), and the potential is unbounded
  below there (`effPotential_unbounded_below`).
* `BRIDGE_COMM` at ⋈-𐑐 (EP): the canonical commutator bridge,
  reused from the electroweak phase transition module
  (`bridge_commutator_ne_zero`).
-/

namespace Uroboraeus.Physics.VacuumStability

open Uroboraeus.Physics.ElectroweakBreaking

/-! ## The running quartic coupling -/

/-- Parameters of the linearized RG flow of the Higgs quartic:
`lam0 > 0` at the reference scale, and the flow coefficient `beta`
(negative in the metastable, top-dominated regime). -/
structure RunningQuartic where
  lam0 : ℝ
  beta : ℝ
  hlam0 : 0 < lam0

/-- The running quartic at log-scale `t`: `lam(t) = lam0 + beta*t`. -/
def lambdaRunning (s : RunningQuartic) (t : ℝ) : ℝ :=
  s.lam0 + s.beta * t

/-- At the reference scale the coupling is its initial value. -/
theorem lambdaRunning_zero (s : RunningQuartic) : lambdaRunning s 0 = s.lam0 := by
  unfold lambdaRunning
  simp

/-- PHI_C: removing the flow contribution returns the initial
coupling exactly (`mu o delta = id` for the RG split). -/
theorem lambda_roundtrip (s : RunningQuartic) (t : ℝ) :
    lambdaRunning s t - s.beta * t = s.lam0 := by
  unfold lambdaRunning
  ring

/-- SEQAX: the flow is sequential in scale. -/
theorem lambda_flow (s : RunningQuartic) (t1 t2 : ℝ) :
    lambdaRunning s t2 = lambdaRunning s t1 + s.beta * (t2 - t1) := by
  unfold lambdaRunning
  ring

/-- SEQAX irreversibility: in the metastable regime the coupling
strictly decreases with scale, so the flow cannot run back up. -/
theorem lambda_flow_down (s : RunningQuartic) (hbeta : s.beta < 0)
    {t1 t2 : ℝ} (h : t1 < t2) :
    lambdaRunning s t2 < lambdaRunning s t1 := by
  rw [lambda_flow]
  have hm := mul_neg_of_neg_of_pos hbeta (sub_pos.mpr h)
  linarith

/-- The instability log-scale `t* = -lam0/beta`, where the running
quartic vanishes. -/
noncomputable def instabilityLogScale (s : RunningQuartic) : ℝ :=
  -s.lam0 / s.beta

theorem instabilityLogScale_pos (s : RunningQuartic) (hbeta : s.beta < 0) :
    0 < instabilityLogScale s := by
  unfold instabilityLogScale
  exact div_pos_of_neg_of_neg (by linarith [s.hlam0]) hbeta

theorem lam0_eq (s : RunningQuartic) (hbeta : s.beta ≠ 0) :
    s.lam0 = -s.beta * instabilityLogScale s := by
  unfold instabilityLogScale
  field_simp [hbeta]

theorem lambdaRunning_instability_zero (s : RunningQuartic) (hbeta : s.beta ≠ 0) :
    lambdaRunning s (instabilityLogScale s) = 0 := by
  have h := lam0_eq s hbeta
  unfold lambdaRunning
  linarith [h]

/-- PRIME_POINT: the zero of the running quartic is the unique
point `t*` of the scale line. -/
theorem lambdaRunning_unique_zero (s : RunningQuartic) (hbeta : s.beta ≠ 0)
    {t : ℝ} (h : lambdaRunning s t = 0) : t = instabilityLogScale s := by
  unfold lambdaRunning at h
  have ht : s.beta * t = -s.lam0 := by linarith
  unfold instabilityLogScale
  rw [eq_div_iff hbeta]
  linarith [ht]

/-- Below the instability scale the running quartic is positive. -/
theorem lambdaRunning_pos_of_lt (s : RunningQuartic) (hbeta : s.beta < 0)
    {t : ℝ} (h : t < instabilityLogScale s) :
    0 < lambdaRunning s t := by
  have hne : s.beta ≠ 0 := ne_of_lt hbeta
  have hlam := lam0_eq s hne
  have hform : lambdaRunning s t = s.beta * (t - instabilityLogScale s) := by
    unfold lambdaRunning
    rw [hlam]
    ring
  rw [hform]
  exact mul_pos_of_neg_of_neg hbeta (sub_neg.mpr h)

/-- Above the instability scale the running quartic is negative. -/
theorem lambdaRunning_neg_of_gt (s : RunningQuartic) (hbeta : s.beta < 0)
    {t : ℝ} (h : instabilityLogScale s < t) :
    0 > lambdaRunning s t := by
  have hne : s.beta ≠ 0 := ne_of_lt hbeta
  have hlam := lam0_eq s hne
  have hform : lambdaRunning s t = s.beta * (t - instabilityLogScale s) := by
    unfold lambdaRunning
    rw [hlam]
    ring
  rw [hform]
  exact mul_neg_of_neg_of_pos hbeta (sub_pos.mpr h)

/-! ## The instability field scale and the effective potential -/

/-- The instability field scale `phi* = exp(t*)`. -/
noncomputable def instabilityField (s : RunningQuartic) : ℝ :=
  Real.exp (instabilityLogScale s)

theorem instabilityField_pos (s : RunningQuartic) : 0 < instabilityField s := by
  unfold instabilityField
  exact Real.exp_pos _

theorem log_instabilityField (s : RunningQuartic) :
    Real.log (instabilityField s) = instabilityLogScale s := by
  unfold instabilityField
  exact Real.log_exp _

/-- The running quartic read at a field value `phi`: `lam(log phi)`. -/
noncomputable def lambdaAtField (s : RunningQuartic) (phi : ℝ) : ℝ :=
  lambdaRunning s (Real.log phi)

/-- PHI_C field round trip: on exponential field values the
field-space coupling equals the scale-space coupling. -/
theorem lambdaAtField_exp (s : RunningQuartic) (t : ℝ) :
    lambdaAtField s (Real.exp t) = lambdaRunning s t := by
  unfold lambdaAtField
  rw [Real.log_exp]

/-- PHI_C scalar round trip: `exp (log phi) = phi` for `phi > 0`. -/
theorem exp_log_roundtrip {phi : ℝ} (h : 0 < phi) :
    Real.exp (Real.log phi) = phi :=
  Real.exp_log h

/-- The large-field effective potential
`V(phi) = lam(log phi) * phi^4 / 4`. -/
noncomputable def effPotential (s : RunningQuartic) (phi : ℝ) : ℝ :=
  lambdaRunning s (Real.log phi) * phi ^ 4 / 4

theorem effPotential_instability_zero (s : RunningQuartic) (hbeta : s.beta ≠ 0) :
    effPotential s (instabilityField s) = 0 := by
  unfold effPotential
  rw [log_instabilityField, lambdaRunning_instability_zero s hbeta]
  simp

/-- TEMPD2: the two-step scale descent across the instability point. -/
theorem scale_descent (s : RunningQuartic) (hbeta : s.beta < 0)
    {t1 t2 : ℝ} (h1 : t1 < instabilityLogScale s)
    (h2 : instabilityLogScale s < t2) :
    0 < lambdaRunning s t1 ∧ lambdaRunning s (instabilityLogScale s) = 0 ∧
      lambdaRunning s t2 < 0 :=
  ⟨lambdaRunning_pos_of_lt s hbeta h1,
   lambdaRunning_instability_zero s (ne_of_lt hbeta),
   lambdaRunning_neg_of_gt s hbeta h2⟩

/-- MOAT_CROSS: the moat crossing at `phi*`.  The effective
potential vanishes at the instability field, is strictly positive
below it, and strictly negative above it. -/
theorem moat_cross (s : RunningQuartic) (hbeta : s.beta < 0) :
    effPotential s (instabilityField s) = 0 ∧
    (∀ phi : ℝ, 0 < phi → Real.log phi < instabilityLogScale s →
      0 < effPotential s phi) ∧
    (∀ phi : ℝ, 0 < phi → instabilityLogScale s < Real.log phi →
      effPotential s phi < 0) := by
  refine ⟨effPotential_instability_zero s (ne_of_lt hbeta), ?_, ?_⟩
  · intro phi hphi hlog
    unfold effPotential
    exact div_pos
      (mul_pos (lambdaRunning_pos_of_lt s hbeta hlog) (pow_pos hphi 4))
      (by norm_num)
  · intro phi hphi hlog
    have hneg : lambdaRunning s (Real.log phi) < 0 :=
      lambdaRunning_neg_of_gt s hbeta hlog
    have hmul := mul_neg_of_neg_of_pos hneg (pow_pos hphi 4)
    unfold effPotential
    linarith [hmul]

/-- BRIDGE_EXIST: a deeper vacuum exists beyond the moat. -/
theorem exists_deeper_vacuum (s : RunningQuartic) (hbeta : s.beta < 0) :
    ∃ phi : ℝ, instabilityField s < phi ∧ effPotential s phi < 0 := by
  refine ⟨Real.exp (instabilityLogScale s + 1), ?_, ?_⟩
  · unfold instabilityField
    exact Real.exp_lt_exp.mpr (lt_add_one _)
  · have hlog : instabilityLogScale s < Real.log (Real.exp (instabilityLogScale s + 1)) := by
      rw [Real.log_exp]
      exact lt_add_one _
    have hneg : lambdaRunning s
        (Real.log (Real.exp (instabilityLogScale s + 1))) < 0 :=
      lambdaRunning_neg_of_gt s hbeta hlog
    have hmul := mul_neg_of_neg_of_pos hneg
      (pow_pos (Real.exp_pos (instabilityLogScale s + 1)) 4)
    unfold effPotential
    linarith [hmul]

/-- BRIDGE_EXIST strengthened: in the metastable regime the
effective potential is unbounded below, so the true vacuum at large
field is deeper than any prescribed level. -/
theorem effPotential_unbounded_below (s : RunningQuartic) (hbeta : s.beta < 0) :
    ∀ M : ℝ, ∃ phi : ℝ, effPotential s phi < M := by
  intro M
  have hbeta_ne : s.beta ≠ 0 := ne_of_lt hbeta
  have habs_pos : 0 < |s.beta| := abs_pos.mpr hbeta_ne
  set E : ℝ := 4 * (|M| + 1) / |s.beta| + 1 with hEdef
  have hEpos : 0 < E := by
    rw [hEdef]
    have h1 : 0 < 4 * (|M| + 1) / |s.beta| :=
      div_pos (mul_pos (by norm_num) (by linarith [abs_nonneg M])) habs_pos
    linarith
  have hinst_pos : 0 < instabilityLogScale s := instabilityLogScale_pos s hbeta
  set t : ℝ := instabilityLogScale s + E with htdef
  have ht_nonneg : 0 ≤ t := by positivity
  have hlam_t : lambdaRunning s t = s.beta * E := by
    have hlam := lam0_eq s hbeta_ne
    unfold lambdaRunning
    rw [htdef, hlam]
    ring
  have hlam_neg : lambdaRunning s t < 0 := by
    rw [hlam_t]
    exact mul_neg_of_neg_of_pos hbeta hEpos
  have hexp1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht_nonneg
  have hphi4 : (1 : ℝ) ≤ (Real.exp t) ^ 4 := one_le_pow₀ hexp1
  have hprod : lambdaRunning s t * (Real.exp t) ^ 4 ≤ lambdaRunning s t := by
    have hnn := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlam_neg)
      (show (0 : ℝ) ≤ (Real.exp t) ^ 4 - 1 by linarith [hphi4])
    nlinarith [hnn]
  have hEeq : |s.beta| * E = 4 * (|M| + 1) + |s.beta| := by
    rw [hEdef]
    field_simp [ne_of_gt habs_pos]
  have hbetaE : s.beta * E = -(|s.beta| * E) := by
    rw [abs_of_neg hbeta]
    ring
  refine ⟨Real.exp t, ?_⟩
  unfold effPotential
  rw [Real.log_exp]
  have hMt : s.beta * E / 4 < M := by
    have h1 : |s.beta| * E = 4 * (|M| + 1) + |s.beta| := hEeq
    have h2 : s.beta * E / 4 = -(|s.beta| * E) / 4 := by
      rw [hbetaE]
    rw [hlam_t] at hprod
    have h3 : s.beta * E / 4 < M := by
      rw [h2, h1]
      have habsM : -|M| ≤ M := neg_abs_le M
      have hbp : 0 < |s.beta| := habs_pos
      linarith
    exact h3
  have h4 : lambdaRunning s t * (Real.exp t) ^ 4 / 4 ≤ lambdaRunning s t / 4 := by
    linarith [hprod]
  rw [hlam_t] at h4
  linarith [h4, hMt]

/-! ## The absolutely stable regime -/

/-- With a nonnegative flow coefficient the running quartic stays
positive at every nonnegative scale: the vacuum is absolutely
stable. -/
theorem lambdaRunning_pos_of_nonneg_beta (s : RunningQuartic)
    (hbeta : 0 ≤ s.beta) {t : ℝ} (ht : 0 ≤ t) :
    0 < lambdaRunning s t := by
  unfold lambdaRunning
  have h := mul_nonneg hbeta ht
  linarith [s.hlam0, h]

theorem effPotential_pos_of_nonneg_beta (s : RunningQuartic)
    (hbeta : 0 ≤ s.beta) {phi : ℝ} (hphi : 0 < phi)
    (hlog : 0 ≤ Real.log phi) :
    0 < effPotential s phi := by
  unfold effPotential
  exact div_pos
    (mul_pos (lambdaRunning_pos_of_nonneg_beta s hbeta hlog) (pow_pos hphi 4))
    (by norm_num)

/-- BRIDGE_COMM (EP): the canonical commutator bridge, reused from
the electroweak phase transition module. -/
theorem bridge_commutator_ne_zero :
    Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  Uroboraeus.Physics.ElectroweakPhaseTransition.bridge_commutator_ne_zero

/-! ## Vacuum stability, assembled -/

/-- The full vacuum-stability package in one statement: the positive
instability scale, the unique zero and two-step descent of the
running quartic, the SEQAX one-way flow, the PHI_C round trips, the
moat crossing with a deeper unbounded-below vacuum beyond it, and
the bridge commutator. -/
theorem vacuum_stability_summary (s : RunningQuartic) (hbeta : s.beta < 0) :
    0 < instabilityLogScale s ∧
    lambdaRunning s (instabilityLogScale s) = 0 ∧
    (∀ t : ℝ, lambdaRunning s t = 0 → t = instabilityLogScale s) ∧
    (∀ t1 t2 : ℝ, t1 < instabilityLogScale s →
      instabilityLogScale s < t2 →
      0 < lambdaRunning s t1 ∧ lambdaRunning s t2 < 0) ∧
    (∀ t1 t2 : ℝ, t1 < t2 → lambdaRunning s t2 < lambdaRunning s t1) ∧
    lambdaRunning s (instabilityLogScale s) -
        s.beta * instabilityLogScale s = s.lam0 ∧
    (∀ t : ℝ, lambdaAtField s (Real.exp t) = lambdaRunning s t) ∧
    effPotential s (instabilityField s) = 0 ∧
    (∃ phi : ℝ, instabilityField s < phi ∧ effPotential s phi < 0) ∧
    (∀ M : ℝ, ∃ phi : ℝ, effPotential s phi < M) ∧
    (Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0) :=
  ⟨instabilityLogScale_pos s hbeta,
   lambdaRunning_instability_zero s (ne_of_lt hbeta),
   fun t ht => lambdaRunning_unique_zero s (ne_of_lt hbeta) ht,
   fun t1 t2 h1 h2 => ⟨lambdaRunning_pos_of_lt s hbeta h1,
     lambdaRunning_neg_of_gt s hbeta h2⟩,
   fun t1 t2 h => lambda_flow_down s hbeta h,
   lambda_roundtrip s _,
   fun t => lambdaAtField_exp s t,
   effPotential_instability_zero s (ne_of_lt hbeta),
   exists_deeper_vacuum s hbeta,
   effPotential_unbounded_below s hbeta,
   bridge_commutator_ne_zero⟩

end Uroboraeus.Physics.VacuumStability

#print axioms Uroboraeus.Physics.VacuumStability.lambdaRunning_zero
#print axioms Uroboraeus.Physics.VacuumStability.lambda_roundtrip
#print axioms Uroboraeus.Physics.VacuumStability.lambda_flow_down
#print axioms Uroboraeus.Physics.VacuumStability.instabilityLogScale_pos
#print axioms Uroboraeus.Physics.VacuumStability.lambdaRunning_instability_zero
#print axioms Uroboraeus.Physics.VacuumStability.lambdaRunning_unique_zero
#print axioms Uroboraeus.Physics.VacuumStability.lambdaRunning_pos_of_lt
#print axioms Uroboraeus.Physics.VacuumStability.lambdaRunning_neg_of_gt
#print axioms Uroboraeus.Physics.VacuumStability.lambdaAtField_exp
#print axioms Uroboraeus.Physics.VacuumStability.exp_log_roundtrip
#print axioms Uroboraeus.Physics.VacuumStability.effPotential_instability_zero
#print axioms Uroboraeus.Physics.VacuumStability.scale_descent
#print axioms Uroboraeus.Physics.VacuumStability.moat_cross
#print axioms Uroboraeus.Physics.VacuumStability.exists_deeper_vacuum
#print axioms Uroboraeus.Physics.VacuumStability.effPotential_unbounded_below
#print axioms Uroboraeus.Physics.VacuumStability.lambdaRunning_pos_of_nonneg_beta
#print axioms Uroboraeus.Physics.VacuumStability.effPotential_pos_of_nonneg_beta
#print axioms Uroboraeus.Physics.VacuumStability.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.VacuumStability.vacuum_stability_summary
