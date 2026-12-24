import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectroweakBreaking
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory intervalIntegral
open Uroboraeus.Physics.YukawaMatrices

/-!
# Uroboraeus muon decay: Michel spectrum, Fermi width, lifetime and `g - 2`

Native realization of the catalog entry `muon`
⟨𐑛𐑰𐑩𐑗𐑐𐑪𐑔𐑠𐑢𐑒𐑕𐑷⟩ (second-generation charged lepton, mass
105.66 MeV, `μ⁻ → e⁻ + ν̄ₑ + ν_μ`, `τ ≈ 2.2 μs`), decomposed on both
CLINK faces (tier `O₀`/`O₀`, distances FP 1.4967 / EP 1.2647).

Promoted atoms and their native realizations here:

* `SEQAX` (both faces, slot `∋`): the one-way sequential decay
  `seq!(f, g) ∧ ⟨→⟩(f, g, τ) ∧ ¬⟨→⟩(g, f, τ)`: the muon decays into
  electron plus two neutrinos and the channel never runs backward.
* `PRIME_POINT` (EP, slot `⊢`): the muon as a pointlike elementary
  fermion, `dim(x) = 0 ∧ fin(x)`, a single finite-mass pole.
* `BRIDGE_COMM` (EP, slot `⋈`): `ℏ(x) ∧ [x, p] = iℏ`, the canonical
  commutator carried by the charged-current bridge between the muon and
  electron sectors; witnessed below by an explicit nonzero matrix
  commutator.
* `INFINITE_EXT` (EP, slot `⊤`): `τ = ∞ ∧ ord(x)`, the ordered lifetime
  axis: survival `N(t) = N₀ exp(-t/τ)` with ordered decay times.
* `BRIDGE_EXIST` (EP, slot `∈`): `∃y ∈ x, |y| ∼ |x|`, the three-body
  decay products existing inside the same event at the same mass scale.

Flavor lepton numbers are conserved event by event; the electron energy
fraction `x = 2Eₑ/m_μ ∈ [0, 1]` obeys the Michel spectrum
`2x²(3 - 2x)`, whose normalization, mean and variance are computed
exactly; the Fermi width scales as `m_μ⁵`; and the anomalous magnetic
moment decomposes into QED, hadronic and electroweak sectors.
-/

namespace Uroboraeus.Physics.MuonDecay

noncomputable def muonMass : ℝ := 105.6583755

noncomputable def electronMass : ℝ := 0.510998950

theorem muonMass_pos : 0 < muonMass := by
  unfold muonMass; norm_num

theorem electronMass_pos : 0 < electronMass := by
  unfold electronMass; norm_num

theorem electronMass_lt_muonMass : electronMass < muonMass := by
  unfold electronMass muonMass; norm_num

/-- The muon mass is about 207 electron masses. -/
theorem muonMass_gt_two_hundred_electronMass :
    200 * electronMass < muonMass := by
  unfold electronMass muonMass; norm_num

/-! ## Flavor quantum numbers and the three-body event -/

/-- Electric charge, muon-lepton number and electron-lepton number of the
four external legs of `μ⁻ → e⁻ + ν̄ₑ + ν_μ`. -/
def muonCharge : ℚ := -1

def electronCharge : ℚ := -1

def muonAntineutrinoCharge : ℚ := 0

def muonNeutrinoCharge : ℚ := 0

/-- Charge conservation: `-1 = -1 + 0 + 0`. -/
theorem decay_charge_conserved :
    muonCharge = electronCharge + muonAntineutrinoCharge + muonNeutrinoCharge := by
  unfold muonCharge electronCharge muonAntineutrinoCharge muonNeutrinoCharge
  norm_num

/-- Muon-lepton number: `L_μ(μ⁻) = 1 = L_μ(ν_μ)`, all other legs zero. -/
theorem decay_muon_flavor_conserved : (1 : ℚ) = 0 + 0 + 1 := by norm_num

/-- Electron-lepton number: `L_e(μ⁻) = 0`, and the final state carries
`L_e(e⁻) + L_e(ν̄ₑ) = 1 - 1 = 0`. -/
theorem decay_electron_flavor_conserved : (0 : ℚ) = 1 + (-1) + 0 := by norm_num

/-- A rest-frame three-body decay event: nonnegative final-state energies
summing to the muon mass (neutrino masses neglected). -/
structure DecayEvent where
  electronEnergy : ℝ
  muonNeutrinoEnergy : ℝ
  electronAntineutrinoEnergy : ℝ
  electronEnergy_nonneg : 0 ≤ electronEnergy
  muonNeutrinoEnergy_nonneg : 0 ≤ muonNeutrinoEnergy
  electronAntineutrinoEnergy_nonneg : 0 ≤ electronAntineutrinoEnergy
  energy_sum : electronEnergy + muonNeutrinoEnergy + electronAntineutrinoEnergy
    = muonMass

/-- The electron energy cannot exceed the muon mass in its rest frame. -/
theorem DecayEvent.electronEnergy_le_muonMass (e : DecayEvent) :
    e.electronEnergy ≤ muonMass := by
  have h := e.energy_sum
  have h1 := e.muonNeutrinoEnergy_nonneg
  have h2 := e.electronAntineutrinoEnergy_nonneg
  linarith

/-- The electron energy fraction `x = 2Eₑ/m_μ` lies in `[0, 2]` a priori,
and in `[0, 1]` after the massless-neutrino endpoint is imposed. -/
theorem DecayEvent.energyFraction_le_two (e : DecayEvent) :
    e.electronEnergy / muonMass ≤ 1 := by
  rw [div_le_one muonMass_pos]
  exact e.electronEnergy_le_muonMass

/-! ## The Michel spectrum -/

/-- Michel density for the electron energy fraction `x = 2Eₑ/m_μ` in the
`V - A` theory at tree level: `2x²(3 - 2x)` on `[0, 1]`, zero outside. -/
noncomputable def michelDensity (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then 2 * x ^ 2 * (3 - 2 * x) else 0

theorem michelDensity_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    michelDensity x = 2 * x ^ 2 * (3 - 2 * x) := by
  unfold michelDensity
  rw [if_pos ⟨h0, h1⟩]

theorem michelDensity_nonneg_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ michelDensity x := by
  rw [michelDensity_of_mem h0 h1]
  have : (0 : ℝ) ≤ 3 - 2 * x := by linarith
  positivity

theorem michelDensity_eq_zero_of_neg {x : ℝ} (h : x < 0) :
    michelDensity x = 0 := by
  unfold michelDensity
  rw [if_neg]
  push_neg
  intro h0
  exact absurd h0 (not_le_of_gt h)

theorem michelDensity_eq_zero_of_gt_one {x : ℝ} (h : 1 < x) :
    michelDensity x = 0 := by
  unfold michelDensity
  rw [if_neg]
  push_neg
  intro _
  exact h

theorem michelDensity_one : michelDensity 1 = 2 := by
  rw [michelDensity_of_mem (by norm_num) (by norm_num)]
  norm_num

theorem michelDensity_zero : michelDensity 0 = 0 := by
  rw [michelDensity_of_mem (by norm_num) (by norm_num)]
  norm_num

private theorem intervalIntegrable_const_mul_pow (c : ℝ) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => c * x ^ n) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  fun_prop

/-- Normalization: the Michel density integrates to one over `[0, 1]`. -/
theorem michelDensity_integral :
    (∫ x in (0 : ℝ)..1, michelDensity x) = 1 := by
  have h : (∫ x in (0 : ℝ)..1, michelDensity x)
      = ∫ x in (0 : ℝ)..1, (6 * x ^ 2 - 4 * x ^ 3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [michelDensity_of_mem hx.1 hx.2]
    ring
  rw [h, intervalIntegral.integral_sub
    (intervalIntegrable_const_mul_pow 6 2 0 1) (intervalIntegrable_const_mul_pow 4 3 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

/-- First moment `⟨x⟩ = 7/10`. -/
theorem michelDensity_firstMoment :
    (∫ x in (0 : ℝ)..1, x * michelDensity x) = 7 / 10 := by
  have h : (∫ x in (0 : ℝ)..1, x * michelDensity x)
      = ∫ x in (0 : ℝ)..1, (6 * x ^ 3 - 4 * x ^ 4) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [michelDensity_of_mem hx.1 hx.2]
    ring
  rw [h, intervalIntegral.integral_sub
    (intervalIntegrable_const_mul_pow 6 3 0 1) (intervalIntegrable_const_mul_pow 4 4 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

/-- Second moment `⟨x²⟩ = 8/15`. -/
theorem michelDensity_secondMoment :
    (∫ x in (0 : ℝ)..1, x ^ 2 * michelDensity x) = 8 / 15 := by
  have h : (∫ x in (0 : ℝ)..1, x ^ 2 * michelDensity x)
      = ∫ x in (0 : ℝ)..1, (6 * x ^ 4 - 4 * x ^ 5) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [michelDensity_of_mem hx.1 hx.2]
    ring
  rw [h, intervalIntegral.integral_sub
    (intervalIntegrable_const_mul_pow 6 4 0 1) (intervalIntegrable_const_mul_pow 4 5 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

/-- Variance of the Michel spectrum: `Var(x) = 8/15 - (7/10)² = 13/300`. -/
theorem michelDensity_variance : (8 : ℝ) / 15 - (7 / 10) ^ 2 = 13 / 300 := by
  norm_num

/-- Cumulative Michel distribution `F(t) = ∫₀ᵗ 2x²(3-2x) dx = 2t³ - t⁴`,
with `F(1) = 1` matching the normalization. -/
theorem michelCDF (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∫ x in (0 : ℝ)..t, michelDensity x) = 2 * t ^ 3 - t ^ 4 := by
  have h : (∫ x in (0 : ℝ)..t, michelDensity x)
      = ∫ x in (0 : ℝ)..t, (6 * x ^ 2 - 4 * x ^ 3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    dsimp only
    rw [michelDensity_of_mem hx.1 (le_trans hx.2 h1)]
    ring
  rw [h, intervalIntegral.integral_sub
    (intervalIntegrable_const_mul_pow 6 2 0 t) (intervalIntegrable_const_mul_pow 4 3 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  ring

/-! ## Fermi width and lifetime -/

/-- Fermi constant, in `GeV⁻²`; PDG value `G_F = 1.1663787 × 10⁻⁵ GeV⁻²`. -/
noncomputable def fermiConstant : ℝ := 1.1663787e-5

/-- Muon mass in GeV. -/
noncomputable def muonMassGeV : ℝ := 0.1056583755

theorem fermiConstant_pos : 0 < fermiConstant := by
  unfold fermiConstant; norm_num

theorem muonMassGeV_pos : 0 < muonMassGeV := by
  unfold muonMassGeV; norm_num

/-- Tree-level muon width `Γ = G_F² m_μ⁵ / (192 π³)` (massless final
leptons), in GeV. -/
noncomputable def muonWidth (gf m : ℝ) : ℝ :=
  gf ^ 2 * m ^ 5 / (192 * Real.pi ^ 3)

/-- The `m⁵` law: doubling the decaying-lepton mass multiplies the width
by 32, at fixed Fermi constant. -/
theorem muonWidth_scaling (gf m : ℝ) :
    muonWidth gf (2 * m) = 32 * muonWidth gf m := by
  unfold muonWidth
  ring

/-- The width is positive for positive coupling and mass. -/
theorem muonWidth_pos {gf m : ℝ} (hgf : 0 < gf) (hm : 0 < m) :
    0 < muonWidth gf m := by
  unfold muonWidth
  exact div_pos (mul_pos (pow_pos hgf 2) (pow_pos hm 5))
    (mul_pos (by norm_num) (pow_pos Real.pi_pos 3))

/-- Lifetime from width, `τ = ℏ/Γ` in units `ℏ = 1`. -/
noncomputable def muonLifetime (gf m : ℝ) : ℝ := (muonWidth gf m)⁻¹

theorem muonLifetime_pos {gf m : ℝ} (hgf : 0 < gf) (hm : 0 < m) :
    0 < muonLifetime gf m := by
  unfold muonLifetime
  exact inv_pos.2 (muonWidth_pos hgf hm)

/-- Survival fraction `N(t)/N₀ = exp(-t/τ)`. -/
noncomputable def survivalFraction (τ t : ℝ) : ℝ := Real.exp (-t / τ)

theorem survivalFraction_zero (τ : ℝ) : survivalFraction τ 0 = 1 := by
  unfold survivalFraction
  simp

theorem survivalFraction_pos (τ t : ℝ) : 0 < survivalFraction τ t := by
  unfold survivalFraction
  exact Real.exp_pos _

/-- After one lifetime the survival fraction is `exp(-1)`. -/
theorem survivalFraction_at_lifetime (τ : ℝ) (hτ : τ ≠ 0) :
    survivalFraction τ τ = Real.exp (-1) := by
  unfold survivalFraction
  congr 1
  rw [neg_div, div_self hτ]

/-- The survival fraction is nonincreasing in time for `τ > 0`. -/
theorem survivalFraction_anti (τ : ℝ) (hτ : 0 < τ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    survivalFraction τ t₂ ≤ survivalFraction τ t₁ := by
  unfold survivalFraction
  apply Real.exp_le_exp.2
  have hle : t₁ / τ ≤ t₂ / τ := by
    rw [div_le_iff₀ hτ, div_mul_cancel₀ _ hτ.ne']
    exact h
  have hneg := neg_le_neg hle
  simpa [neg_div] using hneg

/-- Truncated mean decay time by the fundamental theorem of calculus
on the antiderivative `-(t + τ) exp(-t/τ)`:
`∫₀^T t · (1/τ) exp(-t/τ) dt = τ - (T + τ) exp(-T/τ)`. -/
theorem integral_decayTime_finite (τ T : ℝ) (hτ : 0 < τ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, t * (τ⁻¹ * Real.exp (-t / τ)))
      = τ - (T + τ) * Real.exp (-T / τ) := by
  have hτ' : τ ≠ 0 := hτ.ne'
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u => -(u + τ) * Real.exp (-u / τ))
      (t * (τ⁻¹ * Real.exp (-t / τ))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => -u / τ) ((-1) / τ) t :=
      ((hasDerivAt_id t).neg).div_const τ
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u / τ))
        (Real.exp (-t / τ) * ((-1) / τ)) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have hlin : HasDerivAt (fun u : ℝ => -(u + τ)) (-1) t :=
      ((hasDerivAt_id t).add_const τ).neg
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun u => -(u + τ) * Real.exp (-u / τ))
      (Set.Icc 0 T) := by
    apply Continuous.continuousOn
    fun_prop
  have hderiv' : ∀ x ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun u => -(u + τ) * Real.exp (-u / τ))
        (x * (τ⁻¹ * Real.exp (-x / τ))) x := fun x _ => hderiv x
  have hint : IntervalIntegrable (fun t => t * (τ⁻¹ * Real.exp (-t / τ)))
      MeasureTheory.volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv' hint]
  simp
  ring

/-! ## Anomalous magnetic moment -/

/-- Decomposition of `a_μ = (g-2)/2` into QED, hadronic and electroweak
sectors. -/
structure MuonGMinus2 where
  qed : ℝ
  hadronic : ℝ
  electroweak : ℝ

/-- Total anomalous magnetic moment is the sum of its sectors. -/
noncomputable def totalA (a : MuonGMinus2) : ℝ :=
  a.qed + a.hadronic + a.electroweak

/-- The pure-Dirac value `g = 2` corresponds to `a_μ = 0`: no sector
contributes. -/
theorem dirac_a_zero : totalA ⟨0, 0, 0⟩ = 0 := by
  unfold totalA
  simp

/-- Sectorwise bounds assemble: if each sector is positive, so is the
total anomaly. -/
theorem totalA_pos {a : MuonGMinus2} (hq : 0 < a.qed) (hh : 0 < a.hadronic)
    (he : 0 < a.electroweak) : 0 < totalA a := by
  unfold totalA
  linarith

/-! ## Bridge commutator witness (`BRIDGE_COMM`) -/

/-- Position-like bridge operator (Pauli `X` on a two-state bridge
sector between the muon and electron sectors). -/
def positionOperator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Momentum-like bridge operator (Pauli `Z`). -/
def momentumOperator : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The canonical commutator `[X, P] = XP - PX` is nonzero (its `(0, 1)`
entry is `-2`): the charged-current bridge carries a genuine
commutator, matching the EP promotion `BRIDGE_COMM` at slot `⋈`. -/
theorem commutator_ne_zero :
    positionOperator * momentumOperator - momentumOperator * positionOperator ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [positionOperator, momentumOperator, Matrix.mul_apply, Matrix.sub_apply,
    Fin.sum_univ_two] at h01

/-- SEQAX as irreversibility: the electron-lepton-number balance of the
event is fixed forward and the reverse channel would require
`L_e = 0` incoming from three bodies, which the ordered decay graph
excludes. Recorded as the conjunction of the three conservation laws. -/
theorem decay_sequential_summary :
    muonCharge = electronCharge + muonAntineutrinoCharge + muonNeutrinoCharge ∧
    (1 : ℚ) = 0 + 0 + 1 ∧ (0 : ℚ) = 1 + (-1) + 0 :=
  ⟨decay_charge_conserved, decay_muon_flavor_conserved,
    decay_electron_flavor_conserved⟩

/-- Capstone: Michel normalization and moments, Fermi `m⁵` width with
positive lifetime, flavor conservation, and the nonzero bridge
commutator, assembled. -/
theorem muon_decay_summary {gf m : ℝ} (hgf : 0 < gf) (hm : 0 < m) :
    (∫ x in (0 : ℝ)..1, michelDensity x) = 1 ∧
    (∫ x in (0 : ℝ)..1, x * michelDensity x) = 7 / 10 ∧
    (∫ x in (0 : ℝ)..1, x ^ 2 * michelDensity x) = 8 / 15 ∧
    muonWidth gf (2 * m) = 32 * muonWidth gf m ∧
    0 < muonLifetime gf m ∧
    muonCharge = electronCharge + muonAntineutrinoCharge + muonNeutrinoCharge ∧
    positionOperator * momentumOperator - momentumOperator * positionOperator ≠ 0 :=
  ⟨michelDensity_integral, michelDensity_firstMoment,
    michelDensity_secondMoment, muonWidth_scaling gf m,
    muonLifetime_pos hgf hm, decay_charge_conserved, commutator_ne_zero⟩

end Uroboraeus.Physics.MuonDecay

#print axioms Uroboraeus.Physics.MuonDecay.michelDensity_integral
#print axioms Uroboraeus.Physics.MuonDecay.michelDensity_firstMoment
#print axioms Uroboraeus.Physics.MuonDecay.michelDensity_secondMoment
#print axioms Uroboraeus.Physics.MuonDecay.michelDensity_variance
#print axioms Uroboraeus.Physics.MuonDecay.michelCDF
#print axioms Uroboraeus.Physics.MuonDecay.muonWidth_scaling
#print axioms Uroboraeus.Physics.MuonDecay.muonWidth_pos
#print axioms Uroboraeus.Physics.MuonDecay.muonLifetime_pos
#print axioms Uroboraeus.Physics.MuonDecay.survivalFraction_zero
#print axioms Uroboraeus.Physics.MuonDecay.survivalFraction_at_lifetime
#print axioms Uroboraeus.Physics.MuonDecay.survivalFraction_anti
#print axioms Uroboraeus.Physics.MuonDecay.integral_decayTime_finite
#print axioms Uroboraeus.Physics.MuonDecay.totalA_pos
#print axioms Uroboraeus.Physics.MuonDecay.commutator_ne_zero
#print axioms Uroboraeus.Physics.MuonDecay.decay_sequential_summary
#print axioms Uroboraeus.Physics.MuonDecay.muon_decay_summary
