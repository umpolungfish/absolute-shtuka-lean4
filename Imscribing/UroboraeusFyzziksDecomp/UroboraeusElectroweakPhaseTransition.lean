import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonDecay
import Mathlib.Data.Real.Sqrt

/-!
# Uroboraeus: the electroweak phase transition

This module continues the Standard Model decomposition from the zero
temperature breaking of `UroboraeusElectroweakBreaking` to the finite
temperature transition in the early universe.  At temperature `T` the
Higgs quadratic coefficient receives the thermal mass correction
`mu_eff(T) = mu + c*T^2`, and with the density variable `x = |Phi|^2`
(so `x * sqrt x = |Phi|^3` for `x >= 0`) the finite temperature
potential is

`V_T(x) = (mu + c*T^2)*x + lam*x^2 - E*T*x*sqrt x`.

The cubic term is the bosonic thermal fluctuation contribution.  It
creates a barrier between the symmetric minimum at `x = 0` and the
broken minimum, so for `E > 0` the transition is first order: the
critical temperature `Tc` is where the two minima are degenerate,
with broken density `xc = (E*Tc/(2*lam))^2` and effective mass
`mu_eff(Tc) = E^2*Tc^2/(4*lam)`.  Below `Tc` the broken vacuum wins
through the barrier; above `Tc` (in fact above the spinodal point,
where the discriminant of the bracket quadratic becomes negative)
the symmetric vacuum is restored.

## SIC-POVM readout (catalog `electroweak_phase_transition`)

Tuple: ⟨𐑦𐑡𐑩𐑗𐑐𐑤𐑲𐑵⊙𐑒𐑳𐑷⟩, tier O₁/O₁ at both faces,
distances FP 1.2563 / EP 1.7954 (live `clink_decompose` readout).

Promoted atoms and their native realizations here:

* `HOLOGRAPHIC_STATE` at ⊢-𐑦 (both faces): the thermal bulk state is
  encoded in the one dimensional radial density potential.  At
  criticality the broken minimum is degenerate with the symmetric
  point (`critical_degenerate`), is the global minimum
  (`critical_potential_nonneg`), and is the unique nonzero density
  attaining the vacuum value (`critical_value_unique`).
* `BROADCAST_TRANSCENDENCE` at ∋-𐑵 (both faces): the thermal
  coefficient `c` broadcasts an induced mass `c*T^2` uniformly
  (`mu2Eff_mono_Tsq`), and at the critical VEV the squared-mass
  scaling is broadcast to all four fermion sectors simultaneously
  (`critical_sector_scaling`, `critical_sector_factor_pos`).
* `PHI_C` at ⊙-⊙ (both faces): `mu o delta = id` is the thermal
  round trip.  `delta` sends the zero temperature parameters to
  `(Tc, xc)`; `mu` recovers the original quadratic coefficient
  exactly (`critical_roundtrip`), and the degeneracy identity
  `mu_eff(Tc) = E^2*Tc^2/(4*lam)` holds
  (`critical_mu2Eff_at_critical`).
* `BRIDGE_COMM` at ⋈-𐑐 (EP): the canonical commutator bridge is
  realized by the muon decay module Pauli pair
  (`bridge_commutator_ne_zero`).
* `MOAT_BRIDGE_TYPE` at ⊞-𐑳 (EP): the moat barrier and its bridge
  are disjoint sectors in one parameter space: the barrier is
  strictly positive at criticality (`barrier_pos`), below `Tc` the
  broken vacuum wins through it
  (`exists_below_critical_broken_wins`), above `Tc` the symmetric
  vacuum is restored through it
  (`symmetric_vacuum_restored`), and the two vacua are
  distinct (`minima_distinct`).
-/

namespace Uroboraeus.Physics.ElectroweakPhaseTransition

open Uroboraeus.Physics.ElectroweakBreaking
open Uroboraeus.Physics.YukawaMatrices

/-! ## Thermal Higgs parameters and potential -/

/-- Finite-temperature Higgs parameters in the broken regime:
`mu < 0` (zero-temperature quadratic coefficient), `c > 0` (thermal
mass coefficient), `lam > 0` (quartic coupling), `E > 0` (cubic
thermal coefficient), and `E^2 < 4*lam*c`, the condition that the
critical temperature is real and the discriminant at large `T`
becomes negative. -/
structure ThermalHiggs where
  mu : ℝ
  c : ℝ
  lam : ℝ
  E : ℝ
  hmu : mu < 0
  hc : 0 < c
  hlam : 0 < lam
  hE : 0 < E
  hdom : E ^ 2 < 4 * lam * c

/-- The effective quadratic coefficient at temperature `T`:
`mu_eff = mu + c*T^2`. -/
def mu2Eff (s : ThermalHiggs) (T : ℝ) : ℝ := s.mu + s.c * T ^ 2

/-- The finite-temperature potential in the density variable
`x = |Phi|^2`: `V_T(x) = mu_eff*x + lam*x^2 - E*T*x*sqrt x`.  For
`x >= 0` the last term is `-E*T*|Phi|^3`. -/
noncomputable def thermalPotential (s : ThermalHiggs) (T x : ℝ) : ℝ :=
  mu2Eff s T * x + s.lam * x ^ 2 - s.E * T * x * Real.sqrt x

/-- At zero temperature the thermal mass and the cubic term vanish:
the potential reduces to the zero-temperature Higgs potential. -/
theorem thermalPotential_zero_T (s : ThermalHiggs) (x : ℝ) :
    thermalPotential s 0 x = s.mu * x + s.lam * x ^ 2 := by
  unfold thermalPotential mu2Eff
  simp

/-- The symmetric point has value zero at every temperature, since
every term carries a factor of `x`. -/
theorem thermalPotential_symmetric (s : ThermalHiggs) (T : ℝ) :
    thermalPotential s T 0 = 0 := by
  simp [thermalPotential]

/-- Factorization: the potential is the density times a quadratic in
`y = sqrt x`, `m + lam*y^2 - A*y` with `A = E*T`. -/
theorem thermalPotential_factor (s : ThermalHiggs) (T x : ℝ) :
    thermalPotential s T x =
      x * (mu2Eff s T + s.lam * x - s.E * T * Real.sqrt x) := by
  unfold thermalPotential
  ring

/-- BROADCAST_TRANSCENDENCE (thermal half): the effective mass is
monotone in `T^2`; the thermal coefficient raises the quadratic
coefficient uniformly at every temperature. -/
theorem mu2Eff_mono_Tsq (s : ThermalHiggs) {T1 T2 : ℝ} (h : T1 ^ 2 ≤ T2 ^ 2) :
    mu2Eff s T1 ≤ mu2Eff s T2 := by
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt s.hc)
  unfold mu2Eff
  linarith

/-- The degeneracy denominator `c - E^2/(4*lam)` is positive: the
thermal mass dominates the cubic self-coupling contribution. -/
theorem denom_pos (s : ThermalHiggs) : 0 < s.c - s.E ^ 2 / (4 * s.lam) := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by linarith [s.hlam] : (0 : ℝ) < 4 * s.lam)]
  nlinarith [s.hdom]

/-- The critical temperature squared, where the symmetric and broken
minima are degenerate: `Tc^2 = -mu / (c - E^2/(4*lam))`. -/
noncomputable def criticalTemperatureSq (s : ThermalHiggs) : ℝ :=
  -s.mu / (s.c - s.E ^ 2 / (4 * s.lam))

/-- The critical temperature is real and positive. -/
theorem criticalTemperatureSq_pos (s : ThermalHiggs) :
    0 < criticalTemperatureSq s := by
  unfold criticalTemperatureSq
  exact div_pos (by linarith [s.hmu]) (denom_pos s)

/-- The critical temperature `Tc = sqrt(Tc^2)`. -/
noncomputable def criticalTemperature (s : ThermalHiggs) : ℝ :=
  Real.sqrt (criticalTemperatureSq s)

theorem criticalTemperature_pos (s : ThermalHiggs) :
    0 < criticalTemperature s := by
  unfold criticalTemperature
  exact Real.sqrt_pos.2 (criticalTemperatureSq_pos s)

theorem criticalTemperature_sq (s : ThermalHiggs) :
    (criticalTemperature s) ^ 2 = criticalTemperatureSq s := by
  unfold criticalTemperature
  exact Real.sq_sqrt (le_of_lt (criticalTemperatureSq_pos s))

/-- The broken-vacuum density at criticality,
`xc = E^2*Tc^2/(4*lam^2) = (E*Tc/(2*lam))^2`. -/
noncomputable def criticalDensity (s : ThermalHiggs) : ℝ :=
  s.E ^ 2 * criticalTemperatureSq s / (4 * s.lam ^ 2)

theorem criticalDensity_pos (s : ThermalHiggs) : 0 < criticalDensity s := by
  unfold criticalDensity
  exact div_pos (mul_pos (pow_pos s.hE 2) (criticalTemperatureSq_pos s))
    (mul_pos (by norm_num) (pow_pos s.hlam 2))

theorem criticalDensity_eq (s : ThermalHiggs) :
    criticalDensity s = (s.E * criticalTemperature s / (2 * s.lam)) ^ 2 := by
  have hl : s.lam ≠ 0 := ne_of_gt s.hlam
  unfold criticalDensity
  rw [div_pow, mul_pow, criticalTemperature_sq]
  field_simp [hl]
  ring

/-! ## The spinodal term and the completed-square identity -/

/-- The discriminant (spinodal) term
`mu + (c - E^2/(4*lam))*T^2`: the bracket minimum of the thermal
potential, as a function of temperature.  It is negative below `Tc`,
zero at `Tc`, and positive above `Tc`. -/
noncomputable def spinodalTerm (s : ThermalHiggs) (T : ℝ) : ℝ :=
  s.mu + (s.c - s.E ^ 2 / (4 * s.lam)) * T ^ 2

theorem denom_mul_criticalTemperatureSq (s : ThermalHiggs) :
    (s.c - s.E ^ 2 / (4 * s.lam)) * criticalTemperatureSq s = -s.mu := by
  unfold criticalTemperatureSq
  rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (denom_pos s))]

/-- At the critical temperature the spinodal term vanishes: the
symmetric and broken minima are degenerate. -/
theorem spinodalTerm_critical (s : ThermalHiggs) :
    spinodalTerm s (criticalTemperature s) = 0 := by
  have hmul := denom_mul_criticalTemperatureSq s
  unfold spinodalTerm
  rw [criticalTemperature_sq]
  linarith [hmul]

/-- Below the critical temperature the spinodal term is negative:
the broken vacuum is the global minimum through the barrier. -/
theorem spinodalTerm_neg_of_sq_lt (s : ThermalHiggs) {T : ℝ}
    (h : T ^ 2 < criticalTemperatureSq s) : spinodalTerm s T < 0 := by
  have hmul := mul_lt_mul_of_pos_left h (denom_pos s)
  have hD := denom_mul_criticalTemperatureSq s
  unfold spinodalTerm
  linarith [hmul, hD]

/-- Above the critical temperature the spinodal term is positive:
the bracket of the thermal potential has a positive minimum and the
symmetric vacuum is restored. -/
theorem spinodalTerm_pos_of_sq_gt (s : ThermalHiggs) {T : ℝ}
    (h : criticalTemperatureSq s < T ^ 2) : 0 < spinodalTerm s T := by
  have hmul := mul_lt_mul_of_pos_left h (denom_pos s)
  have hD := denom_mul_criticalTemperatureSq s
  unfold spinodalTerm
  linarith [hmul, hD]

/-- PHI_C at criticality: the effective quadratic coefficient equals
`E^2*Tc^2/(4*lam)`, the degeneracy value. -/
theorem critical_mu2Eff_at_critical (s : ThermalHiggs) :
    mu2Eff s (criticalTemperature s) =
      s.E ^ 2 * criticalTemperatureSq s / (4 * s.lam) := by
  have h0 := spinodalTerm_critical s
  have h1 : mu2Eff s (criticalTemperature s) =
      s.mu + s.c * criticalTemperatureSq s := by
    unfold mu2Eff
    rw [criticalTemperature_sq]
  have h3 : (s.E ^ 2 / (4 * s.lam)) * criticalTemperatureSq s =
      s.E ^ 2 * criticalTemperatureSq s / (4 * s.lam) := by
    rw [div_mul_eq_mul_div]
  unfold spinodalTerm at h0
  rw [criticalTemperature_sq, sub_mul, h3] at h0
  rw [h1]
  linarith [h0]

/-- The critical bracket is a perfect square: at `Tc` the bracket
`mu_eff + lam*y^2 - E*Tc*y` equals `lam*(y - E*Tc/(2*lam))^2`. -/
theorem critical_bracket_eq_square (s : ThermalHiggs) (y : ℝ) :
    mu2Eff s (criticalTemperature s) + s.lam * y ^ 2 -
        s.E * criticalTemperature s * y =
      s.lam * (y - s.E * criticalTemperature s / (2 * s.lam)) ^ 2 := by
  have hl : s.lam ≠ 0 := ne_of_gt s.hlam
  rw [critical_mu2Eff_at_critical, ← criticalTemperature_sq]
  field_simp [hl]
  ring

/-- The spinodal factorization at every temperature: for a density
`x >= 0` the potential is the density times a squared displacement
plus the spinodal term. -/
theorem thermalPotential_spinodal (s : ThermalHiggs) (T x : ℝ) (hx : 0 ≤ x) :
    thermalPotential s T x =
      x * (s.lam * (Real.sqrt x - s.E * T / (2 * s.lam)) ^ 2 +
        spinodalTerm s T) := by
  have hl : s.lam ≠ 0 := ne_of_gt s.hlam
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h2 : s.lam * x = s.lam * (Real.sqrt x) ^ 2 := by rw [hsq]
  rw [thermalPotential_factor]
  congr 1
  rw [h2]
  unfold mu2Eff spinodalTerm
  field_simp [hl]
  ring

/-- The square root of the critical density is the broken-minimum
field value `E*Tc/(2*lam)`. -/
theorem criticalDensity_sqrt (s : ThermalHiggs) :
    Real.sqrt (criticalDensity s) =
      s.E * criticalTemperature s / (2 * s.lam) := by
  rw [criticalDensity_eq]
  exact Real.sqrt_sq (le_of_lt (div_pos (mul_pos s.hE (criticalTemperature_pos s))
    (mul_pos (by norm_num) s.hlam)))

/-- HOLOGRAPHIC_STATE: at criticality the broken vacuum is degenerate
with the symmetric point; the whole thermal state is read off the one
dimensional radial potential. -/
theorem critical_degenerate (s : ThermalHiggs) :
    thermalPotential s (criticalTemperature s) (criticalDensity s) = 0 := by
  rw [thermalPotential_spinodal s _ _ (le_of_lt (criticalDensity_pos s)),
    spinodalTerm_critical, add_zero, criticalDensity_sqrt]
  simp

/-- At criticality the potential is globally nonnegative on densities
and attains zero at both vacua. -/
theorem critical_potential_nonneg (s : ThermalHiggs) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ thermalPotential s (criticalTemperature s) x := by
  rw [thermalPotential_spinodal s _ x hx, spinodalTerm_critical, add_zero]
  exact mul_nonneg hx (mul_nonneg (le_of_lt s.hlam) (sq_nonneg _))

/-- The zero set at criticality is exactly the two vacua: the
symmetric point and the unique broken density. -/
theorem critical_value_unique (s : ThermalHiggs) {x : ℝ} (hx : 0 ≤ x)
    (h : thermalPotential s (criticalTemperature s) x = 0) :
    x = 0 ∨ x = criticalDensity s := by
  rw [thermalPotential_spinodal s _ x hx, spinodalTerm_critical, add_zero] at h
  rcases mul_eq_zero.mp h with hx0 | hbr
  · exact Or.inl hx0
  · right
    rcases mul_eq_zero.mp hbr with hl | hsq
    · exact absurd hl (ne_of_gt s.hlam)
    · have hsub : Real.sqrt x - s.E * criticalTemperature s / (2 * s.lam) = 0 :=
        pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
      have hsqrt : Real.sqrt x =
          s.E * criticalTemperature s / (2 * s.lam) := sub_eq_zero.mp hsub
      have hxeq : x =
          (s.E * criticalTemperature s / (2 * s.lam)) ^ 2 := by
        rw [← Real.sq_sqrt hx, hsqrt]
      rw [hxeq, ← criticalDensity_eq]

/-- PHI_C thermal round trip: `delta` sends the zero-temperature
parameters to the critical temperature, and `mu` recovers the
original quadratic coefficient exactly. -/
theorem critical_roundtrip (s : ThermalHiggs) :
    mu2Eff s (criticalTemperature s) -
        s.c * criticalTemperatureSq s = s.mu := by
  unfold mu2Eff
  rw [criticalTemperature_sq]
  ring

/-! ## The barrier (MOAT_BRIDGE_TYPE) -/

/-- The barrier density `xb = (E*Tc/(4*lam))^2`, midway (in field
space) between the symmetric point and the broken vacuum. -/
noncomputable def barrierDensity (s : ThermalHiggs) : ℝ :=
  (s.E * criticalTemperature s / (4 * s.lam)) ^ 2

theorem barrierDensity_pos (s : ThermalHiggs) : 0 < barrierDensity s := by
  unfold barrierDensity
  exact pow_pos (div_pos (mul_pos s.hE (criticalTemperature_pos s))
    (mul_pos (by norm_num) s.hlam)) 2

/-- The critical density is four times the barrier density: the
broken vacuum sits at twice the barrier field value. -/
theorem criticalDensity_eq_four_mul_barrier (s : ThermalHiggs) :
    criticalDensity s = 4 * barrierDensity s := by
  have hl : s.lam ≠ 0 := ne_of_gt s.hlam
  rw [criticalDensity_eq]
  unfold barrierDensity
  field_simp [hl]
  ring

theorem barrier_lt_criticalDensity (s : ThermalHiggs) :
    barrierDensity s < criticalDensity s := by
  rw [criticalDensity_eq_four_mul_barrier]
  have hb := barrierDensity_pos s
  linarith

/-- The two minima and the barrier are distinct points of the density
line, with the broken density nonzero. -/
theorem minima_distinct (s : ThermalHiggs) :
    barrierDensity s ≠ criticalDensity s ∧ criticalDensity s ≠ 0 :=
  ⟨ne_of_lt (barrier_lt_criticalDensity s),
    ne_of_gt (criticalDensity_pos s)⟩

/-- The barrier is strictly positive at criticality: the moat between
the symmetric and broken vacua has positive height when `E > 0`. -/
theorem barrier_value_pos (s : ThermalHiggs) :
    0 < thermalPotential s (criticalTemperature s) (barrierDensity s) := by
  have hl : s.lam ≠ 0 := ne_of_gt s.hlam
  have hrpos : 0 < s.E * criticalTemperature s / (4 * s.lam) :=
    div_pos (mul_pos s.hE (criticalTemperature_pos s))
      (mul_pos (by norm_num) s.hlam)
  have hsqrtb : Real.sqrt (barrierDensity s) =
      s.E * criticalTemperature s / (4 * s.lam) := by
    unfold barrierDensity
    exact Real.sqrt_sq (le_of_lt hrpos)
  have hrr : s.E * criticalTemperature s / (2 * s.lam) =
      2 * (s.E * criticalTemperature s / (4 * s.lam)) := by
    field_simp [hl]
    ring
  rw [thermalPotential_factor]
  apply mul_pos (barrierDensity_pos s)
  rw [hsqrtb]
  have hbar_eq : barrierDensity s =
      (s.E * criticalTemperature s / (4 * s.lam)) ^ 2 := rfl
  rw [hbar_eq, critical_bracket_eq_square]
  apply mul_pos s.hlam
  apply sq_pos_of_ne_zero
  rw [hrr]
  exact sub_ne_zero.mpr (ne_of_lt (by linarith [hrpos])
    : s.E * criticalTemperature s / (4 * s.lam) ≠
      2 * (s.E * criticalTemperature s / (4 * s.lam)))

/-! ## Winners below and above the critical temperature (MOAT_BRIDGE_TYPE) -/

/-- Below the critical temperature some nonzero density has strictly
negative potential: the broken vacuum wins through the moat barrier.
The witness is the bracket-minimizing density `(E*T/(2*lam))^2`. -/
theorem exists_below_critical_broken_wins (s : ThermalHiggs) {T : ℝ}
    (hT : 0 < T) (h : T ^ 2 < criticalTemperatureSq s) :
    ∃ x : ℝ, 0 < x ∧ thermalPotential s T x < 0 := by
  have hrpos : 0 < s.E * T / (2 * s.lam) :=
    div_pos (mul_pos s.hE hT) (mul_pos (by norm_num) s.hlam)
  have hxpos : 0 < (s.E * T / (2 * s.lam)) ^ 2 := pow_pos hrpos 2
  refine ⟨_, hxpos, ?_⟩
  have hsqrt : Real.sqrt ((s.E * T / (2 * s.lam)) ^ 2) =
      s.E * T / (2 * s.lam) := Real.sqrt_sq (le_of_lt hrpos)
  have key : thermalPotential s T ((s.E * T / (2 * s.lam)) ^ 2) =
      (s.E * T / (2 * s.lam)) ^ 2 * spinodalTerm s T := by
    rw [thermalPotential_spinodal s T _ (le_of_lt hxpos), hsqrt]
    simp
  rw [key]
  exact mul_neg_of_pos_of_neg hxpos (spinodalTerm_neg_of_sq_lt s h)

/-- Above the critical temperature the symmetric vacuum is restored:
the potential is nonnegative on every density and strictly positive
at the former broken density; the bridge through the moat is shut. -/
theorem symmetric_vacuum_restored (s : ThermalHiggs) {T : ℝ}
    (h : criticalTemperatureSq s < T ^ 2) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ thermalPotential s T x) ∧
      0 < thermalPotential s T (criticalDensity s) := by
  have hspin := spinodalTerm_pos_of_sq_gt s h
  constructor
  · intro x hx
    rw [thermalPotential_spinodal s T x hx]
    exact mul_nonneg hx (add_nonneg
      (mul_nonneg (le_of_lt s.hlam) (sq_nonneg _)) (le_of_lt hspin))
  · rw [thermalPotential_spinodal s T _ (le_of_lt (criticalDensity_pos s))]
    exact mul_pos (criticalDensity_pos s)
      (add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt s.hlam) (sq_nonneg _)) hspin)

/-- The sphaleron suppression factor `Tc^2 / T^2`: above the critical
temperature it is below one, the algebraic form of exponential
Boltzmann suppression of baryon-number-violating transitions in the
symmetric phase. -/
noncomputable def sphaleronSuppressionFactor (s : ThermalHiggs) (T : ℝ) : ℝ :=
  criticalTemperatureSq s / T ^ 2

theorem sphaleronSuppression_lt_one (s : ThermalHiggs) {T : ℝ}
    (h : criticalTemperatureSq s < T ^ 2) :
    sphaleronSuppressionFactor s T < 1 := by
  have hpos : 0 < T ^ 2 := lt_trans (criticalTemperatureSq_pos s) h
  unfold sphaleronSuppressionFactor
  exact (div_lt_one hpos).2 h

/-! ## The critical VEV broadcast to the fermion sectors (BROADCAST_TRANSCENDENCE) -/

/-- The critical VEV `vc = sqrt(xc) = E*Tc/(2*lam)` is positive: at
the transition the broken vacuum already carries a nonzero field
value. -/
theorem critical_vev_pos (s : ThermalHiggs) : 0 < Real.sqrt (criticalDensity s) :=
  Real.sqrt_pos.2 (criticalDensity_pos s)

/-- The squared-mass scaling factor at the critical VEV is strictly
positive. -/
theorem critical_sector_factor_pos (s : ThermalHiggs) :
    0 < (Real.sqrt (criticalDensity s) / Real.sqrt 2) ^ 2 := by
  apply pow_pos
  exact div_pos (critical_vev_pos s) (Real.sqrt_pos.2 (by norm_num))

/-- BROADCAST_TRANSCENDENCE at criticality: the same critical VEV
factor rescales the squared-mass operators of all four fermion
sectors simultaneously. -/
theorem critical_sector_scaling (m : FourSectorYukawaData) (s : ThermalHiggs)
    (i j : Family) :
    massSquared (Mu m (Real.sqrt (criticalDensity s))) i j =
        (((Real.sqrt (criticalDensity s) / Real.sqrt 2) ^ 2 : ℝ) : ℂ) *
          Hu m i j ∧
    massSquared (Md m (Real.sqrt (criticalDensity s))) i j =
        (((Real.sqrt (criticalDensity s) / Real.sqrt 2) ^ 2 : ℝ) : ℂ) *
          Hd m i j ∧
    massSquared (Me m (Real.sqrt (criticalDensity s))) i j =
        (((Real.sqrt (criticalDensity s) / Real.sqrt 2) ^ 2 : ℝ) : ℂ) *
          He m i j ∧
    massSquared (Mnu m (Real.sqrt (criticalDensity s))) i j =
        (((Real.sqrt (criticalDensity s) / Real.sqrt 2) ^ 2 : ℝ) : ℂ) *
          Hnu m i j :=
  ⟨massSquared_mu m _ i j, massSquared_md m _ i j,
    massSquared_me m _ i j, massSquared_mnu m _ i j⟩

/-- BRIDGE_COMM (EP): the canonical commutator bridge between the
symmetric and broken sectors is nonzero, as witnessed by the muon
decay module Pauli pair. -/
theorem bridge_commutator_ne_zero :
    Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  Uroboraeus.Physics.MuonDecay.commutator_ne_zero

/-! ## The phase transition, assembled -/

/-- The full electroweak phase-transition package in one statement:
degeneracy and uniqueness at criticality, the positive moat barrier
between distinct vacua, the thermal `mu o delta = id` round trip,
the canonical bridge commutator, and the positive critical-VEV
sector broadcast. -/
theorem electroweak_phase_transition_summary (s : ThermalHiggs)
    (_m : FourSectorYukawaData) :
    spinodalTerm s (criticalTemperature s) = 0 ∧
    thermalPotential s (criticalTemperature s) (criticalDensity s) = 0 ∧
    0 < criticalTemperatureSq s ∧
    0 < criticalDensity s ∧
    mu2Eff s (criticalTemperature s) -
        s.c * criticalTemperatureSq s = s.mu ∧
    mu2Eff s (criticalTemperature s) =
      s.E ^ 2 * criticalTemperatureSq s / (4 * s.lam) ∧
    0 < thermalPotential s (criticalTemperature s) (barrierDensity s) ∧
    barrierDensity s ≠ criticalDensity s ∧
    0 < (Real.sqrt (criticalDensity s) / Real.sqrt 2) ^ 2 ∧
    (Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0) :=
  ⟨spinodalTerm_critical s,
   critical_degenerate s,
   criticalTemperatureSq_pos s,
   criticalDensity_pos s,
   critical_roundtrip s,
   critical_mu2Eff_at_critical s,
   barrier_value_pos s,
   (minima_distinct s).1,
   critical_sector_factor_pos s,
   bridge_commutator_ne_zero⟩

end Uroboraeus.Physics.ElectroweakPhaseTransition

#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.thermalPotential_zero_T
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.mu2Eff_mono_Tsq
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.denom_pos
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.criticalTemperatureSq_pos
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.spinodalTerm_critical
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.spinodalTerm_neg_of_sq_lt
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.spinodalTerm_pos_of_sq_gt
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.critical_mu2Eff_at_critical
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.critical_bracket_eq_square
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.thermalPotential_spinodal
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.critical_degenerate
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.critical_value_unique
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.critical_roundtrip
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.barrier_value_pos
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.exists_below_critical_broken_wins
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.symmetric_vacuum_restored
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.sphaleronSuppression_lt_one
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.critical_sector_scaling
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.ElectroweakPhaseTransition.electroweak_phase_transition_summary
