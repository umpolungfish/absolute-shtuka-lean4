import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectroweakPhaseTransition

/-!
# Uroboraeus: top quark decay

This module continues the Standard Model decomposition at the
third-generation quark.  The catalog entry `top_quark` describes the
heaviest Standard Model particle, charge `+2/3`, which decays
` t -> b + W+ ` before it can hadronize, because its weak width
exceeds the QCD hadronization scale.  The native content proved here:

1. Two-body kinematics: with `mt > mW + mb` the Kaellen function
   `lambda(mt^2, mW^2, mb^2)` factorizes into four positive factors
   and the rest-frame momentum
   `p* = sqrt(lambda)/(2*mt)` is strictly positive.
2. The width `Gamma(t -> bW) = G_F * mt^3/(8*pi*sqrt2) * |Vtb|^2 *
   (1-r)^2 (1+2r)` with `r = (mW/mt)^2` (bottom mass neglected in the
   phase factor), positive whenever `mW < mt`, cubic in `mt`.
3. The CKM row composition: partial widths proportional to
   `|Vtd|^2, |Vts|^2, |Vtb|^2` sum to the base width under row
   unitarity, and `|Vtb|` dominance makes the `bW` channel exceed
   half of the total.
4. Pre-hadronization decay: if the width exceeds the hadronization
   scale `Lambda`, the lifetime `1/Gamma` is strictly below the
   hadronization time `1/Lambda` (the moat is crossed before any
   toponium forms).
5. Charge stitching in rationals: `2/3 = -1/3 + 1` for
   `t -> b + W+`, and `W+ -> l+ + anti-nu` continues the stitch.

## SIC-POVM readout (catalog `top_quark`)

Tuple: ⟨𐑼𐑡𐑑𐑿𐑐𐑧𐑲𐑝⊙𐑖𐑳𐑴⟩, tier O₂†/O₂† at both faces,
distances FP 1.5424 / EP 1.0271 (live `clink_decompose` readout).

* `PHI_C` at ⊙-⊙ (both faces): `mu o delta = id` is the width round
  trip.  `delta` splits the width to its cubic coefficient
  `Gamma/mt^3`; `mu` fuses by `mt^3` and returns `Gamma` exactly
  (`width_roundtrip`), and the mass splits to `sqrt(mt^2)` and fuses
  back (`mass_roundtrip`).
* `TEMPD2` at ⊥-𐑖 (both faces): the two-step rank descent of the
  decay chain `mt > mW + mb > mW > 0` (`decay_chain`): the parent
  top, the two-body system, and the single `W` are three distinct
  ranks with strict descent at each step.
* `BRIDGE_COMP` at ≻-𐑑 (EP): bridge composition.  The weak vertex
  composes with the charge assignment through the CKM row:
  `total_width_of_unitarity` composes the three partial widths into
  the single base width.
* `BRIDGE_COMM` at ⋈-𐑐 (EP): the canonical commutator bridge of the
  electroweak phase transition module (`bridge_commutator_ne_zero`).
* `STITCH_3` at ∋-𐑝 (EP): the three-unit stitch
  `t -> b + W+ -> b + l+ + anti-nu`: charge adds across both seams
  (`top_charge_stitch`, `w_charge_stitch`) and the width factors
  multiply across the seams (`stitched_width`).
* `MOAT_BRIDGE_TYPE` at ⊞-𐑳 (EP): the hadronization moat and the
  decay bridge are disjoint regimes in one parameter space: when
  `Gamma > Lambda` the decay crosses before hadronization
  (`lifetime_lt_hadronization`); the symmetric point of the earlier
  phase-transition module is the other side of the same moat type.
-/

namespace Uroboraeus.Physics.TopDecay

open Uroboraeus.Physics.ElectroweakBreaking

/-! ## Masses, charges, and the open decay channel -/

/-- Physical top mass in GeV, as a positive real constant. -/
noncomputable def topMass : ℝ := 172.5

theorem topMass_pos : 0 < topMass := by
  unfold topMass
  norm_num

/-- Top electric charge `+2/3`. -/
def topCharge : ℚ := 2 / 3

/-- Bottom electric charge `-1/3`. -/
def bottomCharge : ℚ := -1 / 3

/-- Charged `W` electric charge `+1`. -/
def wCharge : ℚ := 1

/-- Charge conservation at the `t -> b + W+` vertex. -/
theorem top_charge_conserved : topCharge = bottomCharge + wCharge := by
  unfold topCharge bottomCharge wCharge
  norm_num

/-- Charge conservation at the leptonic `W+` vertex
(`W+ -> l+ + anti-nu_l`, charges `1` and `0`). -/
theorem w_charge_stitch : wCharge = (1 : ℚ) + 0 := by
  unfold wCharge
  norm_num

/-- The full three-body charge stitch:
`Q_t = Q_b + Q_{l+} + Q_{anti-nu}`. -/
theorem top_charge_stitch : topCharge = bottomCharge + 1 + 0 := by
  unfold topCharge bottomCharge
  norm_num

/-- Parameters of the two-body decay `t -> b + W+` in the open
channel regime `mW + mb < mt`. -/
structure TopDecayParams where
  mt : ℝ
  mW : ℝ
  mb : ℝ
  hmt : 0 < mt
  hmW : 0 < mW
  hmb : 0 < mb
  hopen : mW + mb < mt

/-- TEMPD2: the two-step mass-rank descent of the decay chain.
The parent top outranks the two-body system, which outranks the
single `W`, which is positive. -/
theorem decay_chain (s : TopDecayParams) :
    s.mW < s.mW + s.mb ∧ s.mW + s.mb < s.mt ∧ 0 < s.mW ∧ s.mb < s.mt := by
  refine ⟨by linarith [s.hmb], s.hopen, s.hmW, ?_⟩
  linarith [s.hopen, s.hmW]

/-! ## Kaellen kinematics -/

/-- The Kaellen function `lambda(a, b, c) = a^2+b^2+c^2-2ab-2ac-2bc`
at the squared masses. -/
def kallen (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c

/-- PHI_C factorization: at squared masses the Kaellen function is
the product of the four threshold factors. -/
theorem kallen_factor (s : TopDecayParams) :
    kallen (s.mt ^ 2) (s.mW ^ 2) (s.mb ^ 2) =
      (s.mt - s.mW - s.mb) * (s.mt + s.mW + s.mb) *
        (s.mt - s.mW + s.mb) * (s.mt + s.mW - s.mb) := by
  unfold kallen
  ring

/-- In the open channel every threshold factor is positive, hence
the Kaellen function is positive. -/
theorem kallen_pos (s : TopDecayParams) :
    0 < kallen (s.mt ^ 2) (s.mW ^ 2) (s.mb ^ 2) := by
  rw [kallen_factor]
  apply mul_pos
  · apply mul_pos
    · apply mul_pos
      · linarith [s.hopen]
      · linarith [s.hmt, s.hmW, s.hmb]
    · linarith [s.hopen, s.hmb]
  · linarith [s.hopen, s.hmW]

/-- The rest-frame two-body momentum
`p* = sqrt(lambda)/(2*mt)` is strictly positive in the open channel. -/
noncomputable def twoBodyMomentum (s : TopDecayParams) : ℝ :=
  Real.sqrt (kallen (s.mt ^ 2) (s.mW ^ 2) (s.mb ^ 2)) / (2 * s.mt)

theorem twoBodyMomentum_pos (s : TopDecayParams) : 0 < twoBodyMomentum s := by
  unfold twoBodyMomentum
  exact div_pos (Real.sqrt_pos.2 (kallen_pos s)) (mul_pos (by norm_num) s.hmt)

/-! ## The width -/

/-- Fermi constant scale (GeV^{-2}) as a positive parameter value. -/
noncomputable def fermiConstant : ℝ := 1.1663787e-5

theorem fermiConstant_pos : 0 < fermiConstant := by
  unfold fermiConstant
  norm_num

/-- Squared-mass ratio `r = (mW/mt)^2`. -/
noncomputable def massRatioSq (s : TopDecayParams) : ℝ := (s.mW / s.mt) ^ 2

/-- The phase-space polarization factor `(1-r)^2 (1+2r)`. -/
noncomputable def phaseFactor (s : TopDecayParams) : ℝ :=
  (1 - massRatioSq s) ^ 2 * (1 + 2 * massRatioSq s)

/-- The `t -> b W+` partial width,
`Gamma = G_F * mt^3/(8 pi sqrt2) * |Vtb|^2 * (1-r)^2 (1+2r)` for a
real nonnegative CKM element `vtb`. -/
noncomputable def topWidth (s : TopDecayParams) (vtb : ℝ) : ℝ :=
  fermiConstant * s.mt ^ 3 / (8 * Real.pi * Real.sqrt 2) * vtb ^ 2 * phaseFactor s

/-- The width is positive in the open channel with a nonzero CKM
element: the prefactor is positive and the phase factor is positive
because `r < 1` (from `mW < mt`). -/
theorem massRatioSq_nonneg (s : TopDecayParams) : 0 ≤ massRatioSq s := by
  unfold massRatioSq
  positivity

theorem massRatioSq_lt_one (s : TopDecayParams) : massRatioSq s < 1 := by
  unfold massRatioSq
  rw [div_pow, div_lt_one (pow_pos s.hmt 2)]
  have hmWmt : s.mW < s.mt := by linarith [s.hopen, s.hmb]
  exact pow_lt_pow_left₀ hmWmt (le_of_lt s.hmW) (by norm_num)

theorem phaseFactor_pos (s : TopDecayParams) : 0 < phaseFactor s := by
  have hr := massRatioSq_lt_one s
  have hr0 := massRatioSq_nonneg s
  unfold phaseFactor
  exact mul_pos (pow_pos (by linarith : (0:ℝ) < 1 - massRatioSq s) 2)
    (by linarith)

/-- The width is positive in the open channel with a nonzero CKM
element: the prefactor is positive and the phase factor is positive
because `r < 1` (from `mW < mt`). -/
theorem topWidth_pos (s : TopDecayParams) {vtb : ℝ} (h : vtb ≠ 0) :
    0 < topWidth s vtb := by
  unfold topWidth
  apply mul_pos _ (phaseFactor_pos s)
  apply mul_pos
  · apply div_pos
    · exact mul_pos fermiConstant_pos (pow_pos s.hmt 3)
    · positivity
  · exact sq_pos_of_ne_zero h

/-- The base width `Gamma_0 = G_F * mt^3/(8*pi*sqrt2) * (1-r)^2(1+2r)`,
the width at unit CKM element. -/
noncomputable def baseWidth (s : TopDecayParams) : ℝ :=
  fermiConstant * s.mt ^ 3 / (8 * Real.pi * Real.sqrt 2) * phaseFactor s

theorem baseWidth_pos (s : TopDecayParams) : 0 < baseWidth s := by
  unfold baseWidth
  apply mul_pos _ (phaseFactor_pos s)
  apply div_pos
  · exact mul_pos fermiConstant_pos (pow_pos s.hmt 3)
  · positivity

/-- The partial width is the base width times the squared CKM element. -/
theorem topWidth_eq_base_mul (s : TopDecayParams) (vtb : ℝ) :
    topWidth s vtb = baseWidth s * vtb ^ 2 := by
  unfold topWidth baseWidth
  ring

/-- The cubic coefficient of the width,
`Gamma_0/mt^3 = G_F/(8*pi*sqrt2) * |Vtb|^2 * (1-r)^2 (1+2r)`. -/
noncomputable def widthCoefficient (s : TopDecayParams) (vtb : ℝ) : ℝ :=
  fermiConstant / (8 * Real.pi * Real.sqrt 2) * vtb ^ 2 * phaseFactor s

theorem width_eq_coefficient_mul_cube (s : TopDecayParams) (vtb : ℝ) :
    topWidth s vtb = widthCoefficient s vtb * s.mt ^ 3 := by
  unfold topWidth widthCoefficient
  ring

/-- PHI_C: splitting the width by `mt^3` and fusing back by `mt^3`
returns the width exactly (`mu o delta = id` for the `m^3` law). -/
theorem width_roundtrip (s : TopDecayParams) (vtb : ℝ) :
    topWidth s vtb / s.mt ^ 3 = widthCoefficient s vtb := by
  rw [div_eq_iff (pow_ne_zero 3 (ne_of_gt s.hmt)),
    width_eq_coefficient_mul_cube]

/-- PHI_C for the mass itself: splitting `mt` to `sqrt(mt^2)` and
fusing back returns `mt`. -/
theorem mass_roundtrip (s : TopDecayParams) : Real.sqrt (s.mt ^ 2) = s.mt :=
  Real.sqrt_sq (le_of_lt s.hmt)

/-! ## CKM composition (BRIDGE_COMP) and `b` dominance -/

/-- The third CKM row entries `Vtd, Vts, Vtb` as real parameters. -/
structure CKMTopRow where
  vtd : ℝ
  vts : ℝ
  vtb : ℝ

/-- The partial width for a CKM element `v` is
`Gamma_0 * |v|^2`. -/
noncomputable def partialWidth (s : TopDecayParams) (v : ℝ) : ℝ :=
  baseWidth s * v ^ 2

/-- The total top width summed over the three down-type channels. -/
noncomputable def totalWidth (s : TopDecayParams) (row : CKMTopRow) : ℝ :=
  partialWidth s row.vtd + partialWidth s row.vts + partialWidth s row.vtb

/-- BRIDGE_COMP: row unitarity composes the three partial widths
into the single base width. -/
theorem total_width_of_unitarity (s : TopDecayParams) (row : CKMTopRow)
    (h : row.vtd ^ 2 + row.vts ^ 2 + row.vtb ^ 2 = 1) :
    partialWidth s row.vtd + partialWidth s row.vts + partialWidth s row.vtb =
      baseWidth s := by
  unfold partialWidth
  have key : baseWidth s * row.vtd ^ 2 + baseWidth s * row.vts ^ 2 +
        baseWidth s * row.vtb ^ 2 =
      baseWidth s * (row.vtd ^ 2 + row.vts ^ 2 + row.vtb ^ 2) := by ring
  rw [key, h]
  ring

theorem totalWidth_eq_base (s : TopDecayParams) (row : CKMTopRow)
    (h : row.vtd ^ 2 + row.vts ^ 2 + row.vtb ^ 2 = 1) :
    totalWidth s row = baseWidth s := by
  unfold totalWidth
  exact total_width_of_unitarity s row h

/-- The `bW` partial width is the top width. -/
theorem partialWidth_b_eq_topWidth (s : TopDecayParams) (row : CKMTopRow) :
    partialWidth s row.vtb = topWidth s row.vtb := by
  unfold partialWidth
  exact (topWidth_eq_base_mul s row.vtb).symm

/-- `|Vtb|` dominance: when `|Vtb|^2 > 1/2`, the `bW` channel carries
more than half of the total width. -/
theorem b_dominates (s : TopDecayParams) (row : CKMTopRow)
    (h : row.vtd ^ 2 + row.vts ^ 2 + row.vtb ^ 2 = 1)
    (hdom : (1:ℝ) / 2 < row.vtb ^ 2) :
    totalWidth s row / 2 < partialWidth s row.vtb := by
  rw [totalWidth_eq_base s row h]
  unfold partialWidth
  have hmul := mul_lt_mul_of_pos_left hdom (baseWidth_pos s)
  linarith [hmul]

/-! ## Pre-hadronization decay (MOAT_BRIDGE_TYPE) -/

/-- The top lifetime `tau = 1/Gamma`. -/
noncomputable def topLifetime (s : TopDecayParams) (vtb : ℝ) : ℝ :=
  (topWidth s vtb)⁻¹

theorem topLifetime_pos (s : TopDecayParams) {vtb : ℝ} (h : vtb ≠ 0) :
    0 < topLifetime s vtb := by
  unfold topLifetime
  exact inv_pos.mpr (topWidth_pos s h)

/-- When the width exceeds the hadronization scale `Lambda`, the
lifetime is strictly below the hadronization time `1/Lambda`: the
top decays through the weak bridge before the QCD moat closes. -/
theorem lifetime_lt_hadronization (s : TopDecayParams) (vtb : ℝ) {Lam : ℝ}
    (hLam : 0 < Lam) (h : Lam < topWidth s vtb) :
    topLifetime s vtb < Lam⁻¹ := by
  have h1 := one_div_lt_one_div_of_lt hLam h
  simpa [topLifetime, one_div] using h1

/-! ## Three-unit stitching (STITCH_3) -/

/-- The stitched three-body width: the leptonic `W` branching
fraction `1/9` multiplies the two-body width across the second seam
of the stitch `t -> b + W+ -> b + l+ + anti-nu`. -/
theorem stitched_width (s : TopDecayParams) (vtb : ℝ) :
    topWidth s vtb * ((1:ℝ) / 9) = baseWidth s * vtb ^ 2 * ((1:ℝ) / 9) := by
  rw [topWidth_eq_base_mul]

/-- BRIDGE_COMM (EP): the canonical commutator bridge, reused from
the electroweak phase transition module. -/
theorem bridge_commutator_ne_zero :
    Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  Uroboraeus.Physics.ElectroweakPhaseTransition.bridge_commutator_ne_zero

/-! ## Top decay, assembled -/

/-- The full top-decay package in one statement: the TEMPD2 mass-rank
descent, open-channel Kaellen positivity and momentum, positive
width, unitarity composition and `b` dominance, pre-hadronization
lifetime, the PHI_C round trips, the charge stitch, and the bridge
commutator. -/
theorem top_decay_summary (s : TopDecayParams) (row : CKMTopRow)
    (hunit : row.vtd ^ 2 + row.vts ^ 2 + row.vtb ^ 2 = 1)
    (hdom : (1:ℝ) / 2 < row.vtb ^ 2) (hvtb : row.vtb ≠ 0)
    {Lam : ℝ} (hLam : 0 < Lam) (hGam : Lam < topWidth s row.vtb) :
    (s.mW < s.mW + s.mb ∧ s.mW + s.mb < s.mt ∧ 0 < s.mW ∧ s.mb < s.mt) ∧
    0 < kallen (s.mt ^ 2) (s.mW ^ 2) (s.mb ^ 2) ∧
    0 < twoBodyMomentum s ∧
    0 < topWidth s row.vtb ∧
    totalWidth s row = baseWidth s ∧
    totalWidth s row / 2 < partialWidth s row.vtb ∧
    topLifetime s row.vtb < Lam⁻¹ ∧
    topWidth s row.vtb / s.mt ^ 3 = widthCoefficient s row.vtb ∧
    Real.sqrt (s.mt ^ 2) = s.mt ∧
    topCharge = bottomCharge + 1 + 0 ∧
    (Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0) :=
  ⟨decay_chain s,
   kallen_pos s,
   twoBodyMomentum_pos s,
   topWidth_pos s hvtb,
   totalWidth_eq_base s row hunit,
   b_dominates s row hunit hdom,
   lifetime_lt_hadronization s row.vtb hLam hGam,
   width_roundtrip s row.vtb,
   mass_roundtrip s,
   top_charge_stitch,
   bridge_commutator_ne_zero⟩

end Uroboraeus.Physics.TopDecay

#print axioms Uroboraeus.Physics.TopDecay.topMass_pos
#print axioms Uroboraeus.Physics.TopDecay.top_charge_conserved
#print axioms Uroboraeus.Physics.TopDecay.top_charge_stitch
#print axioms Uroboraeus.Physics.TopDecay.decay_chain
#print axioms Uroboraeus.Physics.TopDecay.kallen_factor
#print axioms Uroboraeus.Physics.TopDecay.kallen_pos
#print axioms Uroboraeus.Physics.TopDecay.twoBodyMomentum_pos
#print axioms Uroboraeus.Physics.TopDecay.topWidth_pos
#print axioms Uroboraeus.Physics.TopDecay.baseWidth_pos
#print axioms Uroboraeus.Physics.TopDecay.topWidth_eq_base_mul
#print axioms Uroboraeus.Physics.TopDecay.width_roundtrip
#print axioms Uroboraeus.Physics.TopDecay.mass_roundtrip
#print axioms Uroboraeus.Physics.TopDecay.total_width_of_unitarity
#print axioms Uroboraeus.Physics.TopDecay.totalWidth_eq_base
#print axioms Uroboraeus.Physics.TopDecay.b_dominates
#print axioms Uroboraeus.Physics.TopDecay.topLifetime_pos
#print axioms Uroboraeus.Physics.TopDecay.lifetime_lt_hadronization
#print axioms Uroboraeus.Physics.TopDecay.stitched_width
#print axioms Uroboraeus.Physics.TopDecay.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.TopDecay.top_decay_summary
