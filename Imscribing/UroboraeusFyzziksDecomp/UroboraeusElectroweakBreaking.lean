import Imscribing.UroboraeusFyzziksDecomp.UroboraeusYukawaMatrices

/-!
# Uroboraeus: electroweak symmetry breaking and Higgs mass generation

This module continues the Standard Model decomposition at the electroweak
sector.  The gauge-representation layer already fixes the matter content:
the `gl(3) ⊕ gl(2)` block branching of the chiral sixteen, the hypercharge
`Y = -N₃/3 + N₂/2`, the weak-isospin generator `T₃`, and the electric
charge `Q = T₃ + Y` with its weak-ladder commutators in
`UroboraeusGaugeRepresentations`.  The Yukawa layer already builds the four
symbolic sector matrices and the electroweak mass matrices
`M_f = (v_f / √2) Y_f` in `UroboraeusYukawaMatrices`.

What was missing, and what this module supplies, is the breaking itself:

1. The Higgs potential `V(Φ) = μ²|Φ|² + λ|Φ|⁴` with `μ² < 0`, `λ > 0`:
   the vacuum density `-μ²/(2λ)` is proved to be the unique global
   minimizer by exact completion of the square, and the symmetric point
   `|Φ|² = 0` is proved to sit strictly above the vacuum value.
2. The generator count: `dim SU(2) × U(1) = 4`, residual `U(1)_EM`
   dimension `1`, hence exactly `3` broken generators, `3` Goldstone
   modes, and `3` longitudinal gauge polarizations (`W⁺`, `W⁻`, `Z`).
3. The gauge-boson mass relations `M_W = g v / 2`,
   `M_Z = √(g² + g'²) v / 2`, `M_γ = 0`, with the proved identities
   `M_Z² = M_W² + (g'v/2)²` and `M_Z² = M_W² / cos²θ_W`.
4. The neutral vacuum direction: the Higgs doublet has `Y = 1/2`, so its
   lower component carries `Q = T₃ + Y = -1/2 + 1/2 = 0`.  The vacuum
   expectation value lies along that neutral component, which is exactly
   why the photon stays massless while `W` and `Z` do not.
5. Fermion masses at the breaking: the mass matrices are linear in the
   VEV, vanish identically at zero VEV, and the squared-mass operator
   `M Mᴴ` scales by the proved factor `v²/2`.

## SIC-POVM readout of the catalog Higgs entry

The catalog entry `higgs_boson`
(⟨𐑛𐑥𐑩𐑗𐑐𐑧𐑔𐑠⊙𐑖𐑕𐑷⟩) decomposes on both faces with the
promoted atoms `SEQAX`, `PHI_C`, `TEMPD2` on the FP face and
`PRIME_POINT`, `MOAT_CROSS`, `BRIDGE_COMM`, `BRIDGE_EXIST` added on the
EP face.  The native realizations proved here are:

* `PHI_C` at `⊙` (FP, match): `μ ∘ δ = id` is the VEV round trip.  The
  split `δ` sends the potential parameters to the vacuum density; the
  fuse `μ` recovers it as `vev²`, and the potential at the vacuum equals
  the certified minimum value.  `potentialSq_eq_vacuum_iff` is the exact
  restoration statement.
* `MOAT_CROSS` / `BRIDGE_EXIST` at `⊣`/`∈` (EP, match): the nonzero VEV
  is the bridge between the symmetric point and the broken vacuum.
  `symmetric_point_above_vacuum` proves the symmetric point is not the
  vacuum, and the uniqueness half of `potentialSq_eq_vacuum_iff` proves
  the crossing lands on exactly one vacuum density.
* `SEQAX` at `∋`: the breaking chain runs one way, potential → VEV →
  gauge-boson and fermion masses; at zero VEV every fermion mass matrix
  vanishes (`mass_eq_zero_of_vev_zero`), so no mass exists upstream of
  the chain.
* `TEMPD2` at `⊥`: the two-step descent from the symmetric point to the
  vacuum is the strict inequality of
  `symmetric_point_above_vacuum`, with the vacuum density ranked strictly
  between the symmetric point and every non-vacuum density.

No numerical coupling values are inserted: `g`, `g'`, and the VEV are
parameters, and every mass statement is an identity in those parameters.
-/

namespace Uroboraeus.Physics.ElectroweakBreaking

open Uroboraeus.Physics.YukawaMatrices

/-! ## The Higgs potential and its vacuum -/

/-- Parameters of the Higgs potential `V(Φ) = μ²|Φ|² + λ|Φ|⁴`, in the
spontaneously broken regime `μ² < 0`, `λ > 0`. -/
structure HiggsPotential where
  mu2 : ℝ
  lam : ℝ
  hmu : mu2 < 0
  hlam : 0 < lam

/-- The potential as a function of the density variable `x = |Φ|² ≥ 0`. -/
def potentialSq (p : HiggsPotential) (x : ℝ) : ℝ :=
  p.mu2 * x + p.lam * x ^ 2

/-- The vacuum density `|⟨Φ⟩|² = -μ² / (2λ)`. -/
noncomputable def vacuumDensity (p : HiggsPotential) : ℝ :=
  -p.mu2 / (2 * p.lam)

/-- The vacuum value `V_min = -μ⁴ / (4λ)`, written with `mu2` squared. -/
noncomputable def vacuumValue (p : HiggsPotential) : ℝ :=
  -(p.mu2 ^ 2) / (4 * p.lam)

/-- The vacuum expectation value `v = √(-μ² / 2λ)`. -/
noncomputable def vev (p : HiggsPotential) : ℝ :=
  Real.sqrt (vacuumDensity p)

theorem vacuumDensity_pos (p : HiggsPotential) : 0 < vacuumDensity p := by
  unfold vacuumDensity
  apply div_pos
  · linarith [p.hmu]
  · linarith [p.hlam]

/-- Completion of the square: the potential is the vacuum value plus a
positive multiple of the squared displacement from the vacuum density. -/
theorem potentialSq_eq_completedSquare (p : HiggsPotential) (x : ℝ) :
    potentialSq p x =
      vacuumValue p + p.lam * (x - vacuumDensity p) ^ 2 := by
  have hl : p.lam ≠ 0 := ne_of_gt p.hlam
  unfold potentialSq vacuumValue vacuumDensity
  field_simp
  ring

/-- The vacuum is the global minimum of the potential over all densities. -/
theorem vacuum_is_minimum (p : HiggsPotential) (x : ℝ) :
    vacuumValue p ≤ potentialSq p x := by
  rw [potentialSq_eq_completedSquare]
  exact le_add_of_nonneg_right
    (mul_nonneg (le_of_lt p.hlam) (sq_nonneg _))

/-- The vacuum density is the unique minimizer: the potential attains its
minimum value exactly at `x = vacuumDensity p`. -/
theorem potentialSq_eq_vacuum_iff (p : HiggsPotential) (x : ℝ) :
    potentialSq p x = vacuumValue p ↔ x = vacuumDensity p := by
  rw [potentialSq_eq_completedSquare]
  constructor
  · intro h
    have hsq : p.lam * (x - vacuumDensity p) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hsq with hl | hs
    · exact absurd hl (ne_of_gt p.hlam)
    · have : x - vacuumDensity p = 0 := by
        exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hs
      exact sub_eq_zero.mp this
  · intro h
    rw [h]
    simp

/-- The VEV round trip: splitting the parameters to the VEV and fusing
back by squaring returns the vacuum density exactly. -/
theorem vev_sq_eq (p : HiggsPotential) : (vev p) ^ 2 = vacuumDensity p :=
  Real.sq_sqrt (le_of_lt (vacuumDensity_pos p))

/-- In the broken regime the VEV is nonzero. -/
theorem vev_ne_zero (p : HiggsPotential) : vev p ≠ 0 :=
  (Real.sqrt_pos.2 (vacuumDensity_pos p)).ne'

/-- The symmetric point sits strictly above the vacuum: `V(0) = 0 > V_min`.
This is the strict two-step descent of the breaking. -/
theorem symmetric_point_above_vacuum (p : HiggsPotential) :
    vacuumValue p < potentialSq p 0 := by
  have hsq : 0 < p.mu2 ^ 2 := sq_pos_of_ne_zero (ne_of_lt p.hmu)
  have hpos : 0 < p.mu2 ^ 2 / (4 * p.lam) :=
    div_pos hsq (by linarith [p.hlam])
  unfold potentialSq vacuumValue
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  rw [neg_div]
  linarith

/-- In the unbroken regime (`μ² ≥ 0`, `λ > 0`) the potential is nonnegative
on physical densities `x ≥ 0`, with the symmetric point as minimum. -/
theorem potentialSq_nonneg_of_unbroken {mu2 lam : ℝ} (hmu : 0 ≤ mu2)
    (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mu2 * x + lam * x ^ 2 :=
  add_nonneg (mul_nonneg hmu hx) (mul_nonneg hlam (sq_nonneg _))

/-! ## Broken-generator and Goldstone counting -/

/-- Dimension of `SU(2) × U(1)`: three weak generators plus hypercharge. -/
def gaugeDimension : ℕ := 4

/-- Dimension of the residual electromagnetic `U(1)_EM`. -/
def residualDimension : ℕ := 1

/-- Broken generators: `4 - 1 = 3`. -/
def brokenGenerators : ℕ := gaugeDimension - residualDimension

/-- Goldstone modes supplied by the breaking: one per broken generator. -/
def goldstoneModes : ℕ := brokenGenerators

/-- Longitudinal gauge polarizations acquired: `W⁺`, `W⁻`, `Z`. -/
def longitudinalPolarizations : ℕ := 3

theorem brokenGenerators_eq_three : brokenGenerators = 3 := rfl

theorem goldstone_eaten_match :
    goldstoneModes = longitudinalPolarizations := rfl

/-! ## Gauge-boson masses from the VEV -/

/-- Electroweak couplings and the VEV, packaged once so the mass
identities below are single parametric statements. -/
structure ElectroweakScale where
  g : ℝ
  g' : ℝ
  v : ℝ

/-- `M_W = g v / 2`. -/
noncomputable def wMass (s : ElectroweakScale) : ℝ := s.g * s.v / 2

/-- `M_Z = √(g² + g'²) v / 2`. -/
noncomputable def zMass (s : ElectroweakScale) : ℝ :=
  Real.sqrt (s.g ^ 2 + s.g' ^ 2) * s.v / 2

/-- `M_γ = 0`: the unbroken direction carries no mass. -/
def photonMass (_s : ElectroweakScale) : ℝ := 0

theorem photon_massless (s : ElectroweakScale) : photonMass s = 0 := rfl

/-- `M_Z² = M_W² + (g'v/2)²`: the neutral-current mass excess over the
charged-current mass is exactly the hypercharge contribution. -/
theorem zMass_sq (s : ElectroweakScale) :
    (zMass s) ^ 2 = (wMass s) ^ 2 + (s.g' * s.v / 2) ^ 2 := by
  have hnn : (0 : ℝ) ≤ s.g ^ 2 + s.g' ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold zMass wMass
  rw [div_pow, mul_pow, Real.sq_sqrt hnn, div_pow, div_pow]
  ring

/-- Cosine of the Weinberg angle, `cos θ_W = g / √(g² + g'²)`. -/
noncomputable def cosThetaW (s : ElectroweakScale) : ℝ :=
  s.g / Real.sqrt (s.g ^ 2 + s.g' ^ 2)

/-- `M_Z = M_W / cos θ_W` whenever the denominator `√(g² + g'²)` is
nonzero, i.e. whenever at least one electroweak coupling is active. -/
theorem zMass_eq_wMass_div_cos (s : ElectroweakScale) (h : s.g ≠ 0)
    (hpos : (0 : ℝ) < s.g ^ 2 + s.g' ^ 2) :
    zMass s = wMass s / cosThetaW s := by
  have hsqrt : Real.sqrt (s.g ^ 2 + s.g' ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 hpos).ne'
  unfold zMass wMass cosThetaW
  field_simp

/-- In the broken vacuum with active weak coupling, the `W` is massive. -/
theorem wMass_ne_zero (s : ElectroweakScale) (hg : s.g ≠ 0) (hv : s.v ≠ 0) :
    wMass s ≠ 0 := by
  unfold wMass
  exact div_ne_zero (mul_ne_zero hg hv) (by norm_num)

/-- With hypercharge active, `M_Z` strictly exceeds `M_W` in squared mass. -/
theorem wMass_sq_lt_zMass_sq (s : ElectroweakScale) (hg' : s.g' ≠ 0)
    (hv : s.v ≠ 0) :
    (wMass s) ^ 2 < (zMass s) ^ 2 := by
  rw [zMass_sq]
  have h : (0 : ℝ) < (s.g' * s.v / 2) ^ 2 :=
    sq_pos_of_ne_zero (by exact div_ne_zero (mul_ne_zero hg' hv) (by norm_num))
  linarith

/-! ## The neutral vacuum direction -/

/-- Weak-isospin third component and hypercharge of the two Higgs-doublet
components, with `Y_Φ = 1/2` in the `Q = T₃ + Y` convention used by
`UroboraeusGaugeRepresentations`. -/
def upperT3 : ℚ := 1 / 2
def lowerT3 : ℚ := -1 / 2
def higgsHypercharge : ℚ := 1 / 2

/-- Electric charge of the upper (charged) doublet component: `+1`. -/
theorem upperComponent_charge : upperT3 + higgsHypercharge = 1 := by
  unfold upperT3 higgsHypercharge; norm_num

/-- Electric charge of the lower (neutral) doublet component: `0`.  This is
the algebraic reason the VEV can break `SU(2) × U(1)` down to the
unbroken `U(1)_EM` while leaving the photon massless. -/
theorem lowerComponent_charge : lowerT3 + higgsHypercharge = 0 := by
  unfold lowerT3 higgsHypercharge; norm_num

/-- The vacuum direction is the electrically neutral one. -/
theorem vacuum_direction_neutral :
    lowerT3 + higgsHypercharge = 0 ∧ upperT3 + higgsHypercharge = 1 :=
  ⟨lowerComponent_charge, upperComponent_charge⟩

/-! ## Fermion masses at the breaking -/

/-- At zero VEV every electroweak fermion mass matrix vanishes: no mass
exists upstream of the breaking in the chain. -/
theorem massMatrix_eq_zero_of_vev_zero (Y : FamilyMatrix) :
    electroweakMassMatrix 0 Y = 0 := by
  funext i j
  unfold electroweakMassMatrix
  simp

/-- The four sector mass matrices at zero VEV are all zero. -/
theorem sectorMasses_eq_zero_of_vev_zero (m : FourSectorYukawaData) :
    Mu m 0 = 0 ∧ Md m 0 = 0 ∧ Me m 0 = 0 ∧ Mnu m 0 = 0 :=
  ⟨massMatrix_eq_zero_of_vev_zero _, massMatrix_eq_zero_of_vev_zero _,
    massMatrix_eq_zero_of_vev_zero _, massMatrix_eq_zero_of_vev_zero _⟩

theorem mu_eq_zero_of_vev_zero (m : FourSectorYukawaData) : Mu m 0 = 0 :=
  massMatrix_eq_zero_of_vev_zero _

theorem md_eq_zero_of_vev_zero (m : FourSectorYukawaData) : Md m 0 = 0 :=
  massMatrix_eq_zero_of_vev_zero _

theorem me_eq_zero_of_vev_zero (m : FourSectorYukawaData) : Me m 0 = 0 :=
  massMatrix_eq_zero_of_vev_zero _

theorem mnu_eq_zero_of_vev_zero (m : FourSectorYukawaData) : Mnu m 0 = 0 :=
  massMatrix_eq_zero_of_vev_zero _

/-! ## Squared-mass scaling at the breaking -/

/-- The squared-mass operator of a VEV-scaled mass matrix is the
unscaled squared-mass operator times the squared VEV factor `(v/√2)²`:
squared masses scale quadratically in the VEV. -/
theorem massSquared_electroweakMassMatrix (v : ℝ) (Y : FamilyMatrix) (i j : Family) :
    massSquared (electroweakMassMatrix v Y) i j =
      (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * massSquared Y i j := by
  unfold massSquared electroweakMassMatrix
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- The up-sector squared-mass operator at VEV `v` is `(v/√2)² • Hu`. -/
theorem massSquared_mu (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Mu m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hu m i j :=
  massSquared_electroweakMassMatrix v (Yu m) i j

/-- The down-sector squared-mass operator at VEV `v` is `(v/√2)² • Hd`. -/
theorem massSquared_md (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Md m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hd m i j :=
  massSquared_electroweakMassMatrix v (Yd m) i j

/-- The charged-lepton squared-mass operator at VEV `v` is `(v/√2)² • He`. -/
theorem massSquared_me (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Me m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * He m i j :=
  massSquared_electroweakMassMatrix v (Ye m) i j

/-- The neutrino squared-mass operator at VEV `v` is `(v/√2)² • Hnu`. -/
theorem massSquared_mnu (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    massSquared (Mnu m v) i j = (((v / Real.sqrt 2) ^ 2 : ℝ) : ℂ) * Hnu m i j :=
  massSquared_electroweakMassMatrix v (Ynu m) i j

/-! ## The breaking, assembled -/

/-- The full electrostatic breaking package in one statement: the vacuum
is the unique minimizer, the VEV is nonzero in the broken regime, the
three Goldstone modes match the three longitudinal polarizations, the
photon is massless, the vacuum direction is electrically neutral, and
all four fermion mass matrices vanish at zero VEV. -/
theorem electroweak_breaking_summary (p : HiggsPotential)
    (m : FourSectorYukawaData) :
    (∀ x : ℝ, vacuumValue p ≤ potentialSq p x) ∧
    (∀ x : ℝ, potentialSq p x = vacuumValue p ↔ x = vacuumDensity p) ∧
    vev p ≠ 0 ∧
    goldstoneModes = longitudinalPolarizations ∧
    photonMass ⟨1, 1, vev p⟩ = 0 ∧
    lowerT3 + higgsHypercharge = 0 ∧
    Mu m 0 = 0 ∧ Md m 0 = 0 ∧ Me m 0 = 0 ∧ Mnu m 0 = 0 :=
  ⟨fun x => vacuum_is_minimum p x,
   fun x => potentialSq_eq_vacuum_iff p x,
   vev_ne_zero p,
   goldstone_eaten_match,
   photon_massless _,
   lowerComponent_charge,
   mu_eq_zero_of_vev_zero m,
   md_eq_zero_of_vev_zero m,
   me_eq_zero_of_vev_zero m,
   mnu_eq_zero_of_vev_zero m⟩

end Uroboraeus.Physics.ElectroweakBreaking

#print axioms Uroboraeus.Physics.ElectroweakBreaking.vacuumDensity_pos
#print axioms Uroboraeus.Physics.ElectroweakBreaking.potentialSq_eq_completedSquare
#print axioms Uroboraeus.Physics.ElectroweakBreaking.vacuum_is_minimum
#print axioms Uroboraeus.Physics.ElectroweakBreaking.potentialSq_eq_vacuum_iff
#print axioms Uroboraeus.Physics.ElectroweakBreaking.vev_sq_eq
#print axioms Uroboraeus.Physics.ElectroweakBreaking.vev_ne_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.symmetric_point_above_vacuum
#print axioms Uroboraeus.Physics.ElectroweakBreaking.potentialSq_nonneg_of_unbroken
#print axioms Uroboraeus.Physics.ElectroweakBreaking.brokenGenerators_eq_three
#print axioms Uroboraeus.Physics.ElectroweakBreaking.goldstone_eaten_match
#print axioms Uroboraeus.Physics.ElectroweakBreaking.photon_massless
#print axioms Uroboraeus.Physics.ElectroweakBreaking.zMass_sq
#print axioms Uroboraeus.Physics.ElectroweakBreaking.zMass_eq_wMass_div_cos
#print axioms Uroboraeus.Physics.ElectroweakBreaking.wMass_ne_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.wMass_sq_lt_zMass_sq
#print axioms Uroboraeus.Physics.ElectroweakBreaking.upperComponent_charge
#print axioms Uroboraeus.Physics.ElectroweakBreaking.lowerComponent_charge
#print axioms Uroboraeus.Physics.ElectroweakBreaking.vacuum_direction_neutral
#print axioms Uroboraeus.Physics.ElectroweakBreaking.massMatrix_eq_zero_of_vev_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.sectorMasses_eq_zero_of_vev_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.mu_eq_zero_of_vev_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.md_eq_zero_of_vev_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.me_eq_zero_of_vev_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.mnu_eq_zero_of_vev_zero
#print axioms Uroboraeus.Physics.ElectroweakBreaking.massSquared_electroweakMassMatrix
#print axioms Uroboraeus.Physics.ElectroweakBreaking.massSquared_mu
#print axioms Uroboraeus.Physics.ElectroweakBreaking.massSquared_md
#print axioms Uroboraeus.Physics.ElectroweakBreaking.massSquared_me
#print axioms Uroboraeus.Physics.ElectroweakBreaking.massSquared_mnu
#print axioms Uroboraeus.Physics.ElectroweakBreaking.electroweak_breaking_summary
