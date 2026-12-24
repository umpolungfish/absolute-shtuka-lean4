import Imscribing.UroboraeusFyzziksDecomp.UroboraeusYukawa

/-!
# Uroboraeus: explicit three-family Yukawa matrices

This module takes the Spin(10) family-index selection rules and turns them
into four concrete symbolic `3 × 3` Yukawa matrices.  The symmetric `10` and
`126` channels each carry six independent complex entries; the alternating
`120` channel carries three.  Sector-dependent coefficients represent the
channel-dependent Higgs projections / Clebsch factors that multiply these
family tensors in the up, down, charged-lepton, and neutrino sectors.

The module also constructs the exact `D₃`-invariant singlet/doublet core,
the cyclic but reflection-odd alternating direction, and its exceptional
branch-exchange law.  The six residual texture directions complete the
three-parameter cyclic texture to a unique nine-complex-parameter
parameterization of every `3 × 3` family matrix.

No numerical coupling constants or native-opcode transition entries are
invented.  The source explicitly leaves those to be computed from the
statewise IMASM transition action.  What is provided here is the actual
matrix-valued Yukawa construction in terms of those coefficients.
-/

namespace Uroboraeus.Physics.YukawaMatrices

open Uroboraeus.Physics.Yukawa

abbrev Family := Fin 3
abbrev FamilyMatrix := Uroboraeus.Physics.Yukawa.FamilyMatrix

/-! ## The three Spin(10) family tensors as explicit matrices -/

/-- The six independent entries of a symmetric three-family matrix. -/
structure SymmetricCoefficients where
  d0 : ℂ
  d1 : ℂ
  d2 : ℂ
  u01 : ℂ
  u02 : ℂ
  u12 : ℂ

/-- The three independent entries of an alternating three-family matrix. -/
structure AlternatingCoefficients where
  u01 : ℂ
  u02 : ℂ
  u12 : ℂ

/-- Explicit symmetric matrix in the ordered family basis `(0,1,2)`. -/
def symmetricMatrix (c : SymmetricCoefficients) : FamilyMatrix :=
  fun i j =>
    if i = 0 then
      if j = 0 then c.d0 else if j = 1 then c.u01 else c.u02
    else if i = 1 then
      if j = 0 then c.u01 else if j = 1 then c.d1 else c.u12
    else
      if j = 0 then c.u02 else if j = 1 then c.u12 else c.d2

/-- Explicit alternating matrix in the ordered family basis `(0,1,2)`. -/
def alternatingMatrix (c : AlternatingCoefficients) : FamilyMatrix :=
  fun i j =>
    if i = 0 then
      if j = 0 then 0 else if j = 1 then c.u01 else c.u02
    else if i = 1 then
      if j = 0 then -c.u01 else if j = 1 then 0 else c.u12
    else
      if j = 0 then -c.u02 else if j = 1 then -c.u12 else 0

/-- The explicit six-entry matrix satisfies the `10`/`126` symmetry rule. -/
theorem symmetricMatrix_isSymmetric (c : SymmetricCoefficients) :
    IsSymmetric (symmetricMatrix c) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [symmetricMatrix]

/-- The explicit three-entry matrix satisfies the `120` alternating rule. -/
theorem alternatingMatrix_isAlternating (c : AlternatingCoefficients) :
    IsAlternating (alternatingMatrix c) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [alternatingMatrix] <;> ring

/-- The complete family tensors for the three Spin(10) channels. -/
structure Spin10FamilyData where
  vector10 : SymmetricCoefficients
  threeForm120 : AlternatingCoefficients
  fiveForm126 : SymmetricCoefficients

/-- Turn the explicit coefficient data into the channel structure used by
`UroboraeusYukawa.lean`. -/
def Spin10FamilyData.toChannels (c : Spin10FamilyData) :
    ThreeFamilyYukawaChannels :=
  { vector10 := symmetricMatrix c.vector10
    threeForm120 := alternatingMatrix c.threeForm120
    fiveForm126 := symmetricMatrix c.fiveForm126
    vector10_symmetric := symmetricMatrix_isSymmetric c.vector10
    threeForm120_alternating := alternatingMatrix_isAlternating c.threeForm120
    fiveForm126_symmetric := symmetricMatrix_isSymmetric c.fiveForm126 }

/-! ## Four explicit sector matrices -/

/-- Effective sector coefficients for the `10`, `120`, and `126` Higgs
channels.  They absorb the corresponding sector projection and VEV factors;
the source does not assign their numerical values. -/
structure SectorWeights where
  ten : ℂ
  oneTwenty : ℂ
  oneTwentySix : ℂ

/-- The matrix assembled from the three Spin(10) family channels in one
fermion sector. -/
def sectorYukawa (c : Spin10FamilyData) (w : SectorWeights) : FamilyMatrix :=
  assembleFamilyYukawa c.toChannels w.ten w.oneTwenty w.oneTwentySix

/-- The four independent sets of sector projections. -/
structure FourSectorWeights where
  up : SectorWeights
  down : SectorWeights
  chargedLepton : SectorWeights
  neutrino : SectorWeights

/-- A complete symbolic four-sector Yukawa system.  The three family tensors
are shared across sectors; the sector weights encode their distinct Higgs
projections. -/
structure FourSectorYukawaData where
  channels : Spin10FamilyData
  weights : FourSectorWeights

/-- Up-quark Yukawa matrix. -/
def Yu (m : FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa m.channels m.weights.up

/-- Down-quark Yukawa matrix. -/
def Yd (m : FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa m.channels m.weights.down

/-- Charged-lepton Yukawa matrix. -/
def Ye (m : FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa m.channels m.weights.chargedLepton

/-- Neutrino Dirac Yukawa matrix. -/
def Ynu (m : FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa m.channels m.weights.neutrino

/-- Entrywise expansion of the up-quark matrix into its three family tensors. -/
theorem Yu_entry (m : FourSectorYukawaData) (i j : Family) :
    Yu m i j =
      m.weights.up.ten * symmetricMatrix m.channels.vector10 i j +
      m.weights.up.oneTwenty * alternatingMatrix m.channels.threeForm120 i j +
      m.weights.up.oneTwentySix * symmetricMatrix m.channels.fiveForm126 i j := by
  rfl

/-- Entrywise expansion of the down-quark matrix into its three family tensors. -/
theorem Yd_entry (m : FourSectorYukawaData) (i j : Family) :
    Yd m i j =
      m.weights.down.ten * symmetricMatrix m.channels.vector10 i j +
      m.weights.down.oneTwenty * alternatingMatrix m.channels.threeForm120 i j +
      m.weights.down.oneTwentySix * symmetricMatrix m.channels.fiveForm126 i j := by
  rfl

/-- Entrywise expansion of the charged-lepton matrix. -/
theorem Ye_entry (m : FourSectorYukawaData) (i j : Family) :
    Ye m i j =
      m.weights.chargedLepton.ten * symmetricMatrix m.channels.vector10 i j +
      m.weights.chargedLepton.oneTwenty * alternatingMatrix m.channels.threeForm120 i j +
      m.weights.chargedLepton.oneTwentySix * symmetricMatrix m.channels.fiveForm126 i j := by
  rfl

/-- Entrywise expansion of the neutrino Dirac matrix. -/
theorem Ynu_entry (m : FourSectorYukawaData) (i j : Family) :
    Ynu m i j =
      m.weights.neutrino.ten * symmetricMatrix m.channels.vector10 i j +
      m.weights.neutrino.oneTwenty * alternatingMatrix m.channels.threeForm120 i j +
      m.weights.neutrino.oneTwentySix * symmetricMatrix m.channels.fiveForm126 i j := by
  rfl

/-! ## Electroweak mass matrices and mass-squared operators -/

/-- Multiply a Yukawa matrix by the sector VEV divided by `√2`. -/
noncomputable def electroweakMassMatrix (v : ℝ) (Y : FamilyMatrix) : FamilyMatrix :=
  fun i j => ((v / Real.sqrt 2 : ℝ) : ℂ) * Y i j

/-- Up-quark Dirac mass matrix. -/
noncomputable def Mu (m : FourSectorYukawaData) (vUp : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vUp (Yu m)

/-- Down-quark Dirac mass matrix. -/
noncomputable def Md (m : FourSectorYukawaData) (vDown : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vDown (Yd m)

/-- Charged-lepton mass matrix. -/
noncomputable def Me (m : FourSectorYukawaData) (vChargedLepton : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vChargedLepton (Ye m)

/-- Neutrino Dirac mass matrix. -/
noncomputable def Mnu (m : FourSectorYukawaData) (vNeutrino : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vNeutrino (Ynu m)

/-- The entrywise left-handed squared-mass operator `Y Yᴴ`. -/
def massSquared (Y : FamilyMatrix) : FamilyMatrix :=
  fun i j =>
    Y i 0 * star (Y j 0) +
    Y i 1 * star (Y j 1) +
    Y i 2 * star (Y j 2)

/-- Every `Y Yᴴ` mass-squared operator is Hermitian. -/
theorem massSquared_hermitian (Y : FamilyMatrix) :
    ∀ i j, massSquared Y i j = star (massSquared Y j i) := by
  intro i j
  simp [massSquared, star_add, star_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Up-quark left-handed squared-mass operator. -/
def Hu (m : FourSectorYukawaData) : FamilyMatrix := massSquared (Yu m)

/-- Down-quark left-handed squared-mass operator. -/
def Hd (m : FourSectorYukawaData) : FamilyMatrix := massSquared (Yd m)

/-- Charged-lepton left-handed squared-mass operator. -/
def He (m : FourSectorYukawaData) : FamilyMatrix := massSquared (Ye m)

/-- Neutrino left-handed squared-mass operator. -/
def Hnu (m : FourSectorYukawaData) : FamilyMatrix := massSquared (Ynu m)

theorem Hu_hermitian (m : FourSectorYukawaData) :
    ∀ i j, Hu m i j = star (Hu m j i) := massSquared_hermitian (Yu m)

theorem Hd_hermitian (m : FourSectorYukawaData) :
    ∀ i j, Hd m i j = star (Hd m j i) := massSquared_hermitian (Yd m)

theorem He_hermitian (m : FourSectorYukawaData) :
    ∀ i j, He m i j = star (He m j i) := massSquared_hermitian (Ye m)

theorem Hnu_hermitian (m : FourSectorYukawaData) :
    ∀ i j, Hnu m i j = star (Hnu m j i) := massSquared_hermitian (Ynu m)

/-! ## The exact `D₃`-invariant singlet/doublet Yukawa texture -/

/-- Singlet projector `P₁ = J/3`. -/
noncomputable def singletProjector : FamilyMatrix := fun _ _ => (1 : ℂ) / 3

/-- Doublet projector `P₂ = I - J/3`. -/
noncomputable def doubletProjector : FamilyMatrix := fun i j =>
  if i = j then (2 : ℂ) / 3 else (-1 : ℂ) / 3

/-- The most general operator scalar on the `D₃` singlet and its irreducible
doublet: `Y = y₁ P₁ + y₂ P₂`. -/
noncomputable def d3InvariantCore (ySinglet yDoublet : ℂ) : FamilyMatrix :=
  fun i j => ySinglet * singletProjector i j +
    yDoublet * doubletProjector i j

theorem d3InvariantCore_diagonal (s d : ℂ) (i : Family) :
    d3InvariantCore s d i i = (s + 2 * d) / 3 := by
  simp [d3InvariantCore, singletProjector, doubletProjector]
  ring

theorem d3InvariantCore_offDiagonal (s d : ℂ) (i j : Family) (h : i ≠ j) :
    d3InvariantCore s d i j = (s - d) / 3 := by
  simp [d3InvariantCore, singletProjector, doubletProjector, h]
  ring

theorem d3InvariantCore_isSymmetric (s d : ℂ) :
    IsSymmetric (d3InvariantCore s d) := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · rw [d3InvariantCore_offDiagonal s d i j h,
      d3InvariantCore_offDiagonal s d j i (Ne.symm h)]

def rotateFamily (i : Family) : Family :=
  if i = 0 then 1 else if i = 1 then 2 else 0

def reflectFamily (i : Family) : Family :=
  if i = 0 then 0 else if i = 1 then 2 else 1

theorem rotateFamily_injective : Function.Injective rotateFamily := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [rotateFamily] at hij ⊢

theorem reflectFamily_injective : Function.Injective reflectFamily := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [reflectFamily] at hij ⊢

/-- Entrywise conjugation action of the cyclic generator on family matrices. -/
def cycleFixed (Y : FamilyMatrix) : Prop :=
  ∀ i j, Y (rotateFamily i) (rotateFamily j) = Y i j

/-- Entrywise conjugation action of the branch reflection. -/
def reflectionFixed (Y : FamilyMatrix) : Prop :=
  ∀ i j, Y (reflectFamily i) (reflectFamily j) = Y i j

/-- Fixed matrices for both generators form the `D₃` commutant. -/
def D3Invariant (Y : FamilyMatrix) : Prop :=
  cycleFixed Y ∧ reflectionFixed Y

theorem d3InvariantCore_cycleFixed (s d : ℂ) :
    cycleFixed (d3InvariantCore s d) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [cycleFixed, d3InvariantCore, singletProjector, doubletProjector]
  · have hrot : rotateFamily i ≠ rotateFamily j :=
      fun h => hij (rotateFamily_injective h)
    simp [cycleFixed, d3InvariantCore, singletProjector,
      doubletProjector, hij, hrot]

theorem d3InvariantCore_reflectionFixed (s d : ℂ) :
    reflectionFixed (d3InvariantCore s d) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [reflectionFixed, d3InvariantCore, singletProjector, doubletProjector]
  · have href : reflectFamily i ≠ reflectFamily j :=
      fun h => hij (reflectFamily_injective h)
    simp [reflectionFixed, d3InvariantCore, singletProjector,
      doubletProjector, hij, href]

theorem d3InvariantCore_isD3Invariant (s d : ℂ) :
    D3Invariant (d3InvariantCore s d) :=
  ⟨d3InvariantCore_cycleFixed s d, d3InvariantCore_reflectionFixed s d⟩

/-- The two generator invariances force every diagonal entry to agree and
every off-diagonal entry to agree. -/
theorem D3Invariant_entry_pattern (Y : FamilyMatrix)
    (hY : D3Invariant Y) (i j : Family) :
    Y i j = if i = j then Y 0 0 else Y 0 1 := by
  have h11 : Y 1 1 = Y 0 0 := by
    simpa [cycleFixed, rotateFamily] using hY.1 0 0
  have h22rot : Y 2 2 = Y 1 1 := by
    simpa [cycleFixed, rotateFamily] using hY.1 1 1
  have h22 : Y 2 2 = Y 0 0 := h22rot.trans h11
  have h12 : Y 1 2 = Y 0 1 := by
    simpa [cycleFixed, rotateFamily] using hY.1 0 1
  have h20rot : Y 2 0 = Y 1 2 := by
    simpa [cycleFixed, rotateFamily] using hY.1 1 2
  have h20 : Y 2 0 = Y 0 1 := h20rot.trans h12
  have h02 : Y 0 2 = Y 0 1 := by
    simpa [reflectionFixed, reflectFamily] using hY.2 0 1
  have h10rot : Y 1 0 = Y 0 2 := by
    simpa [cycleFixed, rotateFamily] using hY.1 0 2
  have h10 : Y 1 0 = Y 0 1 := h10rot.trans h02
  have h21rot : Y 0 2 = Y 2 1 := by
    simpa [cycleFixed, rotateFamily] using hY.1 2 1
  have h21 : Y 2 1 = Y 0 1 := h21rot.symm.trans h02
  fin_cases i <;> fin_cases j <;>
    simp [h11, h22, h12, h20, h02, h10, h21]

/-- Complete classification of the `D₃` commutant on the three-family
permutation representation: every invariant matrix is `y₁ P₁ + y₂ P₂`. -/
theorem D3Invariant_eq_d3InvariantCore (Y : FamilyMatrix)
    (hY : D3Invariant Y) :
    Y = d3InvariantCore (Y 0 0 + 2 * Y 0 1) (Y 0 0 - Y 0 1) := by
  ext i j
  rw [D3Invariant_entry_pattern Y hY i j]
  by_cases hij : i = j
  · subst j
    simp [d3InvariantCore, singletProjector, doubletProjector]
    ring
  · simp [d3InvariantCore, singletProjector, doubletProjector, hij]
    ring

/-- Explicit action of a family matrix on a three-component column. -/
def applyFamilyMatrix (A : FamilyMatrix) (x : Family → ℂ) (i : Family) : ℂ :=
  A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2

/-- Constant singlet vector. -/
def singletVector (z : ℂ) : Family → ℂ := fun _ => z

/-- First standard vector in the sum-zero doublet plane. -/
def doubletVector01 : Family → ℂ := fun i =>
  if i = 0 then 1 else if i = 1 then -1 else 0

/-- Second standard vector in the sum-zero doublet plane. -/
def doubletVector12 : Family → ℂ := fun i =>
  if i = 0 then 0 else if i = 1 then 1 else -1

theorem d3Core_singlet_eigenvalue (s d z : ℂ) (i : Family) :
    applyFamilyMatrix (d3InvariantCore s d) (singletVector z) i = s * z := by
  fin_cases i <;> simp [applyFamilyMatrix, d3InvariantCore,
    singletProjector, doubletProjector, singletVector] <;> ring

theorem d3Core_doubletVector01_eigenvalue (s d : ℂ) (i : Family) :
    applyFamilyMatrix (d3InvariantCore s d) doubletVector01 i =
      d * doubletVector01 i := by
  fin_cases i <;> simp [applyFamilyMatrix, d3InvariantCore,
    singletProjector, doubletProjector, doubletVector01] <;> ring

theorem d3Core_doubletVector12_eigenvalue (s d : ℂ) (i : Family) :
    applyFamilyMatrix (d3InvariantCore s d) doubletVector12 i =
      d * doubletVector12 i := by
  fin_cases i <;> simp [applyFamilyMatrix, d3InvariantCore,
    singletProjector, doubletProjector, doubletVector12] <;> ring

/-! ## The exceptional branch-exchange direction -/

/-- A cyclically invariant alternating direction in the standard
three-family realization, represented by `R - R²`. -/
def branchGenerator : FamilyMatrix := fun i j =>
  if i = 0 then
    if j = 0 then 0 else if j = 1 then -1 else 1
  else if i = 1 then
    if j = 0 then 1 else if j = 1 then 0 else -1
  else
    if j = 0 then -1 else if j = 1 then 1 else 0

theorem branchGenerator_isAlternating :
    IsAlternating branchGenerator := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [branchGenerator] <;> ring

theorem branchGenerator_cycleFixed : cycleFixed branchGenerator := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cycleFixed, rotateFamily, branchGenerator]

theorem branchGenerator_reflectionOdd (i j : Family) :
    branchGenerator (reflectFamily i) (reflectFamily j) =
      -branchGenerator i j := by
  fin_cases i <;> fin_cases j <;> simp [reflectFamily, branchGenerator] <;> ring

/-- Two applications of the exceptional branch generator satisfy
`(R - R²)² = J - 3I`, where `J` is the all-ones matrix. -/
theorem branchGenerator_square_action (x : Family → ℂ) (i : Family) :
    applyFamilyMatrix branchGenerator
      (fun j => applyFamilyMatrix branchGenerator x j) i =
      (x 0 + x 1 + x 2) - 3 * x i := by
  fin_cases i <;> simp [applyFamilyMatrix, branchGenerator] <;> ring

/-- On the two-dimensional sum-zero family plane, the square of the branch
operator is exactly `-3` times the identity. -/
theorem branchGenerator_square_on_doublet
    (x : Family → ℂ) (hsum : x 0 + x 1 + x 2 = 0) (i : Family) :
    applyFamilyMatrix branchGenerator
      (fun j => applyFamilyMatrix branchGenerator x j) i = -3 * x i := by
  rw [branchGenerator_square_action]
  rw [hsum]
  ring

/-- Hermitian branch-splitting perturbation `i γ (R - R²)`. -/
def hermitianBranchPerturbation (γ : ℝ) : FamilyMatrix :=
  fun i j => Complex.I * (γ : ℂ) * branchGenerator i j

/-- The square of the Hermitian branch perturbation on the sum-zero
 doublet plane is `-3 (i γ)²` times the identity.  Since `i² = -1`,
this is the positive scalar `3 γ²`, whose square roots give the two branch
shifts `± √3 γ` in the source's Hermitian cyclic spectrum. -/
theorem hermitianBranchPerturbation_square_on_doublet
    (γ : ℝ) (x : Family → ℂ)
    (hsum : x 0 + x 1 + x 2 = 0) (i : Family) :
    applyFamilyMatrix (hermitianBranchPerturbation γ)
      (fun j => applyFamilyMatrix (hermitianBranchPerturbation γ) x j) i =
      (-3 * (Complex.I * (γ : ℂ)) ^ 2) * x i := by
  calc
    applyFamilyMatrix (hermitianBranchPerturbation γ)
        (fun j => applyFamilyMatrix (hermitianBranchPerturbation γ) x j) i =
        (Complex.I * (γ : ℂ)) ^ 2 *
          applyFamilyMatrix branchGenerator
            (fun j => applyFamilyMatrix branchGenerator x j) i := by
          simp [applyFamilyMatrix, hermitianBranchPerturbation,
            mul_assoc, mul_left_comm, mul_comm]
          ring
    _ = (Complex.I * (γ : ℂ)) ^ 2 * (-3 * x i) := by
          rw [branchGenerator_square_on_doublet x hsum i]
    _ = (-3 * (Complex.I * (γ : ℂ)) ^ 2) * x i := by ring

/-- The general cyclic texture: a `D₃` singlet/doublet core plus the
orientation-sensitive `R - R²` direction. -/
noncomputable def cyclicYukawaTexture (s d κ : ℂ) : FamilyMatrix :=
  fun i j => d3InvariantCore s d i j + κ * branchGenerator i j

theorem cyclicYukawaTexture_cycleFixed (s d κ : ℂ) :
    cycleFixed (cyclicYukawaTexture s d κ) := by
  intro i j
  change d3InvariantCore s d (rotateFamily i) (rotateFamily j) +
      κ * branchGenerator (rotateFamily i) (rotateFamily j) =
    d3InvariantCore s d i j + κ * branchGenerator i j
  rw [d3InvariantCore_cycleFixed s d i j,
    branchGenerator_cycleFixed i j]

theorem cyclicYukawaTexture_reflection (s d κ : ℂ) (i j : Family) :
    cyclicYukawaTexture s d κ (reflectFamily i) (reflectFamily j) =
      cyclicYukawaTexture s d (-κ) i j := by
  change d3InvariantCore s d (reflectFamily i) (reflectFamily j) +
      κ * branchGenerator (reflectFamily i) (reflectFamily j) =
    d3InvariantCore s d i j + (-κ) * branchGenerator i j
  rw [d3InvariantCore_reflectionFixed s d i j,
    branchGenerator_reflectionOdd i j]
  ring

theorem cyclicYukawaTexture_isD3Invariant_iff (s d κ : ℂ) :
    D3Invariant (cyclicYukawaTexture s d κ) ↔ κ = 0 := by
  constructor
  · intro h
    have h01 := h.2 0 1
    simp [reflectionFixed, cyclicYukawaTexture, d3InvariantCore,
      singletProjector, doubletProjector, reflectFamily, branchGenerator] at h01
    have h2 : (2 : ℂ) * κ = 0 := by linear_combination h01
    have hk : κ = 0 := by
      have h3 : κ = (2 : ℂ)⁻¹ * ((2 : ℂ) * κ) := by ring
      rw [h3, h2, mul_zero]
    rw [hk]
  · intro hκ
    subst κ
    exact ⟨cyclicYukawaTexture_cycleFixed s d 0,
      by
        intro i j
        change d3InvariantCore s d (reflectFamily i) (reflectFamily j) +
            0 * branchGenerator (reflectFamily i) (reflectFamily j) =
          d3InvariantCore s d i j + 0 * branchGenerator i j
        rw [d3InvariantCore_reflectionFixed s d i j]
        simp⟩

/-- The three-parameter cyclic matrix in the explicit circulant form
`a I + b R + c R²`. -/
def circulantYukawaMatrix (a b c : ℂ) : FamilyMatrix := fun i j =>
  if i = 0 then
    if j = 0 then a else if j = 1 then c else b
  else if i = 1 then
    if j = 0 then b else if j = 1 then a else c
  else
    if j = 0 then c else if j = 1 then b else a

theorem cyclicYukawaTexture_circulant (s d κ : ℂ) :
    cyclicYukawaTexture s d κ =
      circulantYukawaMatrix ((s + 2 * d) / 3)
        ((s - d) / 3 + κ) ((s - d) / 3 - κ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicYukawaTexture, circulantYukawaMatrix,
      d3InvariantCore, singletProjector, doubletProjector,
      branchGenerator] <;> ring

/-- Symmetric `10` or `126` channel coefficients in the exact
`D₃`-invariant singlet/doublet limit. -/
noncomputable def d3SymmetricCoefficients (s d : ℂ) : SymmetricCoefficients :=
  { d0 := (s + 2 * d) / 3
    d1 := (s + 2 * d) / 3
    d2 := (s + 2 * d) / 3
    u01 := (s - d) / 3
    u02 := (s - d) / 3
    u12 := (s - d) / 3 }

theorem symmetricMatrix_d3Coefficients (s d : ℂ) :
    symmetricMatrix (d3SymmetricCoefficients s d) =
      d3InvariantCore s d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricMatrix, d3SymmetricCoefficients,
      d3InvariantCore, singletProjector, doubletProjector] <;> ring

/-- The `120` alternating channel in the cyclic branch-odd direction.  Its
coefficient changes sign under the exceptional reflection. -/
def branchAlternatingCoefficients (κ : ℂ) : AlternatingCoefficients :=
  { u01 := -κ, u02 := κ, u12 := -κ }

theorem alternatingMatrix_branchCoefficients (κ : ℂ) :
    ∀ i j, alternatingMatrix (branchAlternatingCoefficients κ) i j =
      κ * branchGenerator i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [alternatingMatrix, branchAlternatingCoefficients,
      branchGenerator] <;> ring

/-- The five scalar parameters describing the two symmetric channel cores
and the oriented `120` channel in the cyclic family limit. -/
structure D3Spin10FamilyParameters where
  tenSinglet : ℂ
  tenDoublet : ℂ
  branch120 : ℂ
  oneTwentySixSinglet : ℂ
  oneTwentySixDoublet : ℂ

/-- Spin(10) family-channel data in the `D₃`-symmetric `10`/`126` core and
cyclic branch-odd `120` direction. -/
noncomputable def d3Spin10FamilyData (p : D3Spin10FamilyParameters) : Spin10FamilyData :=
  { vector10 := d3SymmetricCoefficients p.tenSinglet p.tenDoublet
    threeForm120 := branchAlternatingCoefficients p.branch120
    fiveForm126 := d3SymmetricCoefficients
      p.oneTwentySixSinglet p.oneTwentySixDoublet }

/-- Effective singlet eigenvalue in one fermion sector. -/
def sectorSingletWeight (p : D3Spin10FamilyParameters)
    (w : SectorWeights) : ℂ :=
  w.ten * p.tenSinglet + w.oneTwentySix * p.oneTwentySixSinglet

/-- Effective doublet eigenvalue in one fermion sector. -/
def sectorDoubletWeight (p : D3Spin10FamilyParameters)
    (w : SectorWeights) : ℂ :=
  w.ten * p.tenDoublet + w.oneTwentySix * p.oneTwentySixDoublet

/-- Effective branch-odd coefficient in one fermion sector. -/
def sectorBranchWeight (p : D3Spin10FamilyParameters)
    (w : SectorWeights) : ℂ :=
  w.oneTwenty * p.branch120

/-- In the cyclic family limit, each sector is exactly a three-parameter
circulant Yukawa matrix. -/
theorem d3SectorYukawa_eq_cyclicTexture
    (p : D3Spin10FamilyParameters) (w : SectorWeights) :
    sectorYukawa (d3Spin10FamilyData p) w =
      cyclicYukawaTexture (sectorSingletWeight p w)
        (sectorDoubletWeight p w) (sectorBranchWeight p w) := by
  ext i j
  simp [sectorYukawa, d3Spin10FamilyData, Spin10FamilyData.toChannels,
    sectorSingletWeight, sectorDoubletWeight, sectorBranchWeight,
    assembleFamilyYukawa, symmetricMatrix_d3Coefficients,
    alternatingMatrix_branchCoefficients, cyclicYukawaTexture,
    d3InvariantCore]
  ring

/-- Exact matrix-entry form of the sector Yukawa texture.  The row convention
matches `Y = a I + b R + c R²` in the source. -/
theorem d3SectorYukawa_eq_circulant
    (p : D3Spin10FamilyParameters) (w : SectorWeights) :
    sectorYukawa (d3Spin10FamilyData p) w =
      circulantYukawaMatrix
        ((sectorSingletWeight p w + 2 * sectorDoubletWeight p w) / 3)
        ((sectorSingletWeight p w - sectorDoubletWeight p w) / 3 +
          sectorBranchWeight p w)
        ((sectorSingletWeight p w - sectorDoubletWeight p w) / 3 -
          sectorBranchWeight p w) := by
  rw [d3SectorYukawa_eq_cyclicTexture, cyclicYukawaTexture_circulant]

/-- A four-sector model in which each Spin(10) family channel is restricted
to the `D₃` singlet/doublet core and the cyclic branch-odd `120` direction. -/
structure D3FourSectorYukawaData where
  family : D3Spin10FamilyParameters
  weights : FourSectorWeights

noncomputable def YuD3 (m : D3FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa (d3Spin10FamilyData m.family) m.weights.up

noncomputable def YdD3 (m : D3FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa (d3Spin10FamilyData m.family) m.weights.down

noncomputable def YeD3 (m : D3FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa (d3Spin10FamilyData m.family) m.weights.chargedLepton

noncomputable def YnuD3 (m : D3FourSectorYukawaData) : FamilyMatrix :=
  sectorYukawa (d3Spin10FamilyData m.family) m.weights.neutrino

theorem YuD3_eq_circulant (m : D3FourSectorYukawaData) :
    YuD3 m = circulantYukawaMatrix
      ((sectorSingletWeight m.family m.weights.up +
        2 * sectorDoubletWeight m.family m.weights.up) / 3)
      ((sectorSingletWeight m.family m.weights.up -
        sectorDoubletWeight m.family m.weights.up) / 3 +
        sectorBranchWeight m.family m.weights.up)
      ((sectorSingletWeight m.family m.weights.up -
        sectorDoubletWeight m.family m.weights.up) / 3 -
        sectorBranchWeight m.family m.weights.up) :=
  d3SectorYukawa_eq_circulant m.family m.weights.up

theorem YdD3_eq_circulant (m : D3FourSectorYukawaData) :
    YdD3 m = circulantYukawaMatrix
      ((sectorSingletWeight m.family m.weights.down +
        2 * sectorDoubletWeight m.family m.weights.down) / 3)
      ((sectorSingletWeight m.family m.weights.down -
        sectorDoubletWeight m.family m.weights.down) / 3 +
        sectorBranchWeight m.family m.weights.down)
      ((sectorSingletWeight m.family m.weights.down -
        sectorDoubletWeight m.family m.weights.down) / 3 -
        sectorBranchWeight m.family m.weights.down) :=
  d3SectorYukawa_eq_circulant m.family m.weights.down

theorem YeD3_eq_circulant (m : D3FourSectorYukawaData) :
    YeD3 m = circulantYukawaMatrix
      ((sectorSingletWeight m.family m.weights.chargedLepton +
        2 * sectorDoubletWeight m.family m.weights.chargedLepton) / 3)
      ((sectorSingletWeight m.family m.weights.chargedLepton -
        sectorDoubletWeight m.family m.weights.chargedLepton) / 3 +
        sectorBranchWeight m.family m.weights.chargedLepton)
      ((sectorSingletWeight m.family m.weights.chargedLepton -
        sectorDoubletWeight m.family m.weights.chargedLepton) / 3 -
        sectorBranchWeight m.family m.weights.chargedLepton) :=
  d3SectorYukawa_eq_circulant m.family m.weights.chargedLepton

theorem YnuD3_eq_circulant (m : D3FourSectorYukawaData) :
    YnuD3 m = circulantYukawaMatrix
      ((sectorSingletWeight m.family m.weights.neutrino +
        2 * sectorDoubletWeight m.family m.weights.neutrino) / 3)
      ((sectorSingletWeight m.family m.weights.neutrino -
        sectorDoubletWeight m.family m.weights.neutrino) / 3 +
        sectorBranchWeight m.family m.weights.neutrino)
      ((sectorSingletWeight m.family m.weights.neutrino -
        sectorDoubletWeight m.family m.weights.neutrino) / 3 -
        sectorBranchWeight m.family m.weights.neutrino) :=
  d3SectorYukawa_eq_circulant m.family m.weights.neutrino

/-- VEV-scaled up-quark mass matrix in the `D₃`-restricted texture. -/
noncomputable def MuD3 (m : D3FourSectorYukawaData) (vUp : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vUp (YuD3 m)

/-- VEV-scaled down-quark mass matrix in the `D₃`-restricted texture. -/
noncomputable def MdD3 (m : D3FourSectorYukawaData) (vDown : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vDown (YdD3 m)

/-- VEV-scaled charged-lepton mass matrix in the `D₃`-restricted texture. -/
noncomputable def MeD3 (m : D3FourSectorYukawaData) (vChargedLepton : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vChargedLepton (YeD3 m)

/-- VEV-scaled neutrino Dirac mass matrix in the `D₃`-restricted texture. -/
noncomputable def MnuD3 (m : D3FourSectorYukawaData) (vNeutrino : ℝ) : FamilyMatrix :=
  electroweakMassMatrix vNeutrino (YnuD3 m)

/-- D₃-restricted up-quark mass-squared operator. -/
noncomputable def HuD3 (m : D3FourSectorYukawaData) : FamilyMatrix := massSquared (YuD3 m)

/-- D₃-restricted down-quark mass-squared operator. -/
noncomputable def HdD3 (m : D3FourSectorYukawaData) : FamilyMatrix := massSquared (YdD3 m)

/-- D₃-restricted charged-lepton mass-squared operator. -/
noncomputable def HeD3 (m : D3FourSectorYukawaData) : FamilyMatrix := massSquared (YeD3 m)

/-- D₃-restricted neutrino Dirac mass-squared operator. -/
noncomputable def HnuD3 (m : D3FourSectorYukawaData) : FamilyMatrix := massSquared (YnuD3 m)

theorem HuD3_hermitian (m : D3FourSectorYukawaData) :
    ∀ i j, HuD3 m i j = star (HuD3 m j i) :=
  massSquared_hermitian (YuD3 m)

theorem HdD3_hermitian (m : D3FourSectorYukawaData) :
    ∀ i j, HdD3 m i j = star (HdD3 m j i) :=
  massSquared_hermitian (YdD3 m)

theorem HeD3_hermitian (m : D3FourSectorYukawaData) :
    ∀ i j, HeD3 m i j = star (HeD3 m j i) :=
  massSquared_hermitian (YeD3 m)

theorem HnuD3_hermitian (m : D3FourSectorYukawaData) :
    ∀ i j, HnuD3 m i j = star (HnuD3 m j i) :=
  massSquared_hermitian (YnuD3 m)


/-! ## A full nine-coordinate family texture -/

/-- A matrix unit in family space. -/
def matrixUnit (r c : Family) : FamilyMatrix :=
  fun i j => if i = r ∧ j = c then 1 else 0

/-- Difference of the first two diagonal units. -/
def diagonalBreak01 : FamilyMatrix := matrixUnit 0 0 - matrixUnit 1 1

/-- Difference of the second and third diagonal units. -/
def diagonalBreak12 : FamilyMatrix := matrixUnit 1 1 - matrixUnit 2 2

/-- First zero-sum correction on the cyclic off-diagonal orbit `(01,12,20)`. -/
def cycleBreakA01 : FamilyMatrix := matrixUnit 0 1 - matrixUnit 1 2

/-- Second zero-sum correction on the cyclic off-diagonal orbit `(01,12,20)`. -/
def cycleBreakA12 : FamilyMatrix := matrixUnit 1 2 - matrixUnit 2 0

/-- First zero-sum correction on the opposite orbit `(02,10,21)`. -/
def cycleBreakB02 : FamilyMatrix := matrixUnit 0 2 - matrixUnit 1 0

/-- Second zero-sum correction on the opposite orbit `(02,10,21)`. -/
def cycleBreakB10 : FamilyMatrix := matrixUnit 1 0 - matrixUnit 2 1

/-- Nine independent complex coordinates: two `D₃`-invariant eigenvalues,
one branch-odd cyclic coordinate, and six directions transverse to the
cyclic subalgebra. -/
structure FamilyTextureParameters where
  singlet : ℂ
  doublet : ℂ
  branch : ℂ
  diagonal01 : ℂ
  diagonal12 : ℂ
  cycleA01 : ℂ
  cycleA12 : ℂ
  cycleB02 : ℂ
  cycleB10 : ℂ

/-- Assemble all nine texture directions into one family matrix. -/
noncomputable def familyTextureMatrix (p : FamilyTextureParameters) : FamilyMatrix :=
  fun i j =>
    d3InvariantCore p.singlet p.doublet i j +
    p.branch * branchGenerator i j +
    p.diagonal01 * diagonalBreak01 i j +
    p.diagonal12 * diagonalBreak12 i j +
    p.cycleA01 * cycleBreakA01 i j +
    p.cycleA12 * cycleBreakA12 i j +
    p.cycleB02 * cycleBreakB02 i j +
    p.cycleB10 * cycleBreakB10 i j

/-- Every arbitrary complex `3 × 3` family matrix has explicit coordinates
in the nine-direction Uroboraeus texture basis. -/
noncomputable def coordinatesOfFamilyMatrix (Y : FamilyMatrix) : FamilyTextureParameters :=
  let diagMean := (Y 0 0 + Y 1 1 + Y 2 2) / 3
  let cycleAMean := (Y 0 1 + Y 1 2 + Y 2 0) / 3
  let cycleBMean := (Y 0 2 + Y 1 0 + Y 2 1) / 3
  let offMean := (cycleAMean + cycleBMean) / 2
  let branchMean := (cycleBMean - cycleAMean) / 2
  { singlet := diagMean + 2 * offMean
    doublet := diagMean - offMean
    branch := branchMean
    diagonal01 := Y 0 0 - diagMean
    diagonal12 := diagMean - Y 2 2
    cycleA01 := Y 0 1 - cycleAMean
    cycleA12 := cycleAMean - Y 2 0
    cycleB02 := Y 0 2 - cycleBMean
    cycleB10 := cycleBMean - Y 2 1 }

theorem coordinatesOfFamilyMatrix_reconstructs (Y : FamilyMatrix) :
    familyTextureMatrix (coordinatesOfFamilyMatrix Y) = Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [familyTextureMatrix, coordinatesOfFamilyMatrix,
      d3InvariantCore, singletProjector, doubletProjector,
      branchGenerator, diagonalBreak01, diagonalBreak12,
      cycleBreakA01, cycleBreakA12, cycleBreakB02, cycleBreakB10,
      matrixUnit] <;> field_simp <;> ring

/-- Extracting coordinates from a texture matrix returns its original nine
parameters.  This is the left-inverse identity complementary to the matrix
reconstruction theorem. -/
theorem coordinatesOfFamilyMatrix_texture (p : FamilyTextureParameters) :
    coordinatesOfFamilyMatrix (familyTextureMatrix p) = p := by
  cases p
  simp [coordinatesOfFamilyMatrix, familyTextureMatrix,
    d3InvariantCore, singletProjector, doubletProjector,
    branchGenerator, diagonalBreak01, diagonalBreak12,
    cycleBreakA01, cycleBreakA12, cycleBreakB02, cycleBreakB10,
    matrixUnit] <;> field_simp <;> ring <;> simp

/-- The nine explicit texture directions are linearly independent: the
parameter-to-matrix map is injective. -/
theorem familyTextureMatrix_injective :
    Function.Injective familyTextureMatrix := by
  intro p q h
  calc
    p = coordinatesOfFamilyMatrix (familyTextureMatrix p) :=
      (coordinatesOfFamilyMatrix_texture p).symm
    _ = coordinatesOfFamilyMatrix (familyTextureMatrix q) :=
      congrArg coordinatesOfFamilyMatrix h
    _ = q := coordinatesOfFamilyMatrix_texture q

/-! ## The source's Hermitian cyclic mass operator -/

/-- Hermitian cyclic family operator from the Uroboraeus derivation:
`H = α I + β(R + R²) + i γ(R - R²)`. -/
noncomputable def hermitianCyclicFamilyOperator (α β γ : ℝ) : FamilyMatrix :=
  cyclicYukawaTexture ((α + 2 * β : ℝ) : ℂ)
    ((α - β : ℝ) : ℂ) (Complex.I * (γ : ℂ))

def HermitianEntries (A : FamilyMatrix) : Prop :=
  ∀ i j, A i j = star (A j i)

theorem hermitianCyclicFamilyOperator_isHermitian (α β γ : ℝ) :
    HermitianEntries (hermitianCyclicFamilyOperator α β γ) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianCyclicFamilyOperator, cyclicYukawaTexture,
      d3InvariantCore, singletProjector, doubletProjector,
      branchGenerator] <;> ring

/-- The singlet eigenvalue of the Hermitian cyclic family operator. -/
theorem hermitianCyclic_singlet_eigenvalue (α β γ : ℝ) (i : Family) :
    applyFamilyMatrix (hermitianCyclicFamilyOperator α β γ)
      (singletVector 1) i = ((α + 2 * β : ℝ) : ℂ) := by
  fin_cases i <;> simp [applyFamilyMatrix, hermitianCyclicFamilyOperator,
    cyclicYukawaTexture, d3InvariantCore, singletProjector,
    doubletProjector, branchGenerator, singletVector] <;> ring

/-! ## Electroweak mass-matrix equations -/

/-- The four mass matrices are exactly their sector VEV divided by `√2`
times the corresponding Yukawa matrix. -/
theorem Mu_entry (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    Mu m v i j = ((v / Real.sqrt 2 : ℝ) : ℂ) * Yu m i j := rfl

theorem Md_entry (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    Md m v i j = ((v / Real.sqrt 2 : ℝ) : ℂ) * Yd m i j := rfl

theorem Me_entry (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    Me m v i j = ((v / Real.sqrt 2 : ℝ) : ℂ) * Ye m i j := rfl

theorem Mnu_entry (m : FourSectorYukawaData) (v : ℝ) (i j : Family) :
    Mnu m v i j = ((v / Real.sqrt 2 : ℝ) : ℂ) * Ynu m i j := rfl


/-! ## The four Yukawa matrices as fully expanded nine-entry matrices -/

/-- All nine entries of one sector's Yukawa matrix, with upper- and
lower-triangular off-diagonal entries kept distinct. -/
structure ExplicitSectorMatrixEntries where
  y00 : ℂ
  y01 : ℂ
  y02 : ℂ
  y10 : ℂ
  y11 : ℂ
  y12 : ℂ
  y20 : ℂ
  y21 : ℂ
  y22 : ℂ
/-- The literal matrix assembled from its nine entries. -/
def matrixFromExplicitSectorEntries (e : ExplicitSectorMatrixEntries) :
    FamilyMatrix := fun i j =>
  if i = 0 then
    if j = 0 then e.y00 else if j = 1 then e.y01 else e.y02
  else if i = 1 then
    if j = 0 then e.y10 else if j = 1 then e.y11 else e.y12
  else
    if j = 0 then e.y20 else if j = 1 then e.y21 else e.y22

/-- Effective entries calculated directly from the six symmetric channel
coefficients, three alternating channel coefficients, and the three sector
weights.  This record is the explicit Yukawa matrix data, not a free matrix. -/
def explicitSectorMatrixEntries (c : Spin10FamilyData) (w : SectorWeights) :
    ExplicitSectorMatrixEntries :=
  { y00 := w.ten * c.vector10.d0 + w.oneTwentySix * c.fiveForm126.d0
    y11 := w.ten * c.vector10.d1 + w.oneTwentySix * c.fiveForm126.d1
    y22 := w.ten * c.vector10.d2 + w.oneTwentySix * c.fiveForm126.d2
    y01 := w.ten * c.vector10.u01 + w.oneTwenty * c.threeForm120.u01 +
      w.oneTwentySix * c.fiveForm126.u01
    y10 := w.ten * c.vector10.u01 - w.oneTwenty * c.threeForm120.u01 +
      w.oneTwentySix * c.fiveForm126.u01
    y02 := w.ten * c.vector10.u02 + w.oneTwenty * c.threeForm120.u02 +
      w.oneTwentySix * c.fiveForm126.u02
    y20 := w.ten * c.vector10.u02 - w.oneTwenty * c.threeForm120.u02 +
      w.oneTwentySix * c.fiveForm126.u02
    y12 := w.ten * c.vector10.u12 + w.oneTwenty * c.threeForm120.u12 +
      w.oneTwentySix * c.fiveForm126.u12
    y21 := w.ten * c.vector10.u12 - w.oneTwenty * c.threeForm120.u12 +
      w.oneTwentySix * c.fiveForm126.u12 }

/-- The weighted Spin(10) channel sum is exactly the nine-entry matrix
whose entries are displayed in `explicitSectorMatrixEntries`. -/
theorem sectorYukawa_eq_explicitMatrix (c : Spin10FamilyData)
    (w : SectorWeights) :
    sectorYukawa c w =
      matrixFromExplicitSectorEntries (explicitSectorMatrixEntries c w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sectorYukawa, Spin10FamilyData.toChannels,
      assembleFamilyYukawa, symmetricMatrix, alternatingMatrix,
      matrixFromExplicitSectorEntries, explicitSectorMatrixEntries] <;> ring

/-- Symmetric part of a sector matrix: exactly the weighted `10` and `126`
contributions, entry by entry. -/
theorem sectorYukawa_symmetricPart (c : Spin10FamilyData)
    (w : SectorWeights) (i j : Family) :
    symmetricPart (sectorYukawa c w) i j =
      w.ten * symmetricMatrix c.vector10 i j +
      w.oneTwentySix * symmetricMatrix c.fiveForm126 i j := by
  simpa [sectorYukawa] using
    (assembleFamilyYukawa_symmetricPart c.toChannels
      w.ten w.oneTwenty w.oneTwentySix i j)

/-- Alternating part of a sector matrix: exactly the weighted `120`
contribution, entry by entry. -/
theorem sectorYukawa_alternatingPart (c : Spin10FamilyData)
    (w : SectorWeights) (i j : Family) :
    alternatingPart (sectorYukawa c w) i j =
      w.oneTwenty * alternatingMatrix c.threeForm120 i j := by
  simpa [sectorYukawa] using
    (assembleFamilyYukawa_alternatingPart c.toChannels
      w.ten w.oneTwenty w.oneTwentySix i j)

/-- Up-quark Yukawa matrix in fully expanded nine-entry form. -/
theorem Yu_eq_explicitMatrix (m : FourSectorYukawaData) :
    Yu m = matrixFromExplicitSectorEntries
      (explicitSectorMatrixEntries m.channels m.weights.up) :=
  sectorYukawa_eq_explicitMatrix m.channels m.weights.up

/-- Down-quark Yukawa matrix in fully expanded nine-entry form. -/
theorem Yd_eq_explicitMatrix (m : FourSectorYukawaData) :
    Yd m = matrixFromExplicitSectorEntries
      (explicitSectorMatrixEntries m.channels m.weights.down) :=
  sectorYukawa_eq_explicitMatrix m.channels m.weights.down

/-- Charged-lepton Yukawa matrix in fully expanded nine-entry form. -/
theorem Ye_eq_explicitMatrix (m : FourSectorYukawaData) :
    Ye m = matrixFromExplicitSectorEntries
      (explicitSectorMatrixEntries m.channels m.weights.chargedLepton) :=
  sectorYukawa_eq_explicitMatrix m.channels m.weights.chargedLepton

/-- Neutrino Dirac Yukawa matrix in fully expanded nine-entry form. -/
theorem Ynu_eq_explicitMatrix (m : FourSectorYukawaData) :
    Ynu m = matrixFromExplicitSectorEntries
      (explicitSectorMatrixEntries m.channels m.weights.neutrino) :=
  sectorYukawa_eq_explicitMatrix m.channels m.weights.neutrino

/-- All four sectors are assembled from the same three family tensors;
only their sector weights differ. -/
theorem fourSectorYukawa_entries (m : FourSectorYukawaData) :
    (Yu m, Yd m, Ye m, Ynu m) =
      (sectorYukawa m.channels m.weights.up,
       sectorYukawa m.channels m.weights.down,
       sectorYukawa m.channels m.weights.chargedLepton,
       sectorYukawa m.channels m.weights.neutrino) := rfl

/-- A sector mass matrix is the same explicit nine-entry Yukawa matrix scaled
by its electroweak VEV factor. -/
theorem sectorMassMatrix_explicit (v : ℝ) (c : Spin10FamilyData)
    (w : SectorWeights) :
    electroweakMassMatrix v (sectorYukawa c w) =
      fun i j => ((v / Real.sqrt 2 : ℝ) : ℂ) *
        matrixFromExplicitSectorEntries (explicitSectorMatrixEntries c w) i j := by
  funext i
  funext j
  rw [sectorYukawa_eq_explicitMatrix]
  rfl

/-- In the exact reflection-symmetric limit the `120` projection vanishes,
so every sector's Yukawa matrix is symmetric. -/
theorem sectorYukawa_symmetric_of_120_weight_zero
    (c : Spin10FamilyData) (w : SectorWeights)
    (hw : w.oneTwenty = 0) :
    IsSymmetric (sectorYukawa c w) := by
  simpa [sectorYukawa] using
    (assembleFamilyYukawa_symmetric_of_v120_zero c.toChannels
      w.ten w.oneTwenty w.oneTwentySix hw)

/-- If the native `120` family tensor is nonzero, symmetry of a sector
Yukawa matrix is equivalent to vanishing of its `120` weight. -/
theorem sectorYukawa_symmetric_iff_120_weight_zero
    (c : Spin10FamilyData) (w : SectorWeights)
    (h120 : ∃ i j, alternatingMatrix c.threeForm120 i j ≠ 0) :
    IsSymmetric (sectorYukawa c w) ↔ w.oneTwenty = 0 := by
  have h120' : ∃ i j, c.toChannels.threeForm120 i j ≠ 0 := by
    simpa [Spin10FamilyData.toChannels] using h120
  simpa [sectorYukawa] using
    (assembleFamilyYukawa_symmetric_iff_v120_zero c.toChannels
      w.ten w.oneTwenty w.oneTwentySix h120')

end Uroboraeus.Physics.YukawaMatrices

#print axioms Uroboraeus.Physics.YukawaMatrices.symmetricMatrix_isSymmetric
#print axioms Uroboraeus.Physics.YukawaMatrices.alternatingMatrix_isAlternating
#print axioms Uroboraeus.Physics.YukawaMatrices.Yu_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.Yd_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.Ye_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.Ynu_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.massSquared_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.Hu_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.Hd_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.He_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.Hnu_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.d3InvariantCore_diagonal
#print axioms Uroboraeus.Physics.YukawaMatrices.d3InvariantCore_offDiagonal
#print axioms Uroboraeus.Physics.YukawaMatrices.d3InvariantCore_isSymmetric
#print axioms Uroboraeus.Physics.YukawaMatrices.rotateFamily_injective
#print axioms Uroboraeus.Physics.YukawaMatrices.reflectFamily_injective
#print axioms Uroboraeus.Physics.YukawaMatrices.d3InvariantCore_cycleFixed
#print axioms Uroboraeus.Physics.YukawaMatrices.d3InvariantCore_reflectionFixed
#print axioms Uroboraeus.Physics.YukawaMatrices.d3InvariantCore_isD3Invariant
#print axioms Uroboraeus.Physics.YukawaMatrices.D3Invariant_entry_pattern
#print axioms Uroboraeus.Physics.YukawaMatrices.D3Invariant_eq_d3InvariantCore
#print axioms Uroboraeus.Physics.YukawaMatrices.d3Core_singlet_eigenvalue
#print axioms Uroboraeus.Physics.YukawaMatrices.d3Core_doubletVector01_eigenvalue
#print axioms Uroboraeus.Physics.YukawaMatrices.d3Core_doubletVector12_eigenvalue
#print axioms Uroboraeus.Physics.YukawaMatrices.branchGenerator_isAlternating
#print axioms Uroboraeus.Physics.YukawaMatrices.branchGenerator_cycleFixed
#print axioms Uroboraeus.Physics.YukawaMatrices.branchGenerator_reflectionOdd
#print axioms Uroboraeus.Physics.YukawaMatrices.branchGenerator_square_action
#print axioms Uroboraeus.Physics.YukawaMatrices.branchGenerator_square_on_doublet
#print axioms Uroboraeus.Physics.YukawaMatrices.hermitianBranchPerturbation_square_on_doublet
#print axioms Uroboraeus.Physics.YukawaMatrices.cyclicYukawaTexture_cycleFixed
#print axioms Uroboraeus.Physics.YukawaMatrices.cyclicYukawaTexture_reflection
#print axioms Uroboraeus.Physics.YukawaMatrices.cyclicYukawaTexture_isD3Invariant_iff
#print axioms Uroboraeus.Physics.YukawaMatrices.cyclicYukawaTexture_circulant
#print axioms Uroboraeus.Physics.YukawaMatrices.symmetricMatrix_d3Coefficients
#print axioms Uroboraeus.Physics.YukawaMatrices.alternatingMatrix_branchCoefficients
#print axioms Uroboraeus.Physics.YukawaMatrices.d3SectorYukawa_eq_cyclicTexture
#print axioms Uroboraeus.Physics.YukawaMatrices.d3SectorYukawa_eq_circulant
#print axioms Uroboraeus.Physics.YukawaMatrices.YuD3_eq_circulant
#print axioms Uroboraeus.Physics.YukawaMatrices.YdD3_eq_circulant
#print axioms Uroboraeus.Physics.YukawaMatrices.YeD3_eq_circulant
#print axioms Uroboraeus.Physics.YukawaMatrices.YnuD3_eq_circulant
#print axioms Uroboraeus.Physics.YukawaMatrices.HuD3_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.HdD3_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.HeD3_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.HnuD3_hermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.coordinatesOfFamilyMatrix_reconstructs
#print axioms Uroboraeus.Physics.YukawaMatrices.coordinatesOfFamilyMatrix_texture
#print axioms Uroboraeus.Physics.YukawaMatrices.familyTextureMatrix_injective
#print axioms Uroboraeus.Physics.YukawaMatrices.hermitianCyclicFamilyOperator_isHermitian
#print axioms Uroboraeus.Physics.YukawaMatrices.hermitianCyclic_singlet_eigenvalue
#print axioms Uroboraeus.Physics.YukawaMatrices.Mu_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.Md_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.Me_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.Mnu_entry
#print axioms Uroboraeus.Physics.YukawaMatrices.sectorYukawa_eq_explicitMatrix
#print axioms Uroboraeus.Physics.YukawaMatrices.sectorYukawa_symmetricPart
#print axioms Uroboraeus.Physics.YukawaMatrices.sectorYukawa_alternatingPart
#print axioms Uroboraeus.Physics.YukawaMatrices.Yu_eq_explicitMatrix
#print axioms Uroboraeus.Physics.YukawaMatrices.Yd_eq_explicitMatrix
#print axioms Uroboraeus.Physics.YukawaMatrices.Ye_eq_explicitMatrix
#print axioms Uroboraeus.Physics.YukawaMatrices.Ynu_eq_explicitMatrix
#print axioms Uroboraeus.Physics.YukawaMatrices.fourSectorYukawa_entries
#print axioms Uroboraeus.Physics.YukawaMatrices.sectorMassMatrix_explicit
#print axioms Uroboraeus.Physics.YukawaMatrices.sectorYukawa_symmetric_of_120_weight_zero
#print axioms Uroboraeus.Physics.YukawaMatrices.sectorYukawa_symmetric_iff_120_weight_zero