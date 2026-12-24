import Mathlib
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMassCommutant

/-!
# Uroboraeus: native Yukawa matrices and mass-squared commutants

This module specializes the general mass-commutant results to the exact
three-family Yukawa texture obtained from the native-carrier compression:

  Y = [[-2 g126, 0,          g10/2],
       [0,        -2 g126,   g10/2-g120],
       [g10/2,    g10/2+g120, -2 g126]].

It retains the `10`/`126` symmetric part and the `120` alternating part as
separate matrices.  It also packages all four sectors and their Hermitian
mass-squared matrices `Y * Yᴴ`.  A unitary change to the eigenbasis of one
sector then turns commutation of two mass-squared operators into precisely
the mass-block preservation criterion from `UroboraeusMassCommutant`.
-/

namespace Uroboraeus
namespace Physics
namespace NativeMassMixing

open Matrix

abbrev FamilyIndex := Fin 3
abbrev FamilyMatrix := Matrix FamilyIndex FamilyIndex ℂ

/-- The symmetric `10 ⊕ 126` part of the native-carrier Yukawa texture. -/
noncomputable def nativeSymmetricChannel (g10 g126 : ℂ) : FamilyMatrix := fun i j =>
  if i = j then -2 * g126
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
       then g10 / 2
       else 0

/-- The alternating `120` part of the native-carrier Yukawa texture. -/
def nativeAlternatingChannel (g120 : ℂ) : FamilyMatrix := fun i j =>
  if i = 1 ∧ j = 2 then -g120
  else if i = 2 ∧ j = 1 then g120
  else 0

/-- Exact native-carrier Yukawa matrix, assembled from its three Spin(10)
family channels. -/
noncomputable def nativeCarrierYukawaMatrix (g10 g120 g126 : ℂ) : FamilyMatrix :=
  nativeSymmetricChannel g10 g126 + nativeAlternatingChannel g120

/-- The symmetric channel really is symmetric. -/
theorem nativeSymmetricChannel_isSymmetric (g10 g126 : ℂ) :
    MassCommutant.IsSymmetric (nativeSymmetricChannel g10 g126) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeSymmetricChannel] <;> ring

/-- The `120` channel really is alternating, including its zero diagonal. -/
theorem nativeAlternatingChannel_isAlternating (g120 : ℂ) :
    MassCommutant.IsAlternating (nativeAlternatingChannel g120) := by
  constructor
  · intro i
    fin_cases i <;> simp [nativeAlternatingChannel]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [nativeAlternatingChannel] <;> ring

/-- The native Yukawa matrix's nine entries, displayed in the original
family ordering. -/
theorem nativeCarrierYukawaMatrix_entries (g10 g120 g126 : ℂ) :
    nativeCarrierYukawaMatrix g10 g120 g126 =
      !![ -2*g126, 0, g10/2;
          0, -2*g126, g10/2-g120;
          g10/2, g10/2+g120, -2*g126 ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeCarrierYukawaMatrix, nativeSymmetricChannel,
      nativeAlternatingChannel] <;>
    norm_num <;> ring

/-- In a nondegenerate diagonal mass basis, the native Yukawa matrix commutes
with the diagonal mass operator exactly when its `120` channel vanishes and
its combined `10`/`126` channel is diagonal. -/
theorem nativeYukawa_commutant_iff_channels
    (m : FamilyIndex → ℂ) (g10 g120 g126 : ℂ)
    (hm : Function.Injective m) :
    MassCommutant.massDiagonal m * nativeCarrierYukawaMatrix g10 g120 g126 =
        nativeCarrierYukawaMatrix g10 g120 g126 * MassCommutant.massDiagonal m
      ↔ nativeAlternatingChannel g120 = 0 ∧
        MassCommutant.IsDiagonal (nativeSymmetricChannel g10 g126) := by
  unfold nativeCarrierYukawaMatrix
  exact MassCommutant.complex_symmetric_alternating_commutant_iff
    m (nativeSymmetricChannel g10 g126)
    (nativeAlternatingChannel g120) hm
    (nativeSymmetricChannel_isSymmetric g10 g126)
    (nativeAlternatingChannel_isAlternating g120)

/-- The native alternating channel vanishes exactly when its `120`
coefficient vanishes. -/
theorem nativeAlternatingChannel_eq_zero_iff (g120 : ℂ) :
    nativeAlternatingChannel g120 = 0 ↔ g120 = 0 := by
  constructor
  · intro h
    have hentry := congrFun (congrFun h (1 : FamilyIndex)) (2 : FamilyIndex)
    simp [nativeAlternatingChannel] at hentry
    exact hentry
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nativeAlternatingChannel, h]

/-- The symmetric `10 ⊕ 126` channel is diagonal exactly when its `10`
coefficient vanishes; the `126` coefficient contributes only to the diagonal
in this native texture. -/
theorem nativeSymmetricChannel_isDiagonal_iff (g10 g126 : ℂ) :
    MassCommutant.IsDiagonal (nativeSymmetricChannel g10 g126) ↔ g10 = 0 := by
  constructor
  · intro h
    have h02 := h 0 2 (by decide)
    have hhalf : g10 / 2 = 0 := by
      simpa [nativeSymmetricChannel] using h02
    calc
      g10 = 2 * (g10 / 2) := by ring
      _ = 0 := by rw [hhalf]; ring
  · intro h i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [nativeSymmetricChannel] <;>
      split_ifs <;>
      (try simp_all) <;>
      norm_num

/-- In a nondegenerate diagonal mass basis, the native Yukawa matrix commutes
with the diagonal mass operator exactly when both its off-diagonal native
channel coefficients vanish. -/
theorem nativeYukawa_commutant_iff_coefficients
    (m : FamilyIndex → ℂ) (g10 g120 g126 : ℂ)
    (hm : Function.Injective m) :
    MassCommutant.massDiagonal m * nativeCarrierYukawaMatrix g10 g120 g126 =
        nativeCarrierYukawaMatrix g10 g120 g126 * MassCommutant.massDiagonal m
      ↔ g120 = 0 ∧ g10 = 0 := by
  rw [nativeYukawa_commutant_iff_channels m g10 g120 g126 hm,
    nativeAlternatingChannel_eq_zero_iff,
    nativeSymmetricChannel_isDiagonal_iff]

/-- A nonzero native `120` coefficient forces a nonzero mass-basis
commutator whenever the family masses are pairwise distinct. -/
theorem native120_forces_mass_mixing
    (m : FamilyIndex → ℂ) (g10 g120 g126 : ℂ)
    (hm : Function.Injective m) (h120 : g120 ≠ 0) :
    MassCommutant.massDiagonal m * nativeCarrierYukawaMatrix g10 g120 g126 ≠
      nativeCarrierYukawaMatrix g10 g120 g126 * MassCommutant.massDiagonal m := by
  apply MassCommutant.nonzero_alternating_channel_forces_yukawa_mass_mixing
    m (nativeSymmetricChannel g10 g126)
    (nativeAlternatingChannel g120) hm
  · exact nativeSymmetricChannel_isSymmetric g10 g126
  · exact nativeAlternatingChannel_isAlternating g120
  · intro hzero
    have hentry := congrFun (congrFun hzero (1 : FamilyIndex)) (2 : FamilyIndex)
    simp [nativeAlternatingChannel] at hentry
    exact h120 hentry

/-- A nonzero `10` coefficient also forces a nonzero mass-basis commutator:
it gives a symmetric but off-diagonal family transition. -/
theorem native10_forces_mass_mixing
    (m : FamilyIndex → ℂ) (g10 g120 g126 : ℂ)
    (hm : Function.Injective m) (h10 : g10 ≠ 0) :
    MassCommutant.massDiagonal m * nativeCarrierYukawaMatrix g10 g120 g126 ≠
      nativeCarrierYukawaMatrix g10 g120 g126 * MassCommutant.massDiagonal m := by
  apply MassCommutant.nonzero_transition_forces_noncommutation
    m (nativeCarrierYukawaMatrix g10 g120 g126) hm
    (i := 0) (j := 2) (by decide)
  have hentry :
      nativeCarrierYukawaMatrix g10 g120 g126
        (0 : FamilyIndex) (2 : FamilyIndex) = g10 / 2 := by
    rw [nativeCarrierYukawaMatrix_entries]
    simp
  rw [hentry]
  exact div_ne_zero h10 (by norm_num)

/-- The three independent couplings in one native-derived sector. -/
structure NativeSectorCouplings where
  g10 : ℂ
  g120 : ℂ
  g126 : ℂ

/-- Four independent Higgs-sector projections, all using the same native
`10`, `120`, and `126` family-channel matrices. -/
structure NativeFourSectorCouplings where
  up : NativeSectorCouplings
  down : NativeSectorCouplings
  chargedLepton : NativeSectorCouplings
  neutrino : NativeSectorCouplings

/-- Sector tags for the four Dirac Yukawa matrices. -/
inductive NativeSector
  | up
  | down
  | chargedLepton
  | neutrino
  deriving DecidableEq, Repr

/-- Select the coupling projection associated with a physical sector. -/
def sectorCouplings (W : NativeFourSectorCouplings) : NativeSector →
    NativeSectorCouplings
  | .up => W.up
  | .down => W.down
  | .chargedLepton => W.chargedLepton
  | .neutrino => W.neutrino

/-- The four native-derived Yukawa matrices, uniformly indexed by sector. -/
noncomputable def nativeYukawa (W : NativeFourSectorCouplings) (s : NativeSector) :
    FamilyMatrix :=
  let w := sectorCouplings W s
  nativeCarrierYukawaMatrix w.g10 w.g120 w.g126

/-- Explicit names for the four Yukawa matrices. -/
noncomputable def YuNative (W : NativeFourSectorCouplings) : FamilyMatrix := nativeYukawa W .up
noncomputable def YdNative (W : NativeFourSectorCouplings) : FamilyMatrix := nativeYukawa W .down
noncomputable def YeNative (W : NativeFourSectorCouplings) : FamilyMatrix := nativeYukawa W .chargedLepton
noncomputable def YnuNative (W : NativeFourSectorCouplings) : FamilyMatrix := nativeYukawa W .neutrino

/-- Hermitian mass-squared matrix associated with a native-derived sector:
`H_f = Y_f Y_fᴴ`. -/
noncomputable def nativeSectorMassSquared (W : NativeFourSectorCouplings)
    (s : NativeSector) : FamilyMatrix :=
  nativeYukawa W s * (nativeYukawa W s)ᴴ

/-- The four Hermitian mass-squared matrices. -/
noncomputable def HuNative (W : NativeFourSectorCouplings) : FamilyMatrix :=
  nativeSectorMassSquared W .up
noncomputable def HdNative (W : NativeFourSectorCouplings) : FamilyMatrix :=
  nativeSectorMassSquared W .down
noncomputable def HeNative (W : NativeFourSectorCouplings) : FamilyMatrix :=
  nativeSectorMassSquared W .chargedLepton
noncomputable def HnuNative (W : NativeFourSectorCouplings) : FamilyMatrix :=
  nativeSectorMassSquared W .neutrino

/-- Every native-sector mass-squared matrix is Hermitian. -/
theorem nativeSectorMassSquared_isHermitian
    (W : NativeFourSectorCouplings) (s : NativeSector) :
    (nativeSectorMassSquared W s)ᴴ = nativeSectorMassSquared W s := by
  simp [nativeSectorMassSquared, Matrix.conjTranspose_mul]

/-- The corresponding statement for each of the four sectors. -/
theorem HuNative_isHermitian (W : NativeFourSectorCouplings) :
    (HuNative W)ᴴ = HuNative W := nativeSectorMassSquared_isHermitian W .up

theorem HdNative_isHermitian (W : NativeFourSectorCouplings) :
    (HdNative W)ᴴ = HdNative W := nativeSectorMassSquared_isHermitian W .down

theorem HeNative_isHermitian (W : NativeFourSectorCouplings) :
    (HeNative W)ᴴ = HeNative W := nativeSectorMassSquared_isHermitian W .chargedLepton

theorem HnuNative_isHermitian (W : NativeFourSectorCouplings) :
    (HnuNative W)ᴴ = HnuNative W := nativeSectorMassSquared_isHermitian W .neutrino

/-- Unitary-basis conjugation, with columns interpreted as the basis vectors. -/
noncomputable def massBasisConjugate (U A : FamilyMatrix) : FamilyMatrix := Uᴴ * A * U

/-- Conjugation by a unitary basis matrix preserves products.  The displayed
unitarity identity `U Uᴴ = 1` is the one used in the multiplication. -/
theorem massBasisConjugate_mul
    (U A B : FamilyMatrix) (hU : U * Uᴴ = 1) :
    massBasisConjugate U (A * B) =
      massBasisConjugate U A * massBasisConjugate U B := by
  unfold massBasisConjugate
  calc
    Uᴴ * (A * B) * U = Uᴴ * A * (B * U) := by
      simp only [Matrix.mul_assoc]
    _ = Uᴴ * A * ((U * Uᴴ) * (B * U)) := by
      rw [hU]
      simp
    _ = (Uᴴ * A * U) * (Uᴴ * B * U) := by
      simp [Matrix.mul_assoc]

/-- Unitary-basis conjugation is injective. -/
theorem massBasisConjugate_eq_iff
    (U A B : FamilyMatrix) (hU : U * Uᴴ = 1) :
    massBasisConjugate U A = massBasisConjugate U B ↔ A = B := by
  constructor
  · intro h
    have h' : Uᴴ * A * U = Uᴴ * B * U := by
      simpa [massBasisConjugate] using h
    calc
      A = (U * Uᴴ) * A * (U * Uᴴ) := by simp [hU]
      _ = U * (Uᴴ * A * U) * Uᴴ := by
        simp [Matrix.mul_assoc]
      _ = U * (Uᴴ * B * U) * Uᴴ := by rw [h']
      _ = (U * Uᴴ) * B * (U * Uᴴ) := by
        simp [Matrix.mul_assoc]
      _ = B := by simp [hU]
  · intro h
    simp [massBasisConjugate, h]

/-- If sector `f` is diagonalized by `U` with spectral masses `m`, then sector
`g` commutes with it exactly when its transformed mass-squared matrix preserves
the eigenspaces of `m`.  This is the arbitrary-degeneracy version, covering
all sixteen ordered pairs among `Yu`, `Yd`, `Ye`, and `Ynu`. -/
theorem nativeMassSquared_commutes_iff_preservesMassBlocks
    (W : NativeFourSectorCouplings) (f g : NativeSector)
    (U : FamilyMatrix) (m : FamilyIndex → ℂ)
    (hU : U * Uᴴ = 1)
    (hdiag : massBasisConjugate U (nativeSectorMassSquared W f) =
      Matrix.diagonal m) :
    nativeSectorMassSquared W f * nativeSectorMassSquared W g =
        nativeSectorMassSquared W g * nativeSectorMassSquared W f
      ↔ MassCommutant.PreservesMassBlocks m
        (massBasisConjugate U (nativeSectorMassSquared W g)) := by
  have hconj :
      (nativeSectorMassSquared W f * nativeSectorMassSquared W g =
        nativeSectorMassSquared W g * nativeSectorMassSquared W f) ↔
      (massBasisConjugate U
          (nativeSectorMassSquared W f * nativeSectorMassSquared W g) =
        massBasisConjugate U
          (nativeSectorMassSquared W g * nativeSectorMassSquared W f)) :=
    (massBasisConjugate_eq_iff U _ _ hU).symm
  simp_rw [massBasisConjugate_mul U _ _ hU, hdiag] at hconj
  exact hconj.trans
    (MassCommutant.commute_iff_preservesMassBlocks m
      (massBasisConjugate U (nativeSectorMassSquared W g)))

/-- In a nondegenerate mass spectrum, the transformed second-sector mass
operator must be diagonal for it to commute with the first. -/
theorem nativeMassSquared_commutes_iff_diagonal
    (W : NativeFourSectorCouplings) (f g : NativeSector)
    (U : FamilyMatrix) (m : FamilyIndex → ℂ)
    (hU : U * Uᴴ = 1)
    (hdiag : massBasisConjugate U (nativeSectorMassSquared W f) =
      Matrix.diagonal m)
    (hm : Function.Injective m) :
    nativeSectorMassSquared W f * nativeSectorMassSquared W g =
        nativeSectorMassSquared W g * nativeSectorMassSquared W f
      ↔ MassCommutant.IsDiagonal
        (massBasisConjugate U (nativeSectorMassSquared W g)) := by
  have hconj :
      (nativeSectorMassSquared W f * nativeSectorMassSquared W g =
        nativeSectorMassSquared W g * nativeSectorMassSquared W f) ↔
      (massBasisConjugate U
          (nativeSectorMassSquared W f * nativeSectorMassSquared W g) =
        massBasisConjugate U
          (nativeSectorMassSquared W g * nativeSectorMassSquared W f)) :=
    (massBasisConjugate_eq_iff U _ _ hU).symm
  simp_rw [massBasisConjugate_mul U _ _ hU, hdiag] at hconj
  exact hconj.trans
    (MassCommutant.commute_iff_diagonal m
      (massBasisConjugate U (nativeSectorMassSquared W g)) hm)

#print axioms nativeSymmetricChannel_isSymmetric
#print axioms nativeAlternatingChannel_isAlternating
#print axioms nativeCarrierYukawaMatrix_entries
#print axioms nativeYukawa_commutant_iff_channels
#print axioms nativeAlternatingChannel_eq_zero_iff
#print axioms nativeSymmetricChannel_isDiagonal_iff
#print axioms nativeYukawa_commutant_iff_coefficients
#print axioms native120_forces_mass_mixing
#print axioms native10_forces_mass_mixing
#print axioms nativeSectorMassSquared_isHermitian
#print axioms HuNative_isHermitian
#print axioms HdNative_isHermitian
#print axioms HeNative_isHermitian
#print axioms HnuNative_isHermitian
#print axioms massBasisConjugate_mul
#print axioms massBasisConjugate_eq_iff
#print axioms nativeMassSquared_commutes_iff_preservesMassBlocks
#print axioms nativeMassSquared_commutes_iff_diagonal

end NativeMassMixing
end Physics
end Uroboraeus
