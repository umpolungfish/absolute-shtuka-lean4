import Imscribing.UroboraeusFyzziksDecomp.UroboraeusSpectral

/-!
# Uroboraeus: leptonic mixing and the PMNS mass operator

This module uses the same three-angle/one-Dirac-phase parameterization for the
leptonic mixing matrix.  The parameters are separate mathematical inputs from
the quark-sector parameters, even though the underlying parameter type and
proved unitary matrix formula are shared.  Majorana phases, which do not enter
the oscillation Jarlskog invariant, are not included in this Dirac-mixing
module.

The neutrino mass-squared operator is `U diag(mν²) Uᴴ`.  The module proves its
Hermiticity, positive semidefiniteness for nonnegative mass-squared weights,
and the leptonic counterpart of the three-family commutator-cube identity.
-/

namespace Uroboraeus.Physics.PMNS

open Uroboraeus.Physics.CKM
open Uroboraeus.Physics.Flavor
open Uroboraeus.Physics.MassMixing
open Uroboraeus.Physics.Spectral

abbrev Family := Fin 3

/-- A PMNS parameter tuple: three mixing-angle sine/cosine pairs, a unit
complex Dirac phase, and its imaginary-part parameter. -/
abbrev Parameters := Uroboraeus.Physics.CKM.Parameters

/-- The standard three-family Dirac PMNS parameterization. -/
def matrix (p : Parameters) : Family → Family → ℂ :=
  Uroboraeus.Physics.CKM.matrix p

/-- Every vector has a unique expansion in the three PMNS family columns.
Existence uses row unitarity, while uniqueness uses column orthonormality. -/
theorem matrix_coordinates_reconstruct
    (p : Parameters) (x : Family → ℂ) (i : Family) :
    applyMatrix (matrix p) (spectralAmplitude (matrix p) x) i = x i := by
  exact ckm_matrix_coordinates_reconstruct p x i

theorem matrix_coordinates_unique
    (p : Parameters) (c d : Family → ℂ)
    (hEq : ∀ i, applyMatrix (matrix p) c i =
      applyMatrix (matrix p) d i) :
    ∀ j, c j = d j := by
  exact ckm_matrix_coordinates_unique p c d hEq

/-- The PMNS quartet invariant. -/
def quartet (p : Parameters) : ℂ :=
  quartetOfMatrix (matrix p)

/-- The leptonic Dirac CP invariant. -/
noncomputable def jarlskog (p : Parameters) : ℂ :=
  jarlskogCKM p

/-- The neutrino mass-squared operator in the charged-lepton flavor basis. -/
def neutrinoMassSquaredOperator (p : Parameters) (mν : Family → ℝ) :
    Family → Family → ℂ :=
  spectralConjugate (matrix p) mν

/-- The PMNS parameterization has orthonormal rows. -/
theorem matrix_isUnitary (p : Parameters) :
    Uroboraeus.Physics.CKM.IsUnitary (matrix p) := by
  exact Uroboraeus.Physics.CKM.matrix_isUnitary p

/-- The standard PMNS matrix has orthonormal columns, inherited from the
explicit two-sided unitarity proof for the parameterized mixing matrix. -/
theorem matrix_columns_orthonormal (p : Parameters) :
    ColumnOrthonormal (matrix p) := by
  exact ckm_matrix_columns_orthonormal p

/-- The PMNS quartet is the standard three-angle/one-Dirac-phase invariant. -/
theorem jarlskog_parameterization (p : Parameters) :
    jarlskog p =
      ((p.c12 * p.s12 * p.c23 * p.s23 * p.c13 ^ 2 *
        p.s13 * p.sinDelta : ℝ) : ℂ) := by
  exact Uroboraeus.Physics.CKM.jarlskogCKM_parameterization p

/-- In PMNS spectral coordinates the neutrino mass-squared operator acts
by multiplying each coordinate by its corresponding neutrino mass-squared
weight. -/
theorem neutrinoMassSquaredOperator_diagonal_action
    (p : Parameters) (mν : Family → ℝ)
    (x : Family → ℂ) (i : Family) :
    applyMatrix (neutrinoMassSquaredOperator p mν) x i =
      applyMatrix (matrix p)
        (fun k => (mν k : ℂ) * spectralAmplitude (matrix p) x k) i := by
  exact spectralConjugate_diagonal_action (matrix p) mν x i

/-- The trace of the PMNS-generated neutrino mass-squared operator is the
sum of its three spectral weights. -/
theorem neutrinoMassSquaredOperator_trace
    (p : Parameters) (mν : Family → ℝ) :
    matrixTrace (neutrinoMassSquaredOperator p mν) =
      ((mν 0 + mν 1 + mν 2 : ℝ) : ℂ) := by
  exact spectralConjugate_trace (matrix p) mν
    (matrix_columns_orthonormal p)

/-- The neutrino mass-squared operator is Hermitian. -/
theorem neutrinoMassSquaredOperator_hermitian
    (p : Parameters) (mν : Family → ℝ) :
    HermitianEntries (neutrinoMassSquaredOperator p mν) := by
  exact spectralConjugate_hermitian (matrix p) mν

/-- The neutrino mass-squared operator is positive semidefinite whenever its
spectral mass-squared eigenvalues are nonnegative. -/
theorem neutrinoMassSquaredOperator_positive_semidefinite
    (p : Parameters) (mν : Family → ℝ)
    (hmν : ∀ k, 0 ≤ mν k) :
    ∀ x : Family → ℂ,
      0 ≤ matrixQuadraticForm (neutrinoMassSquaredOperator p mν) x := by
  exact spectralConjugate_positive_semidefinite (matrix p) mν hmν

/-- Under column orthonormality, each PMNS column is an eigenvector of the
neutrino mass-squared operator with its prescribed neutrino eigenvalue. -/
theorem neutrinoMassSquaredOperator_column_eigenvector
    (p : Parameters) (mν : Family → ℝ)
    (hCols : ColumnOrthonormal (matrix p)) (j i : Family) :
    applyMatrix (neutrinoMassSquaredOperator p mν)
      (fun k => matrix p k j) i = matrix p i j * (mν j : ℂ) := by
  exact spectralConjugate_column_eigenvector (matrix p) mν hCols j i

/-- Every PMNS column is an unconditional eigenvector of the neutrino
mass-squared operator with its prescribed eigenvalue. -/
theorem neutrinoMassSquaredOperator_column_eigenvector_unconditional
    (p : Parameters) (mν : Family → ℝ) (j i : Family) :
    applyMatrix (neutrinoMassSquaredOperator p mν)
      (fun k => matrix p k j) i = matrix p i j * (mν j : ℂ) := by
  exact spectralConjugate_column_eigenvector (matrix p) mν
    (matrix_columns_orthonormal p) j i

/-- The leptonic Jarlskog invariant extracted from the spectral neutrino
operator agrees with the PMNS quartet invariant, for nondegenerate neutrino
mass-squared eigenvalues. -/
theorem neutrinoMassSquaredOperator_jarlskog_eq_pmns
    (p : Parameters) (mν : Family → ℝ)
    (hν : massVandermonde mν ≠ 0) :
    jarlskogInvariant (neutrinoMassSquaredOperator p mν) mν =
      jarlskog p := by
  exact downSectorJarlskog_eq_ckm p mν hν

/-- Leptonic mass-commutator-cube factorization.  The charged-lepton masses
are diagonal in the chosen basis; the neutrino mixing is carried by the
Hermitian operator `U diag(mν²) Uᴴ`. -/
theorem pmns_massCommutatorCube_factorization
    (p : Parameters) (mℓ mν : Family → ℝ)
    (hν : massVandermonde mν ≠ 0) :
    massCommutatorCubeTrace mℓ (neutrinoMassSquaredOperator p mν) =
      (6 : ℂ) * Complex.I * jarlskog p *
        (massVandermonde mℓ : ℂ) * (massVandermonde mν : ℂ) := by
  rw [jarlskog_trace_factorization mℓ mν
    (neutrinoMassSquaredOperator p mν)
    (neutrinoMassSquaredOperator_hermitian p mν) hν,
    neutrinoMassSquaredOperator_jarlskog_eq_pmns p mν hν]

/-- Degenerate charged-lepton squared masses force the leptonic
commutator-cube invariant to vanish. -/
theorem pmns_trace_zero_of_chargedLepton_degeneracy
    (p : Parameters) (mℓ mν : Family → ℝ)
    (hν : massVandermonde mν ≠ 0)
    (hℓ : mℓ 0 = mℓ 1 ∨ mℓ 1 = mℓ 2 ∨ mℓ 2 = mℓ 0) :
    massCommutatorCubeTrace mℓ (neutrinoMassSquaredOperator p mν) = 0 := by
  exact massCommutatorCubeTrace_zero_of_up_degeneracy mℓ
    (neutrinoMassSquaredOperator p mν)
    (neutrinoMassSquaredOperator_hermitian p mν) hℓ

/-- Vanishing PMNS Dirac invariant whenever one of the mixing factors
vanishes. -/
theorem pmns_jarlskog_zero_of_vanishing_factor
    (p : Parameters) :
    jarlskog p = 0 ↔
      p.c12 * p.s12 * p.c23 * p.s23 * p.c13 ^ 2 *
        p.s13 * p.sinDelta = 0 := by
  rw [jarlskog_parameterization]
  exact Complex.ofReal_eq_zero

#print matrix_coordinates_reconstruct
#print matrix_coordinates_unique
#print matrix_isUnitary
#print matrix_columns_orthonormal
#print jarlskog_parameterization
#print neutrinoMassSquaredOperator_diagonal_action
#print neutrinoMassSquaredOperator_trace
#print neutrinoMassSquaredOperator_hermitian
#print neutrinoMassSquaredOperator_positive_semidefinite
#print neutrinoMassSquaredOperator_column_eigenvector
#print neutrinoMassSquaredOperator_column_eigenvector_unconditional
#print neutrinoMassSquaredOperator_jarlskog_eq_pmns
#print pmns_massCommutatorCube_factorization
#print pmns_trace_zero_of_chargedLepton_degeneracy
#print pmns_jarlskog_zero_of_vanishing_factor

end Uroboraeus.Physics.PMNS
