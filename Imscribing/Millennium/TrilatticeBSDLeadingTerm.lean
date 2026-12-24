import Mathlib
import Imscribing.Millennium.BSD

/-!
# Trilattice BSD: arithmetic volume and the analytic leading term

This module isolates the full leading-term interface from the rank-only BSD
statement.  It proves determinant facts about the regulator model and gives
an axiom-free type for the local analytic leading-term expansion.

The arithmetic factors are explicit data.  In a later arithmetic-geometry
layer they must be connected to the actual real period, Neron--Tate height,
Tate--Shafarevich group, Tamagawa numbers, and rational torsion subgroup.
Likewise, AnalyticLeadingTerm is the local Taylor normal form to be instantiated
from holomorphicity of the elliptic-curve L-function.

Nothing in this file assumes the BSD rank equality or the leading-coefficient
identity as an axiom.
-/

open scoped BigOperators

namespace Imscribing.Millennium.TrilatticeBSD.LeadingTerm

/-- The regulator attached to a Gram matrix of a height pairing. -/
def regulator {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  H.det

/-- Change the Mordell--Weil basis by the matrix U. -/
def gramAfterBasisChange {r : ℕ}
    (H U : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  U.transpose * H * U

/--
The regulator is unchanged by a unimodular basis change.
For an integral basis change U in GL_r(ℤ), its realification has determinant
+1 or -1, which is the hypothesis used here.
-/
theorem regulator_basis_invariant {r : ℕ}
    (H U : Matrix (Fin r) (Fin r) ℝ)
    (hU : U.det = 1 ∨ U.det = -1) :
    regulator (gramAfterBasisChange H U) = regulator H := by
  unfold regulator gramAfterBasisChange
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases hU with hU | hU
  · rw [hU]
    ring
  · rw [hU]
    ring

/-- Positive definiteness of the height Gram matrix gives a positive regulator. -/
theorem regulator_pos {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℝ)
    (hH : H.PosDef) :
    0 < regulator H := by
  unfold regulator
  exact hH.det_pos

/--
The positive arithmetic factors on the right side of the BSD leading-term
formula.  The height Gram matrix has size r, so its determinant is the
rank-r regulator.  shaOrder is intended to be |Sha|; the actual identification
with the Tate--Shafarevich group is deliberately left to the arithmetic layer.
-/
structure BSDArithmeticFactors (r : ℕ) where
  heightGram : Matrix (Fin r) (Fin r) ℝ
  heightGram_pos : heightGram.PosDef
  realPeriod : ℝ
  realPeriod_pos : 0 < realPeriod
  shaOrder : ℕ
  shaOrder_pos : 0 < shaOrder
  badPrimes : Finset ℕ
  badPrime : ∀ p ∈ badPrimes, Nat.Prime p
  tamagawaNumber : ℕ → ℕ
  tamagawaNumber_pos : ∀ p ∈ badPrimes, 0 < tamagawaNumber p
  torsionOrder : ℕ
  torsionOrder_pos : 0 < torsionOrder

namespace BSDArithmeticFactors

/-- The finite product of the local Tamagawa factors. -/
def tamagawaProduct {r : ℕ} (d : BSDArithmeticFactors r) : ℝ :=
  ∏ p ∈ d.badPrimes, (d.tamagawaNumber p : ℝ)

/-- Every local Tamagawa factor is positive, hence so is their finite product. -/
theorem tamagawaProduct_pos {r : ℕ} (d : BSDArithmeticFactors r) :
    0 < d.tamagawaProduct := by
  unfold tamagawaProduct
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast d.tamagawaNumber_pos p hp

/-- The regulator is the determinant of the Neron--Tate height Gram matrix. -/
def regulator {r : ℕ} (d : BSDArithmeticFactors r) : ℝ :=
  d.heightGram.det

/-- Positive definiteness makes the arithmetic regulator strictly positive. -/
theorem regulator_pos {r : ℕ} (d : BSDArithmeticFactors r) :
    0 < d.regulator := by
  unfold regulator
  exact d.heightGram_pos.det_pos

/--
The arithmetic side of the BSD leading-term formula:
  Omega_E * Reg_E * |Sha(E)| * product(c_p) / |E(Q)_tors|^2.
-/
noncomputable def arithmeticVolume {r : ℕ} (d : BSDArithmeticFactors r) : ℝ :=
  d.realPeriod * d.regulator * (d.shaOrder : ℝ) *
    d.tamagawaProduct / (d.torsionOrder : ℝ) ^ 2

/-- All arithmetic factors being positive, the BSD arithmetic volume is positive. -/
theorem arithmeticVolume_pos {r : ℕ} (d : BSDArithmeticFactors r) :
    0 < d.arithmeticVolume := by
  have hreg : 0 < d.regulator := d.regulator_pos
  have hsha : (0 : ℝ) < (d.shaOrder : ℝ) := by
    exact_mod_cast d.shaOrder_pos
  have htor : (0 : ℝ) < (d.torsionOrder : ℝ) := by
    exact_mod_cast d.torsionOrder_pos
  unfold arithmeticVolume
  exact div_pos
    (mul_pos (mul_pos (mul_pos d.realPeriod_pos hreg) hsha)
      d.tamagawaProduct_pos)
    (pow_pos htor 2)

end BSDArithmeticFactors

/--
A local normal form for a function with exact vanishing order r at center s₀.

The equation
  L(s₀ + z) = z^r * (a + z * R(z))
with R continuous at zero and a nonzero makes a the normalized leading Taylor
coefficient (the coefficient corresponding to L^(r)(s₀) / r!).
-/
structure AnalyticLeadingTerm
    (L : ℂ → ℂ) (s₀ : ℂ) (r : ℕ) where
  leadingCoefficient : ℂ
  remainder : ℂ → ℂ
  remainder_continuous : ContinuousAt remainder 0
  radius : ℝ
  radius_pos : 0 < radius
  leading_expansion :
    ∀ z : ℂ, ‖z‖ < radius →
      L (s₀ + z) =
        z ^ r * (leadingCoefficient + z * remainder z)
  leadingCoefficient_ne_zero : leadingCoefficient ≠ 0

/--
The coupled BSD re-entry datum for one elliptic curve.

The first invariant is the rank/vanishing-order identity.  The second is the
full leading-coefficient identity.  The analytic normal form is indexed by
the analytic rank; the arithmetic height Gram matrix is indexed by the
algebraic rank, and rank_identity is what identifies those dimensions.
-/
structure BSDReentrantData
    (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  arithmetic : BSDArithmeticFactors (Millennium.BSD.ellipticRank W)
  analytic :
    AnalyticLeadingTerm (Millennium.BSD.LFunction W) (1 : ℂ)
      (Millennium.BSD.analyticRank W)
  rank_identity :
    Millennium.BSD.ellipticRank W = Millennium.BSD.analyticRank W
  leading_coefficient_identity :
    analytic.leadingCoefficient =
      Complex.ofReal arithmetic.arithmeticVolume

/-- The full two-part BSD target, now expressed as an inhabitance problem. -/
def BSDReentrantConjecture : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    Nonempty (BSDReentrantData W)

end Imscribing.Millennium.TrilatticeBSD.LeadingTerm
