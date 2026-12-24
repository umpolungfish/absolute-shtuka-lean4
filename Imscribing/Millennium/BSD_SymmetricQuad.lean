import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Imscribing.Millennium.BSDDivisionEval

open MvPolynomial

/-- Base division polynomial `ψ₃` for a short Weierstrass curve `y² = x³ + a*x + b`. -/
def psi3Poly {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Cofactor `preΨ₄` where `ψ₄ = 2 * y * preΨ₄`. -/
def prePsi4Poly {R : Type*} [CommRing R] (a b x : R) : R :=
  2 * x ^ 6 + 10 * a * x ^ 4 + 40 * b * x ^ 3 - 10 * a ^ 2 * x ^ 2 - 8 * a * b * x - 2 * a ^ 3 - 16 * b ^ 2

/-- Base polynomial identity: `ψ₂⁴ + preΨ₄ = 2 * (3*x² + a) * ψ₃` modulo `y² = x³ + a*x + b`. -/
lemma psi2_pow4_add_prePsi4 {R : Type*} [CommRing R] {a b x y : R}
    (heq : y ^ 2 = x ^ 3 + a * x + b) :
    (2 * y) ^ 4 + prePsi4Poly a b x = 2 * (3 * x ^ 2 + a) * psi3Poly a b x := by
  unfold prePsi4Poly psi3Poly
  linear_combination 16 * (y ^ 2 + x ^ 3 + a * x + b) * heq

end Imscribing.Millennium.BSDDivisionEval
