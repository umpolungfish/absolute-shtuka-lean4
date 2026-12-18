module
import Imscribing.Shtuka.AbsoluteShtukaSpecZ

/-!
# Absolute-shtuka cocycle audit / first algebraic patch

This file is intentionally additive: it does not rewrite the existing
`AbsoluteShtukaSpecZ` definitions.  It records two kernel-checkable facts about
the current source and supplies the inverse of the displayed 2-by-2 unipotent
transition matrix.

Important limitation: proving that this matrix is invertible is a necessary
precondition for Čech gluing, not the gluing construction itself.  In
particular, these lemmas do not claim that `twistedRankSheaf` is already glued
using this matrix.
-/

namespace AbsoluteShtukaSpecZ.CocycleAudit

/-- The inverse candidate for the unipotent transition matrix
    `[[1, 1/(pq)], [0, 1]]`. -/
noncomputable def baseGluingMatrixInv (cov : CoprimeOpenCover) :
    Matrix (Fin 2) (Fin 2) (OverlapRing cov) :=
  !![1, -invPQ cov; 0, 1]

/-- Right inverse identity for the displayed transition matrix. -/
theorem baseGluingMatrix_mul_inv (cov : CoprimeOpenCover) :
    baseGluingMatrix cov * baseGluingMatrixInv cov = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [baseGluingMatrix, baseGluingMatrixInv, Matrix.mul_apply] <;> ring

/-- Left inverse identity for the displayed transition matrix. -/
theorem baseGluingMatrixInv_mul (cov : CoprimeOpenCover) :
    baseGluingMatrixInv cov * baseGluingMatrix cov = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [baseGluingMatrix, baseGluingMatrixInv, Matrix.mul_apply] <;> ring

/-- The current `piPresheaf` does not depend on the chosen coprime open cover.
    This is definitional: `cov` is not used in its object or restriction maps. -/
theorem piPresheaf_cover_irrelevant
    (cov₁ cov₂ : CoprimeOpenCover) (n : ℕ) :
    piPresheaf cov₁ n = piPresheaf cov₂ n := rfl

/-- The underlying presheaf of `twistedRankSheaf` is exactly `piPresheaf`. -/
theorem twistedRankSheaf_underlying_presheaf
    (cov : CoprimeOpenCover) (n : ℕ) :
    (twistedRankSheaf cov n).val = piPresheaf cov n := rfl

/-- Consequently, changing the coprime cover does not change the underlying
    presheaf currently used by `twistedRankSheaf`. -/
theorem twistedRankSheaf_presheaf_cover_irrelevant
    (cov₁ cov₂ : CoprimeOpenCover) (n : ℕ) :
    (twistedRankSheaf cov₁ n).val = (twistedRankSheaf cov₂ n).val := rfl

/-- The same cover-independence holds for the underlying presheaf of the
    `twistedSpecZBundle` currently defined in the source. -/
theorem twistedSpecZBundle_presheaf_cover_irrelevant
    (cov₁ cov₂ : CoprimeOpenCover) (n : ℕ) :
    (twistedSpecZBundle cov₁ n).sheaf.val =
      (twistedSpecZBundle cov₂ n).sheaf.val := rfl

end AbsoluteShtukaSpecZ.CocycleAudit

#print axioms AbsoluteShtukaSpecZ.CocycleAudit.baseGluingMatrix_mul_inv
#print axioms AbsoluteShtukaSpecZ.CocycleAudit.baseGluingMatrixInv_mul
#print axioms AbsoluteShtukaSpecZ.CocycleAudit.piPresheaf_cover_irrelevant
#print axioms AbsoluteShtukaSpecZ.CocycleAudit.twistedRankSheaf_presheaf_cover_irrelevant
