import Imscribing.SICZetaLemniscate
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Imscribing.Millennium.DualFrameMajor

open Imscribing.Millennium.ZetaSICDualFrame
open scoped BigOperators Matrix

/- Helper facts for non-zero denominators in ℂ -/
private lemma d_cast_ne_zero (d : ℕ+) : (d : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr d.ne_zero

private lemma d_add_one_cast_ne_zero (d : ℕ+) : (d : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (d + 1).ne_zero

private lemma d_sq_cast_ne_zero (d : ℕ+) : ((d : ℕ) ^ 2 : ℂ) ≠ 0 :=
  pow_ne_zero 2 (d_cast_ne_zero d)

/- The all-ones matrix J_n. -/
def onesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun _ _ => 1

theorem ones_square (n : ℕ) : onesMatrix n * onesMatrix n = (n : ℂ) • onesMatrix n := by
  ext i j
  simp [onesMatrix, Matrix.mul_apply]

noncomputable def bornMatrix (d : ℕ+) : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ :=
  ((d + 1 : ℂ)) • 1 - ((1 : ℂ) / (d : ℂ)) • onesMatrix ((d : ℕ) ^ 2)

noncomputable def gramMatrix (d : ℕ+) : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ :=
  ((d : ℂ) / (d + 1 : ℂ)) • 1 + (1 / (d + 1 : ℂ)) • onesMatrix ((d : ℕ) ^ 2)

private lemma bornMatrix_eq_smul_sicDual (d : ℕ+) :
    bornMatrix d = (d : ℂ) • sicDualGeneral d := by
  have hd := d_cast_ne_zero d
  ext i j
  dsimp [bornMatrix, sicDualGeneral]
  rw [zeta_neg_one]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    onesMatrix, uniformMatrix, smul_eq_mul]
  split_ifs <;> field_simp [hd] <;> ring

private lemma gramMatrix_eq_sicGram (d : ℕ+) :
    gramMatrix d = sicGramGeneral d := by
  ext i j
  dsimp [gramMatrix, sicGramGeneral]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    onesMatrix, uniformMatrix, smul_eq_mul]

theorem born_residue_cancel {d : ℕ+} : (1 / (d : ℂ)) • gramMatrix d * bornMatrix d = 1 := by
  have hd := d_cast_ne_zero d
  calc
    (1 / (d : ℂ)) • gramMatrix d * bornMatrix d
      = (1 / (d : ℂ)) • sicGramGeneral d * ((d : ℂ) • sicDualGeneral d) := by
        rw [gramMatrix_eq_sicGram, bornMatrix_eq_smul_sicDual]
    _ = ((1 / (d : ℂ)) * (d : ℂ)) • (sicGramGeneral d * sicDualGeneral d) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = sicGramGeneral d * sicDualGeneral d := by
        rw [one_div_mul_cancel hd, one_smul]
    _ = 1 := (sic_inverse_general d).2

theorem born_residue_cancel_right {d : ℕ+} : bornMatrix d * ((1 / (d : ℂ)) • gramMatrix d) = 1 := by
  have hd := d_cast_ne_zero d
  calc
    bornMatrix d * ((1 / (d : ℂ)) • gramMatrix d)
      = ((d : ℂ) • sicDualGeneral d) * ((1 / (d : ℂ)) • sicGramGeneral d) := by
        rw [bornMatrix_eq_smul_sicDual, gramMatrix_eq_sicGram]
    _ = ((d : ℂ) * (1 / (d : ℂ))) • (sicDualGeneral d * sicGramGeneral d) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = sicDualGeneral d * sicGramGeneral d := by
        rw [mul_one_div_cancel hd, one_smul]
    _ = 1 := (sic_inverse_general d).1

theorem born_fixes_uniform {d : ℕ+} :
    (fun i : Fin ((d : ℕ) ^ 2) =>
      ∑ j : Fin ((d : ℕ) ^ 2), (bornMatrix d) i j * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ))) =
      (fun _ : Fin ((d : ℕ) ^ 2) => (1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by
  funext i
  have hd := d_cast_ne_zero d
  have hd2 := d_sq_cast_ne_zero d
  have h_diag : (bornMatrix d) i i = (d + 1 : ℂ) - (1 : ℂ) / (d : ℂ) := by
    simp [bornMatrix, onesMatrix]
  have h_off : ∀ j, j ≠ i → (bornMatrix d) i j = -(1 : ℂ) / (d : ℂ) := by
    intro j hj
    simp [bornMatrix, onesMatrix, hj.symm, neg_div]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h_diag]
  have h_sum_off :
      ∑ j ∈ Finset.univ.erase i, (bornMatrix d) i j * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) =
        (((d : ℕ) ^ 2 : ℂ) - 1) * (-(1 : ℂ) / (d : ℂ)) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by
    calc
      ∑ j ∈ Finset.univ.erase i, (bornMatrix d) i j * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ))
        = ∑ j ∈ Finset.univ.erase i, (-(1 : ℂ) / (d : ℂ)) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [h_off j (Finset.ne_of_mem_erase hj)]
      _ = ((Finset.univ.erase i).card : ℂ) * ((-(1 : ℂ) / (d : ℂ)) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((d : ℕ) ^ 2 : ℂ) - 1) * (-(1 : ℂ) / (d : ℂ)) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have h_ge : 1 ≤ (d : ℕ) ^ 2 := Nat.one_le_pow 2 (d : ℕ) d.pos
          rw [Nat.cast_sub h_ge, Nat.cast_pow, Nat.cast_one, mul_assoc]
  rw [h_sum_off]
  field_simp [hd, hd2]
  ring

theorem born_dilates_contrast {d : ℕ+} {v : Fin ((d : ℕ) ^ 2) → ℂ}
    (hv : ∑ α : Fin ((d : ℕ) ^ 2), v α = 0) :
    (fun i : Fin ((d : ℕ) ^ 2) => ∑ j : Fin ((d : ℕ) ^ 2), (bornMatrix d) i j * v j) =
      (fun i : Fin ((d : ℕ) ^ 2) => (d + 1 : ℂ) * v i) := by
  funext i
  have hd := d_cast_ne_zero d
  have h_diag : (bornMatrix d) i i = (d + 1 : ℂ) - (1 : ℂ) / (d : ℂ) := by
    simp [bornMatrix, onesMatrix]
  have h_off : ∀ j, j ≠ i → (bornMatrix d) i j = -(1 : ℂ) / (d : ℂ) := by
    intro j hj
    simp [bornMatrix, onesMatrix, hj.symm, neg_div]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h_diag]
  have h_sum_off :
      ∑ j ∈ Finset.univ.erase i, (bornMatrix d) i j * v j =
        (-(1 : ℂ) / (d : ℂ)) * ∑ j ∈ Finset.univ.erase i, v j := by
    calc
      ∑ j ∈ Finset.univ.erase i, (bornMatrix d) i j * v j
        = ∑ j ∈ Finset.univ.erase i, (-(1 : ℂ) / (d : ℂ)) * v j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [h_off j (Finset.ne_of_mem_erase hj)]
      _ = (-(1 : ℂ) / (d : ℂ)) * ∑ j ∈ Finset.univ.erase i, v j := by
          rw [← Finset.mul_sum]
  have h_erase_v : ∑ j ∈ Finset.univ.erase i, v j = -v i := by
    have h_split := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    rw [hv] at h_split
    exact eq_neg_of_add_eq_zero_right h_split
  rw [h_sum_off, h_erase_v]
  field_simp [hd]
  ring

theorem born_hs_departure {d : ℕ+} (_hd : 2 ≤ d) :
    (∑ i : Fin ((d : ℕ) ^ 2), ∑ j : Fin ((d : ℕ) ^ 2),
      ‖(bornMatrix d - 1 : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ) i j‖ ^ 2) =
    ((d : ℕ) ^ 2 * ((d : ℕ) ^ 2 - 1) : ℝ) := by
  have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  have h_entry : ∀ i j : Fin ((d : ℕ) ^ 2),
      ‖(bornMatrix d - 1) i j‖ ^ 2 =
        if i = j then ((d : ℝ) - 1 / (d : ℝ)) ^ 2 else (-(1 : ℝ) / (d : ℝ)) ^ 2 := by
    intro i j
    dsimp [bornMatrix, onesMatrix]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · have h_eq : ((d : ℂ) + 1) * 1 - 1 / (d : ℂ) * 1 - 1 = (((d : ℝ) - 1 / (d : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · have h_eq : ((d : ℂ) + 1) * 0 - 1 / (d : ℂ) * 1 - 0 = ((-(1 : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [h_entry]
  have h_row : ∀ i : Fin ((d : ℕ) ^ 2),
      (∑ j : Fin ((d : ℕ) ^ 2),
        if i = j then ((d : ℝ) - 1 / (d : ℝ)) ^ 2 else (-(1 : ℝ) / (d : ℝ)) ^ 2) =
      ((d : ℝ) - 1 / (d : ℝ)) ^ 2 + (((d : ℕ) ^ 2 : ℝ) - 1) * (-(1 : ℝ) / (d : ℝ)) ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    calc
      ∑ j ∈ Finset.univ.erase i, (if i = j then ((d : ℝ) - 1 / (d : ℝ)) ^ 2 else (-(1 : ℝ) / (d : ℝ)) ^ 2)
        = ∑ j ∈ Finset.univ.erase i, (-(1 : ℝ) / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      _ = ((Finset.univ.erase i).card : ℝ) * (-(1 : ℝ) / (d : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((d : ℕ) ^ 2 : ℝ) - 1) * (-(1 : ℝ) / (d : ℝ)) ^ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have h_ge : 1 ≤ (d : ℕ) ^ 2 := Nat.one_le_pow 2 (d : ℕ) d.pos
          rw [Nat.cast_sub h_ge, Nat.cast_pow, Nat.cast_one]
  simp_rw [h_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_pow]
  field_simp [hd_real]
  ring

noncomputable def frameOperator (d : ℕ+) (X : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ) :
    Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ :=
  ((d : ℂ) / (d + 1 : ℂ)) • (X + (X.trace : ℂ) • 1)

noncomputable def frameOperatorInverse (d : ℕ+) (X : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ) :
    Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ :=
  ((d + 1 : ℂ) / (d : ℂ)) • X - (1 / (d : ℂ)) • (X.trace : ℂ) • 1

theorem frameOperator_inverse_left (d : ℕ+) (X : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ) :
    frameOperatorInverse d (frameOperator d X) = X := by
  have hd := d_cast_ne_zero d
  have hd1 := d_add_one_cast_ne_zero d
  have h_tr : (frameOperator d X).trace = (d : ℂ) * X.trace := by
    dsimp [frameOperator]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    field_simp [hd1]
    ring
  dsimp [frameOperatorInverse]
  rw [h_tr]
  dsimp [frameOperator]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> field_simp [hd, hd1] <;> ring

end Imscribing.Millennium.DualFrameMajor
