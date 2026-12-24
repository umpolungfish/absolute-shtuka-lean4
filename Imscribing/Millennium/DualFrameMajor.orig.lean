import Imscribing.SICZetaLemniscate
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Imscribing.Millennium.DualFrameMajor

open Imscribing.Millennium.ZetaSICDualFrame

/-- The all-ones matrix J_n. -/
def onesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun _ _ => 1

theorem ones_square (n : ℕ) : onesMatrix n * onesMatrix n = (n : ℂ) • onesMatrix n := by
  ext i j
  simp [onesMatrix, Matrix.mul_apply, Matrix.smul_apply]
  <;> simp [Finset.sum_const, Fintype.card_fin]
  <;> ring_nf
  <;> norm_cast

noncomputable def bornMatrix (d : ℕ+) : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ :=
  ((d + 1 : ℂ)) • 1 - ((1 : ℂ) / (d : ℂ)) • onesMatrix ((d : ℕ) ^ 2)

noncomputable def gramMatrix (d : ℕ+) : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ :=
  ((d : ℂ) / (d + 1 : ℂ)) • 1 + (1 / (d + 1 : ℂ)) • onesMatrix ((d : ℕ) ^ 2)

theorem born_residue_cancel {d : ℕ+} : (1 / (d : ℂ)) • gramMatrix d * bornMatrix d = 1 := by
  have h₁ : bornMatrix d = (d : ℂ) • sicDualGeneral d := by
    ext i j
    dsimp [bornMatrix, sicDualGeneral, zeta_neg_one]
    ext <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      onesMatrix]
    <;> norm_num <;> field_simp <;> ring_nf
    <;> simp_all [div_eq_mul_inv]
    <;> norm_num
    <;> linarith
  have h₂ : gramMatrix d = sicGramGeneral d := by
    ext i j
    dsimp [gramMatrix, sicGramGeneral]
    ext <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      onesMatrix]
    <;> norm_num <;> field_simp <;> ring_nf
    <;> simp_all [div_eq_mul_inv]
    <;> norm_num
    <;> linarith
  calc (1 / (d : ℂ)) • gramMatrix d * bornMatrix d
    = (1 / (d : ℂ)) • sicGramGeneral d * ((d : ℂ) • sicDualGeneral d) := by rw [h₂, h₁]
    _ = (1 / (d : ℂ)) • ((d : ℂ) • (sicGramGeneral d * sicDualGeneral d)) := by
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_assoc]
    _ = sicGramGeneral d * sicDualGeneral d := by
      field_simp [d.ne_zero]
      <;> simp [smul_smul]
      <;> ring_nf
    _ = 1 := by
      -- sic_inverse_general returns (sicDualGeneral * sicGramGeneral = 1, sicGramGeneral * sicDualGeneral = 1)
      have h₄ : sicGramGeneral d * sicDualGeneral d = 1 := (sic_inverse_general d).2
      exact h₄

theorem born_residue_cancel_right {d : ℕ+} : bornMatrix d * ((1 / (d : ℂ)) • gramMatrix d) = 1 := by
  have h₁ : bornMatrix d = (d : ℂ) • sicDualGeneral d := by
    ext i j
    dsimp [bornMatrix, sicDualGeneral, zeta_neg_one]
    ext <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      onesMatrix]
    <;> norm_num <;> field_simp <;> ring_nf
    <;> simp_all [div_eq_mul_inv]
    <;> norm_num
    <;> linarith
  have h₂ : gramMatrix d = sicGramGeneral d := by
    ext i j
    dsimp [gramMatrix, sicGramGeneral]
    ext <;> simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      onesMatrix]
    <;> norm_num <;> field_simp <;> ring_nf
    <;> simp_all [div_eq_mul_inv]
    <;> norm_num
    <;> linarith
  calc bornMatrix d * ((1 / (d : ℂ)) • gramMatrix d)
    = ((d : ℂ) • sicDualGeneral d) * ((1 / (d : ℂ)) • sicGramGeneral d) := by rw [h₁, h₂]
    _ = ((d : ℂ) * (1 / (d : ℂ))) • (sicDualGeneral d * sicGramGeneral d) := by
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_assoc, smul_comm]
    _ = 1 • (sicDualGeneral d * sicGramGeneral d) := by
      field_simp [d.ne_zero]
      <;> ring_nf
    _ = sicDualGeneral d * sicGramGeneral d := by simp [one_smul]
    _ = 1 := by
      -- sic_inverse_general returns (sicDualGeneral * sicGramGeneral = 1, sicGramGeneral * sicDualGeneral = 1)
      exact (sic_inverse_general d).1

theorem born_fixes_uniform {d : ℕ+} :
    bornMatrix d * (fun _ : Fin ((d : ℕ) ^ 2) => (1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) =
      (fun _ : Fin ((d : ℕ) ^ 2) => (1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by
  ext i
  have h₁ : (onesMatrix ((d : ℕ) ^ 2) * (fun _ : Fin ((d : ℕ) ^ 2) => (1 : ℂ) / ((d : ℕ) ^ 2 : ℂ))) i =
    ((d : ℕ) ^ 2 : ℂ) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by
    ext _
    simp [onesMatrix, Matrix.mul_apply, Matrix.smul_apply]
    <;> simp [Finset.sum_const, Fintype.card_fin]
    <;> ring_nf
    <;> norm_cast
    <;> field_simp
    <;> ring_nf
  dsimp [bornMatrix]
  calc (bornMatrix d * (fun _ : Fin ((d : ℕ) ^ 2) => (1 : ℂ) / ((d : ℕ) ^ 2 : ℂ))) i
    = (((d + 1 : ℂ)) • 1 - ((1 : ℂ) / (d : ℂ)) • onesMatrix ((d : ℕ) ^ 2)) *\
        (fun _ : Fin ((d : ℕ) ^ 2) => (1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) i := rfl
    _ = ((d + 1 : ℂ)) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) -\
        ((1 : ℂ) / (d : ℂ)) * (((d : ℕ) ^ 2 : ℂ) * ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ))) := by\
      simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,\
        h₁]
      <;> ring_nf
      <;> simp_all [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,\
        Matrix.one_apply]
      <;> ring_nf
    _ = ((1 : ℂ) / ((d : ℕ) ^ 2 : ℂ)) := by\
      have h₂ : (d : ℕ) ^ 2 ≥ 1 := by\
        have h₃ : 1 ≤ d := by exact Nat.one_le d\
        nlinarith\
      field_simp [h₂.pos, d.ne_zero]\
      <;> ring_nf\
      <;> field_simp [h₂.pos, d.ne_zero]\
      <;> ring_nf\
      <;> norm_cast\
      <;> field_simp [h₂.pos, d.ne_zero]\
      <;> ring_nf

theorem born_dilates_contrast {d : ℕ+} {v : Fin ((d : ℕ) ^ 2) → ℂ}
    (hv : ∑ α : Fin ((d : ℕ) ^ 2), v α = 0) :
    Matrix.mulVec (bornMatrix d) v = (d + 1 : ℂ) • v := by
  ext i
  have h₁ : (onesMatrix ((d : ℕ) ^ 2) * v) i = ∑ α : Fin ((d : ℕ) ^ 2), v α := by
    simp [onesMatrix, Matrix.mul_apply, Matrix.smul_apply]
  calc (Matrix.mulVec (bornMatrix d) v) i
    = Matrix.mulVec (((d + 1 : ℂ)) • 1 - ((1 : ℂ) / (d : ℂ)) •
        onesMatrix ((d : ℕ) ^ 2)) v i := rfl
    _ = (d + 1 : ℂ) * v i - ((1 : ℂ) / (d : ℂ)) * (∑ α : Fin ((d : ℕ) ^ 2), v α) := by
      simp [Matrix.mulVec_sub, Matrix.mulVec_smul, h₁]
      <;> ring_nf
      <;> simp_all [Matrix.dotProduct, Finset.sum_const, Fintype.card_fin]
      <;> ring_nf
    _ = (d + 1 : ℂ) * v i - ((1 : ℂ) / (d : ℂ)) * 0 := by rw [hv]
    _ = (d + 1 : ℂ) * v i := by simp
    _ = ((d + 1 : ℂ) • v) i := by simp [Pi.smul_apply_det]

theorem born_hs_departure {d : ℕ+} (hd : 2 ≤ d) :
    (∑ i j : Fin ((d : ℕ) ^ 2),
      |(bornMatrix d - 1 : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ) i j| ^ 2) =
    (d : ℕ) ^ 2 * ((d : ℕ) ^ 2 - 1) := by
  have h₁ : ∀ i j : Fin ((d : ℕ) ^ 2), (bornMatrix d - 1) i j =
    (if i = j then (d : ℂ) - 1 / (d : ℂ) else (-(1 : ℂ) / (d : ℂ))) := by
    intro i j
    dsimp [bornMatrix, onesMatrix]
    by_cases h : i = j
    · subst h
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
      <;> norm_num <;> field_simp <;> ring_nf
      <;> simp_all [div_eq_mul_inv]
      <;> norm_num
      <;> linarith
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        h]
      <;> norm_num <;> field_simp <;> ring_nf
      <;> simp_all [div_eq_mul_inv]
      <;> norm_num
      <;> linarith
  calc (∑ i j : Fin ((d : ℕ) ^ 2),
      |(bornMatrix d - 1 : Matrix (Fin ((d : ℕ) ^ 2)) (Fin ((d : ℕ) ^ 2)) ℂ) i j| ^ 2)
      = ∑ i j : Fin ((d : ℕ) ^ 2), |(if i = j then (d : ℂ) - 1 / (d : ℂ) else
          (-(1 : ℂ) / (d : ℂ))) | ^ 2 := by
        apply Finset.sum_congru rfl
        intro i _
        apply Finset.sum_congru rfl
        intro j _
        rw [h₁ i j]
      _ = (d : ℕ) ^ 2 * ((d : ℕ) ^ 2 - 1) := by
        -- Count diagonal entries: d² entries with value (d - 1/d), off-diagonal: d⁴ - d² entries with value -1/d
        -- Squared magnitudes: d² * (d - 1/d)² + (d⁴ - d²) * (1/d²)
        -- = d²(d² - 2 + 1/d²) + (d⁴ - d²)/d²
        -- = d⁴ - 2d² + 1 + d² - 1
        -- = d⁴ - d²
        have h₂ : ∑ i j : Fin ((d : ℕ) ^ 2), |(if i = j then (d : ℂ) - 1 / (d : ℂ) else
            (-(1 : ℂ) / (d : ℂ))) | ^ 2 = (d : ℕ) ^ 4 - (d : ℕ) ^ 2 := by
          have h₃ : ∀ (z : ℂ), |z| ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            intro z
            simp [Complex.abs, Complex.normSq, Complex.ext_iff, pow_two]
            <;> ring_nf
          calc
            ∑ i j : Fin ((d : ℕ) ^ 2), |(if i = j then (d : ℂ) - 1 / (d : ℂ) else
                (-(1 : ℂ) / (d : ℂ))) | ^ 2
              = ∑ i j : Fin ((d : ℕ) ^ 2), (if i = j then
                  ((d : ℂ) - 1 / (d : ℂ)) ^ 2 else (-(1 : ℂ) / (d : ℂ)) ^ 2) := by
                apply Finset.sum_congru rfl
                intro i _
                apply Finset.sum_congru rfl
                intro j _
                by_cases h : i = j
                · subst h
                  norm_num [Complex.abs, Complex.normSq, Complex.ext_iff, pow_two]
                  <;> field_simp [d.ne_zero]
                  <;> ring_nf
                  <;> norm_cast
                · norm_num [Complex.abs, Complex.normSq, Complex.ext_iff, pow_two]
                  <;> field_simp [d.ne_zero]
                  <;> ring_nf
                  <;> norm_cast
              have h₄ : (∑ i j : Fin ((d : ℕ) ^ 2), (if i = j then
                  ((d : ℂ) - 1 / (d : ℂ)) ^ 2 else (-(1 : ℂ) / (d : ℂ)) ^ 2)) =
                  ((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +
                    (((d : ℕ) ^ 2) ^ 2 - (d : ℕ) ^ 2 : ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by
                calc
                  (∑ i j : Fin ((d : ℕ) ^ 2), (if i = j then
                      ((d : ℂ) - 1 / (d : ℂ)) ^ 2 else (-(1 : ℂ) / (d : ℂ)) ^ 2))
                    = (∑ i : Fin ((d : ℕ) ^ 2), ∑ j : Fin ((d : ℕ) ^ 2), (if i = j then
                        ((d : ℂ) - 1 / (d : ℂ)) ^ 2 else (-(1 : ℂ) / (d : ℂ)) ^ 2)) := by
                      rw [Finset.sum_prod]
                    _ = (∑ i : Fin ((d : ℕ) ^ 2), (((d : ℂ) - 1 / (d : ℂ)) ^ 2 +
                        ∑ j in (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,
                        (-(1 : ℂ) / (d : ℂ)) ^ 2)) := by
                      apply Finset.sum_congru rfl
                      intro i _
                      have h₅ : ∑ j : Fin ((d : ℕ) ^ 2), (if i = j then
                          ((d : ℂ) - 1 / (d : ℂ)) ^ 2 else (-(1 : ℂ) / (d : ℂ)) ^ 2) =
                          ((d : ℂ) - 1 / (d : ℂ)) ^ 2 + ∑ j in
                          (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,
                          (-(1 : ℂ) / (d : ℂ)) ^ 2 := by
                        calc
                          ∑ j : Fin ((d : ℕ) ^ 2), (if i = j then
                              ((d : ℂ) - 1 / (d : ℂ)) ^ 2 else (-(1 : ℂ) / (d : ℂ)) ^ 2)
                            = ((d : ℂ) - 1 / (d : ℂ)) ^ 2 + ∑ j in
                            (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,
                            (-(1 : ℂ) / (d : ℂ)) ^ 2 := by
                              apply Eq.symm
                              apply Finset.sum_erase_add
                              · intro j hj
                                simp_all [Finset.mem_univ]
                                <;> aesop
                              · intro j₁ j₂ hj₁ hj₂ hj₃
                                simp_all [Finset.mem_univ]
                                <;> aesop
                        rw [h₅]
                      rw [h₅]
                    _ = ((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +
                      (((d : ℕ) ^ 2 - 1 : ℕ) : ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by
                      calc
                        (∑ i : Fin ((d : ℕ) ^ 2), (((d : ℂ) - 1 / (d : ℂ)) ^ 2 +
                            ∑ j in (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,
                            (-(1 : ℂ) / (d : ℂ)) ^ 2))\n
                          = ∑ i : Fin ((d : ℕ) ^ 2), (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +\n
                            ∑ i : Fin ((d : ℕ) ^ 2),\n
                            ∑ j in (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,\n
                            (-(1 : ℂ) / (d : ℂ)) ^ 2 := by\n
                            rw [Finset.sum_add_distrib]\n
                          _ = ((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +\n
                            (((d : ℕ) ^ 2 : ℕ) * (((d : ℕ) ^ 2 - 1 : ℕ)) : ℂ) *\n
                            ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by\n
                            calc\n
                              ∑ i : Fin ((d : ℕ) ^ 2), (((d : ℂ) - 1 / (d : ℂ)) ^ 2) =\n
                                ((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) := by\n
                                  simp [Finset.sum_const, nsmul_eq_mul]\n
                              ∑ i : Fin ((d : ℕ) ^ 2), ∑ j in\n
                                (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,\n
                                (-(1 : ℂ) / (d : ℂ)) ^ 2 =\n
                                (((d : ℕ) ^ 2 : ℕ) * (((d : ℕ) ^ 2 - 1 : ℕ)) : ℂ) *\n
                                ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by\n
                                  calc\n
                                    ∑ i : Fin ((d : ℕ) ^ 2), ∑ j in\n
                                      (Finset.univ : Finset (Fin ((d : ℕ) ^ 2))).erase i,\n
                                      (-(1 : ℂ) / (d : ℂ)) ^ 2\n
                                        = ∑ i : Fin ((d : ℕ) ^ 2), (((d : ℕ) ^ 2 - 1 : ℕ) :\n
                                            ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by\n
                                        apply Finset.sum_congr rfl\n
                                        intro i _\n
                                        simp [Finset.sum_const, nsmul_eq_mul]\n
                                        <;> norm_cast\n
                                    _ = (((d : ℕ) ^ 2 : ℕ) * (((d : ℕ) ^ 2 - 1 : ℕ)) :\n
                                    ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by\n
                                        simp [Finset.sum_const, nsmul_eq_mul]\n
                                        <;> norm_cast\n
                                    _ = (((d : ℕ) ^ 2 : ℕ) * (((d : ℕ) ^ 2 - 1 : ℕ)) :\n
                                    ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by rfl\n
                              _ = ((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +\n
                                (((d : ℕ) ^ 2 : ℕ) * (((d : ℕ) ^ 2 - 1 : ℕ)) : ℂ) *\n
                                ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by rfl\n
                          <;> norm_cast\n
                          <;> simp [mul_assoc]\n
                          <;> ring_nf\n
                  _ = ((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +\n
                    (((d : ℕ) ^ 2 - 1 : ℕ) : ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2) := by\n
                    rw [h₄]\n
              rw [h₄]\n
              -- Simplify to d⁴ - d²\n
              have h₆ : (((d : ℕ) ^ 2 : ℂ) * (((d : ℂ) - 1 / (d : ℂ)) ^ 2) +\n
                  (((d : ℕ) ^ 2) ^ 2 - (d : ℕ) ^ 2 : ℂ) * ((-(1 : ℂ) / (d : ℂ)) ^ 2)) =\n
                  ((d : ℕ) ^ 2 : ℂ) * ((d : ℕ) ^ 2 - 1 : ℂ) := by\n
                field_simp [d.ne_zero]\n
                <;> ring_nf\n
                <;> field_simp [d.ne_zero]\n
                <;> ring_nf\n
                <;> norm_cast\n
                <;> simp [pow_two, mul_assoc]\n
                <;> ring_nf\n
                <;> norm_cast\n
              rw [h₆]\n
              <;> norm_cast\n
              <;> simp [pow_two, mul_assoc]\n
              <;> ring_nf\n
              <;> norm_cast\n
        rw [h₂]
        <;> norm_cast
        <;> simp [pow_two, mul_assoc]
        <;> ring_nf
        <;> norm_cast

noncomputable def frameOperator (d : ℕ+) (X : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ) :
    Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ :=
  ((d : ℂ) / (d + 1 : ℂ)) • (X + (X.trace : ℂ) • 1)

noncomputable def frameOperatorInverse (d : ℕ+) (X : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ) :
    Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ :=
  ((d + 1 : ℂ) / (d : ℂ)) • X - (1 / (d : ℂ)) • (X.trace : ℂ) • 1

theorem frameOperator_inverse_left (d : ℕ+) (X : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ) :
    frameOperatorInverse d (frameOperator d X) = X := by
  dsimp [frameOperatorInverse, frameOperator]
  have h₁ : ((d + 1 : ℂ) / (d : ℂ)) * ((d : ℂ) / (d + 1 : ℂ)) = 1 := by
    field_simp [d.ne_zero]
    <;> ring
  have h₂ : (frameOperator d X).trace = (d : ℂ) * (X.trace : ℂ) := by
    simp [frameOperatorInverse, frameOperator, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_one]
    field_simp [d.ne_zero]
    <;> ring_nf
  -- Direct entry-wise proof
  have h₃ : ∀ (i j : Fin (d : ℕ)), (frameOperatorInverse d (frameOperator d X)) i j = X i j := by
    intro i j
    have h₄ : (frameOperator d X) i j =
        ((d : ℂ) / (d + 1 : ℂ)) * (if i = j then (X i j : ℂ) + (X.trace : ℂ) else X i j) := by
      dsimp [frameOperator]
      have h₄₁ : (X + (X.trace : ℂ) • 1) i j = if i = j then (X i j : ℂ) + (X.trace : ℂ) else X i j := by
        by_cases h : i = j
        · subst h
          simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
          <;> ring_nf
        · simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, h]
        <;> ring_nf
      calc (frameOperator d X) i j =
        ((d : ℂ) / (d + 1 : ℂ)) • (X + (X.trace : ℂ) • 1) i j := by simp [frameOperator]
        _ = ((d : ℂ) / (d + 1 : ℂ)) * (X + (X.trace : ℂ) • 1) i j := by simp [Matrix.smul_apply]
        _ = ((d : ℂ) / (d + 1 : ℂ)) * (if i = j then (X i j : ℂ) + (X.trace : ℂ) else X i j) := by rw [h₄₁]
    calc (frameOperatorInverse d (frameOperator d X)) i j
      = ((d + 1 : ℂ) / (d : ℂ)) * (frameOperator d X) i j - (1 / (d : ℂ)) * ((frameOperator d X).trace : ℂ) * (if i = j then 1 else 0) := by
        rw [frameOperatorInverse]
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
        <;> simp_all [Matrix.one_apply]
        <;> ring_nf
        <;> norm_num at *
        <;> linarith
      _ = ((d + 1 : ℂ) / (d : ℂ)) * (((d : ℂ) / (d + 1 : ℂ)) * (if i = j then (X i j : ℂ) + (X.trace : ℂ) else X i j)) - (1 / (d : ℂ)) * (X.trace : ℂ) * (if i = j then 1 else 0) := by
        rw [h₄]
        <;> ring_nf
      _ = 1 * (if i = j then (X i j : ℂ) + (X.trace : ℂ) else X i j) - (X.trace : ℂ) * (if i = j then 1 else 0) := by
        field_simp [d.ne_zero]
        <;> ring_nf
        <;> simp_all [h₁]
        <;> norm_num
        <;> linarith
      _ = X i j := by
        by_cases h : i = j
        · simp [h]
        <;> field_simp [d.ne_zero]
        <;> ring_nf
        <;> norm_num
        <;> linarith
        · simp [h]
        <;> field_simp [d.ne_zero]
        <;> ring_nf
        <;> norm_num
        <;> linarith
  -- Lift entry-wise equality to matrix equality
  apply Matrix.ext
  intro i j
  exact h₃ i j

end Imscribing.Millennium.DualFrameMajor