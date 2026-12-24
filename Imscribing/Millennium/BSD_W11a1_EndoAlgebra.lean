import Imscribing.Millennium.BSD_W11a1_ComparisonData

/-!
# W11a1 endomorphism algebra: the quadratic order of the Frobenius pair

Translation of the uniform-p catalog pieces, algebra halves:

* *Entry (e), arithmetic geometry*: the Frobenius/Verschiebung pair `F, V`
  with `FV = p·id` and `F + V = t_p·id`.  Since `V = t_p·id − F`, the pair is
  equivalent to the single quadratic relation `F (t_p·id − F) = p·id`.  The
  theorem `trace_det_of_quadratic` extracts `tr F = t_p` and `det F = p`
  from the quadratic relation plus non-scalar-ness of `F` (Frobenius is
  inseparable, hence not a scalar matrix).  This turns the pair data into
  `LefschetzWeilData`.
* *Entry (f), operator theory*: the Rosati/Weil degree form on the
  endomorphism order `ℤ[Φ]`, presented as the quadratic order with
  `Φ² = t_p Φ − p`: conjugation `ᾱ(Φ) = t_p − Φ = V`, the norm
  `deg(mΦ+n) = pm² + t_p mn + n²`, its multiplicativity, and positivity
  from kernel counting `deg(α) = |ker α| ≥ 1` for `α ≠ 0`.  Positivity of
  the norm form gives the Hasse square bound via `W11a1_hasse_of_normForm`.

The assembly from the three scalar data to the full Eichler-Shimura identity
is closed in `BSD_W11a1_ComparisonData`; what remains geometric input after
this module is exactly: the Frobenius pair with the two identities and
non-scalar-ness, the kernel-counting equality, and the Eichler-Shimura trace
relation `tr(Φ + p Φ⁻¹) = 2 · c11 p`.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open Matrix

/-! ## Entry (e): the quadratic relation gives trace and determinant -/

private theorem det_of_quad_sum (F : Matrix (Fin 2) (Fin 2) ℚ) (t p : ℚ)
    (e00 : F 0 0 * (t - F 0 0) - F 0 1 * F 1 0 = p)
    (hst : t = F 0 0 + F 1 1) :
    F 0 0 * F 1 1 - F 0 1 * F 1 0 = p := by
  have h : F 0 0 * (t - F 0 0) = F 0 0 * F 1 1 := by rw [hst]; ring
  linarith [e00, h]

/-- A 2×2 rational matrix satisfying the quadratic relation
`F · (t·id − F) = p·id` which is not a scalar matrix has trace `t` and
determinant `p`. -/
theorem trace_det_of_quadratic
    (F : Matrix (Fin 2) (Fin 2) ℚ) (t p : ℚ)
    (hquad : ∀ i j : Fin 2,
      (F * (((Matrix.diagonal fun _ : Fin 2 => t :
        Matrix (Fin 2) (Fin 2) ℚ)) - F)) i j
        = (Matrix.diagonal fun _ : Fin 2 => p) i j)
    (hnonscalar : ¬ (F 0 1 = 0 ∧ F 1 0 = 0 ∧ F 0 0 = F 1 1)) :
    Matrix.trace F = t ∧ Matrix.det F = p := by
  -- the four entry equations, from the pointwise quadratic relation
  have e00 : F 0 0 * (t - F 0 0) - F 0 1 * F 1 0 = p := by
    have h := hquad 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.diagonal_apply, if_pos (rfl : (0 : Fin 2) = 0),
      if_neg (by decide : ¬((1 : Fin 2) = 0)), if_pos (rfl : (1 : Fin 2) = 1),
      if_neg (by decide : ¬((0 : Fin 2) = 1)), reduceIte, zero_sub, mul_neg] at h
    linarith [h]
  have e01 : F 0 1 * (t - F 0 0 - F 1 1) = 0 := by
    have h := hquad 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.diagonal_apply, if_pos (rfl : (0 : Fin 2) = 0),
      if_neg (by decide : ¬((1 : Fin 2) = 0)), if_pos (rfl : (1 : Fin 2) = 1),
      if_neg (by decide : ¬((0 : Fin 2) = 1)), reduceIte, zero_sub, mul_neg] at h
    have br : F 0 1 * (t - F 0 0 - F 1 1)
        = F 0 1 * (t - F 1 1) - F 0 0 * F 0 1 := by ring
    linarith [h, br]
  have e10 : F 1 0 * (t - F 0 0 - F 1 1) = 0 := by
    have h := hquad 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.diagonal_apply, if_pos (rfl : (0 : Fin 2) = 0),
      if_neg (by decide : ¬((1 : Fin 2) = 0)), if_pos (rfl : (1 : Fin 2) = 1),
      if_neg (by decide : ¬((0 : Fin 2) = 1)), reduceIte, zero_sub, mul_neg] at h
    have br : F 1 0 * (t - F 0 0 - F 1 1)
        = F 1 0 * (t - F 0 0) - F 1 1 * F 1 0 := by ring
    linarith [h, br]
  have e11 : F 1 1 * (t - F 1 1) - F 1 0 * F 0 1 = p := by
    have h := hquad 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.diagonal_apply, if_pos (rfl : (0 : Fin 2) = 0),
      if_neg (by decide : ¬((1 : Fin 2) = 0)), if_pos (rfl : (1 : Fin 2) = 1),
      if_neg (by decide : ¬((0 : Fin 2) = 1)), reduceIte, zero_sub, mul_neg] at h
    linarith [h]
  by_cases hbc : F 0 1 = 0 ∧ F 1 0 = 0
  · -- diagonal case: F = diag(a, d) with a ≠ d, both roots of x² − tx + p
    obtain ⟨hb0, hc0⟩ := hbc
    have hne : F 0 0 ≠ F 1 1 := fun hcon => hnonscalar ⟨hb0, hc0, hcon⟩
    have h1 : F 0 0 * (t - F 0 0) = p := by
      have hz : F 0 1 * F 1 0 = 0 := by rw [hb0, zero_mul]
      linarith [e00, hz]
    have h2 : F 1 1 * (t - F 1 1) = p := by
      have hz : F 1 0 * F 0 1 = 0 := by rw [hc0, zero_mul]
      linarith [e11, hz]
    have hexp : (F 0 0 - F 1 1) * (t - F 0 0 - F 1 1)
        = F 0 0 * (t - F 0 0) - F 1 1 * (t - F 1 1) := by ring
    have hzero : (F 0 0 - F 1 1) * (t - F 0 0 - F 1 1) = 0 := by
      rw [hexp]; linarith [h1, h2]
    have hst : t = F 0 0 + F 1 1 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd (by linarith : F 0 0 = F 1 1) hne
      · linarith
    refine ⟨by simp only [Matrix.trace_fin_two]; linarith, ?_⟩
    rw [Matrix.det_fin_two, hb0, hc0]
    simp only [mul_zero, zero_mul, sub_zero]
    linarith [det_of_quad_sum F t p e00 hst]
  · -- off-diagonal case: a nonzero off-diagonal entry forces s = t
    rcases not_and_or.mp hbc with hb | hc
    · have hst : t = F 0 0 + F 1 1 := by
        rcases mul_eq_zero.mp e01 with h | h
        · exact absurd h hb
        · linarith
      refine ⟨by simp only [Matrix.trace_fin_two]; linarith, ?_⟩
      rw [Matrix.det_fin_two]
      exact det_of_quad_sum F t p e00 hst
    · have hst : t = F 0 0 + F 1 1 := by
        rcases mul_eq_zero.mp e10 with h | h
        · exact absurd h hc
        · linarith
      refine ⟨by simp only [Matrix.trace_fin_two]; linarith, ?_⟩
      rw [Matrix.det_fin_two]
      exact det_of_quad_sum F t p e00 hst

/-- **Entry (e) packaged:** the Frobenius/Verschiebung pair `(F, V)` with
`F V = p·id`, `V = t_p·id − F`, and `F` not a scalar matrix, yields the
Lefschetz-Weil data `det F = p`, `tr F = t_p`. -/
theorem W11a1_lefschetzWeil_of_frobeniusPair (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin 2) (Fin 2) ℚ)
    (hpair : ∀ i j : Fin 2,
      (F * (((Matrix.diagonal fun _ : Fin 2 =>
          ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ)) - F)) i j
        = (Matrix.diagonal fun _ : Fin 2 => ((p : ℤ) : ℚ)) i j)
    (hnonscalar : ¬ (F 0 1 = 0 ∧ F 1 0 = 0 ∧ F 0 0 = F 1 1)) :
    LefschetzWeilData p F := by
  have h := trace_det_of_quadratic F _ _ hpair hnonscalar
  exact ⟨h.2, h.1⟩

/-! ## Entry (f): the Rosati/Weil degree form on the quadratic order -/

/-- The quadratic order of the Frobenius: elements are pairs `(m, n)`
standing for `mΦ + n` in `ℤ[Φ]/(Φ² − tΦ + p)`, i.e. `Φ² = tΦ − p`. -/
abbrev QuadElt := ℤ × ℤ

/-- Multiplication in `ℤ[Φ]` with `Φ² = tΦ − p`:
`(mΦ + n)(m'Φ + n') = (t mm' + mn' + m'n)Φ + (nn' − p mm')`. -/
def quadMul (t p : ℤ) : QuadElt → QuadElt → QuadElt
  | (m, n), (m', n') => (t * m * m' + m * n' + m' * n, n * n' - p * m * m')

/-- Rosati conjugation: `ᾱ = m(t − Φ) + n = (−m)Φ + (tm + n)`, i.e. the
conjugate of `Φ` is the Verschiebung `V = t·id − Φ`. -/
def quadConj (t : ℤ) : QuadElt → QuadElt
  | (m, n) => (-m, t * m + n)

/-- The Rosati/Weil degree form: `deg(mΦ + n) = p m² + t mn + n²`,
equivalently `α ᾱ`. -/
def quadNorm (t p : ℤ) : QuadElt → ℤ
  | (m, n) => p * m * m + t * m * n + n * n

theorem quadNorm_eq (t p : ℤ) (α : QuadElt) :
    quadNorm t p α = (quadMul t p α (quadConj t α)).2 := by
  cases α with
  | mk m n => simp only [quadMul, quadConj, quadNorm]; ring

/-- Rosati conjugation is an anti-automorphism of the quadratic order. -/
theorem quadConj_mul (t p : ℤ) (α β : QuadElt) :
    quadConj t (quadMul t p α β) = quadMul t p (quadConj t α) (quadConj t β) := by
  cases α with
  | mk m n =>
    cases β with
    | mk m' n' =>
      simp only [quadMul, quadConj]
      exact Prod.ext (by ring) (by ring)

/-- The degree form is multiplicative: `deg(αβ) = deg(α) deg(β)`. -/
theorem quadNorm_mul (t p : ℤ) (α β : QuadElt) :
    quadNorm t p (quadMul t p α β) = quadNorm t p α * quadNorm t p β := by
  cases α with
  | mk m n =>
    cases β with
    | mk m' n' =>
      simp only [quadMul, quadNorm]
      ring

/-- **Entry (f) positivity:** kernel counting, `deg(α) = |ker α| ≥ 1` for
`α ≠ 0`, gives positivity of the degree form
`p m² + t_p mn + n²` for all `(m, n)`. -/
theorem W11a1_norm_pos_of_kernelCount (p : ℕ) [Fact (Nat.Prime p)]
    (h_ker : ∀ α : QuadElt, α ≠ (0, 0) →
      1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) p α) :
    ∀ m n : ℤ, (0 : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ 2 +
      ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) * (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by
  intro m n
  by_cases h : (m, n) = (0, 0)
  · rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · have h1 : 1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) p (m, n) :=
      h_ker (m, n) h
    have h2 : quadNorm (frobeniusTraceAtPrime W11a1_int p) p (m, n)
        = p * m * m + frobeniusTraceAtPrime W11a1_int p * m * n + n * n := rfl
    rw [h2] at h1
    have hz : (0 : ℤ) ≤ p * m * m + frobeniusTraceAtPrime W11a1_int p * m * n + n * n :=
      by linarith
    have h4 : (0 : ℝ) ≤
        ((p * m * m + frobeniusTraceAtPrime W11a1_int p * m * n + n * n : ℤ) : ℝ) :=
      by exact_mod_cast hz
    have h6 : ((p * m * m + frobeniusTraceAtPrime W11a1_int p * m * n + n * n : ℤ) : ℝ)
        = (p : ℝ) * (m : ℝ) ^ 2
          + ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) * (m : ℝ) * (n : ℝ)
          + (n : ℝ) ^ 2 := by
      push_cast
      ring
    linarith [h4, h6]

/-- The Hasse square bound from kernel counting: positivity of the degree
form forces `t_p² ≤ 4p` for `p ≥ 2`. -/
theorem W11a1_hasse_of_kernelCount (p : ℕ) [Fact (Nat.Prime p)] (hp2 : 2 ≤ p)
    (h_ker : ∀ α : QuadElt, α ≠ (0, 0) →
      1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) p α) :
    ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) :=
  W11a1_hasse_of_normForm p hp2 (W11a1_norm_pos_of_kernelCount p h_ker)

#print axioms W11a1_lefschetzWeil_of_frobeniusPair
#print axioms W11a1_hasse_of_kernelCount

end Imscribing.Millennium.TrilatticeBSD
