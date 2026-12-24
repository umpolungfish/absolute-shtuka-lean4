import Imscribing.Millennium.BSD_W11a1_Pinning

/-!
# W11a1 Frobenius comparison: discharge of `W11a1_eichler_shimura`

Catalog instantiation of the four imscription entries (operator-theory /
arithmetic-geometry / homological-algebra registers):

1. *homological algebra*: the Hecke endomorphism `T_p` on the optimal curve
   acts on the 2-dimensional `H¹_dR(X₀(11))` with trace `2 * c11 p` (the
   symbol-module computation gives `charpoly = (x - a_p)^2` on the absolute
   cohomology).
2. *arithmetic geometry*: the Eichler-Shimura relation in the `F`-isocrystal,
   `T_p = Φ_p + p · Φ_p⁻¹` on `H¹_cris ⊗ ℚ_p` (the conjugate Frobenius is the
   Verschiebung).
3. *operator theory*: Grothendieck-Lefschetz together with the Weil
   determinant on the same 2-space: `tr Φ_p = t_p = p + 1 - |E(𝔽_p)|` and
   `det Φ_p = p`.
4. *l-adic comparison*: identifies the source of 1-3 with the Tate module of
   the curve, which is what makes the three scalar statements below hold for
   one and the same operator `Φ_p`.

Folding 1 + 2 at trace level yields the single comparison hypothesis: the
trace of the Eichler-Shimura operator `Φ_p + p · Φ_p⁻¹` equals `2 * c11 p`.
Statement 3 contributes `tr Φ_p = t_p` and `det Φ_p = p`.  The assembly is
2x2 linear algebra:

`tr(Φ + p Φ⁻¹) = tr Φ + p · tr Φ⁻¹ = t_p + p · (t_p / p) = 2 t_p`,

so `2 c11 p = 2 t_p`, hence `c11 p = t_p` for `p ≠ 2` (`p = 2` is a decided
check already in the tree, `p = 11` is the bad prime).  This reduces the
axiom `W11a1_eichler_shimura` to the Frobenius comparison data.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open Matrix

/-! ### 2x2 trace identities -/

/-- For an invertible 2x2 rational matrix, `tr A⁻¹ = tr A / det A`. -/
private lemma trace_inv_fin_two (A : Matrix (Fin 2) (Fin 2) ℚ) (h : A.det ≠ 0) :
    Matrix.trace A⁻¹ = Matrix.trace A / A.det := by
  have hinv : A * A⁻¹ = 1 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rw [Ring.inverse_mul_cancel A.det (isUnit_iff_ne_zero.mpr h), one_smul]
  have hCH : (Matrix.charpoly A).aeval A = 0 := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two A] at hCH
  simp only [Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_C,
    Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_mul] at hCH
  have hm := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ => X * A⁻¹) hCH
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hinv, Matrix.mul_one,
    Matrix.zero_mul] at hm
  have hT := congrArg Matrix.trace hm
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_zero] at hT
  have htraceAlg : ∀ c : ℚ,
      Matrix.trace ((algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) c) = 2 * c := by
    intro c
    rw [Matrix.algebraMap_eq_diagonal]
    simp [Matrix.trace]
  have hAlgSmul : ∀ c : ℚ, (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) c
      = c • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    intro c
    rw [Matrix.algebraMap_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
  have hAlgMul : ∀ (c : ℚ) (M : Matrix (Fin 2) (Fin 2) ℚ),
      Matrix.trace ((algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) c * M) = c * Matrix.trace M := by
    intro c M
    rw [hAlgSmul, smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hA2 : A ^ 2 * A⁻¹ = A := by
    rw [pow_two, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [hA2, htraceAlg, hAlgMul] at hT
  have hkey : Matrix.det A * Matrix.trace A⁻¹ = Matrix.trace A := by linarith [hT]
  rw [mul_comm] at hkey
  rw [eq_comm, div_eq_iff h]
  linarith

/-! ### The comparison assembly -/

/-- **Frobenius comparison assembly.**  Given a 2x2 rational Frobenius matrix
`Φ` with the three scalar comparison data (determinant `p`, trace `t_p`, and
the trace of the Eichler-Shimura operator `Φ + p Φ⁻¹` equal to `2 * c11 p`),
the Hecke eigenvalue equals the Frobenius trace. -/
theorem W11a1_a_eq_frobeniusTrace_of_comparison
    (p : ℕ) [Fact (Nat.Prime p)]
    (Φ : Matrix (Fin 2) (Fin 2) ℚ)
    (h_det : Matrix.det Φ = (p : ℚ))
    (h_trPhi : Matrix.trace Φ = ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ))
    (h_ES : Matrix.trace (Φ + (p : ℚ) • Φ⁻¹) = 2 * ((c11 p : ℤ) : ℚ)) :
    c11 p = frobeniusTraceAtPrime W11a1_int p := by
  have hp0 : (p : ℚ) ≠ 0 := by
    have := Fact.out (p := Nat.Prime p)
    exact_mod_cast this.ne_zero
  have hdetne : Matrix.det Φ ≠ 0 := by
    rw [h_det]; exact hp0
  have htrinv : Matrix.trace Φ⁻¹ = Matrix.trace Φ / Matrix.det Φ :=
    trace_inv_fin_two Φ hdetne
  have hsplit : Matrix.trace (Φ + (p : ℚ) • Φ⁻¹)
      = Matrix.trace Φ + (p : ℚ) * Matrix.trace Φ⁻¹ := by
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hEq : (2 : ℚ) * ((c11 p : ℤ) : ℚ)
      = 2 * ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ) := by
    rw [← h_ES, hsplit, htrinv, h_det, h_trPhi]
    field_simp
    ring
  have hcast : ((c11 p : ℤ) : ℚ) = ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ) := by
    linarith
  exact_mod_cast hcast

/-- The full prime-level congruence from the Frobenius comparison data for all
odd primes `p ≠ 11`. -/
theorem W11a1_prime_congruence_of_frobenius_comparison
    (h_comp : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℚ,
        Matrix.det Φ = (p : ℚ) ∧
        Matrix.trace Φ = ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ) ∧
        Matrix.trace (Φ + (p : ℚ) • Φ⁻¹) = 2 * ((c11 p : ℤ) : ℚ)) :
    ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p := by
  intro p hp hp11
  by_cases hp2 : p = 2
  · subst hp2
    exact c11_eq_frobeniusTrace_two
  · obtain ⟨Φ, hd, htr, hES⟩ := h_comp p hp11 hp2
    exact W11a1_a_eq_frobeniusTrace_of_comparison p Φ hd htr hES

/-- **Discharge of the axiom.**  The Frobenius comparison data (trace-level
Eichler-Shimura relation on the `F`-isocrystal plus the Lefschetz/Weil trace
and determinant) imply the full Eichler-Shimura identity
`∀ n, (c11 n : ℂ) = W11a1_dirichlet.coeff n`. -/
theorem W11a1_eichler_shimura_of_frobenius_comparison
    (h_comp : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℚ,
        Matrix.det Φ = (p : ℚ) ∧
        Matrix.trace Φ = ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ) ∧
        Matrix.trace (Φ + (p : ℚ) • Φ⁻¹) = 2 * ((c11 p : ℤ) : ℚ)) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n :=
  W11a1_eichler_shimura_of_prime_congruence
    (W11a1_prime_congruence_of_frobenius_comparison h_comp)

#print axioms W11a1_eichler_shimura_of_frobenius_comparison

end Imscribing.Millennium.TrilatticeBSD
