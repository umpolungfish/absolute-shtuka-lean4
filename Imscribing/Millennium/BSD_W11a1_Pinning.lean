import Imscribing.Millennium.BSD_W11a1_ModularityBridge

/-!
# W11a1 Hasse Pinning and the two-input reduction

The Eichler-Shimura congruence plus the two Hasse square bounds pin the
Hecke eigenvalue `a_p = c11 p` to the Frobenius trace `t_p` for every prime
`p ≥ 17`; the primes `p ∈ {2, 3, 5, 7, 13}` are decided checks already in the
tree, and `p = 11` is the bad prime.  Consequently the single remaining
axiom `W11a1_eichler_shimura` reduces to exactly two uniform inputs:

1. the mod-`p` Eichler-Shimura congruence
   `(c11 p : ZMod p) = (frobeniusTraceAtPrime W11a1_int p : ZMod p)`
   for odd primes `p ≠ 11` (the operator identity `T_p = Φ + p·Φ⁻¹` on
   `H¹(X₀(11); 𝔽_p)` from the double-coset degeneration), and
2. the Hasse square bound, here derived from positivity of the degree form
   on the endomorphism algebra: `deg(mφ + n) = pm² + tmn + n² ≥ 0` forces
   the discriminant `t² − 4p ≤ 0`, i.e. `|t_p| ≤ 2√p`, and the same
   mechanism bounds `a_p`.

Both reductions are proved here in full; nothing is admitted.
-/

namespace Imscribing.Millennium.TrilatticeBSD

/-! ## The pinning lemma -/

/-- If two integers agree mod `p` and each has square at most `4p`, and
`p ≥ 17`, then they are equal: their difference is a nonzero multiple of `p`
of absolute value at least `p`, while the bounds give absolute value at most
`4√p < p`. -/
theorem W11a1_hasse_pinning (p : ℕ) (a t : ℤ)
    (hcong : (a : ZMod p) = (t : ZMod p))
    (ha : ((a : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ))
    (ht : ((t : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ))
    (hp17 : 17 ≤ p) : a = t := by
  by_contra hne
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpz : (0 : ℤ) < p := by omega
  have hp_nonneg : 0 ≤ (p : ℤ) := Nat.cast_nonneg p
  haveI : NeZero p := ⟨by omega⟩
  have hsub_ne : a - t ≠ 0 := sub_ne_zero.mpr hne
  have h0 : ((a - t : ℤ) : ZMod p) = 0 := by
    have e : ((a - t : ℤ) : ZMod p) = (a : ZMod p) - (t : ZMod p) :=
      map_sub (Int.castRingHom (ZMod p)) a t
    rw [e, sub_eq_zero]
    exact hcong
  have hdvd : (p : ℤ) ∣ a - t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - t) p).mp h0
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := fun h0 => hsub_ne (by rw [hk, h0, mul_zero])
  have hknn : 0 ≤ |k| := abs_nonneg k
  have hp_le : (p : ℤ) ≤ |a - t| := by
    have hp_ge : (1 : ℤ) ≤ p := by omega
    have h1 : 1 ≤ |k| := by
      by_contra hc
      push_neg at hc
      have hkz : k = 0 := abs_eq_zero.mp (by omega : |k| = 0)
      exact hk0 hkz
    have habs : |a - t| = (p : ℤ) * |k| := by
      rw [hk, abs_mul, abs_of_nonneg hp_nonneg]
    have h2 : (p : ℤ) * 1 ≤ (p : ℤ) * |k| := by nlinarith
    rw [mul_one] at h2
    rw [habs]
    exact h2
  -- real bounds
  have hsqp : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt (by linarith)
  have hsq2 : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by
    rw [mul_pow, hsqp]; ring
  have hsqrt_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have ha2 : |(a : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) :=
    by nlinarith [sq_abs (a : ℝ), ha, hsq2, abs_nonneg (a : ℝ), hsqrt_nn]
  have ht2 : |(t : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) :=
    by nlinarith [sq_abs (t : ℝ), ht, hsq2, abs_nonneg (t : ℝ), hsqrt_nn]
  have htri : |((a - t : ℤ) : ℝ)| ≤ |(a : ℝ)| + |(t : ℝ)| := by
    have e : ((a - t : ℤ) : ℝ) = (a : ℝ) - (t : ℝ) := by push_cast; ring
    rw [e]
    have h2 := abs_sub_le ((a : ℝ)) 0 ((t : ℝ))
    simpa using h2
  have hbound : (((a - t : ℤ) : ℝ)) ^ 2 ≤ 16 * (p : ℝ) := by
    have hstep1 : ((2 * Real.sqrt (p : ℝ)) + 2 * Real.sqrt (p : ℝ)) ^ 2
        = 16 * (p : ℝ) := by
      calc ((2 * Real.sqrt (p : ℝ)) + 2 * Real.sqrt (p : ℝ)) ^ 2
          = (4 * Real.sqrt (p : ℝ)) ^ 2 := by ring
        _ = 16 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
        _ = 16 * (p : ℝ) := by rw [hsqp]
    nlinarith [sq_abs ((a - t : ℤ) : ℝ), htri, ha2, ht2, hstep1,
      abs_nonneg ((a - t : ℤ) : ℝ), hsqrt_nn]
  have hlt : 16 * (p : ℝ) < (p : ℝ) ^ 2 := by
    have h17 : ((17 : ℝ)) ≤ (p : ℝ) := by exact_mod_cast hp17
    nlinarith
  have hpow : ((p : ℝ)) ^ 2 ≤ (((a - t : ℤ) : ℝ)) ^ 2 := by
    have hle : ((p : ℝ)) ≤ |((a - t : ℤ) : ℝ)| := by exact_mod_cast hp_le
    have hsq : (((a - t : ℤ) : ℝ)) ^ 2 = |((a - t : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
    nlinarith [hle, hsq, sq_abs ((a - t : ℤ) : ℝ), abs_nonneg ((a - t : ℤ) : ℝ),
      hp_nn]
  exact lt_irrefl ((p : ℝ) ^ 2)
    (lt_of_le_of_lt (le_trans hpow hbound) hlt)

/-! ## Positivity of the degree form gives the Hasse square bound -/

/-- The degree form `deg(mφ + n) = pm² + tmn + n²` on the endomorphism
algebra of the reduction is nonnegative (Rosati positivity: the degree of an
endomorphism is a count of points).  An indefinite binary quadratic form with
positive leading coefficient takes negative values exactly between its two
real roots, and the rationals meet that interval, so positivity forces the
discriminant `t² − 4p ≤ 0`. -/
theorem W11a1_hasse_of_degree_positivity
    (p : ℕ) (hp2 : 2 ≤ p)
    (t : ℤ)
    (hpos : ∀ m n : ℤ, (0 : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ 2 +
      (t : ℝ) * (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) :
    ((t : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
  by_contra hcon
  push_neg at hcon
  have hpp : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega : 0 < p)
  have hdisc : ((t : ℝ) ^ 2 - 4 * (p : ℝ)) > 0 := by
    have : 4 * (p : ℝ) < (t : ℝ) ^ 2 := by linarith
    linarith
  set s : ℝ := Real.sqrt ((t : ℝ) ^ 2 - 4 * (p : ℝ)) with hs_def
  have hs : s ^ 2 = (t : ℝ) ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt hdisc.le
  have h12 : 0 < s := Real.sqrt_pos.mpr hdisc
  -- the two roots of p x² + t x + 1
  set r₁ : ℝ := (-(t : ℝ) - s) / (2 * (p : ℝ)) with hr₁
  set r₂ : ℝ := (-(t : ℝ) + s) / (2 * (p : ℝ)) with hr₂
  have h2p : ((0 : ℝ)) < 2 * (p : ℝ) := by linarith
  have hr1_lt_r2 : r₁ < r₂ := by
    have hlt : -(t : ℝ) - s < -(t : ℝ) + s := by linarith
    rw [hr₁, hr₂, div_lt_div_iff₀ h2p h2p]
    nlinarith
  have hsum : r₁ + r₂ = -(t : ℝ) / (p : ℝ) := by
    rw [hr₁, hr₂]
    field_simp
    ring
  have hprod : r₁ * r₂ = 1 / (p : ℝ) := by
    have hcross : (-(t : ℝ) - s) * (-(t : ℝ) + s) = ((t : ℝ) ^ 2 - s ^ 2) := by ring
    rw [hr₁, hr₂, div_mul_div_comm, hcross, hs]
    field_simp [hpp.ne']
    ring
  -- a rational strictly between the roots
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hr1_lt_r2
  have hx : (p : ℝ) * (q : ℝ) ^ 2 + (t : ℝ) * (q : ℝ) + 1 < 0 := by
    have hfac : (p : ℝ) * (((q : ℝ) - r₁) * ((q : ℝ) - r₂))
        = (p : ℝ) * (q : ℝ) ^ 2 + (t : ℝ) * (q : ℝ) + 1 := by
      have he : ((q : ℝ) - r₁) * ((q : ℝ) - r₂)
          = (q : ℝ) * (q : ℝ) - (r₁ + r₂) * (q : ℝ) + r₁ * r₂ := by ring
      rw [he, hsum, hprod]
      field_simp [hpp.ne']
      ring
    have hsign : ((q : ℝ) - r₁) * ((q : ℝ) - r₂) < 0 := by
      have h1 : 0 < (q : ℝ) - r₁ := sub_pos.mpr hq₁
      have h2 : (q : ℝ) - r₂ < 0 := sub_neg.mpr hq₂
      nlinarith [h1, h2]
    rw [← hfac]
    exact mul_neg_of_pos_of_neg hpp hsign
  -- convert to integer m, n
  have hqcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hneg : (p : ℝ) * (q.num : ℝ) ^ 2 + (t : ℝ) * (q.num : ℝ) * (q.den : ℝ) +
      (q.den : ℝ) ^ 2 < 0 := by
    have hd : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.pos.ne'
    have h1 : 0 < ((q.den : ℝ)) ^ 2 := by positivity
    have e : (p : ℝ) * (q.num : ℝ) ^ 2 + (t : ℝ) * (q.num : ℝ) * (q.den : ℝ) +
        (q.den : ℝ) ^ 2 = ((q.den : ℝ)) ^ 2 *
          ((p : ℝ) * ((q : ℝ)) ^ 2 + (t : ℝ) * ((q : ℝ)) + 1) := by
      rw [hqcast]
      field_simp
    rw [e]
    exact mul_neg_of_pos_of_neg h1 hx
  exact absurd (hpos q.num q.den) (not_le.mpr hneg)

/-! ## The two-input reduction of the remaining axiom -/

/-- **Two-input reduction**: given the mod-`p` Eichler-Shimura congruence for
odd primes `p ≠ 11` and the two Hasse square bounds, `c11` matches the
Hasse-Weil Dirichlet coefficients at every index, with no admission: the
pinning handles `p ≥ 17`, the primes `2, 3, 5, 7, 13` are decided in the
tree, and `11` is the bad prime. -/
theorem W11a1_eichler_shimura_of_congruence_and_hasse
    (h_cong : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      (c11 p : ZMod p) = (frobeniusTraceAtPrime W11a1_int p : ZMod p))
    (h_a : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      ((c11 p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ))
    (h_t : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ)) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n := by
  apply W11a1_eichler_shimura_of_prime_congruence
  intro p hp hp11
  have hpP : Nat.Prime p := hp.out
  rcases Nat.lt_or_ge p 17 with hsmall | hbig
  · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
      interval_cases p <;> (try norm_num at hpP) <;> simp_all
    rcases hcases with h | h | h | h | h
    · subst h; exact c11_eq_frobeniusTrace_two
    · subst h; exact c11_eq_frobeniusTrace_three
    · subst h; exact c11_eq_frobeniusTrace_five
    · subst h; exact c11_eq_frobeniusTrace_seven
    · subst h; rw [c11_thirteen, W11a1_a13]
  · exact W11a1_hasse_pinning p (c11 p) (frobeniusTraceAtPrime W11a1_int p)
      (@h_cong p hp hp11 (by omega)) (@h_a p hp hp11) (@h_t p hp hp11) hbig

end Imscribing.Millennium.TrilatticeBSD
