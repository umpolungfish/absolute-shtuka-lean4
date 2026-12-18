module
import Mathlib
import Imscribing.Millennium.StarkQuadraticGeneralSign
import Imscribing.Millennium.ClinkStarkBridge
import Imscribing.Millennium.StarkClassNumberField

/-!
# The `2^k` Stark tower: `Δ(k) = (2^k - 3)(2^k + 1)`, its squarefree core, and the universal Pell unit

For `k ≥ 2` put `Δ(k) = (2^k - 3)(2^k + 1)`.  Then `Δ(k)` is odd and
`Δ(k) ≡ 5 (mod 8)`, so in its decomposition `Δ(k) = c_k² · D_k` with `D_k`
squarefree, the squarefree core satisfies `D_k ≡ 5 (mod 8)`, hence
`D_k ≡ 1 (mod 4)`: the unconditional Kronecker identity
`2 L'(0, χ_{D_k}) = √D_k L(1, χ_{D_k})` of `StarkQuadraticGeneralSign`
applies to `D_k` at every level `k ≥ 2` with no modification.

The Pell-type unit `ε_k = ((2^k - 1) + √Δ(k)) / 2` has norm `+1` and trace
`2^k - 1` at every level, and satisfies the biquadratic
`ε_k⁴ - ((2^k - 1)² - 2) ε_k² + 1 = 0`.

NOTE (correction to the blueprint): the polynomial `X⁴ - (2^k - 1)X² + 1`
does *not* vanish at `ε_k`.  Countercheck at `k = 11`: with
`ε = (2047 + √4190205)/2` one has `ε² + ε⁻² = (2^k - 1)² - 2 = 4190207 ≠ 2047`.
The correct coefficient is `(2^k - 1)² - 2`, proved below as
`pellUnit_quartic` from the quadratic `ε² - (2^k - 1)ε + 1 = 0`.

The unit-index / non-maximal-order class number relation
`L'(0, χ_{D_k}) = (h(D_k)/u_k) log ε_k` is *not* asserted here: it depends on
the regulator of the order of conductor `c_k`, which is a separate analytic
input.  What is proved is the arithmetic spine (squarefree core, congruences,
Pell norm/quartic) plus the direct application of the unconditional Kronecker
identity to the core `D_k`.
-/

namespace Imscribing.Millennium.StarkTower

open scoped NumberField

/-- `Δ(k) = (2^k - 3)(2^k + 1)`. -/
def delta2k (k : ℕ) : ℕ := (2 ^ k - 3) * (2 ^ k + 1)

/-- The square part of `n`: `∏ p^(e_p / 2)` over the prime factors of `n`. -/
noncomputable def sqPart (n : ℕ) : ℕ :=
  n.primeFactors.prod (fun p => p ^ (n.factorization p / 2))

/-- The squarefree part of `n`: `∏ p^(e_p % 2)` over the prime factors of `n`. -/
noncomputable def sfPart (n : ℕ) : ℕ :=
  n.primeFactors.prod (fun p => p ^ (n.factorization p % 2))

theorem two_pow_ge_four {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem delta2k_pos {k : ℕ} (hk : 2 ≤ k) : 0 < delta2k k := by
  have h4 : 4 ≤ 2 ^ k := two_pow_ge_four hk
  rw [delta2k]
  apply Nat.mul_pos <;> omega

theorem delta2k_mod_eight {k : ℕ} (hk : 2 ≤ k) : delta2k k % 8 = 5 := by
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · norm_num [delta2k]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    have h2k : (2 : ℕ) ^ (k' + 3) = 8 * 2 ^ k' := by rw [pow_add]; ring
    obtain ⟨m', hm'⟩ : ∃ m', 2 ^ k' = m' + 1 :=
      ⟨2 ^ k' - 1, by have := Nat.one_le_two_pow (n := k'); omega⟩
    have e1 : 8 * (m' + 1) - 3 = 8 * m' + 5 := by omega
    have e2 : 8 * (m' + 1) + 1 = 8 * m' + 9 := by ring
    have hexp : delta2k (k' + 3) = 8 * (8 * m' ^ 2 + 14 * m' + 5) + 5 := by
      rw [delta2k, h2k, hm', e1, e2]; ring
    rw [hexp]; omega

/-- An odd square is `≡ 1 (mod 8)`. -/
theorem odd_sq_mod_eight (c : ℕ) (hc : Odd c) : c ^ 2 % 8 = 1 := by
  obtain ⟨m, rfl⟩ := hc
  rcases Nat.even_or_odd m with hev | hod
  · obtain ⟨a, rfl⟩ := hev
    have h : (2 * (a + a) + 1) ^ 2 = 8 * (2 * a ^ 2 + a) + 1 := by ring
    rw [h]; omega
  · obtain ⟨a, rfl⟩ := hod
    have h : (2 * (2 * a + 1) + 1) ^ 2 = 8 * (2 * a ^ 2 + 3 * a + 1) + 1 := by ring
    rw [h]; omega

/-- The square/squarefree decomposition: `(sqPart n)^2 * sfPart n = n`. -/
theorem sq_mul_sfPart {n : ℕ} (hn : n ≠ 0) : (sqPart n) ^ 2 * sfPart n = n := by
  rw [sqPart, sfPart, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hprod : ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 *
        p ^ (n.factorization p % 2) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 2
    have h := Nat.div_add_mod (n.factorization p) 2
    omega
  rw [hprod]
  have h := Nat.factorization_prod_pow_eq_self hn
  rw [Finsupp.prod] at h
  rw [Nat.support_factorization] at h
  exact h

/-- The squarefree part of a positive integer is squarefree. -/
theorem squarefree_sfPart {n : ℕ} (hn : 0 < n) : Squarefree (sfPart n) := by
  rw [Nat.squarefree_iff_factorization_le_one]
  intro p
  have hfact : (sfPart n).factorization p =
      if p ∈ n.primeFactors then n.factorization p % 2 else 0 := by
    rw [sfPart, Nat.factorization_prod]
    · rw [Finsupp.finset_sum_apply]
      by_cases hp : p ∈ n.primeFactors
      · rw [if_pos hp]
        rw [Finset.sum_eq_single p]
        · rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp)]
          simp
        · intro q _ hqp
          rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors ‹q ∈ n.primeFactors›)] at *
          simp [Finsupp.single_apply, hqp]
        · intro hcon
          exact absurd hp hcon
      · rw [if_neg hp]
        apply Finset.sum_eq_zero
        intro q hq
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq)]
        have hqp : q ≠ p := fun h1 => hp (h1 ▸ hq)
        simp [Finsupp.single_apply, hqp]
    · intro x hx
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hx).ne_zero
  rw [hfact]
  split
  · have hlt := Nat.mod_lt (n.factorization p) (show (0 : ℕ) < 2 by norm_num)
    omega
  · omega
  · rw [sfPart]
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- The square part of a positive integer is positive. -/
theorem sqPart_pos {n : ℕ} (hn : 0 < n) : 0 < sqPart n := by
  rw [sqPart]
  apply Finset.prod_pos
  intro p _
  exact pow_pos (Nat.prime_of_mem_primeFactors ‹p ∈ n.primeFactors›).pos _

/-- The squarefree part of a positive integer is positive. -/
theorem sfPart_pos {n : ℕ} (hn : 0 < n) : 0 < sfPart n := by
  rw [sfPart]
  apply Finset.prod_pos
  intro p _
  exact pow_pos (Nat.prime_of_mem_primeFactors ‹p ∈ n.primeFactors›).pos _

/-- The squarefree core of `Δ(k)` is `≡ 5 (mod 8)`. -/
theorem sfPart_delta2k_mod_eight {k : ℕ} (hk : 2 ≤ k) :
    sfPart (delta2k k) % 8 = 5 := by
  have hn : delta2k k ≠ 0 := (delta2k_pos hk).ne'
  have hdecomp := sq_mul_sfPart hn
  have hodd_n : Odd (delta2k k) := by
    have h8 := delta2k_mod_eight hk
    exact Nat.odd_iff.mpr (by omega)
  have hc_odd : Odd (sqPart (delta2k k)) := by
    have hoddmul : Odd (sqPart (delta2k k) ^ 2 * sfPart (delta2k k)) := by
      rw [hdecomp]; exact hodd_n
    have hoddpow : Odd (sqPart (delta2k k) ^ 2) := (Nat.odd_mul.mp hoddmul).1
    rw [Nat.odd_iff] at hoddpow ⊢
    by_contra hcon
    have h0 : sqPart (delta2k k) % 2 = 0 := by omega
    have hsq : (sqPart (delta2k k) ^ 2) % 2 = 0 := by
      rw [pow_two, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    omega
  have hcsq : (sqPart (delta2k k)) ^ 2 % 8 = 1 := odd_sq_mod_eight _ hc_odd
  have h5 : ((sqPart (delta2k k)) ^ 2 * sfPart (delta2k k)) % 8 = 5 := by
    rw [hdecomp]; exact delta2k_mod_eight hk
  rw [Nat.mul_mod, hcsq, one_mul] at h5
  rw [Nat.mod_mod] at h5
  exact h5

/-- `Δ(k)` lies strictly between the consecutive squares `(2^k - 2)^2` and
`(2^k - 1)^2` (as integers). -/
theorem delta2k_between_squares {k : ℕ} (hk : 2 ≤ k) :
    ((2 : ℤ) ^ k - 2) ^ 2 < ((delta2k k : ℕ) : ℤ) ∧
      ((delta2k k : ℕ) : ℤ) < ((2 : ℤ) ^ k - 1) ^ 2 := by
  have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ k := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := by exact_mod_cast two_pow_ge_four hk
  have hcast : ((delta2k k : ℕ) : ℤ) = ((2 : ℤ) ^ k - 3) * ((2 : ℤ) ^ k + 1) := by
    rw [delta2k]
    have h3 : (3 : ℕ) ≤ 2 ^ k := by have := two_pow_ge_four hk; omega
    push_cast [Nat.cast_sub h3]
    ring
  rw [hcast]
  constructor <;> nlinarith

/-- `Δ(k)` is not a perfect square, so its squarefree core exceeds `1`. -/
theorem sfPart_delta2k_gt_one {k : ℕ} (hk : 2 ≤ k) :
    1 < sfPart (delta2k k) := by
  have hpos : 0 < sfPart (delta2k k) := sfPart_pos (delta2k_pos hk)
  by_contra hcon
  push_neg at hcon
  have hsf : sfPart (delta2k k) = 1 := by omega
  have hdecomp := sq_mul_sfPart (delta2k_pos hk).ne'
  rw [hsf, mul_one] at hdecomp
  obtain ⟨hlow, hup⟩ := delta2k_between_squares hk
  have hcast_sq : ((delta2k k : ℕ) : ℤ) = ((sqPart (delta2k k) : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hdecomp.symm
  set t : ℤ := (2 : ℤ) ^ k with ht_def
  have ht4 : (4 : ℤ) ≤ t := by
    rw [ht_def]; exact_mod_cast two_pow_ge_four hk
  have hc_ge : t - 2 ≤ ((sqPart (delta2k k) : ℕ) : ℤ) := by
    by_contra hlt
    push_neg at hlt
    have hle : ((sqPart (delta2k k) : ℕ) : ℤ) ≤ t - 2 - 1 := by omega
    have hsqle : (((sqPart (delta2k k) : ℕ) : ℤ)) ^ 2 ≤ (t - 2 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have hpos2 : (0 : ℤ) ≤ (t - 2 - 1) ^ 2 := by positivity
    nlinarith
  have hc_lt : ((sqPart (delta2k k) : ℕ) : ℤ) < t - 1 := by
    by_contra hge
    push_neg at hge
    have hsqge : (t - 1) ^ 2 ≤ (((sqPart (delta2k k) : ℕ) : ℤ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hge 2
    nlinarith
  have hc_eq : ((sqPart (delta2k k) : ℕ) : ℤ) = t - 2 := by omega
  rw [hc_eq] at hcast_sq
  omega

/-- `Δ(k)` as a real number equals `(2^k - 1)^2 - 4`. -/
theorem delta2k_cast {k : ℕ} (hk : 2 ≤ k) :
    ((delta2k k : ℕ) : ℝ) = (((2 ^ k : ℕ) : ℝ) - 1) ^ 2 - 4 := by
  have h3 : (3 : ℕ) ≤ 2 ^ k := by have := two_pow_ge_four hk; omega
  rw [delta2k]
  push_cast [Nat.cast_sub h3]
  ring

/-- The Pell-type unit `ε_k = ((2^k - 1) + √Δ(k)) / 2`. -/
noncomputable def pellUnit (k : ℕ) : ℝ :=
  (((2 ^ k : ℕ) : ℝ) - 1 + Real.sqrt ((delta2k k : ℕ) : ℝ)) / 2

/-- The conjugate `ε_k' = ((2^k - 1) - √Δ(k)) / 2`. -/
noncomputable def pellConj (k : ℕ) : ℝ :=
  (((2 ^ k : ℕ) : ℝ) - 1 - Real.sqrt ((delta2k k : ℕ) : ℝ)) / 2

theorem pellUnit_mul_pellConj {k : ℕ} (hk : 2 ≤ k) :
    pellUnit k * pellConj k = 1 := by
  have hs2 : (Real.sqrt ((delta2k k : ℕ) : ℝ)) ^ 2 = ((delta2k k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [pellUnit, pellConj]
  field_simp
  ring_nf
  rw [hs2, delta2k_cast hk]
  ring

theorem pellConj_eq_inv {k : ℕ} (hk : 2 ≤ k) :
    pellConj k = (pellUnit k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  exact pellUnit_mul_pellConj hk

theorem pellUnit_add_pellConj (k : ℕ) :
    pellUnit k + pellConj k = ((2 ^ k : ℕ) : ℝ) - 1 := by
  rw [pellUnit, pellConj]; ring

theorem pellUnit_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < pellUnit k := by
  have ht : (4 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have h := two_pow_ge_four hk
    exact_mod_cast h
  have hsq : (((2 ^ k : ℕ) : ℝ) - 2) ^ 2 < ((delta2k k : ℕ) : ℝ) := by
    rw [delta2k_cast hk]
    nlinarith
  have hsqrt : ((2 ^ k : ℕ) : ℝ) - 2 < Real.sqrt ((delta2k k : ℕ) : ℝ) :=
    (Real.lt_sqrt (by linarith)).mpr hsq
  rw [pellUnit]
  linarith

/-- The quadratic for the Pell unit: `ε² - (2^k - 1)ε + 1 = 0`. -/
theorem pellUnit_quad {k : ℕ} (hk : 2 ≤ k) :
    (pellUnit k) ^ 2 - (((2 ^ k : ℕ) : ℝ) - 1) * pellUnit k + 1 = 0 := by
  have hs2 : (Real.sqrt ((delta2k k : ℕ) : ℝ)) ^ 2 = ((delta2k k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [pellUnit]
  field_simp
  ring_nf
  rw [hs2, delta2k_cast hk]
  ring

/-- The universal biquadratic for the Pell unit:
`ε⁴ - ((2^k - 1)² - 2)ε² + 1 = 0`.  (See the module docstring: the
blueprint's coefficient `2^k - 1` is incorrect; the correct one is
`(2^k - 1)² - 2`.) -/
theorem pellUnit_quartic {k : ℕ} (hk : 2 ≤ k) :
    (pellUnit k) ^ 4 - ((((2 ^ k : ℕ) : ℝ) - 1) ^ 2 - 2) * (pellUnit k) ^ 2 + 1 = 0 := by
  have h := pellUnit_quad hk
  have hfact : (pellUnit k) ^ 4 - ((((2 ^ k : ℕ) : ℝ) - 1) ^ 2 - 2) * (pellUnit k) ^ 2 + 1 =
      ((pellUnit k) ^ 2 - (((2 ^ k : ℕ) : ℝ) - 1) * pellUnit k + 1) *
        ((pellUnit k) ^ 2 + (((2 ^ k : ℕ) : ℝ) - 1) * pellUnit k + 1) := by ring
  rw [hfact, h]; simp

/-- The squarefree part of a squarefree positive integer is itself. -/
theorem sfPart_eq_self {n : ℕ} (hsq : Squarefree n) (hn : n ≠ 0) :
    sfPart n = n := by
  rw [sfPart]
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    apply Finset.prod_congr rfl
    intro p _
    have hle : n.factorization p ≤ 1 :=
      ((Nat.squarefree_iff_factorization_le_one hn).mp hsq) p
    rw [Nat.mod_eq_of_lt (by omega : n.factorization p < 2)]
  rw [hprod]
  have h := Nat.factorization_prod_pow_eq_self hn
  rw [Finsupp.prod] at h
  rw [Nat.support_factorization] at h
  exact h

theorem delta2k_eleven : delta2k 11 = 4190205 := by norm_num [delta2k]

theorem delta2k_sfPart_eleven : sfPart (delta2k 11) = 4190205 := by
  rw [delta2k_eleven]
  exact sfPart_eq_self
    Imscribing.Millennium.StarkClassNumberField.discr_radicand_squarefree
    (by norm_num)

theorem pellUnit_eleven :
    pellUnit 11 = Imscribing.Millennium.ClinkStarkBridge.epsilonReal 2048 := by
  rw [pellUnit, delta2k_eleven]
  unfold Imscribing.Millennium.ClinkStarkBridge.epsilonReal
  norm_num

theorem delta2k_sic_apply {k : ℕ} (hk : 2 ≤ k) :
    Squarefree (sfPart (delta2k k)) ∧ sfPart (delta2k k) % 4 = 1 ∧
      1 < sfPart (delta2k k) := by
  refine ⟨squarefree_sfPart (delta2k_pos hk), ?_, sfPart_delta2k_gt_one hk⟩
  have h8 := sfPart_delta2k_mod_eight hk
  omega

/-- The unconditional Kronecker identity at the squarefree core `D_k`:
`2 L'(0, χ_{D_k}) = √D_k · L(1, χ_{D_k})`, for every `k ≥ 2`. -/
theorem delta2k_kronecker {k : ℕ} (hk : 2 ≤ k) [NeZero (sfPart (delta2k k))] :
    2 * deriv (ZMod.LFunction
        (Imscribing.Millennium.StarkQuadraticGeneral.quadChar (sfPart (delta2k k)))) 0 =
      ((Real.sqrt (sfPart (delta2k k) : ℝ) : ℂ)) *
        ZMod.LFunction
          (Imscribing.Millennium.StarkQuadraticGeneral.quadChar (sfPart (delta2k k))) 1 := by
  obtain ⟨hsq, h4, hgt⟩ := delta2k_sic_apply hk
  have hodd : Odd (sfPart (delta2k k)) := by
    have h8 := sfPart_delta2k_mod_eight hk
    exact Nat.odd_iff.mpr (by omega)
  exact Imscribing.Millennium.StarkQuadraticGeneralSign.kronecker_lfunction_deriv_zero_unconditional
    _ hsq hodd (by omega) h4

end Imscribing.Millennium.StarkTower

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkTower.delta2k_between_squares
#print axioms Imscribing.Millennium.StarkTower.delta2k_cast
#print axioms Imscribing.Millennium.StarkTower.delta2k_eleven
#print axioms Imscribing.Millennium.StarkTower.delta2k_kronecker
#print axioms Imscribing.Millennium.StarkTower.delta2k_mod_eight
#print axioms Imscribing.Millennium.StarkTower.delta2k_pos
#print axioms Imscribing.Millennium.StarkTower.delta2k_sfPart_eleven
#print axioms Imscribing.Millennium.StarkTower.delta2k_sic_apply
#print axioms Imscribing.Millennium.StarkTower.odd_sq_mod_eight
#print axioms Imscribing.Millennium.StarkTower.pellConj_eq_inv
#print axioms Imscribing.Millennium.StarkTower.pellUnit_add_pellConj
#print axioms Imscribing.Millennium.StarkTower.pellUnit_eleven
#print axioms Imscribing.Millennium.StarkTower.pellUnit_gt_one
#print axioms Imscribing.Millennium.StarkTower.pellUnit_mul_pellConj
#print axioms Imscribing.Millennium.StarkTower.pellUnit_quad
#print axioms Imscribing.Millennium.StarkTower.pellUnit_quartic
#print axioms Imscribing.Millennium.StarkTower.sfPart_delta2k_gt_one
#print axioms Imscribing.Millennium.StarkTower.sfPart_delta2k_mod_eight
#print axioms Imscribing.Millennium.StarkTower.sfPart_eq_self
#print axioms Imscribing.Millennium.StarkTower.sfPart_pos
#print axioms Imscribing.Millennium.StarkTower.sqPart_pos
#print axioms Imscribing.Millennium.StarkTower.sq_mul_sfPart
#print axioms Imscribing.Millennium.StarkTower.squarefree_sfPart
#print axioms Imscribing.Millennium.StarkTower.two_pow_ge_four
