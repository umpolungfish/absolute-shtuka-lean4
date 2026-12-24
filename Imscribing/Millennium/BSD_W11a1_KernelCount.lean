import Imscribing.Millennium.BSD_W11a1_Pinning
import Imscribing.Millennium.BSD_W11a1_EndoAlgebra

/-!
# W11a1 kernel counting: the Hasse bound for `t_p` from degree form positivity

The second uniform input of the pinning reduction, `h_t : t_p² ≤ 4p`, is
closed here from a single narrow geometric axiom, the kernel-counting
equality in the endomorphism order of the special fiber of `X₀(11) = E`:

* `W11a1_kernelCount`: for every prime `p ≠ 11` (good reduction) and every
  nonzero `α = mΦ + n` in `ℤ[Φ]`, the Rosati/Weil degree form satisfies
  `deg(α) = |ker α| ≥ 1`.

The algebra half is `W11a1_hasse_of_kernelCount` in `BSD_W11a1_EndoAlgebra`
(kernel counting ⟹ norm positivity ⟹ Hasse square bound, via
`W11a1_hasse_of_normForm`).  This module packages the axiom into the
`h_t` hypothesis shape consumed by `W11a1_eichler_shimura_of_congruence_and_hasse`
and states the correspondingly shrunk reduction
`W11a1_eichler_shimura_of_congruence_kernelCount`: the Eichler-Shimura
coefficient match now rests on exactly

1. the mod-`p` congruence `c11 p ≡ t_p` for odd `p ≠ 11` (entry a + b + c),
2. the Hasse bound for the form coefficients `|c11 p| ≤ 2√p` (entry d),
3. kernel counting in `ℤ[Φ]` (this module, closes `h_t`).

with the primes `2, 3, 5, 7, 13` decided in the tree and `11` the bad prime.
-/

namespace Imscribing.Millennium.TrilatticeBSD

/-- **Kernel-counting input (entry f, geometric half):** on the special fiber
of `X₀(11)` over `𝔽_p` (`p ≠ 11`, good reduction), every nonzero element
`α = mΦ + n` of the Frobenius order `ℤ[Φ]` has degree
`deg(α) = p m² + t_p mn + n² = |ker α| ≥ 1`.

This is the only point where the quadratic order meets an actual kernel
cardinality; it is what breaks the circularity `t_p² ≤ 4p ⟺ N positive
definite`. -/
axiom W11a1_kernelCount (p : ℕ) [Fact (Nat.Prime p)] (hp11 : p ≠ 11) :
    ∀ α : QuadElt, α ≠ (0, 0) →
      1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) p α

/-- The Hasse square bound for `t_p` from kernel counting, in the exact
hypothesis shape of the pinning reduction. -/
theorem W11a1_hasse_t_of_kernelCount (p : ℕ) [Fact (Nat.Prime p)] (hp11 : p ≠ 11) :
    ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) :=
  W11a1_hasse_of_kernelCount p (Nat.Prime.two_le (Fact.out (p := Nat.Prime p)))
    (W11a1_kernelCount p hp11)

/-- Kernel counting at `p = 2`, discharged directly: the trace is `-2`
    (`W11a1_a2`), and `2m² - 2mn + n² = m² + (m-n)² ≥ 1` for `(m, n) ≠ 0`. -/
theorem W11a1_kernelCount_two (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int 2) ((2 : ℕ) : ℤ) α := by
  obtain ⟨m, n⟩ := α
  have hα' : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hα (Prod.ext h.1 h.2)
  have hform : quadNorm (-2) ((2 : ℕ) : ℤ) (m, n) = m * m + (m - n) * (m - n) := by
    simp [quadNorm]
    ring
  rw [W11a1_a2, hform]
  rcases hα' with hm | hn
  · nlinarith [sq_nonneg (m - n), sq_pos_of_ne_zero hm]
  · have hn' : n ≠ 0 := hn
    have hmn : m - n ≠ 0 ∨ m ≠ 0 := by
      by_cases hm : m = 0
      · left
        rw [hm]
        simpa using hn'
      · right
        exact hm
    rcases hmn with h | h
    · nlinarith [sq_nonneg m, sq_pos_of_ne_zero h]
    · nlinarith [sq_nonneg (m - n), sq_pos_of_ne_zero h]

/-- The Hasse square bound at `p = 2`, from `W11a1_kernelCount_two`. -/
theorem W11a1_hasse_t_two :
    ((frobeniusTraceAtPrime W11a1_int 2 : ℤ) : ℝ) ^ 2 ≤ 4 * ((2 : ℕ) : ℝ) :=
  W11a1_hasse_of_kernelCount 2 (by norm_num) (W11a1_kernelCount_two)

/-- Positive definiteness from negative discriminant: if `t^2 < 4p` and
    `0 < p`, then `quadNorm t p α >= 1` for every nonzero `α`.
    The identity `4p * (pm^2 + tmn + n^2) = (2pm + tn)^2 + (4p - t^2)n^2`
    gives positivity off `(0, 0)`. -/
theorem quadNorm_pos_of_disc_neg {t p : ℤ} (hp : 0 < p) (hd : t * t < 4 * p)
    (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm t p α := by
  obtain ⟨m, n⟩ := α
  have hα' : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hα (Prod.ext h.1 h.2)
  have hform : quadNorm t p (m, n) = p * m * m + t * m * n + n * n := by
    simp [quadNorm]
  rw [hform]
  have hdisc : 0 < 4 * p - t * t := by linarith
  have h4p : 0 < 4 * p := by linarith
  have hid : 4 * p * (p * m * m + t * m * n + n * n)
      = (2 * p * m + t * n) * (2 * p * m + t * n) + (4 * p - t * t) * (n * n) := by ring
  have hsum : 0 < 4 * p * (p * m * m + t * m * n + n * n) := by
    rw [hid]
    rcases eq_or_ne n 0 with hn0 | hn0
    · subst hn0
      have hm : m ≠ 0 := by
        rcases hα' with h | h
        · exact h
        · exact absurd rfl h
      have h1 : 0 < m * m := mul_self_pos.mpr hm
      have h2 : 0 < p * p := mul_pos hp hp
      nlinarith [mul_pos h2 h1, mul_self_nonneg (2 * p * m + t * 0)]
    · have h1 : 0 <= (2 * p * m + t * n) * (2 * p * m + t * n) := mul_self_nonneg _
      have h2 : 0 < (4 * p - t * t) * (n * n) := mul_pos hdisc (mul_self_pos.mpr hn0)
      linarith
  have hpos : 0 < p * m * m + t * m * n + n * n := by
    by_contra hle
    push_neg at hle
    have hle2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h4p) hle
    linarith
  omega

/-- Kernel counting at a prime whose Frobenius trace satisfies `t^2 < 4p`. -/
theorem W11a1_kernelCount_at {p : ℕ} [Fact p.Prime] (hp : 0 < (p : ℤ))
    (hd : (frobeniusTraceAtPrime W11a1_int p) * (frobeniusTraceAtPrime W11a1_int p)
      < 4 * (p : ℤ))
    (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) ((p : ℤ)) α :=
  quadNorm_pos_of_disc_neg hp hd α hα

/-- Kernel counting at `p = 3`, from the decided trace `W11a1_a3` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_three (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 3 ⟨by norm_num⟩) ((3 : ℤ)) α := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 3 = _ := W11a1_a3
  exact W11a1_kernelCount_at (p := 3) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 3`, from `W11a1_kernelCount_three`. -/
theorem W11a1_hasse_t_three :
    ((@frobeniusTraceAtPrime W11a1_int 3 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((3 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 3 (by norm_num) (W11a1_kernelCount_three)

/-- Kernel counting at `p = 5`, from the decided trace `W11a1_a5` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_five (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩) ((5 : ℤ)) α := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 5 = _ := W11a1_a5
  exact W11a1_kernelCount_at (p := 5) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 5`, from `W11a1_kernelCount_five`. -/
theorem W11a1_hasse_t_five :
    ((@frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((5 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 5 (by norm_num) (W11a1_kernelCount_five)

/-- Kernel counting at `p = 7`, from the decided trace `W11a1_a7` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_seven (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩) ((7 : ℤ)) α := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 7 = _ := W11a1_a7
  exact W11a1_kernelCount_at (p := 7) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 7`, from `W11a1_kernelCount_seven`. -/
theorem W11a1_hasse_t_seven :
    ((@frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((7 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 7 (by norm_num) (W11a1_kernelCount_seven)

/-- Kernel counting at `p = 13`, from the decided trace `W11a1_a13` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_thirteen (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 13 ⟨by norm_num⟩) ((13 : ℤ)) α := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 13 = _ := W11a1_a13
  exact W11a1_kernelCount_at (p := 13) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 13`, from `W11a1_kernelCount_thirteen`. -/
theorem W11a1_hasse_t_thirteen :
    ((@frobeniusTraceAtPrime W11a1_int 13 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((13 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 13 (by norm_num) (W11a1_kernelCount_thirteen)

/-- Kernel counting at `p = 17`, from the decided trace `W11a1_a17` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_seventeen (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 17 ⟨by norm_num⟩) ((17 : ℤ)) α := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 17 = _ := W11a1_a17
  exact W11a1_kernelCount_at (p := 17) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 17`, from `W11a1_kernelCount_seventeen`. -/
theorem W11a1_hasse_t_seventeen :
    ((@frobeniusTraceAtPrime W11a1_int 17 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((17 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 17 (by norm_num) (W11a1_kernelCount_seventeen)

/-- Kernel counting at `p = 19`, from the decided trace `W11a1_a19` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_nineteen (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 19 ⟨by norm_num⟩) ((19 : ℤ)) α := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 19 = _ := W11a1_a19
  exact W11a1_kernelCount_at (p := 19) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 19`, from `W11a1_kernelCount_nineteen`. -/
theorem W11a1_hasse_t_nineteen :
    ((@frobeniusTraceAtPrime W11a1_int 19 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((19 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 19 (by norm_num) (W11a1_kernelCount_nineteen)

/-- Kernel counting at `p = 23`, from the decided trace `W11a1_a23` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_twenty_three (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 23 ⟨by norm_num⟩) ((23 : ℤ)) α := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 23 = _ := W11a1_a23
  exact W11a1_kernelCount_at (p := 23) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 23`, from `W11a1_kernelCount_twenty_three`. -/
theorem W11a1_hasse_t_twenty_three :
    ((@frobeniusTraceAtPrime W11a1_int 23 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((23 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 23 (by norm_num) (W11a1_kernelCount_twenty_three)

/-- Kernel counting at `p = 29`, from the decided trace `W11a1_a29` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_twenty_nine (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 29 ⟨by norm_num⟩) ((29 : ℤ)) α := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 29 = _ := W11a1_a29
  exact W11a1_kernelCount_at (p := 29) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 29`, from `W11a1_kernelCount_twenty_nine`. -/
theorem W11a1_hasse_t_twenty_nine :
    ((@frobeniusTraceAtPrime W11a1_int 29 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((29 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 29 (by norm_num) (W11a1_kernelCount_twenty_nine)

/-- Kernel counting at `p = 31`, from the decided trace `W11a1_a31` and
    `quadNorm_pos_of_disc_neg`. -/
theorem W11a1_kernelCount_thirty_one (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 31 ⟨by norm_num⟩) ((31 : ℤ)) α := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 31 = _ := W11a1_a31
  exact W11a1_kernelCount_at (p := 31) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 31`, from `W11a1_kernelCount_thirty_one`. -/
theorem W11a1_hasse_t_thirty_one :
    ((@frobeniusTraceAtPrime W11a1_int 31 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 <= 4 * ((31 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 31 (by norm_num) (W11a1_kernelCount_thirty_one)

/-- Kernel counting at `p = 37`, from the decided trace `W11a1_a37`. -/
theorem W11a1_kernelCount_thirty_seven (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 37 ⟨by norm_num⟩) ((37 : ℤ)) α := by
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 37 = _ := W11a1_a37
  exact W11a1_kernelCount_at (p := 37) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 37`, from `W11a1_kernelCount_thirty_seven`. -/
theorem W11a1_hasse_t_thirty_seven :
    ((@frobeniusTraceAtPrime W11a1_int 37 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((37 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 37 (by norm_num) (W11a1_kernelCount_thirty_seven)

/-- Kernel counting at `p = 41`, from the decided trace `W11a1_a41`. -/
theorem W11a1_kernelCount_forty_one (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 41 ⟨by norm_num⟩) ((41 : ℤ)) α := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 41 = _ := W11a1_a41
  exact W11a1_kernelCount_at (p := 41) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 41`, from `W11a1_kernelCount_forty_one`. -/
theorem W11a1_hasse_t_forty_one :
    ((@frobeniusTraceAtPrime W11a1_int 41 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((41 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 41 (by norm_num) (W11a1_kernelCount_forty_one)

/-- Kernel counting at `p = 43`, from the decided trace `W11a1_a43`. -/
theorem W11a1_kernelCount_forty_three (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 43 ⟨by norm_num⟩) ((43 : ℤ)) α := by
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 43 = _ := W11a1_a43
  exact W11a1_kernelCount_at (p := 43) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 43`, from `W11a1_kernelCount_forty_three`. -/
theorem W11a1_hasse_t_forty_three :
    ((@frobeniusTraceAtPrime W11a1_int 43 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((43 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 43 (by norm_num) (W11a1_kernelCount_forty_three)

/-- Kernel counting at `p = 47`, from the decided trace `W11a1_a47`. -/
theorem W11a1_kernelCount_forty_seven (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 47 ⟨by norm_num⟩) ((47 : ℤ)) α := by
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 47 = _ := W11a1_a47
  exact W11a1_kernelCount_at (p := 47) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 47`, from `W11a1_kernelCount_forty_seven`. -/
theorem W11a1_hasse_t_forty_seven :
    ((@frobeniusTraceAtPrime W11a1_int 47 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((47 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 47 (by norm_num) (W11a1_kernelCount_forty_seven)

/-- Kernel counting at `p = 53`, from the decided trace `W11a1_a53`. -/
theorem W11a1_kernelCount_fifty_three (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 53 ⟨by norm_num⟩) ((53 : ℤ)) α := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 53 = _ := W11a1_a53
  exact W11a1_kernelCount_at (p := 53) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 53`, from `W11a1_kernelCount_fifty_three`. -/
theorem W11a1_hasse_t_fifty_three :
    ((@frobeniusTraceAtPrime W11a1_int 53 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((53 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 53 (by norm_num) (W11a1_kernelCount_fifty_three)

/-- Kernel counting at `p = 59`, from the decided trace `W11a1_a59`. -/
theorem W11a1_kernelCount_fifty_nine (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 59 ⟨by norm_num⟩) ((59 : ℤ)) α := by
  haveI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 59 = _ := W11a1_a59
  exact W11a1_kernelCount_at (p := 59) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 59`, from `W11a1_kernelCount_fifty_nine`. -/
theorem W11a1_hasse_t_fifty_nine :
    ((@frobeniusTraceAtPrime W11a1_int 59 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((59 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 59 (by norm_num) (W11a1_kernelCount_fifty_nine)

/-- Kernel counting at `p = 61`, from the decided trace `W11a1_a61`. -/
theorem W11a1_kernelCount_sixty_one (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 61 ⟨by norm_num⟩) ((61 : ℤ)) α := by
  haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 61 = _ := W11a1_a61
  exact W11a1_kernelCount_at (p := 61) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 61`, from `W11a1_kernelCount_sixty_one`. -/
theorem W11a1_hasse_t_sixty_one :
    ((@frobeniusTraceAtPrime W11a1_int 61 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((61 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 61 (by norm_num) (W11a1_kernelCount_sixty_one)

/-- Kernel counting at `p = 67`, from the decided trace `W11a1_a67`. -/
theorem W11a1_kernelCount_sixty_seven (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 67 ⟨by norm_num⟩) ((67 : ℤ)) α := by
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 67 = _ := W11a1_a67
  exact W11a1_kernelCount_at (p := 67) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 67`, from `W11a1_kernelCount_sixty_seven`. -/
theorem W11a1_hasse_t_sixty_seven :
    ((@frobeniusTraceAtPrime W11a1_int 67 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((67 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 67 (by norm_num) (W11a1_kernelCount_sixty_seven)

/-- Kernel counting at `p = 71`, from the decided trace `W11a1_a71`. -/
theorem W11a1_kernelCount_seventy_one (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 71 ⟨by norm_num⟩) ((71 : ℤ)) α := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 71 = _ := W11a1_a71
  exact W11a1_kernelCount_at (p := 71) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 71`, from `W11a1_kernelCount_seventy_one`. -/
theorem W11a1_hasse_t_seventy_one :
    ((@frobeniusTraceAtPrime W11a1_int 71 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((71 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 71 (by norm_num) (W11a1_kernelCount_seventy_one)

/-- Kernel counting at `p = 73`, from the decided trace `W11a1_a73`. -/
theorem W11a1_kernelCount_seventy_three (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 73 ⟨by norm_num⟩) ((73 : ℤ)) α := by
  haveI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 73 = _ := W11a1_a73
  exact W11a1_kernelCount_at (p := 73) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 73`, from `W11a1_kernelCount_seventy_three`. -/
theorem W11a1_hasse_t_seventy_three :
    ((@frobeniusTraceAtPrime W11a1_int 73 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((73 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 73 (by norm_num) (W11a1_kernelCount_seventy_three)

/-- Kernel counting at `p = 79`, from the decided trace `W11a1_a79`. -/
theorem W11a1_kernelCount_seventy_nine (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 79 ⟨by norm_num⟩) ((79 : ℤ)) α := by
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 79 = _ := W11a1_a79
  exact W11a1_kernelCount_at (p := 79) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 79`, from `W11a1_kernelCount_seventy_nine`. -/
theorem W11a1_hasse_t_seventy_nine :
    ((@frobeniusTraceAtPrime W11a1_int 79 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((79 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 79 (by norm_num) (W11a1_kernelCount_seventy_nine)

/-- Kernel counting at `p = 83`, from the decided trace `W11a1_a83`. -/
theorem W11a1_kernelCount_eighty_three (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 83 ⟨by norm_num⟩) ((83 : ℤ)) α := by
  haveI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 83 = _ := W11a1_a83
  exact W11a1_kernelCount_at (p := 83) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 83`, from `W11a1_kernelCount_eighty_three`. -/
theorem W11a1_hasse_t_eighty_three :
    ((@frobeniusTraceAtPrime W11a1_int 83 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((83 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 83 (by norm_num) (W11a1_kernelCount_eighty_three)

/-- Kernel counting at `p = 89`, from the decided trace `W11a1_a89`. -/
theorem W11a1_kernelCount_eighty_nine (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 89 ⟨by norm_num⟩) ((89 : ℤ)) α := by
  haveI : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 89 = _ := W11a1_a89
  exact W11a1_kernelCount_at (p := 89) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 89`, from `W11a1_kernelCount_eighty_nine`. -/
theorem W11a1_hasse_t_eighty_nine :
    ((@frobeniusTraceAtPrime W11a1_int 89 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((89 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 89 (by norm_num) (W11a1_kernelCount_eighty_nine)

/-- Kernel counting at `p = 97`, from the decided trace `W11a1_a97`. -/
theorem W11a1_kernelCount_ninety_seven (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (@frobeniusTraceAtPrime W11a1_int 97 ⟨by norm_num⟩) ((97 : ℤ)) α := by
  haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  have ht : frobeniusTraceAtPrime W11a1_int 97 = _ := W11a1_a97
  exact W11a1_kernelCount_at (p := 97) (by norm_num) (by rw [ht]; norm_num) α hα

/-- Hasse bound at `p = 97`, from `W11a1_kernelCount_ninety_seven`. -/
theorem W11a1_hasse_t_ninety_seven :
    ((@frobeniusTraceAtPrime W11a1_int 97 ⟨by norm_num⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * ((97 : ℕ) : ℝ) := by
  haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  exact W11a1_hasse_of_kernelCount 97 (by norm_num) (W11a1_kernelCount_ninety_seven)

/-- **Shrunk two-input reduction**: the mod-`p` Eichler-Shimura congruence
and the Hasse bound on the form coefficients alone, together with kernel
counting (which supplies `h_t`), give the full coefficient match. -/
theorem W11a1_eichler_shimura_of_congruence_kernelCount
    (h_cong : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      (c11 p : ZMod p) = (frobeniusTraceAtPrime W11a1_int p : ZMod p))
    (h_a : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      ((c11 p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ)) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n :=
  W11a1_eichler_shimura_of_congruence_and_hasse h_cong h_a
    (fun p _ hp11 => W11a1_hasse_t_of_kernelCount p hp11)

#print axioms W11a1_eichler_shimura_of_congruence_kernelCount

end Imscribing.Millennium.TrilatticeBSD
