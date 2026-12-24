import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace DualQuadraticHolonomy

/-!
  # SECTION 1: SPLIT NORM-2 PRIME FORM IN Cl(-N) FOR N ≡ 7 (MOD 8)
-/

/-- For N = 8k + 7 (so Δ = -N ≡ 1 mod 8), the binary quadratic form
    f₂ = (2, 1, k + 1) = (2, 1, (N + 1)/8) has exact discriminant -N. -/
theorem split_prime_two_form_disc (k : ℤ) :
    let N := 8 * k + 7
    let c := k + 1
    (1 : ℤ) ^ 2 - 4 * 2 * c = -N := by
  dsimp
  ring

/-!
  # SECTION 2: SHANKS REAL-QUADRATIC INFRASTRUCTURE INVARIANT (Δ_+ = +4D)
-/

/-- Forward infrastructure step preserves P_{k+1}² + Q_k * Q_{k+1} = D identically. -/
theorem real_quad_step_invariant (D P_k Q_prev Q_k b_k : ℤ)
    (h_inv : P_k ^ 2 + Q_prev * Q_k = D) :
    let P_next := b_k * Q_k - P_k
    let Q_next := Q_prev + b_k * (P_k - P_next)
    P_next ^ 2 + Q_k * Q_next = D := by
  dsimp
  calc (b_k * Q_k - P_k) ^ 2 + Q_k * (Q_prev + b_k * (P_k - (b_k * Q_k - P_k)))
    _ = P_k ^ 2 + Q_prev * Q_k := by ring
    _ = D := h_inv

/-- Chiral reverse descent symmetry fixed point (Case 1: even quotient b_m = 2u).
    When P_{m+1} = P_m with b_m = 2u, P_m = u * Q_m, forcing Q_m ∣ D over ℤ. -/
theorem chiral_fixed_point_even_divides (D Q_prev Q_m u : ℤ)
    (h_inv : (u * Q_m) ^ 2 + Q_prev * Q_m = D) :
    Q_m ∣ D := by
  refine ⟨u ^ 2 * Q_m + Q_prev, ?_⟩
  rw [← h_inv]
  ring

/-- Chiral reverse descent symmetry fixed point (Case 2: odd quotient b_m = 2u + 1, Q_m = 2r).
    When P_{m+1} = P_m with Q_m = 2r, P_m = (2u + 1) * r, forcing (Q_m / 2) = r ∣ D over ℤ. -/
theorem chiral_fixed_point_odd_divides (D Q_prev r u : ℤ)
    (h_inv : ((2 * u + 1) * r) ^ 2 + Q_prev * (2 * r) = D) :
    r ∣ D := by
  refine ⟨(2 * u + 1) ^ 2 * r + 2 * Q_prev, ?_⟩
  rw [← h_inv]
  ring

/-!
  # SECTION 3: CONSTRUCTIVE 2-SYLOW DESCENT TO AMBIGUOUS 2-TORSION
-/

/-- In any group G with decidable equality, any non-identity element g satisfying
    g^(2^(s+1)) = 1 projects via repeated squaring to an element of exact order 2
    (an ambiguous class in ker(Φ) = Cl(-N)[2]). -/
theorem two_sylow_order_two_existence {G : Type*} [Group G] [DecidableEq G] :
    ∀ (s : ℕ) (g : G), g ≠ 1 → g ^ (2 ^ (s + 1)) = 1 →
      ∃ r ≤ s, g ^ (2 ^ r) ≠ 1 ∧ (g ^ (2 ^ r)) ^ 2 = 1
  | 0, g, hg_ne, hg_sq => by
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simpa using hg_ne
    · simpa using hg_sq
  | s + 1, g, hg_ne, hg_pow => by
    by_cases h2 : g ^ 2 = 1
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · simpa using hg_ne
      · simpa using h2
    · have h_next : (g ^ 2) ^ (2 ^ (s + 1)) = 1 := by
        rw [← pow_mul]
        have hexp : 2 * 2 ^ (s + 1) = 2 ^ (s + 1 + 1) := by ring
        rw [hexp]
        exact hg_pow
      rcases two_sylow_order_two_existence s (g ^ 2) h2 h_next with ⟨r', hr'_le, hr'_ne, hr'_sq⟩
      refine ⟨r' + 1, Nat.succ_le_succ hr'_le, ?_, ?_⟩
      · have hexp : 2 ^ (r' + 1) = 2 * 2 ^ r' := by ring
        rw [hexp, pow_mul]
        exact hr'_ne
      · have hexp : 2 ^ (r' + 1) = 2 * 2 ^ r' := by ring
        rw [hexp, pow_mul]
        exact hr'_sq

end DualQuadraticHolonomy