import Mathlib.Tactic
import Mathlib.NumberTheory.PythagoreanTriples

set_option maxHeartbeats 1000000

namespace EulerBrickPrimaLogicaComplete

/-! ## Axiom-free arithmetic toolkit (mod, parity, squares) -/

/-- Square as an explicit product: the exponent notation `x ^ 2` routes through
instance machinery whose defeq pulls `propext`; `sq` never does. -/
def sq {M : Type} [Mul M] (x : M) : M := x * x
def pow3 {M : Type} [Mul M] (x : M) : M := x * x * x
def pow4 {M : Type} [Mul M] (x : M) : M := x * x * x * x

/-- Definitional unfolding of `sq`; rewriting with it turns every square into
an explicit product so `ring` sees a pure polynomial. -/
theorem sqeq {M : Type} [Mul M] (a : M) : sq a = a * a := rfl

namespace PLT

/-! ## Nat basics -/
theorem not_succ_le_zero' {n : ℕ} (h : n + 1 ≤ 0) : False := by cases h
theorem lt_one_iff_zero' {n : ℕ} (h : n < 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact absurd (Nat.le_of_succ_le_succ h) not_succ_le_zero'
theorem succ_ne_zero' (n : ℕ) : n + 1 ≠ 0 := fun h => not_succ_le_zero' (Nat.le_of_eq h)
theorem add_comm' (a b : ℕ) : a + b = b + a := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.add_zero]
  | succ n ih => rw [Nat.succ_add, Nat.add_succ, ih]
theorem add_mul' (a b c : ℕ) : (a + b) * c = a * c + b * c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ n ih => rw [Nat.succ_add, Nat.succ_mul, Nat.succ_mul, ih, Nat.add_assoc, Nat.add_assoc, add_comm' (b * c) c]
theorem mul_assoc' (a b c : ℕ) : a * b * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul b, Nat.zero_mul c, Nat.zero_mul (b * c)]
  | succ n ih => rw [Nat.succ_mul, Nat.succ_mul, add_mul', ih]
theorem mul_left_comm' (a b c : ℕ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', ← mul_assoc', Nat.mul_comm a b]
theorem add_left_comm' (a b c : ℕ) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, add_comm' a b, Nat.add_assoc]
theorem mul_add' (a b c : ℕ) : a * (b + c) = a * b + a * c := by
  rw [Nat.mul_comm a (b + c), add_mul', Nat.mul_comm c a, Nat.mul_comm b a]
theorem mul_comm' (a b : ℕ) : a * b = b * a := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.mul_zero]
  | succ n ih => rw [Nat.succ_mul, Nat.mul_succ, ih]
theorem add_right_cancel' {a b c : ℕ} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)
theorem add_left_cancel' {a b c : ℕ} (h : a + c = b + c) : a = b :=
  add_right_cancel' (by rw [add_comm' a c, add_comm' b c, add_comm' c a, add_comm' c b]; exact h)

/-! ## Subtraction -/
theorem sub_zero' (n : ℕ) : n - 0 = n := by induction n <;> rfl
theorem subG : ∀ k y : ℕ, (y + k) - k = y ∧ ((y + k) + 1) - k = y + 1 := by
  intro k
  induction k with
  | zero => intro y; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro y
    obtain ⟨e1, e2⟩ := ih y
    refine ⟨?_, ?_⟩
    · show ((y + k) + 1) - (k + 1) = y
      rw [Nat.sub_succ, e2, Nat.pred_succ]
    · show (((y + k) + 1) + 1) - (k + 1) = y + 1
      rw [Nat.sub_succ]
      have h1 : ((y + k) + 1) + 1 = ((y + 1) + k) + 1 := by
        rw [Nat.succ_add, Nat.succ_add]
      rw [h1, (ih (y + 1)).2, Nat.pred_succ]
theorem add_sub_self' (x j : ℕ) : x + j - j = x := (subG j x).1
theorem sub_self' (n : ℕ) : n - n = 0 := by
  have h := (subG n 0).1
  rw [Nat.zero_add] at h
  exact h
theorem sub_eq_of_add {m t n : ℕ} (h : m + t = n) : n - m = t := by
  rw [← h, add_comm' m t, add_sub_self']
theorem sub_add_cancel'' (n m : ℕ) (h : m ≤ n) : (n - m) + m = n := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  rw [sub_eq_of_add ht, add_comm' t m, ht]
theorem sub_succ_le (n m : ℕ) (h : m ≤ n) : (n + 1) - m = (n - m) + 1 := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  have e1 : n + 1 = m + (t + 1) := by rw [← ht, Nat.add_assoc]
  rw [e1, add_comm' m (t + 1), add_sub_self' (t + 1) m, sub_eq_of_add ht]
/-! ## Mod theory from scratch (axiom-free) -/
theorem sub_lt_of_le (y : ℕ) (hy : 0 < y) (x f : ℕ) (h' : y ≤ x) (h : x < Nat.succ f) :
    x - y < f := by
  cases y with
  | zero => exact absurd hy (Nat.lt_irrefl 0)
  | succ y' =>
    have h1 : Nat.succ (x - Nat.succ y') ≤ (x - Nat.succ y') + Nat.succ y' := by
      rw [Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have h2 : (x - Nat.succ y') + Nat.succ y' = x := sub_add_cancel'' x (Nat.succ y') h'
    exact Nat.lt_of_succ_le (Nat.le_trans h1 (by rw [h2]; exact Nat.le_of_lt_succ h))

theorem go_unfold (y : ℕ) (hy : 0 < y) (f x : ℕ) (h : x < Nat.succ f) :
    Nat.modCore.go y hy (Nat.succ f) x h
      = if h' : y ≤ x then Nat.modCore.go y hy f (x - y) (sub_lt_of_le y hy x f h' h)
        else x := by
  rw [Nat.modCore.go.eq_def]

theorem le_of_lt' {n m : ℕ} (h : n < m) : n ≤ m := by
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.succ_le_of_lt h)
  exact Nat.le.intro (k := k + 1) (by rw [Nat.add_succ, ← Nat.succ_add]; exact hk)

theorem go_fuel (y : ℕ) (hy : 0 < y) :
    ∀ f1 : ℕ, ∀ f2 x (h1 : x < f1) (h2 : x < f2),
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro f2 x h1 _; exact absurd h1 (Nat.not_lt_zero x)
  | succ f1 ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_lt_zero x)
    | succ f2' =>
      rw [go_unfold y hy f1 x h1, go_unfold y hy f2' x h2]
      rcases Decidable.em (y ≤ x) with hle | hlt
      · rw [dif_pos hle, dif_pos hle]
        exact ih f2' (x - y) (sub_lt_of_le y hy x f1 hle h1)
          (sub_lt_of_le y hy x f2' hle h2)
      · rw [dif_neg hlt, dif_neg hlt]

noncomputable def gow (y : ℕ) (hy : 0 < y) (x : ℕ) : ℕ :=
  Nat.modCore.go y hy (Nat.succ x) x (Nat.lt_succ_self x)

theorem modCore_eq_gow (x y : ℕ) (hy : 0 < y) : Nat.modCore x y = gow y hy x := by
  rw [Nat.modCore.eq_1, dif_pos hy]
  rfl

theorem gow_stop (y : ℕ) (hy : 0 < y) (x : ℕ) (h : ¬ y ≤ x) : gow y hy x = x := by
  unfold gow
  cases x with
  | zero => rw [go_unfold y hy 0 0 (Nat.lt_succ_self 0), dif_neg h]
  | succ x' =>
    rw [go_unfold y hy (Nat.succ x') (Nat.succ x') (Nat.lt_succ_self (Nat.succ x')), dif_neg h]

theorem gow_step (y : ℕ) (hy : 0 < y) (x : ℕ) (h : y ≤ x) : gow y hy x = gow y hy (x - y) := by
  have h1 : x - y < x := sub_lt_of_le y hy x x h (Nat.lt_succ_self x)
  unfold gow
  rw [go_unfold y hy x x (Nat.lt_succ_self x), dif_pos h]
  rw [go_fuel y hy x (Nat.succ (x - y)) (x - y) h1 (Nat.lt_succ_self (x - y))]

theorem gow_add (y : ℕ) (hy : 0 < y) (x : ℕ) : gow y hy (x + y) = gow y hy x := by
  rw [gow_step y hy (x + y) (Nat.le_add_left y x), sub_eq_of_add (add_comm' y x)]

theorem mod_zero' (m : ℕ) : (0 : ℕ) % m = 0 := rfl

theorem mod_succ (x m : ℕ) :
    (Nat.succ x) % m = if m ≤ Nat.succ x then Nat.modCore (Nat.succ x) m else Nat.succ x :=
  Nat.mod.eq_def (Nat.succ x) m

theorem modCore_zero (y : ℕ) : Nat.modCore 0 y = 0 := by
  rw [Nat.modCore.eq_1]
  rcases Decidable.em (0 < y) with h | h
  · have hn : ¬ y ≤ 0 := fun hc => by
      have hy0 : y = 0 := Nat.le_antisymm hc (Nat.zero_le y)
      rw [hy0] at h
      exact Nat.lt_irrefl 0 h
    rw [dif_pos h, go_unfold y h 0 0 (Nat.lt_succ_self 0), dif_neg hn]
  · rw [dif_neg h]

theorem mod_cases (x m : ℕ) : x % m = if m ≤ x then Nat.modCore x m else x := by
  cases x with
  | zero =>
    rw [mod_zero']
    rcases Decidable.em (m ≤ 0) with h | h
    · rw [if_pos h, modCore_zero]
    · rw [if_neg h]
  | succ x' => exact mod_succ x' m

theorem mod_of_lt {x y : ℕ} (h : x < y) : x % y = x := by
  rw [mod_cases, if_neg (fun hc => Nat.lt_irrefl y (Nat.lt_of_le_of_lt hc h))]

theorem mod_add (m n : ℕ) (hn : 0 < n) : (m + n) % n = m % n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n' =>
    rw [Nat.add_succ, mod_succ]
    rw [if_pos (Nat.succ_le_succ (Nat.le_add_left n' m))]
    rw [modCore_eq_gow]
    rw [show Nat.succ (m + n') = m + Nat.succ n' from (Nat.add_succ m n').symm, gow_add]
    rw [mod_cases]
    rcases Decidable.em (Nat.succ n' ≤ m) with h | h
    · rw [if_pos h, modCore_eq_gow]
    · rw [if_neg h]
      exact gow_stop (Nat.succ n') hn m h

theorem mod_add_mul (x m w : ℕ) (hm : 0 < m) : (x + m * w) % m = x % m := by
  induction w with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ w ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, mod_add _ m hm, ih]

theorem mod_zero'' (m : ℕ) : (0 : ℕ) % m = 0 := by
  rw [mod_cases]
  rcases Decidable.em (m ≤ 0) with h | h
  · rw [if_pos h, modCore_zero]
  · rw [if_neg h]

theorem mul_mod_zero (m w : ℕ) (hm : 0 < m) : (m * w) % m = 0 := by
  calc (m * w) % m = (0 + m * w) % m := by rw [Nat.zero_add]
  _ = 0 % m := mod_add_mul 0 m w hm
  _ = 0 := mod_zero'' m

theorem mod_add_lt (m w r : ℕ) (hr : r < m) (hm : 0 < m) : (m * w + r) % m = r := by
  rw [add_comm' (m * w) r, mod_add_mul r m w hm, mod_of_lt hr]

/-! ## Parity -/
theorem even_mod (t : ℕ) : (2 * t) % 2 = 0 := mul_mod_zero 2 t (by decide)
theorem odd_mod (t : ℕ) : (2 * t + 1) % 2 = 1 := mod_add_lt 2 t 1 (by decide) (by decide)
theorem exists_parity (k : ℕ) : (∃ t, k = 2 * t) ∨ (∃ t, k = 2 * t + 1) := by
  induction k with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inr ⟨t, by rw [ht]⟩
    · exact Or.inl ⟨t + 1, by rw [ht]; rfl⟩
theorem parity_cases (k : ℕ) : k % 2 = 0 ∨ k % 2 = 1 := by
  rcases exists_parity k with ⟨t, ht⟩ | ⟨t, ht⟩
  · left; rw [ht]; exact even_mod t
  · right; rw [ht]; exact odd_mod t
theorem even_of_mod_zero {k : ℕ} (h : k % 2 = 0) : ∃ t, k = 2 * t := by
  rcases exists_parity k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  · exfalso
    rw [ht, odd_mod t] at h
    exact absurd h (by decide)
theorem odd_of_mod_one {k : ℕ} (h : k % 2 = 1) : ∃ t, k = 2 * t + 1 := by
  rcases exists_parity k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso; rw [ht, even_mod t] at h; exact absurd h (by decide)
  · exact ⟨t, ht⟩

/-! ## Squares -/
theorem mul_mul_mul_comm (a b c d : ℕ) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc' a b (c * d), mul_left_comm' b c d, ← mul_assoc' a c (b * d)]
theorem mul2twice (x : ℕ) : 2 * (2 * x) = 4 * x := by rw [← mul_assoc']
theorem two_add_two_mul (x : ℕ) : 2 * x + 2 * x = 4 * x := by rw [← add_mul']
theorem sq2t (t : ℕ) : sq (2 * t) = 4 * (t * t) := by
  rw [sq, mul_mul_mul_comm 2 t 2 t, show (2 : ℕ) * 2 = 4 from rfl]
theorem sq2t1 (t : ℕ) : sq (2 * t + 1) = 4 * (t * t + t) + 1 := by
  rw [sq, Nat.mul_add (2*t+1) (2*t) 1, Nat.mul_one, mul_comm' (2*t+1) (2*t),
      Nat.mul_add (2*t) (2*t) 1, Nat.mul_one, mul_mul_mul_comm 2 t 2 t,
      show (2 : ℕ) * 2 = 4 from rfl, Nat.mul_add 4 (t*t) t,
      Nat.add_assoc (4*(t*t)) (2*t) (2*t + 1),
      ← Nat.add_assoc (2*t) (2*t) 1, two_add_two_mul t,
      Nat.add_assoc (4*(t*t)) (4*t) 1]
theorem mul4twice (x : ℕ) : 4 * (4 * x) = 16 * x := by rw [← mul_assoc']
theorem mul4by2 (x : ℕ) : 4 * (2 * x) = 8 * x := by rw [← mul_assoc']
theorem mul8by2 (x : ℕ) : 8 * (2 * x) = 16 * x := by rw [← mul_assoc']
theorem mul8by3 (x : ℕ) : 8 * (3 * x) = 24 * x := by rw [← mul_assoc']

private theorem sq_mod_four_even {k : ℕ} (h : k % 2 = 0) : sq k % 4 = 0 := by
  obtain ⟨t, rfl⟩ := even_of_mod_zero h
  rw [sq2t, mul_mod_zero 4 (t * t) (by decide)]

private theorem sq_mod_four_odd {k : ℕ} (h : k % 2 = 1) : sq k % 4 = 1 := by
  obtain ⟨t, rfl⟩ := odd_of_mod_one h
  rw [sq2t1, mod_add_lt 4 (t * t + t) 1 (by decide) (by decide)]

private theorem sq_mod_two_even {k : ℕ} (h : k % 2 = 0) : sq k % 2 = 0 := by
  obtain ⟨t, rfl⟩ := even_of_mod_zero h
  have hk : sq (2 * t) = 2 * (2 * (t * t)) := by rw [sq2t, mul2twice]
  rw [hk, mul_mod_zero 2 (2 * (t * t)) (by decide)]

private theorem sq_mod_two_odd {k : ℕ} (h : k % 2 = 1) : sq k % 2 = 1 := by
  obtain ⟨t, rfl⟩ := odd_of_mod_one h
  have hk : sq (2 * t + 1) = 2 * (2 * (t * t + t)) + 1 := by
    rw [sq2t1, ← mul2twice (t * t + t)]
  rw [hk, mod_add_lt 2 (2 * (t * t + t)) 1 (by decide) (by decide)]

theorem sq_mod_two (k : ℕ) : sq k % 2 = k % 2 := by
  rcases parity_cases k with h | h
  · rw [h, sq_mod_two_even h]
  · rw [h, sq_mod_two_odd h]

private theorem sq_mod_eight_odd {k : ℕ} (h : k % 2 = 1) : sq k % 8 = 1 := by
  obtain ⟨t, rfl⟩ := odd_of_mod_one h
  rcases parity_cases t with ht | ht
  · obtain ⟨s, rfl⟩ := even_of_mod_zero ht
    have hk : sq (2 * (2 * s) + 1) = 8 * (2 * (s * s) + s) + 1 := by
      rw [sq2t1 (2 * s), PLT.mul_mul_mul_comm 2 s 2 s, mul_add' 4 (4 * (s * s)) (2 * s),
          mul4twice, mul4by2, mul_add' 8 (2 * (s * s)) s, mul8by2]
    rw [hk, mod_add_lt 8 (2 * (s * s) + s) 1 (by decide) (by decide)]
  · obtain ⟨s, rfl⟩ := odd_of_mod_one ht
    have hk : sq (2 * (2 * s + 1) + 1) = 8 * (2 * (s * s) + 3 * s + 1) + 1 := by
      have h2 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s + s) + 1 := sq2t1 s
      rw [sq2t1 (2 * s + 1), h2, mul_add' 4 (s * s) s,
          mul_add' 4 ((4 * (s * s) + 4 * s) + 1) (2 * s + 1),
          mul_add' 4 (4 * (s * s) + 4 * s) 1,
          mul_add' 4 (4 * (s * s)) (4 * s), mul4twice (s * s), mul4twice s,
          mul_add' 4 (2 * s) 1, Nat.mul_one, mul4by2 s,
          mul_add' 8 (2 * (s * s) + 3 * s) 1,
          mul_add' 8 (2 * (s * s)) (3 * s), mul8by2, mul8by3, Nat.mul_one,
          Nat.add_assoc (16 * (s * s) + 16 * s) 4 (8 * s + 4),
          add_left_comm' 4 (8 * s) 4, show (4 : ℕ) + 4 = 8 from rfl,
          Nat.add_assoc (16 * (s * s)) (16 * s) (8 * s + 8),
          ← Nat.add_assoc (16 * s) (8 * s) 8,
          ← add_mul' 16 8 s,
          ← Nat.add_assoc (16 * (s * s)) ((16 + 8) * s) 8]
    rw [hk, mod_add_lt 8 (2 * (s * s) + 3 * s + 1) 1 (by decide) (by decide)]

theorem mod_mod_self (a m : ℕ) (hm : 0 < m) : (a % m) % m = a % m :=
  mod_of_lt (Nat.mod_lt a hm)

theorem mod_eq_gow (z m : ℕ) (hm : 0 < m) : z % m = gow m hm z := by
  rw [mod_cases z m]
  rcases Decidable.em (m ≤ z) with h | h
  · rw [if_pos h, modCore_eq_gow]
  · rw [if_neg h, gow_stop m hm z h]

theorem mod_add_left (m : ℕ) (hm : 0 < m) : ∀ x y, (x + y) % m = (x % m + y) % m := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y
    rcases Decidable.em (m ≤ x) with hx | hx
    · have exm : x % m = (x - m) % m := by
        rw [mod_eq_gow x m hm, gow_step m hm x hx, ← mod_eq_gow (x - m) m hm]
      rcases Decidable.em (m ≤ x + y) with hxy | hxy
      · have hxs : x = (x - m) + m := (sub_add_cancel'' x m hx).symm
        have hxy2 : x + y = (x - m + y) + m := by
          rw [congrArg (fun w => w + y) hxs, Nat.add_assoc, add_comm' m y,
              ← Nat.add_assoc]
        have eR : (x + y) % m = ((x - m) + y) % m := by
          rw [mod_eq_gow (x + y) m hm, hxy2, gow_add m hm (x - m + y),
              ← mod_eq_gow (x - m + y) m hm]
        rw [eR, exm]
        exact ih (x - m) (Nat.sub_lt (Nat.lt_of_lt_of_le hm hx) hm) y
      · exact absurd (Nat.le_trans hx (Nat.le_add_right x y)) hxy
    · rw [mod_cases x m, if_neg hx]

theorem mod_add_mod (x y m : ℕ) (hm : 0 < m) : (x % m + y % m) % m = (x + y) % m := by
  rw [← mod_add_left m hm x (y % m), add_comm' x (y % m), ← mod_add_left m hm y x,
      add_comm' y x]

theorem mod_add_right (m : ℕ) (hm : 0 < m) (a b : ℕ) :
    (a + b) % m = (a + b % m) % m := by
  rw [add_comm' a b, mod_add_left m hm b a, add_comm' (b % m) a]

theorem mod_add3 (x y z m : ℕ) (hm : 0 < m) :
    (x % m + (y % m + z % m)) % m = (x + (y + z)) % m := by
  rw [← mod_add_left m hm x (y % m + z % m), mod_add_right m hm x (y % m + z % m),
      mod_add_mod y z m hm, ← mod_add_right m hm x (y + z)]

end PLT

open PLT


/-! ## Part I: Prima Logica (SIXTEEN_3) carrier, orders, re-entry, walk

The carrier is the powerset of Belnap FOUR encoded as four membership bits:
16 states, `le_i` the information order, `join_i` the informational join `|`,
`delta2`/`mu2` the split/unfold `δ` and fuse/fold `μ` with `μ ∘ δ = id`.
Paradox tolerance is structural: T and F may coexist, no explosion. -/

@[ext]
structure Sixteen3 where
  bitT  : Bool
  bitF  : Bool
  bit_t : Bool
  bit_f : Bool
  deriving DecidableEq, BEq, Repr

namespace Sixteen3

def N : Sixteen3 := ⟨false, false, false, false⟩
def T : Sixteen3 := ⟨true, false, false, false⟩
def F : Sixteen3 := ⟨false, true, false, false⟩
def B : Sixteen3 := ⟨true, true, false, false⟩
def A : Sixteen3 := ⟨true, true, true, true⟩

def ofMask (m : ℕ) : Sixteen3 :=
  ⟨m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1⟩

/-- Information order `≤_i`: bitwise inclusion. -/
def le_i (x y : Sixteen3) : Bool :=
  (!x.bitT || y.bitT) && (!x.bitF || y.bitF) &&
  (!x.bit_t || y.bit_t) && (!x.bit_f || y.bit_f)

/-- Truth order `≤_t`: inclusion on the T-axes, reverse inclusion on the F-axes. -/
def le_t (x y : Sixteen3) : Bool :=
  (!x.bitT || y.bitT) && (!x.bit_t || y.bit_t) &&
  (!y.bitF || x.bitF) && (!y.bit_f || x.bit_f)

/-- Falsity order `≤_f`: inclusion on the F-axes, reverse inclusion on the T-axes. -/
def le_f (x y : Sixteen3) : Bool :=
  (!x.bitF || y.bitF) && (!x.bit_f || y.bit_f) &&
  (!y.bitT || x.bitT) && (!y.bit_t || x.bit_t)

/-- The informational join `|`: supremum for `≤_i`. -/
def join_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT || y.bitT, x.bitF || y.bitF, x.bit_t || y.bit_t, x.bit_f || y.bit_f⟩

def meet_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT && y.bitT, x.bitF && y.bitF, x.bit_t && y.bit_t, x.bit_f && y.bit_f⟩

def join_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT && y.bitT, x.bitF || y.bitF, x.bit_t && y.bit_t, x.bit_f || y.bit_f⟩

def meet_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT || y.bitT, x.bitF && y.bitF, x.bit_t || y.bit_t, x.bit_f && y.bit_f⟩

def join_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT || y.bitT, x.bitF && y.bitF, x.bit_t || y.bit_t, x.bit_f && y.bit_f⟩

def meet_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT && y.bitT, x.bitF || y.bitF, x.bit_t && y.bit_t, x.bit_f && y.bit_f⟩

/-- `arev`: reversal of the value axes. -/
def arev (x : Sixteen3) : Sixteen3 :=
  ⟨x.bitF, x.bitT, x.bit_f, x.bit_t⟩

/-- `evalT` / `evalF`: project the T-marked / F-marked faces. -/
def evalT (x : Sixteen3) : Sixteen3 :=
  ⟨x.bitT, false, x.bit_t, false⟩

def evalF (x : Sixteen3) : Sixteen3 :=
  ⟨false, x.bitF, false, x.bit_f⟩

/-- `engagr`: total engagement of the secondary axes. -/
def engagr (x : Sixteen3) : Sixteen3 :=
  ⟨x.bitT, x.bitF, true, true⟩

/-- `δ`: the observation map, splitting the whole into its two faces. -/
def delta2 (x : Sixteen3) : Sixteen3 × Sixteen3 :=
  (evalT x, evalF x)

/-- `μ`: the folding map, re-integrating the two faces. -/
def mu2 (p : Sixteen3 × Sixteen3) : Sixteen3 :=
  join_i p.1 p.2

/-- Core law: `μ ∘ δ = id`. Proof by inference: after the constructor case each
coordinate reduces to `a || false` or `false || a`, discharged by the core Bool
algebra lemmas, not by a 16-way brute force. -/
theorem mu2_delta2_id (x : Sixteen3) : mu2 (delta2 x) = x := by
  cases x with
  | mk a b c d =>
    show Sixteen3.mk (a || false) (false || b) (c || false) (false || d) = Sixteen3.mk a b c d
    rw [Bool.or_false, Bool.false_or, Bool.or_false, Bool.false_or]

theorem arev_involutive (x : Sixteen3) : arev (arev x) = x := by
  cases x; rfl

/-- `δ ∘ μ ≠ id`: folding loses the phase between the faces. -/
theorem delta_mu_not_id : ∃ p : Sixteen3 × Sixteen3, delta2 (mu2 p) ≠ p := by
  refine ⟨(T, T), ?_⟩
  decide

theorem le_i_self (s : Sixteen3) : le_i s s = true := by
  cases s with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The orders are mutually independent: `≤_t` does not determine `≤_i`,
and `≤_f` does not determine `≤_i`. -/
theorem orders_independent :
    le_t B T = true ∧ le_i B T = false ∧ le_f T N = true ∧ le_i T N = false := by
  decide

/-- Paraconsistency: T join F is the Both state, which is not the Void. -/
theorem gap_escapes_join_i : join_i T F = B := rfl

theorem glut_escapes_meet_i : meet_i T F = N := rfl

theorem paraconsistent : join_i T F ≠ N := by
  rw [gap_escapes_join_i]; decide

end Sixteen3

/-! ## Part I.b: Executability of the join `|`, as a reduction certificate

The non-axiomatic way to claim "this operation is executable": the operation
carries its own finite derivation. `ExecJoin x y z` is a proof object witnessing
the bit-by-bit execution of `join_i x y` down to `z`. -/

inductive ExecOr : Bool → Bool → Bool → Prop
  | tt : ExecOr true true true
  | tf : ExecOr true false true
  | ft : ExecOr false true true
  | ff : ExecOr false false false

inductive ExecJoin : Sixteen3 → Sixteen3 → Sixteen3 → Prop
  | join {a b c d a' b' c' d' e f g h : Bool} :
      ExecOr a a' e → ExecOr b b' f → ExecOr c c' g → ExecOr d d' h →
      ExecJoin ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ ⟨e, f, g, h⟩

theorem execOr_det {a b c : Bool} (h : ExecOr a b c) : c = (a || b) := by
  cases h <;> rfl

/-- The join `|` runs on every input: each of the 16 state pairs has an
execution certificate. -/
theorem join_i_executable (x y : Sixteen3) : ExecJoin x y (Sixteen3.join_i x y) := by
  cases x with
  | mk a b c d =>
    cases y with
    | mk a' b' c' d' =>
      exact ExecJoin.join
        (by cases a <;> cases a' <;> constructor)
        (by cases b <;> cases b' <;> constructor)
        (by cases c <;> cases c' <;> constructor)
        (by cases d <;> cases d' <;> constructor)

theorem execJoin_sound {x y z : Sixteen3} (h : ExecJoin x y z) : z = Sixteen3.join_i x y := by
  induction h with
  | join h1 h2 h3 h4 => cases h1 <;> cases h2 <;> cases h3 <;> cases h4 <;> rfl

/-! ## Part I.c: The informational walk

`reveal σ n` is the observer's epistemic state after `n` steps: the first `n`
membership bits of the target register `σ` have been distinguished. Every step
strictly increases information in `≤_i`, no distinction is ever discarded, and
the walk converges to the total state `σ` (the fixed point). -/

/-- The informational walk: reveal the bits of `σ` one at a time. -/
def reveal (σ : Sixteen3) (n : ℕ) : Sixteen3 :=
  ⟨σ.bitT && decide (1 ≤ n), σ.bitF && decide (2 ≤ n),
   σ.bit_t && decide (3 ≤ n), σ.bit_f && decide (4 ≤ n)⟩

private theorem coord_mono (b : Bool) (k n : ℕ)
    (h : decide (k ≤ n) = true → decide (k ≤ n + 1) = true) :
    (!(b && decide (k ≤ n)) || (b && decide (k ≤ n + 1))) = true := by
  cases b
  · rfl
  · cases hd : decide (k ≤ n)
    · rfl
    · have h2 := h hd
      rw [h2]; rfl

/-- Monotonicity of the walk: every step increases information. -/
theorem reveal_monotone (σ : Sixteen3) (n : ℕ) :
    Sixteen3.le_i (reveal σ n) (reveal σ (n + 1)) = true := by
  have h1 : decide (1 ≤ n) = true → decide (1 ≤ n + 1) = true := fun hh =>
    decide_eq_true (Nat.le.step (of_decide_eq_true (p := (1 ≤ n)) hh))
  have h2 : decide (2 ≤ n) = true → decide (2 ≤ n + 1) = true := fun hh =>
    decide_eq_true (Nat.le.step (of_decide_eq_true (p := (2 ≤ n)) hh))
  have h3 : decide (3 ≤ n) = true → decide (3 ≤ n + 1) = true := fun hh =>
    decide_eq_true (Nat.le.step (of_decide_eq_true (p := (3 ≤ n)) hh))
  have h4 : decide (4 ≤ n) = true → decide (4 ≤ n + 1) = true := fun hh =>
    decide_eq_true (Nat.le.step (of_decide_eq_true (p := (4 ≤ n)) hh))
  show ((((!(σ.bitT && decide (1 ≤ n)) || (σ.bitT && decide (1 ≤ n + 1))) &&
      (!(σ.bitF && decide (2 ≤ n)) || (σ.bitF && decide (2 ≤ n + 1)))) &&
      (!(σ.bit_t && decide (3 ≤ n)) || (σ.bit_t && decide (3 ≤ n + 1)))) &&
      (!(σ.bit_f && decide (4 ≤ n)) || (σ.bit_f && decide (4 ≤ n + 1)))) = true
  rw [coord_mono σ.bitT 1 n h1, coord_mono σ.bitF 2 n h2,
      coord_mono σ.bit_t 3 n h3, coord_mono σ.bit_f 4 n h4]
  rfl

/-- Convergence to totality: from step 4 on, the walk sits at its fixed point. -/
theorem reveal_converges (σ : Sixteen3) (n : ℕ) (h4 : 4 ≤ n) : reveal σ n = σ := by
  have e1 : decide (1 ≤ n) = true := decide_eq_true (Nat.le_trans (by decide) h4)
  have e2 : decide (2 ≤ n) = true := decide_eq_true (Nat.le_trans (by decide) h4)
  have e3 : decide (3 ≤ n) = true := decide_eq_true (Nat.le_trans (by decide) h4)
  have e4 : decide (4 ≤ n) = true := decide_eq_true (Nat.le_trans (by decide) h4)
  show ⟨σ.bitT && decide (1 ≤ n), σ.bitF && decide (2 ≤ n),
        σ.bit_t && decide (3 ≤ n), σ.bit_f && decide (4 ≤ n)⟩ = σ
  rw [e1, e2, e3, e4, Bool.and_true, Bool.and_true, Bool.and_true, Bool.and_true]

-- Executable sanity check: over all 16 masks the walk converges and is monotone.
#eval (List.range 16).all fun m =>
  let σ : Sixteen3 := Sixteen3.ofMask m
  reveal σ 4 == σ && Sixteen3.le_i (reveal σ 3) (reveal σ 4)

/-! ## Part I.d: The parity register and the residue tables

The logical content of the cuboid obstruction lives on the carrier: each edge
parity is one membership bit, and the mod-4 residue of a square is a function
into the two-point information values `{0, 1}`. The two tables below are
exhaustive decisions over the 8 parity states of three edges; they are the
Prima Logica engine used in Part VI. -/

/-- Parity of a natural number as a carrier bit: `true` = odd. -/
def oddB (x : ℕ) : Bool := decide (x % 2 = 1)

/-- Residue of a parity bit: `1` for odd, `0` for even. -/
def residueOf : Bool → ℕ
  | true => 1
  | false => 0

private theorem sq_mod_four_even {k : ℕ} (h : k % 2 = 0) : sq k % 4 = 0 := by
  obtain ⟨t, rfl⟩ := even_of_mod_zero h
  rw [sq2t, mul_mod_zero 4 (t * t) (by decide)]

private theorem sq_mod_four_odd {k : ℕ} (h : k % 2 = 1) : sq k % 4 = 1 := by
  obtain ⟨t, rfl⟩ := odd_of_mod_one h
  rw [sq2t1, mod_add_lt 4 (t * t + t) 1 (by decide) (by decide)]

private theorem sq_mod_two_even {k : ℕ} (h : k % 2 = 0) : sq k % 2 = 0 := by
  obtain ⟨t, rfl⟩ := even_of_mod_zero h
  have hk : sq (2 * t) = 2 * (2 * (t * t)) := by rw [sq2t, mul2twice]
  rw [hk, mul_mod_zero 2 (2 * (t * t)) (by decide)]

private theorem sq_mod_two_odd {k : ℕ} (h : k % 2 = 1) : sq k % 2 = 1 := by
  obtain ⟨t, rfl⟩ := odd_of_mod_one h
  have hk : sq (2 * t + 1) = 2 * (2 * (t * t + t)) + 1 := by
    rw [sq2t1, ← mul2twice (t * t + t)]
  rw [hk, mod_add_lt 2 (2 * (t * t + t)) 1 (by decide) (by decide)]

/-- A square carries the parity of its base, in the information values. -/
theorem sq_mod_two (k : ℕ) : sq k % 2 = k % 2 := by
  rcases parity_cases k with h | h
  · rw [h, sq_mod_two_even h]
  · rw [h, sq_mod_two_odd h]

private theorem sq_mod_eight_odd {k : ℕ} (h : k % 2 = 1) : sq k % 8 = 1 := by
  obtain ⟨t, rfl⟩ := odd_of_mod_one h
  rcases parity_cases t with ht | ht
  · obtain ⟨s, rfl⟩ := even_of_mod_zero ht
    have hk : sq (2 * (2 * s) + 1) = 8 * (2 * (s * s) + s) + 1 := by
      rw [sq2t1 (2 * s), PLT.mul_mul_mul_comm 2 s 2 s, mul_add' 4 (4 * (s * s)) (2 * s),
          mul4twice, mul4by2, mul_add' 8 (2 * (s * s)) s, mul8by2]
    rw [hk, mod_add_lt 8 (2 * (s * s) + s) 1 (by decide) (by decide)]
  · obtain ⟨s, rfl⟩ := odd_of_mod_one ht
    have h2 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s + s) + 1 := sq2t1 s
    have hk : sq (2 * (2 * s + 1) + 1) = 8 * (2 * (s * s) + 3 * s + 1) + 1 := by
      rw [sq2t1 (2 * s + 1), h2, mul_add' 4 (s * s) s,
          mul_add' 4 ((4 * (s * s) + 4 * s) + 1) (2 * s + 1),
          mul_add' 4 (4 * (s * s) + 4 * s) 1,
          mul_add' 4 (4 * (s * s)) (4 * s), mul4twice (s * s), mul4twice s,
          mul_add' 4 (2 * s) 1, Nat.mul_one, mul4by2 s,
          mul_add' 8 (2 * (s * s) + 3 * s) 1,
          mul_add' 8 (2 * (s * s)) (3 * s), mul8by2, mul8by3, Nat.mul_one,
          Nat.add_assoc (16 * (s * s) + 16 * s) 4 (8 * s + 4),
          add_left_comm' 4 (8 * s) 4, show (4 : ℕ) + 4 = 8 from rfl,
          Nat.add_assoc (16 * (s * s)) (16 * s) (8 * s + 8),
          ← Nat.add_assoc (16 * s) (8 * s) 8,
          ← add_mul' 16 8 s,
          ← Nat.add_assoc (16 * (s * s)) ((16 + 8) * s) 8]
    rw [hk, mod_add_lt 8 (2 * (s * s) + 3 * s + 1) 1 (by decide) (by decide)]

/-- Transport: the mod-4 residue of a square is the residue of its parity bit. -/
theorem sq_residue (x : ℕ) : sq x % 4 = residueOf (oddB x) := by
  unfold oddB
  rcases parity_cases x with h | h
  · rw [h, sq_mod_four_even h]; rfl
  · rw [h, sq_mod_four_odd h]; rfl

/-- Prima Logica table I: three residues summing to 0 mod 4 force the
all-unmarked parity state. Decided by exhaustion over the 8 states. -/
theorem residueTable_zero (x y z : Bool)
    (h : (residueOf x + (residueOf y + residueOf z)) % 4 = 0) :
    x = false ∧ y = false ∧ z = false := by
  cases x <;> cases y <;> cases z <;> first | decide | exact absurd h (by decide)

/-- Prima Logica table II: three residues summing to 1 mod 4 force exactly one
marked parity bit. Decided by exhaustion over the 8 states. -/
theorem residueTable_one (x y z : Bool)
    (h : (residueOf x + (residueOf y + residueOf z)) % 4 = 1) :
    (x = true ∧ y = false ∧ z = false) ∨
    (x = false ∧ y = true ∧ z = false) ∨
    (x = false ∧ y = false ∧ z = true) := by
  cases x <;> cases y <;> cases z <;> first | decide | exact absurd h (by decide)

private theorem even_of_oddB_false {x : ℕ} (h : oddB x = false) : x % 2 = 0 := by
  unfold oddB at h
  rcases parity_cases x with d | d
  · exact d
  · rw [d] at h
    exact absurd h (by decide)

private theorem odd_of_oddB_true {x : ℕ} (h : oddB x = true) : x % 2 = 1 := by
  unfold oddB at h
  rcases parity_cases x with d | d
  · rw [d] at h
    exact absurd h (by decide)
  · exact d

/-- Transport of table I through the residue bridge: if three squares sum to a
multiple of 4, all three bases are even. -/
theorem three_sq_residue_zero {a b c : ℕ} (h : (sq a + (sq b + sq c)) % 4 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by
  have e1 := sq_residue a
  have e2 := sq_residue b
  have e3 := sq_residue c
  have ht : (residueOf (oddB a) + (residueOf (oddB b) + residueOf (oddB c))) % 4 = 0 := by
    rw [← e1, ← e2, ← e3, mod_add3 (sq a) (sq b) (sq c) 4 (by decide)]
    exact h
  obtain ⟨ha, hb, hc⟩ := residueTable_zero (oddB a) (oddB b) (oddB c) ht
  exact ⟨even_of_oddB_false ha, even_of_oddB_false hb, even_of_oddB_false hc⟩

/-- Transport of table II through the residue bridge: if three squares sum to
1 mod 4, exactly one base is odd. -/
theorem three_sq_residue_one {a b c : ℕ} (h : (sq a + (sq b + sq c)) % 4 = 1) :
    (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0) ∨
    (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0) ∨
    (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1) := by
  have e1 := sq_residue a
  have e2 := sq_residue b
  have e3 := sq_residue c
  have ht : (residueOf (oddB a) + (residueOf (oddB b) + residueOf (oddB c))) % 4 = 1 := by
    rw [← e1, ← e2, ← e3, mod_add3 (sq a) (sq b) (sq c) 4 (by decide)]
    exact h
  rcases residueTable_one (oddB a) (oddB b) (oddB c) ht with ⟨ha, hb, hc⟩ |
    ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact Or.inl ⟨odd_of_oddB_true ha, even_of_oddB_false hb, even_of_oddB_false hc⟩
  · exact Or.inr (Or.inl ⟨even_of_oddB_false ha, odd_of_oddB_true hb, even_of_oddB_false hc⟩)
  · exact Or.inr (Or.inr ⟨even_of_oddB_false ha, even_of_oddB_false hb, odd_of_oddB_true hc⟩)

/-! ## Part II: Definitions, Euler Brick Witness, and Saunderson Identity -/

def IsEulerBrick (a b c d e f : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
  sq (a) + sq (b) = sq (d) ∧
  sq (b) + sq (c) = sq (e) ∧
  sq (c) + sq (a) = sq (f)

def IsPerfectCuboid (a b c d e f g : ℕ) : Prop :=
  IsEulerBrick a b c d e f ∧ 0 < g ∧ sq (a) + sq (b) + sq (c) = sq (g)

def IsPrimitive (a b c : ℕ) : Prop :=
  Nat.gcd a (Nat.gcd b c) = 1

def NoPerfectCuboid : Prop :=
  ¬ ∃ a b c d e f g : ℕ, IsPerfectCuboid a b c d e f g

theorem eulerBrick_44_117_240 : IsEulerBrick 44 117 240 125 267 244 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

namespace ZR
open PLT

/-! ### Nat subtraction helpers -/

theorem sub_add_zero' (a b : ℕ) : a - (a + b) = 0 := by
  induction b with
  | zero => exact sub_self' a
  | succ b' ih =>
    have e : a + Nat.succ b' = Nat.succ (a + b') := rfl
    rw [e, Nat.sub_succ, ih]
    rfl

theorem sub_eq_zero_le (n m : ℕ) : n - m = 0 → n ≤ m := by
  induction n generalizing m with
  | zero => intro _; exact Nat.zero_le m
  | succ n' ih =>
    intro h
    cases m with
    | zero => rw [Nat.sub_zero] at h; exact absurd h (succ_ne_zero' n')
    | succ m' =>
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_le_succ (ih m' h)

/-! ### The subNatNat match and eliminator -/

theorem subNatNat_match (m n : ℕ) :
    Int.subNatNat m n
      = match n - m with
        | 0 => Int.ofNat (m - n)
        | Nat.succ k => Int.negSucc k := rfl

theorem subNatNat_of_le (i n : ℕ) : Int.subNatNat (n + i) n = Int.ofNat i := by
  rw [subNatNat_match, sub_add_zero' n i]
  show Int.ofNat ((n + i) - n) = Int.ofNat i
  rw [Nat.add_comm n i, add_sub_self' i n]

theorem subNatNat_succ_succ (a b : ℕ) :
    Int.subNatNat (Nat.succ a) (Nat.succ b) = Int.subNatNat a b := by
  rw [subNatNat_match, subNatNat_match, Nat.succ_sub_succ]
  cases heq : b - a with
  | zero => rw [Nat.succ_sub_succ]
  | succ k => rfl

theorem subNatNat_add : ∀ m k, Int.subNatNat m (m + Nat.succ k) = Int.negSucc k := by
  intro m
  induction m with
  | zero => intro k; rw [Nat.zero_add]; rfl
  | succ m' ih =>
    intro k
    rw [Nat.succ_add, subNatNat_succ_succ]
    exact ih k

theorem snn_elim {motive : ℕ → ℕ → Int → Prop}
    (h1 : ∀ i n, motive (n + i) n (Int.ofNat i))
    (h2 : ∀ i m, motive m (m + Nat.succ i) (Int.negSucc i)) :
    ∀ m n, motive m n (Int.subNatNat m n) := by
  intro m n
  rcases Nat.lt_or_ge m n with hlt | hge
  · obtain ⟨k, hk⟩ : ∃ k, n = m + Nat.succ k := by
      have h0 : n = m + (n - m) := by
        rw [Nat.add_comm m (n - m)]
        exact (sub_add_cancel'' n m (le_of_lt' hlt)).symm
      cases he : n - m with
      | zero =>
        exfalso
        have hle : n ≤ m := sub_eq_zero_le n m he
        exact absurd (Nat.lt_of_lt_of_le hlt hle) (Nat.lt_irrefl m)
      | succ k =>
        refine ⟨k, ?_⟩
        rw [he] at h0
        exact h0
    subst hk
    rw [subNatNat_add]
    exact h2 k m
  · obtain ⟨i, hi⟩ : ∃ i, m = n + i :=
      ⟨m - n, by rw [← Nat.add_comm (m - n) n]; exact (sub_add_cancel'' m n hge).symm⟩
    subst hi
    rw [subNatNat_of_le]
    exact h1 i n




/-! ### Normal forms and shift lemmas -/

theorem subNatNat_zero_right (x : ℕ) : Int.subNatNat x 0 = Int.ofNat x := by
  rw [subNatNat_match, Nat.zero_sub]
  cases x <;> rfl

theorem SN (m i n : ℕ) : Int.subNatNat (m + n + i) n = Int.ofNat (m + i) := by
  induction n with
  | zero => rw [Nat.add_zero, subNatNat_zero_right]
  | succ n' ih =>
    rw [Nat.add_succ, Nat.succ_add, subNatNat_succ_succ]
    exact ih

theorem SN' (m n : ℕ) : Int.subNatNat (m + n) n = Int.ofNat m := by
  have h := SN m 0 n
  rwa [Nat.add_zero] at h

theorem SN2 (a b t : ℕ) : Int.subNatNat a b = Int.subNatNat (a + t) (b + t) := by
  induction t with
  | zero => rw [Nat.add_zero, Nat.add_zero]
  | succ t' ih =>
    rw [Nat.add_succ, Nat.add_succ, subNatNat_succ_succ]
    exact ih

theorem negOfNat_sub (n : ℕ) : Int.negOfNat n = Int.subNatNat 0 n := by
  rw [subNatNat_match]
  cases n <;> rfl

/-! ### Addition normal forms -/

theorem S1 (m p q : ℕ) : Int.ofNat m + Int.subNatNat p q = Int.subNatNat (m + p) q := by
  refine @snn_elim (fun p q z => Int.ofNat m + z = Int.subNatNat (m + p) q) ?_ ?_ p q
  · intro i n
    show Int.ofNat (m + i) = Int.subNatNat (m + (n + i)) n
    rw [← Nat.add_assoc m n i]
    rw [SN m i n]
  · intro i p
    show Int.subNatNat m (Nat.succ i) = Int.subNatNat (m + p) (p + Nat.succ i)
    rw [Nat.add_comm p (Nat.succ i)]
    rw [← SN2 m (Nat.succ i) p]

theorem S2 (k p q : ℕ) : Int.subNatNat p q + Int.ofNat k = Int.subNatNat (p + k) q := by
  refine @snn_elim (fun p q z => z + Int.ofNat k = Int.subNatNat (p + k) q) ?_ ?_ p q
  · intro i n
    show Int.ofNat (i + k) = Int.subNatNat ((n + i) + k) n
    rw [Nat.add_comm (n + i) k, ← Nat.add_assoc k n i]
    rw [SN k i n]
    rw [Nat.add_comm i k]
  · intro i p
    show Int.subNatNat k (Nat.succ i) = Int.subNatNat (p + k) (p + Nat.succ i)
    rw [Nat.add_comm p k]
    rw [Nat.add_comm p (Nat.succ i)]
    rw [← SN2 k (Nat.succ i) p]

theorem S4 (c p q : ℕ) : Int.subNatNat p q + Int.negSucc c = Int.subNatNat p (q + Nat.succ c) := by
  refine @snn_elim (fun p q z => z + Int.negSucc c = Int.subNatNat p (q + Nat.succ c)) ?_ ?_ p q
  · intro i n
    show Int.subNatNat i (Nat.succ c) = Int.subNatNat (n + i) (n + Nat.succ c)
    rw [Nat.add_comm n i]
    rw [Nat.add_comm n (Nat.succ c)]
    rw [← SN2 i (Nat.succ c) n]
  · intro k m
    show Int.subNatNat 0 (Nat.succ (Nat.succ (k + c)))
        = Int.subNatNat m (m + Nat.succ k + Nat.succ c)
    rw [SN2 0 (Nat.succ (Nat.succ (k + c))) m, Nat.zero_add,
        Nat.add_comm (Nat.succ (Nat.succ (k + c))) m,
        Nat.add_succ m (Nat.succ (k + c)), Nat.add_succ m (k + c),
        Nat.add_succ m k, Nat.add_succ (Nat.succ (m + k)) c, Nat.succ_add (m + k) c,
        Nat.add_assoc m k c]

theorem S5 (i p q : ℕ) : Int.negSucc i + Int.subNatNat p q = Int.subNatNat p (q + Nat.succ i) := by
  refine @snn_elim (fun p q z => Int.negSucc i + z = Int.subNatNat p (q + Nat.succ i)) ?_ ?_ p q
  · intro d n
    show Int.subNatNat d (Nat.succ i) = Int.subNatNat (n + d) (n + Nat.succ i)
    rw [Nat.add_comm n d]
    rw [Nat.add_comm n (Nat.succ i)]
    rw [← SN2 d (Nat.succ i) n]
  · intro k m
    show Int.subNatNat 0 (Nat.succ (Nat.succ (i + k)))
        = Int.subNatNat m (m + Nat.succ k + Nat.succ i)
    rw [SN2 0 (Nat.succ (Nat.succ (i + k))) m, Nat.zero_add,
        Nat.add_comm (Nat.succ (Nat.succ (i + k))) m,
        Nat.add_succ m (Nat.succ (i + k)), Nat.add_succ m (i + k),
        Nat.add_succ m k, Nat.add_succ (Nat.succ (m + k)) i, Nat.succ_add (m + k) i,
        Nat.add_assoc m k i, Nat.add_comm k i]

/-! ### Addition ring lemmas -/

theorem add_comm' (a b : Int) : a + b = b + a := by
  match a, b with
  | .ofNat a, .ofNat b => show Int.ofNat (a + b) = Int.ofNat (b + a); rw [Nat.add_comm]
  | .ofNat _, .negSucc _ => rfl
  | .negSucc _, .ofNat _ => rfl
  | .negSucc a, .negSucc b =>
    show Int.negSucc (a + b).succ = Int.negSucc (b + a).succ
    rw [Nat.add_comm]

theorem add_zero' (a : Int) : a + 0 = a := by
  match a with
  | .ofNat a => show Int.ofNat (a + 0) = Int.ofNat a; rw [Nat.add_zero]
  | .negSucc a => rfl

theorem zero_add' (a : Int) : 0 + a = a := by rw [add_comm', add_zero']

theorem add_assoc' (a b c : Int) : a + b + c = a + (b + c) := by
  match a, b, c with
  | .ofNat a, .ofNat b, .ofNat c =>
    show Int.ofNat ((a + b) + c) = Int.ofNat (a + (b + c)); rw [Nat.add_assoc]
  | .ofNat a, .ofNat b, .negSucc c =>
    show Int.subNatNat (a + b) (Nat.succ c) = Int.ofNat a + Int.subNatNat b (Nat.succ c)
    rw [S1 a b (Nat.succ c)]
  | .ofNat a, .negSucc b, .ofNat c =>
    show Int.subNatNat a (Nat.succ b) + Int.ofNat c = Int.ofNat a + Int.subNatNat c (Nat.succ b)
    rw [S2 c a (Nat.succ b)]
    rw [S1 a c (Nat.succ b)]
  | .ofNat a, .negSucc b, .negSucc c =>
    show Int.subNatNat a (Nat.succ b) + Int.negSucc c
      = Int.ofNat a + (Int.negSucc b + Int.negSucc c)
    rw [S4 c a (Nat.succ b), Nat.add_succ (Nat.succ b) c, Nat.succ_add b c]
    rfl
  | .negSucc a, .ofNat b, .ofNat c =>
    show Int.subNatNat b (Nat.succ a) + Int.ofNat c = Int.subNatNat (b + c) (Nat.succ a)
    rw [S2 c b (Nat.succ a)]
  | .negSucc a, .ofNat b, .negSucc c =>
    show Int.subNatNat b (Nat.succ a) + Int.negSucc c = Int.negSucc a + Int.subNatNat b (Nat.succ c)
    rw [S4 c b (Nat.succ a)]
    rw [S5 a b (Nat.succ c)]
    rw [Nat.add_comm (Nat.succ a) (Nat.succ c)]
  | .negSucc a, .negSucc b, .ofNat c =>
    show Int.subNatNat c (Nat.succ (Nat.succ (a + b)))
      = Int.negSucc a + Int.subNatNat c (Nat.succ b)
    rw [S5 a c (Nat.succ b), Nat.add_succ (Nat.succ b) a, Nat.succ_add b a,
        Nat.add_comm a b]
  | .negSucc a, .negSucc b, .negSucc c =>
    show Int.negSucc ((a + b).succ + c).succ = Int.negSucc (a + (b + c).succ).succ
    have e0 : (a + b).succ + c = a + (b + c).succ := by
      rw [Nat.succ_add, Nat.add_succ, Nat.add_assoc a b c]
    rw [e0]

/-! ### Multiplication coherence -/

theorem ofNat_mul_negOfNat (a w : ℕ) :
    Int.ofNat a * Int.negOfNat w = Int.negOfNat (a * w) := by
  cases w <;> rfl

theorem negOfNat_mul_ofNat (w a : ℕ) :
    Int.negOfNat w * Int.ofNat a = Int.negOfNat (w * a) := by
  cases w with
  | zero => show Int.ofNat (0 * a) = Int.negOfNat (0 * a); rw [Nat.zero_mul]; rfl
  | succ w' => rfl

theorem negOfNat_mul_negOfNat (w v : ℕ) :
    Int.negOfNat w * Int.negOfNat v = Int.ofNat (w * v) := by
  cases w with
  | zero =>
    cases v with
    | zero => rfl
    | succ v' =>
      show Int.negOfNat (0 * Nat.succ v') = Int.ofNat (0 * Nat.succ v')
      rw [Nat.zero_mul]; rfl
  | succ w' => cases v <;> rfl

theorem negSucc_mul_negOfNat (x w : ℕ) :
    Int.negSucc x * Int.negOfNat w = Int.ofNat (Nat.succ x * w) := by
  cases w <;> rfl

/-- Distributivity of `ofNat` over the `subNatNat` normal form. -/
theorem M1 (a p q : ℕ) :
    Int.ofNat a * Int.subNatNat p q = Int.subNatNat (a * p) (a * q) := by
  refine @snn_elim (fun p q z => Int.ofNat a * z = Int.subNatNat (a * p) (a * q)) ?_ ?_ p q
  · intro i n
    show Int.ofNat (a * i) = Int.subNatNat (a * (n + i)) (a * n)
    rw [Nat.left_distrib a n i, Nat.add_comm (a * n) (a * i), SN' (a * i) (a * n)]
  · intro k p
    show Int.negOfNat (a * Nat.succ k) = Int.subNatNat (a * p) (a * (p + Nat.succ k))
    rw [negOfNat_sub, Nat.left_distrib a p (Nat.succ k),
        SN2 0 (a * Nat.succ k) (a * p), Nat.zero_add,
        Nat.add_comm (a * Nat.succ k) (a * p)]

theorem M2 (a p q : ℕ) :
    Int.negSucc a * Int.subNatNat p q = Int.subNatNat (Nat.succ a * q) (Nat.succ a * p) := by
  refine @snn_elim (fun p q z => Int.negSucc a * z = Int.subNatNat (Nat.succ a * q) (Nat.succ a * p)) ?_ ?_ p q
  · intro i n
    show Int.negOfNat (Nat.succ a * i) = Int.subNatNat (Nat.succ a * n) (Nat.succ a * (n + i))
    rw [negOfNat_sub, Nat.left_distrib (Nat.succ a) n i,
        SN2 0 (Nat.succ a * i) (Nat.succ a * n), Nat.zero_add,
        Nat.add_comm (Nat.succ a * i) (Nat.succ a * n)]
  · intro k p
    show Int.ofNat (Nat.succ a * Nat.succ k)
        = Int.subNatNat (Nat.succ a * (p + Nat.succ k)) (Nat.succ a * p)
    rw [Nat.left_distrib (Nat.succ a) p (Nat.succ k),
        Nat.add_comm (Nat.succ a * p) (Nat.succ a * Nat.succ k),
        SN' (Nat.succ a * Nat.succ k) (Nat.succ a * p)]

theorem mul_comm' (a b : Int) : a * b = b * a := by
  match a, b with
  | .ofNat a, .ofNat b => show Int.ofNat (a * b) = Int.ofNat (b * a); rw [Nat.mul_comm]
  | .ofNat a, .negSucc b => show Int.negOfNat (a * Nat.succ b) = Int.negOfNat (Nat.succ b * a); rw [Nat.mul_comm]
  | .negSucc a, .ofNat b => show Int.negOfNat (Nat.succ a * b) = Int.negOfNat (b * Nat.succ a); rw [Nat.mul_comm]
  | .negSucc a, .negSucc b =>
    show Int.ofNat (Nat.succ a * Nat.succ b) = Int.ofNat (Nat.succ b * Nat.succ a)
    rw [Nat.mul_comm]

theorem mul_one' (a : Int) : a * 1 = a := by
  match a with
  | .ofNat a => show Int.ofNat (a * 1) = Int.ofNat a; rw [Nat.mul_one]
  | .negSucc a => show Int.negOfNat (Nat.succ a * 1) = Int.negSucc a; rw [Nat.mul_one]; rfl

theorem one_mul' (a : Int) : 1 * a = a := by rw [mul_comm', mul_one']

theorem mul_zero' (a : Int) : a * 0 = 0 := by
  match a with
  | .ofNat a => show Int.ofNat (a * 0) = Int.ofNat 0; rw [Nat.mul_zero]
  | .negSucc a => show Int.negOfNat (Nat.succ a * 0) = Int.ofNat 0; rw [Nat.mul_zero]; rfl

theorem zero_mul' (a : Int) : 0 * a = 0 := by rw [mul_comm', mul_zero']

theorem ON (x y : ℕ) : Int.ofNat x + Int.negOfNat y = Int.subNatNat x y := by
  cases y with
  | zero => show Int.ofNat (x + 0) = Int.subNatNat x 0; rw [Nat.add_zero, subNatNat_zero_right]
  | succ y' => rfl

theorem NO (x y : ℕ) : Int.negOfNat x + Int.ofNat y = Int.subNatNat y x := by
  cases x with
  | zero => show Int.ofNat (0 + y) = Int.subNatNat y 0; rw [Nat.zero_add, subNatNat_zero_right]
  | succ x' => rfl

theorem NN (x y : ℕ) : Int.negOfNat x + Int.negOfNat y = Int.negOfNat (x + y) := by
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' => show Int.negSucc y' = Int.negSucc (0 + y'); rw [Nat.zero_add y']
  | succ x' =>
    cases y with
    | zero =>
      cases x' with
      | zero => rfl
      | succ k => rfl
    | succ y' =>
      show Int.negSucc (x' + y' + 1) = Int.negSucc (Nat.succ x' + y')
      rw [Nat.succ_add x' y']

theorem nat_shift_add (b c : ℕ) : b + c + 2 = Nat.succ b + Nat.succ c := by
  rw [Nat.succ_add, Nat.add_succ]
  rfl

theorem mul_add' (a b c : Int) : a * (b + c) = a * b + a * c := by
  match a, b, c with
  | .ofNat a, .ofNat b, .ofNat c =>
    show Int.ofNat (a * (b + c)) = Int.ofNat (a * b + a * c)
    rw [Nat.left_distrib]
  | .ofNat a, .ofNat b, .negSucc c =>
    show Int.ofNat a * Int.subNatNat b (Nat.succ c)
      = Int.ofNat (a * b) + Int.negOfNat (a * Nat.succ c)
    rw [M1 a b (Nat.succ c), ON (a * b) (a * Nat.succ c)]
  | .ofNat a, .negSucc b, .ofNat c =>
    show Int.ofNat a * Int.subNatNat c (Nat.succ b)
      = Int.negOfNat (a * Nat.succ b) + Int.ofNat (a * c)
    rw [M1 a c (Nat.succ b), NO (a * Nat.succ b) (a * c)]
  | .ofNat a, .negSucc b, .negSucc c =>
    show Int.negOfNat (a * (b + c + 2))
      = Int.negOfNat (a * Nat.succ b) + Int.negOfNat (a * Nat.succ c)
    rw [NN (a * Nat.succ b) (a * Nat.succ c), nat_shift_add b c,
        PLT.mul_add' a (Nat.succ b) (Nat.succ c)]
  | .negSucc a, .ofNat b, .ofNat c =>
    show Int.negOfNat (Nat.succ a * (b + c))
      = Int.negOfNat (Nat.succ a * b) + Int.negOfNat (Nat.succ a * c)
    rw [NN (Nat.succ a * b) (Nat.succ a * c), PLT.mul_add' (Nat.succ a) b c]
  | .negSucc a, .ofNat b, .negSucc c =>
    show Int.negSucc a * Int.subNatNat b (Nat.succ c)
      = Int.negOfNat (Nat.succ a * b) + Int.ofNat (Nat.succ a * Nat.succ c)
    rw [M2 a b (Nat.succ c), NO (Nat.succ a * b) (Nat.succ a * Nat.succ c)]
  | .negSucc a, .negSucc b, .ofNat c =>
    show Int.negSucc a * Int.subNatNat c (Nat.succ b)
      = Int.ofNat (Nat.succ a * Nat.succ b) + Int.negOfNat (Nat.succ a * c)
    rw [M2 a c (Nat.succ b), ON (Nat.succ a * Nat.succ b) (Nat.succ a * c)]
  | .negSucc a, .negSucc b, .negSucc c =>
    show Int.ofNat (Nat.succ a * (b + c + 2))
      = Int.ofNat (Nat.succ a * Nat.succ b + Nat.succ a * Nat.succ c)
    rw [nat_shift_add b c, PLT.mul_add' (Nat.succ a) (Nat.succ b) (Nat.succ c)]

theorem add_mul' (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [mul_comm' (a + b) c, mul_add' c a b, mul_comm' c a, mul_comm' c b]

/-! ### Negation -/

theorem neg_negOfNat (w : ℕ) : -Int.negOfNat w = Int.ofNat w := by
  cases w <;> rfl

theorem neg_neg' (a : Int) : -(-a) = a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem mul_neg' (a b : Int) : a * -b = -(a * b) := by
  match a, b with
  | .ofNat a, .ofNat b =>
    cases b with
    | zero => show Int.ofNat (a * 0) = Int.negOfNat (a * 0); rw [Nat.mul_zero a]; rfl
    | succ b' => rfl
  | .ofNat a, .negSucc b =>
    show Int.ofNat (a * Nat.succ b) = -(Int.ofNat a * Int.negSucc b)
    rw [← neg_negOfNat (a * Nat.succ b)]
    rfl
  | .negSucc a, .ofNat b =>
    cases b with
    | zero =>
      show Int.negOfNat (Nat.succ a * 0) = -(Int.negSucc a * Int.ofNat 0)
      rw [Nat.mul_zero (Nat.succ a)]
      rfl
    | succ b' =>
      show Int.ofNat (Nat.succ a * Nat.succ b') = -Int.negOfNat (Nat.succ a * Nat.succ b')
      rw [neg_negOfNat (Nat.succ a * Nat.succ b')]
  | .negSucc a, .negSucc b => rfl

theorem neg_mul' (a b : Int) : -a * b = -(a * b) := by
  rw [mul_comm' (-a) b, mul_neg' b a, mul_comm' b a]

theorem subNatNat_self (n : ℕ) : Int.subNatNat n n = Int.ofNat 0 := by
  induction n with
  | zero => rfl
  | succ n' ih => rw [subNatNat_succ_succ]; exact ih

theorem neg_subNatNat (m n : ℕ) : -Int.subNatNat m n = Int.subNatNat n m := by
  refine @snn_elim (fun m n z => -z = Int.subNatNat n m) ?_ ?_ m n
  · intro i n
    cases i with
    | zero => show Int.ofNat 0 = Int.subNatNat n (n + 0); rw [Nat.add_zero, subNatNat_self]
    | succ i' =>
      show Int.negSucc i' = Int.subNatNat n (n + Nat.succ i')
      rw [subNatNat_add]
  · intro i m
    show Int.ofNat (Nat.succ i) = Int.subNatNat (m + Nat.succ i) m
    rw [subNatNat_of_le]

theorem neg_add' (a b : Int) : -(a + b) = -a + -b := by
  match a, b with
  | .ofNat a, .ofNat b =>
    show Int.negOfNat (a + b) = Int.negOfNat a + Int.negOfNat b
    exact (NN a b).symm
  | .ofNat a, .negSucc b =>
    calc -(Int.ofNat a + Int.negSucc b) = -Int.subNatNat a (Nat.succ b) := rfl
      _ = Int.subNatNat (Nat.succ b) a := neg_subNatNat a (Nat.succ b)
      _ = Int.negOfNat a + Int.ofNat (b + 1) := (NO a (b + 1)).symm
  | .negSucc a, .ofNat b =>
    calc -(Int.negSucc a + Int.ofNat b) = -Int.subNatNat b (Nat.succ a) := rfl
      _ = Int.subNatNat (Nat.succ a) b := neg_subNatNat b (Nat.succ a)
      _ = Int.ofNat (a + 1) + Int.negOfNat b := (ON (a + 1) b).symm
  | .negSucc a, .negSucc b =>
    show Int.ofNat (a + b + 2) = Int.ofNat (a + 1 + (b + 1))
    rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1)]
    rfl

theorem negOfNat_mul_negSucc (w v : ℕ) :
    Int.negOfNat w * Int.negSucc v = Int.ofNat (w * Nat.succ v) := by
  cases w with
  | zero => show Int.negOfNat (0 * Nat.succ v) = Int.ofNat (0 * Nat.succ v); rw [Nat.zero_mul]; rfl
  | succ w' => rfl

/-! ### Axiom-free Nat ring helpers (Nat.mul_assoc is propext-tainted on this toolchain) -/

theorem nata (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show Nat.succ (a + b + c) = Nat.succ (a + (b + c))
    rw [ih]

theorem nmd (n a b : Nat) : n * (a + b) = n * a + n * b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show n * (Nat.succ (a + b)) = n * a + n * (Nat.succ b)
    show n * (a + b) + n = n * a + (n * b + n)
    rw [ih, nata (n * a) (n * b) n]

theorem nmul_assoc (n m k : Nat) : n * m * k = n * (m * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show n * m * k + n * m = n * (m * k + m)
    rw [nmd n (m * k) m, ih]

theorem mul_assoc' (a b c : Int) : a * b * c = a * (b * c) := by
  match a, b, c with
  | .ofNat a, .ofNat b, .ofNat c =>
    show Int.ofNat (a * b * c) = Int.ofNat (a * (b * c))
    rw [nmul_assoc]
  | .ofNat a, .ofNat b, .negSucc c =>
    rw [show Int.ofNat b * Int.negSucc c = Int.negOfNat (b * Nat.succ c) from rfl,
        ofNat_mul_negOfNat a (b * Nat.succ c)]
    show Int.negOfNat (a * b * Nat.succ c) = Int.negOfNat (a * (b * Nat.succ c))
    rw [nmul_assoc]
  | .ofNat a, .negSucc b, .ofNat c =>
    rw [show Int.ofNat a * Int.negSucc b = Int.negOfNat (a * Nat.succ b) from rfl,
        show Int.negSucc b * Int.ofNat c = Int.negOfNat (Nat.succ b * c) from rfl,
        negOfNat_mul_ofNat (a * Nat.succ b) c, ofNat_mul_negOfNat a (Nat.succ b * c)]
    show Int.negOfNat (a * Nat.succ b * c) = Int.negOfNat (a * (Nat.succ b * c))
    rw [nmul_assoc]
  | .ofNat a, .negSucc b, .negSucc c =>
    rw [show Int.ofNat a * Int.negSucc b = Int.negOfNat (a * Nat.succ b) from rfl,
        negOfNat_mul_negSucc (a * Nat.succ b) c]
    show Int.ofNat (a * Nat.succ b * Nat.succ c) = Int.ofNat (a * (Nat.succ b * Nat.succ c))
    rw [nmul_assoc]
  | .negSucc a, .ofNat b, .ofNat c =>
    rw [show Int.negSucc a * Int.ofNat b = Int.negOfNat (Nat.succ a * b) from rfl,
        negOfNat_mul_ofNat (Nat.succ a * b) c]
    show Int.negOfNat (Nat.succ a * b * c) = Int.negOfNat (Nat.succ a * (b * c))
    rw [nmul_assoc]
  | .negSucc a, .ofNat b, .negSucc c =>
    rw [show Int.ofNat b * Int.negSucc c = Int.negOfNat (b * Nat.succ c) from rfl,
        show Int.negSucc a * Int.ofNat b = Int.negOfNat (Nat.succ a * b) from rfl,
        negOfNat_mul_negSucc (Nat.succ a * b) c, negSucc_mul_negOfNat a (b * Nat.succ c)]
    show Int.ofNat (Nat.succ a * b * Nat.succ c) = Int.ofNat (Nat.succ a * (b * Nat.succ c))
    rw [nmul_assoc]
  | .negSucc a, .negSucc b, .ofNat c =>
    rw [show Int.negSucc b * Int.ofNat c = Int.negOfNat (Nat.succ b * c) from rfl,
        negSucc_mul_negOfNat a (Nat.succ b * c)]
    show Int.ofNat (Nat.succ a * Nat.succ b * c) = Int.ofNat (Nat.succ a * (Nat.succ b * c))
    rw [nmul_assoc]
  | .negSucc a, .negSucc b, .negSucc c =>
    show Int.negOfNat (Nat.succ a * Nat.succ b * Nat.succ c)
      = Int.negOfNat (Nat.succ a * (Nat.succ b * Nat.succ c))
    rw [nmul_assoc]

theorem mul_left_comm' (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc' a b c, mul_comm' a b, mul_assoc' b a c]

theorem sub_eq_add_neg' (a b : Int) : a - b = a + -b := rfl

theorem add_neg_cancel' (a : Int) : a + -a = 0 := by
  match a with
  | .ofNat a =>
    cases a with
    | zero => rfl
    | succ k =>
      show Int.subNatNat (Nat.succ k) (Nat.succ k) = Int.ofNat 0
      rw [subNatNat_succ_succ, subNatNat_self]
  | .negSucc a =>
    cases a with
    | zero => rfl
    | succ k =>
      show Int.subNatNat (Nat.succ (Nat.succ k)) (Nat.succ (Nat.succ k)) = Int.ofNat 0
      rw [subNatNat_succ_succ, subNatNat_succ_succ, subNatNat_self]

theorem int2_4 : (2 : Int) * 4 = 8 := rfl
theorem int2_8 : (2 : Int) * 8 = 16 := rfl

theorem mul_two' (a : Int) : a * 2 = a + a := by
  rw [show (2 : Int) = 1 + 1 from rfl, mul_add', mul_one']

theorem neg2 (P : Int) : -P + -P = -(P * 2) := by
  rw [← neg_add', mul_two' P]

theorem int4_2 : (4 : Int) * 2 = 8 := rfl
theorem int8_2 : (8 : Int) * 2 = 16 := rfl
theorem int4_4 : (4 : Int) * 4 = 16 := rfl

end ZR

namespace SAUP
set_option maxHeartbeats 4000000 in
theorem Lx' (x y z : Int) :
    sq (x * (4 * sq y - sq z))
      = (x * x) * (((4 * (y * y)) * (4 * (y * y))))
        + ((x * x) * (-((8 * (y * y)) * (z * z))) + (x * x) * (((z * z) * (z * z)))) := by
  show (x * (4 * (y * y) - z * z)) * (x * (4 * (y * y) - z * z)) = _
  rw [ZR.sub_eq_add_neg' (4 * (y * y)) (z * z)]
  rw [ZR.mul_assoc' x (4 * (y * y) + -(z * z)) (x * (4 * (y * y) + -(z * z)))]
  rw [ZR.mul_comm' (4 * (y * y) + -(z * z)) (x * (4 * (y * y) + -(z * z)))]
  rw [← ZR.mul_assoc' x (x * (4 * (y * y) + -(z * z))) (4 * (y * y) + -(z * z))]
  rw [← ZR.mul_assoc' x x (4 * (y * y) + -(z * z))]
  rw [ZR.mul_assoc' (x * x) (4 * (y * y) + -(z * z)) (4 * (y * y) + -(z * z))]
  rw [ZR.add_mul' (4 * (y * y)) (-(z * z)) (4 * (y * y) + -(z * z))]
  rw [ZR.mul_add' (4 * (y * y)) (4 * (y * y)) (-(z * z))]
  rw [ZR.mul_add' (-(z * z)) (4 * (y * y)) (-(z * z))]
  rw [ZR.mul_neg' (4 * (y * y)) (z * z)]
  rw [ZR.neg_mul' (z * z) (4 * (y * y))]
  rw [ZR.mul_comm' (z * z) (4 * (y * y))]
  rw [ZR.mul_neg' (-(z * z)) (z * z)]
  rw [ZR.neg_mul' (z * z) (z * z)]
  rw [ZR.neg_neg' (((z * z) * (z * z)))]
  rw [ZR.add_assoc' ((4 * (y * y)) * (4 * (y * y))) (-(((4 * (y * y)) * (z * z)))) (-(((4 * (y * y)) * (z * z))) + ((z * z) * (z * z)))]
  rw [← ZR.add_assoc' (-(((4 * (y * y)) * (z * z)))) (-(((4 * (y * y)) * (z * z)))) ((z * z) * (z * z))]
  rw [← ZR.neg_add' ((4 * (y * y)) * (z * z)) ((4 * (y * y)) * (z * z))]
  rw [← ZR.mul_two' ((4 * (y * y)) * (z * z))]
  rw [ZR.mul_comm' ((4 * (y * y)) * (z * z)) 2]
  rw [← ZR.mul_assoc' 2 (4 * (y * y)) (z * z)]
  have h24 : (2:Int) * (4 * (y * y)) = 8 * (y * y) := by
    rw [← ZR.mul_assoc' 2 4 (y * y), ZR.mul_comm' 2 4, ZR.int4_2]
  rw [h24]
  rw [ZR.mul_add' (x * x) ((4 * (y * y)) * (4 * (y * y))) (-((8 * (y * y)) * (z * z)) + ((z * z) * (z * z)))]
  rw [ZR.mul_add' (x * x) (-((8 * (y * y)) * (z * z))) ((z * z) * (z * z))]

set_option maxHeartbeats 4000000 in
theorem Ly' (x y z : Int) :
    sq (y * (4 * sq x - sq z))
      = (y * y) * (((4 * (x * x)) * (4 * (x * x))))
        + ((y * y) * (-((8 * (x * x)) * (z * z))) + (y * y) * (((z * z) * (z * z)))) := by
  show (y * (4 * (x * x) - z * z)) * (y * (4 * (x * x) - z * z)) = _
  rw [ZR.sub_eq_add_neg' (4 * (x * x)) (z * z)]
  rw [ZR.mul_assoc' y (4 * (x * x) + -(z * z)) (y * (4 * (x * x) + -(z * z)))]
  rw [ZR.mul_comm' (4 * (x * x) + -(z * z)) (y * (4 * (x * x) + -(z * z)))]
  rw [← ZR.mul_assoc' y (y * (4 * (x * x) + -(z * z))) (4 * (x * x) + -(z * z))]
  rw [← ZR.mul_assoc' y y (4 * (x * x) + -(z * z))]
  rw [ZR.mul_assoc' (y * y) (4 * (x * x) + -(z * z)) (4 * (x * x) + -(z * z))]
  rw [ZR.add_mul' (4 * (x * x)) (-(z * z)) (4 * (x * x) + -(z * z))]
  rw [ZR.mul_add' (4 * (x * x)) (4 * (x * x)) (-(z * z))]
  rw [ZR.mul_add' (-(z * z)) (4 * (x * x)) (-(z * z))]
  rw [ZR.mul_neg' (4 * (x * x)) (z * z)]
  rw [ZR.neg_mul' (z * z) (4 * (x * x))]
  rw [ZR.mul_comm' (z * z) (4 * (x * x))]
  rw [ZR.mul_neg' (-(z * z)) (z * z)]
  rw [ZR.neg_mul' (z * z) (z * z)]
  rw [ZR.neg_neg' (((z * z) * (z * z)))]
  rw [ZR.add_assoc' ((4 * (x * x)) * (4 * (x * x))) (-(((4 * (x * x)) * (z * z)))) (-(((4 * (x * x)) * (z * z))) + ((z * z) * (z * z)))]
  rw [← ZR.add_assoc' (-(((4 * (x * x)) * (z * z)))) (-(((4 * (x * x)) * (z * z)))) ((z * z) * (z * z))]
  rw [← ZR.neg_add' ((4 * (x * x)) * (z * z)) ((4 * (x * x)) * (z * z))]
  rw [← ZR.mul_two' ((4 * (x * x)) * (z * z))]
  rw [ZR.mul_comm' ((4 * (x * x)) * (z * z)) 2]
  rw [← ZR.mul_assoc' 2 (4 * (x * x)) (z * z)]
  have h24 : (2:Int) * (4 * (x * x)) = 8 * (x * x) := by
    rw [← ZR.mul_assoc' 2 4 (x * x), ZR.mul_comm' 2 4, ZR.int4_2]
  rw [h24]
  rw [ZR.mul_add' (y * y) ((4 * (x * x)) * (4 * (x * x))) (-((8 * (x * x)) * (z * z)) + ((z * z) * (z * z)))]
  rw [ZR.mul_add' (y * y) (-((8 * (x * x)) * (z * z))) ((z * z) * (z * z))]

set_option maxHeartbeats 4000000 in
theorem hA' (x y z : Int) :
    (((x * x) * ((4 * (y * y)) * (4 * (y * y)))) + (((y * y) * ((4 * (x * x)) * (4 * (x * x)))) + (((x * x) * (-((8 * (y * y)) * (z * z)))) + ((y * y) * (-((8 * (x * x)) * (z * z)))))))
      = ((16 * (x * x)) * (y * y)) * (sq x + sq y - sq z) := by
  show (((x * x) * ((4 * (y * y)) * (4 * (y * y)))) + (((y * y) * ((4 * (x * x)) * (4 * (x * x)))) + (((x * x) * (-((8 * (y * y)) * (z * z)))) + ((y * y) * (-((8 * (x * x)) * (z * z))))))) = ((16 * (x * x)) * (y * y)) * ((x * x) + (y * y) - (z * z))
  rw [ZR.sub_eq_add_neg' ((x * x) + (y * y)) (z * z)]
  rw [ZR.mul_add' ((16 * (x * x)) * (y * y)) ((x * x) + (y * y)) (-((z * z)))]
  rw [ZR.mul_neg' ((16 * (x * x)) * (y * y)) (z * z)]
  rw [ZR.mul_add' ((16 * (x * x)) * (y * y)) (x * x) (y * y)]
  rw [← ZR.mul_assoc' (x * x) (4 * (y * y)) (4 * (y * y))]
  rw [ZR.mul_comm' (x * x) (4 * (y * y))]
  rw [ZR.mul_assoc' 4 (y * y) (x * x)]
  rw [ZR.mul_comm' (y * y) (x * x)]
  rw [ZR.mul_comm' (4 * ((x * x) * (y * y))) (4 * (y * y))]
  rw [ZR.mul_assoc' 4 (y * y) (4 * ((x * x) * (y * y)))]
  rw [ZR.mul_comm' (y * y) (4 * ((x * x) * (y * y)))]
  rw [← ZR.mul_assoc' 4 (4 * ((x * x) * (y * y))) (y * y)]
  rw [← ZR.mul_assoc' 4 4 ((x * x) * (y * y))]
  rw [ZR.int4_4]
  rw [← ZR.mul_assoc' 16 (x * x) (y * y)]
  rw [← ZR.mul_assoc' (y * y) (4 * (x * x)) (4 * (x * x))]
  rw [ZR.mul_comm' (y * y) (4 * (x * x))]
  rw [ZR.mul_assoc' 4 (x * x) (y * y)]
  rw [ZR.mul_comm' (4 * ((x * x) * (y * y))) (4 * (x * x))]
  rw [ZR.mul_assoc' 4 (x * x) (4 * ((x * x) * (y * y)))]
  rw [ZR.mul_comm' (x * x) (4 * ((x * x) * (y * y)))]
  rw [← ZR.mul_assoc' 4 (4 * ((x * x) * (y * y))) (x * x)]
  rw [← ZR.mul_assoc' 4 4 ((x * x) * (y * y))]
  rw [ZR.int4_4]
  rw [← ZR.mul_assoc' 16 (x * x) (y * y)]
  rw [ZR.mul_neg' (x * x) ((8 * (y * y)) * (z * z))]
  rw [ZR.mul_comm' (x * x) ((8 * (y * y)) * (z * z))]
  rw [ZR.mul_assoc' (8 * (y * y)) (z * z) (x * x)]
  rw [ZR.mul_comm' (z * z) (x * x)]
  rw [ZR.mul_assoc' 8 (y * y) ((x * x) * (z * z))]
  rw [← ZR.mul_assoc' (y * y) (x * x) (z * z)]
  rw [ZR.mul_comm' (y * y) (x * x)]
  rw [ZR.mul_assoc' (x * x) (y * y) (z * z)]
  rw [← ZR.mul_assoc' 8 (x * x) ((y * y) * (z * z))]
  rw [← ZR.mul_assoc' (8 * (x * x)) (y * y) (z * z)]
  rw [ZR.mul_neg' (y * y) ((8 * (x * x)) * (z * z))]
  rw [ZR.mul_comm' (y * y) ((8 * (x * x)) * (z * z))]
  rw [ZR.mul_assoc' (8 * (x * x)) (z * z) (y * y)]
  rw [ZR.mul_comm' (z * z) (y * y)]
  rw [ZR.mul_assoc' 8 (x * x) ((y * y) * (z * z))]
  rw [← ZR.mul_assoc' (x * x) (y * y) (z * z)]
  rw [ZR.mul_assoc' (x * x) (y * y) (z * z)]
  rw [← ZR.mul_assoc' 8 (x * x) ((y * y) * (z * z))]
  rw [← ZR.mul_assoc' (8 * (x * x)) (y * y) (z * z)]
  rw [← ZR.neg_add' (((8 * (x * x)) * (y * y)) * (z * z)) (((8 * (x * x)) * (y * y)) * (z * z))]
  rw [← ZR.mul_two' (((8 * (x * x)) * (y * y)) * (z * z))]
  rw [ZR.mul_comm' (((8 * (x * x)) * (y * y)) * (z * z)) 2]
  rw [← ZR.mul_assoc' 2 ((8 * (x * x)) * (y * y)) (z * z)]
  rw [← ZR.mul_assoc' 2 (8 * (x * x)) (y * y)]
  have h216 : (2:Int) * (8 * (x * x)) = 16 * (x * x) := by
    rw [← ZR.mul_assoc' 2 8 (x * x), ZR.mul_comm' 2 8, ZR.int8_2]
  rw [h216]
  rw [ZR.add_comm' (((16 * (x * x)) * (y * y)) * (x * x)) (((16 * (x * x)) * (y * y)) * (y * y))]
  rw [← ZR.add_assoc' (((16 * (x * x)) * (y * y)) * (y * y)) (((16 * (x * x)) * (y * y)) * (x * x)) (-(((((16 * (x * x)) * (y * y)) * (z * z)))))]

set_option maxHeartbeats 4000000 in
theorem sq_pow3' (z : Int) : sq (pow3 z) = (z * z) * ((z * z) * (z * z)) := by
  show ((z * z) * z) * ((z * z) * z) = (z * z) * ((z * z) * (z * z))
  rw [ZR.mul_assoc' (z * z) z ((z * z) * z)]
  rw [← ZR.mul_assoc' z (z * z) z]
  rw [ZR.mul_comm' z (z * z)]
  rw [ZR.mul_comm' (z * z) (((z * z) * z) * z)]
  rw [ZR.mul_assoc' (z * z) z z]
  rw [ZR.mul_assoc' (z * z) (z * z) (z * z)]

theorem mul_zero' (a : Int) : a * 0 = 0 := by
  have h0 : (0:Int) = a - a := by rw [ZR.sub_eq_add_neg' a a, ZR.add_neg_cancel' a]
  rw [h0, ZR.sub_eq_add_neg' a a, ZR.mul_add' a a (-a), ZR.mul_neg' a a,
    ZR.add_neg_cancel' (a * a), ZR.add_neg_cancel' a]

theorem add_zero' (a : Int) : a + 0 = a := by
  match a with
  | .ofNat n => show Int.ofNat (n + 0) = Int.ofNat n; rw [Nat.add_zero]
  | .negSucc n => show Int.negSucc (n + 0) = Int.negSucc n; rw [Nat.add_zero]

set_option maxHeartbeats 4000000 in
theorem pow4z' (z : Int) : pow4 z = (z * z) * (z * z) := by
  show (((z * z) * z) * z) = (z * z) * (z * z)
  rw [ZR.mul_assoc' (z * z) z z]

set_option maxHeartbeats 4000000 in
theorem e1' (x y z : Int) :
    sq (x * (4 * sq y - sq z)) + sq (y * (4 * sq x - sq z))
      = sq (pow3 z) + (16 * sq x * sq y + pow4 z) * (sq x + sq y - sq z) := by
  rw [Lx', Ly', sq_pow3', pow4z']
  show (((x * x) * ((4 * (y * y)) * (4 * (y * y)))) + (((x * x) * (-((8 * (y * y)) * (z * z)))) + ((x * x) * ((z * z) * (z * z))))) + (((y * y) * ((4 * (x * x)) * (4 * (x * x)))) + (((y * y) * (-((8 * (x * x)) * (z * z)))) + ((y * y) * ((z * z) * (z * z)))))
    = ((z * z) * ((z * z) * (z * z))) + ((((16 * (x * x)) * (y * y)) + ((z * z) * (z * z))) * (((x * x) + (y * y)) + -(z * z)))
  rw [ZR.mul_add' (((16 * (x * x)) * (y * y)) + ((z * z) * (z * z))) ((x * x) + (y * y)) (-(z * z))]
  rw [ZR.mul_neg' (((16 * (x * x)) * (y * y)) + ((z * z) * (z * z))) (z * z)]
  rw [ZR.add_mul' (((16 * (x * x)) * (y * y))) (((z * z) * (z * z))) ((x * x) + (y * y))]
  rw [ZR.mul_add' (((16 * (x * x)) * (y * y))) (x * x) (y * y)]
  rw [ZR.mul_add' (((z * z) * (z * z))) (x * x) (y * y)]
  rw [ZR.add_mul' (((16 * (x * x)) * (y * y))) (((z * z) * (z * z))) (z * z)]
  rw [ZR.neg_add' ((((16 * (x * x)) * (y * y)) * (z * z))) ((((z * z) * (z * z)) * (z * z)))]
  rw [← ZR.add_assoc' ((x * x) * ((4 * (y * y)) * (4 * (y * y)))) ((x * x) * (-((8 * (y * y)) * (z * z)))) ((x * x) * ((z * z) * (z * z)))]
  rw [← ZR.add_assoc' ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) ((y * y) * (-((8 * (x * x)) * (z * z)))) ((y * y) * ((z * z) * (z * z)))]
  rw [ZR.add_assoc' (((x * x) * ((4 * (y * y)) * (4 * (y * y)))) + ((x * x) * (-((8 * (y * y)) * (z * z))))) ((x * x) * ((z * z) * (z * z))) ((((y * y) * ((4 * (x * x)) * (4 * (x * x)))) + ((y * y) * (-((8 * (x * x)) * (z * z))))) + ((y * y) * ((z * z) * (z * z))))]
  rw [ZR.add_assoc' ((x * x) * ((4 * (y * y)) * (4 * (y * y)))) ((x * x) * (-((8 * (y * y)) * (z * z)))) (((x * x) * ((z * z) * (z * z))) + ((((y * y) * ((4 * (x * x)) * (4 * (x * x)))) + ((y * y) * (-((8 * (x * x)) * (z * z))))) + ((y * y) * ((z * z) * (z * z)))))]
  rw [ZR.add_assoc' ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) ((y * y) * (-((8 * (x * x)) * (z * z)))) ((y * y) * ((z * z) * (z * z)))]
  rw [← ZR.add_assoc' ((x * x) * ((z * z) * (z * z))) ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) (((y * y) * (-((8 * (x * x)) * (z * z)))) + ((y * y) * ((z * z) * (z * z))))]
  rw [ZR.add_comm' ((x * x) * ((z * z) * (z * z))) ((y * y) * ((4 * (x * x)) * (4 * (x * x))))]
  rw [ZR.add_assoc' ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) ((x * x) * ((z * z) * (z * z))) (((y * y) * (-((8 * (x * x)) * (z * z)))) + ((y * y) * ((z * z) * (z * z))))]
  rw [← ZR.add_assoc' ((x * x) * (-((8 * (y * y)) * (z * z)))) ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) (((x * x) * ((z * z) * (z * z))) + (((y * y) * (-((8 * (x * x)) * (z * z)))) + ((y * y) * ((z * z) * (z * z)))))]
  rw [ZR.add_comm' ((x * x) * (-((8 * (y * y)) * (z * z)))) ((y * y) * ((4 * (x * x)) * (4 * (x * x))))]
  rw [ZR.add_assoc' ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) ((x * x) * (-((8 * (y * y)) * (z * z)))) (((x * x) * ((z * z) * (z * z))) + (((y * y) * (-((8 * (x * x)) * (z * z)))) + ((y * y) * ((z * z) * (z * z)))))]
  rw [← ZR.add_assoc' ((x * x) * ((z * z) * (z * z))) ((y * y) * (-((8 * (x * x)) * (z * z)))) ((y * y) * ((z * z) * (z * z)))]
  rw [ZR.add_comm' ((x * x) * ((z * z) * (z * z))) ((y * y) * (-((8 * (x * x)) * (z * z))))]
  rw [ZR.add_assoc' ((y * y) * (-((8 * (x * x)) * (z * z)))) ((x * x) * ((z * z) * (z * z))) ((y * y) * ((z * z) * (z * z)))]
  rw [← ZR.add_assoc' ((x * x) * (-((8 * (y * y)) * (z * z)))) ((y * y) * (-((8 * (x * x)) * (z * z)))) (((x * x) * ((z * z) * (z * z))) + ((y * y) * ((z * z) * (z * z))))]
  rw [← ZR.add_assoc' ((y * y) * ((4 * (x * x)) * (4 * (x * x)))) (((x * x) * (-((8 * (y * y)) * (z * z)))) + ((y * y) * (-((8 * (x * x)) * (z * z))))) (((x * x) * ((z * z) * (z * z))) + ((y * y) * ((z * z) * (z * z))))]
  rw [← ZR.add_assoc' ((x * x) * ((4 * (y * y)) * (4 * (y * y)))) (((y * y) * ((4 * (x * x)) * (4 * (x * x)))) + (((x * x) * (-((8 * (y * y)) * (z * z)))) + ((y * y) * (-((8 * (x * x)) * (z * z)))))) (((x * x) * ((z * z) * (z * z))) + ((y * y) * ((z * z) * (z * z))))]
  rw [hA']
  show ((((16 * (x * x)) * (y * y)) * (((x * x) + (y * y)) + -(z * z))) + (((x * x) * ((z * z) * (z * z))) + ((y * y) * ((z * z) * (z * z)))))
    = (((z * z) * ((z * z) * (z * z))) + ((((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))) + ((-((((16 * (x * x)) * (y * y)) * (z * z)))) + (-((((z * z) * (z * z)) * (z * z)))))))
  rw [ZR.mul_add' (((16 * (x * x)) * (y * y))) ((x * x) + (y * y)) (-(z * z))]
  rw [ZR.mul_neg' (((16 * (x * x)) * (y * y))) (z * z)]
  rw [ZR.mul_add' (((16 * (x * x)) * (y * y))) (x * x) (y * y)]
  rw [ZR.mul_comm' (x * x) (((z * z) * (z * z)))]
  rw [ZR.mul_comm' (y * y) (((z * z) * (z * z)))]
  rw [ZR.mul_comm' (z * z) (((z * z) * (z * z)))]
  rw [ZR.add_comm' (-((((16 * (x * x)) * (y * y)) * (z * z)))) (-((((z * z) * (z * z)) * (z * z))))]
  rw [← ZR.add_assoc' (((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))) (-((((z * z) * (z * z)) * (z * z)))) (-((((16 * (x * x)) * (y * y)) * (z * z))))]
  rw [← ZR.add_assoc' ((((z * z) * (z * z)) * (z * z))) ((((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))) + (-((((z * z) * (z * z)) * (z * z))))) (-((((16 * (x * x)) * (y * y)) * (z * z))))]
  rw [← ZR.add_assoc' ((((z * z) * (z * z)) * (z * z))) (((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))) (-((((z * z) * (z * z)) * (z * z))))]
  rw [← ZR.add_assoc' ((((z * z) * (z * z)) * (z * z))) ((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))]
  rw [ZR.add_comm' ((((z * z) * (z * z)) * (z * z))) ((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y)))]
  rw [ZR.add_assoc' ((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) ((((z * z) * (z * z)) * (z * z))) ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))]
  rw [ZR.add_comm' ((((z * z) * (z * z)) * (z * z))) ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))]
  rw [← ZR.add_assoc' ((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y))) ((((z * z) * (z * z)) * (z * z)))]
  rw [ZR.add_assoc' (((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))) ((((z * z) * (z * z)) * (z * z))) (-((((z * z) * (z * z)) * (z * z))))]
  rw [ZR.add_neg_cancel' ((((z * z) * (z * z)) * (z * z)))]
  rw [ZR.add_zero' (((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y))))]
  rw [ZR.add_comm' (((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) + (-((((16 * (x * x)) * (y * y)) * (z * z))))) ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y)))]
  rw [← ZR.add_assoc' ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y))) ((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y))) (-((((16 * (x * x)) * (y * y)) * (z * z))))]
  rw [ZR.add_comm' ((((z * z) * (z * z)) * (x * x)) + (((z * z) * (z * z)) * (y * y))) ((((16 * (x * x)) * (y * y)) * (x * x)) + (((16 * (x * x)) * (y * y)) * (y * y)))]

theorem clause1' (x y z : Int) (h : sq (x) + sq (y) = sq (z)) :
    sq (x * (4 * sq y - sq z)) + sq (y * (4 * sq x - sq z)) = sq (pow3 z) := by
  have h0 : sq (x) + sq (y) - sq (z) = 0 := by
    rw [h, ZR.sub_eq_add_neg' (sq z) (sq z), ZR.add_neg_cancel' (sq z)]
  rw [e1', h0, ZR.mul_zero' (((16 * sq x) * sq y) + pow4 z), ZR.add_zero' (sq (pow3 z))]

theorem add_zero'l (a : Int) : 0 + a = a := by
  rw [ZR.add_comm' 0 a, ZR.add_zero' a]

theorem add_neg_cancel'l (a b : Int) : (a + -a) + b = b := by
  rw [ZR.add_neg_cancel' a, add_zero'l b]

theorem mul_one'c (a : Int) : 1 * a = a := by
  rw [ZR.mul_comm' 1 a, ZR.mul_one' a]

theorem i55 : (5 * 5 : Int) = 25 := rfl
theorem i16p9 : (16 + 9 : Int) = 25 := rfl
theorem i16p1 : (16 + 1 : Int) = 17 := rfl
theorem i8p9 : (8 + 9 : Int) = 17 := rfl
theorem i9p1 : (9 + 1 : Int) = 10 := rfl

theorem mul_sq' (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [← ZR.mul_assoc' (a * b) a b]
  rw [ZR.mul_comm' (a * b) a]
  rw [← ZR.mul_assoc' a a b]
  rw [ZR.mul_assoc' (a * a) b b]

theorem sqkx' (k t : Int) : (k * t) * (k * t) = ((k * k) * t) * t := by
  rw [← ZR.mul_assoc' (k * t) k t]
  rw [ZR.mul_comm' (k * t) k]
  rw [← ZR.mul_assoc' k k t]

theorem coef_merge (k1 k2 t : Int) : k1 * t + k2 * t = (k1 + k2) * t := by
  rw [ZR.mul_comm' k1 t]
  rw [ZR.mul_comm' k2 t]
  rw [← ZR.mul_add' t k1 k2]
  rw [ZR.mul_comm' (k1 + k2) t]

theorem coef1 (k t : Int) : k * t + t = (k + 1) * t := by
  rw [← coef_merge k 1 t]
  rw [mul_one'c t]

theorem coef9 (t : Int) : 9 * t + t = 10 * t := by
  rw [coef1 9 t, i9p1]

theorem sq4' (x y z : Int) : sq (4 * x * y * z) = ((16 * (x * x)) * (y * y)) * (z * z) := by
  show (((4 * x) * y) * z) * (((4 * x) * y) * z) = ((16 * (x * x)) * (y * y)) * (z * z)
  rw [mul_sq' ((4 * x) * y) z]
  rw [mul_sq' (4 * x) y]
  rw [mul_sq' 4 x]
  rw [ZR.int4_4]

set_option maxHeartbeats 4000000 in
theorem hB (x y : Int) :
    sq (y * (5 * sq x + sq y))
      = (y*y)*((25*(x*x))*(x*x)) + ((y*y)*((10*(x*x))*(y*y)) + (y*y)*((y*y)*(y*y))) := by
  show ((y*((5*(x*x))+(y*y)))*(y*((5*(x*x))+(y*y))))
    = (y*y)*((25*(x*x))*(x*x)) + ((y*y)*((10*(x*x))*(y*y)) + (y*y)*((y*y)*(y*y)))
  rw [← ZR.mul_assoc' (y*((5*(x*x))+(y*y))) y ((5*(x*x))+(y*y))]
  rw [ZR.mul_assoc' y ((5*(x*x))+(y*y)) y]
  rw [ZR.mul_comm' ((5*(x*x))+(y*y)) y]
  rw [← ZR.mul_assoc' y y ((5*(x*x))+(y*y))]
  rw [ZR.mul_assoc' (y*y) ((5*(x*x))+(y*y)) ((5*(x*x))+(y*y))]
  rw [ZR.add_mul' (5*(x*x)) (y*y) ((5*(x*x))+(y*y))]
  rw [ZR.mul_add' (5*(x*x)) (5*(x*x)) (y*y)]
  rw [ZR.mul_add' (y*y) (5*(x*x)) (y*y)]
  rw [sqkx' 5 (x*x), i55]
  rw [ZR.mul_add' (y*y) ((((25*(x*x))*(x*x)) + ((5*(x*x))*(y*y)))) ((((y*y)*(5*(x*x)))) + ((y*y)*(y*y)))]
  rw [ZR.mul_add' (y*y) ((25*(x*x))*(x*x)) ((5*(x*x))*(y*y))]
  rw [ZR.mul_add' (y*y) ((y*y)*(5*(x*x))) ((y*y)*(y*y))]
  rw [ZR.mul_comm' (y*y) ((5*(x*x))*(y*y))]
  rw [← ZR.mul_assoc' (y*y) (y*y) (5*(x*x))]
  rw [ZR.mul_comm' ((y*y)*(y*y)) (5*(x*x))]
  rw [← ZR.mul_assoc' (5*(x*x)) (y*y) (y*y)]
  rw [← ZR.add_assoc' (((y*y)*((25*(x*x))*(x*x))) + (((5*(x*x))*(y*y))*(y*y))) (((5*(x*x))*(y*y))*(y*y)) ((y*y)*((y*y)*(y*y)))]
  rw [ZR.add_assoc' ((y*y)*((25*(x*x))*(x*x))) (((5*(x*x))*(y*y))*(y*y)) (((5*(x*x))*(y*y))*(y*y))]
  rw [coef_merge ((5*(x*x))*(y*y)) ((5*(x*x))*(y*y)) (y*y)]
  rw [coef_merge (5*(x*x)) (5*(x*x)) (y*y)]
  rw [coef_merge 5 5 (x*x)]
  rw [show ((5 + 5 : Int)) = 10 from rfl]
  rw [ZR.mul_comm' ((10*(x*x))*(y*y)) (y*y)]
  rw [ZR.add_assoc' ((y*y)*((25*(x*x))*(x*x))) ((y*y)*((10*(x*x))*(y*y))) ((y*y)*((y*y)*(y*y)))]

theorem perm13 (a1 a2 a3 p n1 n2 n3 x1 x2 x3 y1 y2 y3 : Int) :
    ((a1 + (a2 + a3)) + p) + (((n1 + n2) + n3) + (((x1 + x2) + x3) + ((y1 + y2) + y3)))
      = (a3 + (n1 + (a2 + (n2 + (a1 + (x2 + (p + (x1 + (y1 + (n3 + (x3 + (y2 + y3)))))))))))) := by
  rw [ZR.add_assoc' (a1 + (a2 + a3)) p (((n1 + n2) + n3) + (((x1 + x2) + x3) + ((y1 + y2) + y3)))]
  rw [ZR.add_assoc' a1 (a2 + a3) (p + (((n1 + n2) + n3) + (((x1 + x2) + x3) + ((y1 + y2) + y3))))]
  rw [ZR.add_assoc' a2 a3 (p + (((n1 + n2) + n3) + (((x1 + x2) + x3) + ((y1 + y2) + y3))))]
  rw [ZR.add_assoc' (n1 + n2) n3 (((x1 + x2) + x3) + ((y1 + y2) + y3))]
  rw [ZR.add_assoc' n1 n2 (n3 + (((x1 + x2) + x3) + ((y1 + y2) + y3)))]
  rw [ZR.add_assoc' (x1 + x2) x3 ((y1 + y2) + y3)]
  rw [ZR.add_assoc' x1 x2 (x3 + ((y1 + y2) + y3))]
  rw [ZR.add_assoc' y1 y2 y3]
  rw [← ZR.add_assoc' a2 a3 (p + (n1 + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))))]
  rw [ZR.add_comm' a2 a3]
  rw [ZR.add_assoc' a3 a2 (p + (n1 + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))))]
  rw [← ZR.add_assoc' a1 a3 (a2 + (p + (n1 + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))))))]
  rw [ZR.add_comm' a1 a3]
  rw [ZR.add_assoc' a3 a1 (a2 + (p + (n1 + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))))))]
  rw [← ZR.add_assoc' p n1 (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))]
  rw [ZR.add_comm' p n1]
  rw [ZR.add_assoc' n1 p (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))]
  rw [← ZR.add_assoc' a2 n1 (p + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))))]
  rw [ZR.add_comm' a2 n1]
  rw [ZR.add_assoc' n1 a2 (p + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))))]
  rw [← ZR.add_assoc' a1 n1 (a2 + (p + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))))]
  rw [ZR.add_comm' a1 n1]
  rw [ZR.add_assoc' n1 a1 (a2 + (p + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))))]
  rw [← ZR.add_assoc' a1 a2 (p + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))))]
  rw [ZR.add_comm' a1 a2]
  rw [ZR.add_assoc' a2 a1 (p + (n2 + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))))]
  rw [← ZR.add_assoc' p n2 (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))]
  rw [ZR.add_comm' p n2]
  rw [ZR.add_assoc' n2 p (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3))))))]
  rw [← ZR.add_assoc' a1 n2 (p + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))]
  rw [ZR.add_comm' a1 n2]
  rw [ZR.add_assoc' n2 a1 (p + (n3 + (x1 + (x2 + (x3 + (y1 + (y2 + y3)))))))]
  rw [← ZR.add_assoc' x1 x2 (x3 + (y1 + (y2 + y3)))]
  rw [ZR.add_comm' x1 x2]
  rw [ZR.add_assoc' x2 x1 (x3 + (y1 + (y2 + y3)))]
  rw [← ZR.add_assoc' n3 x2 (x1 + (x3 + (y1 + (y2 + y3))))]
  rw [ZR.add_comm' n3 x2]
  rw [ZR.add_assoc' x2 n3 (x1 + (x3 + (y1 + (y2 + y3))))]
  rw [← ZR.add_assoc' p x2 (n3 + (x1 + (x3 + (y1 + (y2 + y3)))))]
  rw [ZR.add_comm' p x2]
  rw [ZR.add_assoc' x2 p (n3 + (x1 + (x3 + (y1 + (y2 + y3)))))]
  rw [← ZR.add_assoc' n3 x1 (x3 + (y1 + (y2 + y3)))]
  rw [ZR.add_comm' n3 x1]
  rw [ZR.add_assoc' x1 n3 (x3 + (y1 + (y2 + y3)))]
  rw [← ZR.add_assoc' x3 y1 (y2 + y3)]
  rw [ZR.add_comm' x3 y1]
  rw [ZR.add_assoc' y1 x3 (y2 + y3)]
  rw [← ZR.add_assoc' n3 y1 (x3 + (y2 + y3))]
  rw [ZR.add_comm' n3 y1]
  rw [ZR.add_assoc' y1 n3 (x3 + (y2 + y3))]
set_option maxHeartbeats 4000000 in
theorem e2' (x y z : Int) :
    sq (y * (4 * sq x - sq z)) + sq (4 * x * y * z)
      + ((sq y * sq z + 9 * sq x * sq y + pow4 y) * (sq x + sq y - sq z))
      = sq (y * (5 * sq x + sq y)) := by
  rw [Ly', sq4', pow4z', hB]
  show (((((y*y)*((4*(x*x))*(4*(x*x)))) + (((y*y)*(-((8*(x*x))*(z*z)))) + ((y*y)*((z*z)*(z*z))))) + ((((16*(x*x))*(y*y))*(z*z)))) + (((((((y*y)*(z*z)) + ((9*(x*x))*(y*y))) + ((y*y)*(y*y)))) * (((x*x) + (y*y)) + -(z*z)))))
    = (((y*y)*((25*(x*x))*(x*x))) + (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y)))))
  rw [ZR.add_comm' ((x*x) + (y*y)) (-(z*z))]
  rw [ZR.mul_add' ((((y*y)*(z*z)) + ((9*(x*x))*(y*y))) + ((y*y)*(y*y))) (-(z*z)) ((x*x) + (y*y))]
  rw [ZR.mul_neg' ((((y*y)*(z*z)) + ((9*(x*x))*(y*y))) + ((y*y)*(y*y))) (z*z)]
  rw [ZR.mul_add' ((((y*y)*(z*z)) + ((9*(x*x))*(y*y))) + ((y*y)*(y*y))) (x*x) (y*y)]
  rw [ZR.add_mul' (((y*y)*(z*z)) + ((9*(x*x))*(y*y))) ((y*y)*(y*y)) (x*x)]
  rw [ZR.add_mul' ((y*y)*(z*z)) ((9*(x*x))*(y*y)) (x*x)]
  rw [ZR.add_mul' (((y*y)*(z*z)) + ((9*(x*x))*(y*y))) ((y*y)*(y*y)) (y*y)]
  rw [ZR.add_mul' ((y*y)*(z*z)) ((9*(x*x))*(y*y)) (y*y)]
  rw [ZR.add_mul' (((y*y)*(z*z)) + ((9*(x*x))*(y*y))) ((y*y)*(y*y)) (z*z)]
  rw [ZR.add_mul' ((y*y)*(z*z)) ((9*(x*x))*(y*y)) (z*z)]
  rw [ZR.neg_add' (((y*y)*(z*z))*(z*z) + ((9*(x*x))*(y*y))*(z*z)) (((y*y)*(y*y))*(z*z))]
  rw [ZR.neg_add' (((y*y)*(z*z))*(z*z)) (((9*(x*x))*(y*y))*(z*z))]
  rw [ZR.mul_assoc' (y*y) (z*z) (z*z)]
  rw [ZR.mul_neg' (y*y) ((8*(x*x))*(z*z))]
  rw [ZR.mul_comm' (y*y) ((8*(x*x))*(z*z))]
  rw [ZR.mul_assoc' (8*(x*x)) (z*z) (y*y)]
  rw [ZR.mul_comm' (z*z) (y*y)]
  rw [← ZR.mul_assoc' (8*(x*x)) (y*y) (z*z)]
  rw [ZR.mul_comm' (((y*y)*(z*z))) (x*x)]
  rw [← ZR.mul_assoc' (x*x) (y*y) (z*z)]
  rw [ZR.mul_comm' (((9*(x*x))*(y*y))) (x*x)]
  rw [ZR.mul_left_comm' (x*x) (9*(x*x)) (y*y)]
  rw [← ZR.mul_assoc' (9*(x*x)) (x*x) (y*y)]
  rw [ZR.mul_comm' (((9*(x*x))*(x*x))) (y*y)]
  rw [ZR.mul_comm' (((y*y)*(y*y))) (x*x)]
  rw [← ZR.mul_assoc' (x*x) (y*y) (y*y)]
  rw [ZR.mul_assoc' (y*y) (z*z) (y*y)]
  rw [ZR.mul_comm' (z*z) (y*y)]
  rw [ZR.mul_assoc' (y*y) (y*y) (z*z)]
  rw [ZR.mul_assoc' (y*y) (y*y) (y*y)]
  rw [sqkx' 4 (x*x), ZR.int4_4]
  rw [perm13 ((y*y)*((16*(x*x))*(x*x))) (-((((8*(x*x))*(y*y))*(z*z)))) ((y*y)*((z*z)*(z*z))) ((((16*(x*x))*(y*y))*(z*z))) (-((y*y)*((z*z)*(z*z)))) (-((((9*(x*x))*(y*y))*(z*z)))) (-((y*y)*((y*y)*(z*z)))) (((x*x)*(y*y))*(z*z)) ((y*y)*((9*(x*x))*(x*x))) (((x*x)*(y*y))*(y*y)) ((y*y)*((y*y)*(z*z))) (((9*(x*x))*(y*y))*(y*y)) ((y*y)*((y*y)*(y*y)))]
  rw [← ZR.add_assoc' ((y*y)*((z*z)*(z*z))) (-((y*y)*((z*z)*(z*z)))) ((-((((8*(x*x))*(y*y))*(z*z)))) + ((-((((9*(x*x))*(y*y))*(z*z)))) + (((y*y)*((16*(x*x))*(x*x))) + (((y*y)*((9*(x*x))*(x*x))) + (((((16*(x*x))*(y*y))*(z*z))) + ((((x*x)*(y*y))*(z*z)) + (((y*y)*((y*y)*(z*z))) + ((-((y*y)*((y*y)*(z*z)))) + ((((x*x)*(y*y))*(y*y)) + ((((9*(x*x))*(y*y))*(y*y)) + ((y*y)*((y*y)*(y*y)))))))))))))]
  rw [add_neg_cancel'l ((y*y)*((z*z)*(z*z))) ((-((((8*(x*x))*(y*y))*(z*z)))) + ((-((((9*(x*x))*(y*y))*(z*z)))) + (((y*y)*((16*(x*x))*(x*x))) + (((y*y)*((9*(x*x))*(x*x))) + (((((16*(x*x))*(y*y))*(z*z))) + ((((x*x)*(y*y))*(z*z)) + (((y*y)*((y*y)*(z*z))) + ((-((y*y)*((y*y)*(z*z)))) + ((((x*x)*(y*y))*(y*y)) + ((((9*(x*x))*(y*y))*(y*y)) + ((y*y)*((y*y)*(y*y)))))))))))))]
  rw [← ZR.add_assoc' (-((((8*(x*x))*(y*y))*(z*z)))) (-((((9*(x*x))*(y*y))*(z*z)))) (((y*y)*((16*(x*x))*(x*x))) + (((y*y)*((9*(x*x))*(x*x))) + (((((16*(x*x))*(y*y))*(z*z))) + ((((x*x)*(y*y))*(z*z)) + (((y*y)*((y*y)*(z*z))) + ((-((y*y)*((y*y)*(z*z)))) + ((((x*x)*(y*y))*(y*y)) + ((((9*(x*x))*(y*y))*(y*y)) + ((y*y)*((y*y)*(y*y)))))))))))]
  rw [← ZR.neg_add' ((((8*(x*x))*(y*y))*(z*z))) ((((9*(x*x))*(y*y))*(z*z)))]
  rw [coef_merge ((8*(x*x))*(y*y)) ((9*(x*x))*(y*y)) (z*z)]
  rw [coef_merge (8*(x*x)) (9*(x*x)) (y*y)]
  rw [coef_merge 8 9 (x*x)]
  rw [i8p9]
  rw [← ZR.add_assoc' ((y*y)*((16*(x*x))*(x*x))) ((y*y)*((9*(x*x))*(x*x))) (((((16*(x*x))*(y*y))*(z*z))) + ((((x*x)*(y*y))*(z*z)) + (((y*y)*((y*y)*(z*z))) + ((-((y*y)*((y*y)*(z*z)))) + ((((x*x)*(y*y))*(y*y)) + ((((9*(x*x))*(y*y))*(y*y)) + ((y*y)*((y*y)*(y*y)))))))))]
  rw [← ZR.mul_add' (y*y) ((16*(x*x))*(x*x)) ((9*(x*x))*(x*x))]
  rw [coef_merge (16*(x*x)) (9*(x*x)) (x*x)]
  rw [coef_merge 16 9 (x*x)]
  rw [i16p9]
  rw [← ZR.add_assoc' ((((16*(x*x))*(y*y))*(z*z))) (((x*x)*(y*y))*(z*z)) (((y*y)*((y*y)*(z*z))) + ((-((y*y)*((y*y)*(z*z)))) + ((((x*x)*(y*y))*(y*y)) + ((((9*(x*x))*(y*y))*(y*y)) + ((y*y)*((y*y)*(y*y)))))))]
  rw [coef_merge ((16*(x*x))*(y*y)) ((x*x)*(y*y)) (z*z)]
  rw [coef_merge (16*(x*x)) (x*x) (y*y)]
  rw [coef1 16 (x*x)]
  rw [i16p1]
  rw [← ZR.add_assoc' (((x*x)*(y*y))*(y*y)) (((9*(x*x))*(y*y))*(y*y)) ((y*y)*((y*y)*(y*y)))]
  rw [ZR.add_comm' ((x*x)*(y*y)*(y*y)) (((9*(x*x))*(y*y))*(y*y))]
  rw [coef_merge ((9*(x*x))*(y*y)) ((x*x)*(y*y)) (y*y)]
  rw [coef_merge (9*(x*x)) (x*x) (y*y)]
  rw [coef9 (x*x)]
  rw [ZR.mul_comm' ((10*(x*x))*(y*y)) (y*y)]
  rw [← ZR.add_assoc' ((y*y)*((y*y)*(z*z))) (-((y*y)*((y*y)*(z*z)))) (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y))))]
  rw [ZR.add_neg_cancel' ((y*y)*((y*y)*(z*z)))]
  rw [add_zero'l (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y))))]
  rw [← ZR.add_assoc' (-(((((17*(x*x))*(y*y))*(z*z))))) ((y*y)*((25*(x*x))*(x*x))) (((((17*(x*x))*(y*y))*(z*z))) + (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y)))))]
  rw [ZR.add_comm' (-(((((17*(x*x))*(y*y))*(z*z))))) ((y*y)*((25*(x*x))*(x*x)))]
  rw [ZR.add_assoc' ((y*y)*((25*(x*x))*(x*x))) (-(((((17*(x*x))*(y*y))*(z*z))))) (((((17*(x*x))*(y*y))*(z*z))) + (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y)))))]
  rw [← ZR.add_assoc' (-(((((17*(x*x))*(y*y))*(z*z))))) (((((17*(x*x))*(y*y))*(z*z)))) (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y))))]
  rw [ZR.add_comm' (-(((((17*(x*x))*(y*y))*(z*z))))) (((((17*(x*x))*(y*y))*(z*z))))]
  rw [ZR.add_neg_cancel' (((((17*(x*x))*(y*y))*(z*z))))]
  rw [add_zero'l (((y*y)*((10*(x*x))*(y*y))) + ((y*y)*((y*y)*(y*y))))]

theorem clause2' (x y z : Int) (h : sq (x) + sq (y) = sq (z)) :
    sq (y * (4 * sq x - sq z)) + sq (4 * x * y * z) = sq (y * (5 * sq x + sq y)) := by
  have h0 : sq (x) + sq (y) - sq (z) = 0 := by
    rw [h, ZR.sub_eq_add_neg' (sq z) (sq z), ZR.add_neg_cancel' (sq z)]
  have h1 := e2' x y z
  rw [h0] at h1
  rw [ZR.mul_zero' (((sq y * sq z) + ((9 * sq x) * sq y) + pow4 y))] at h1
  rw [ZR.add_zero' ((sq (y * (4 * sq x - sq z))) + (sq (4 * x * y * z)))] at h1
  exact h1

theorem e3' (y x z : Int) :
    sq (x * (4 * sq y - sq z)) + sq (4 * y * x * z)
      + ((sq x * sq z + 9 * sq y * sq x + pow4 x) * (sq y + sq x - sq z))
      = sq (x * (5 * sq y + sq x)) := by
  rw [Lx', sq4' y x z, pow4z', hB y x]
  show (((((x*x)*((4*(y*y))*(4*(y*y)))) + (((x*x)*(-((8*(y*y))*(z*z)))) + ((x*x)*((z*z)*(z*z))))) + ((((16*(y*y))*(x*x))*(z*z)))) + (((((((x*x)*(z*z)) + ((9*(y*y))*(x*x))) + ((x*x)*(x*x)))) * (((y*y) + (x*x)) + -(z*z)))))
    = (((x*x)*((25*(y*y))*(y*y))) + (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x)))))
  rw [ZR.add_comm' ((y*y) + (x*x)) (-(z*z))]
  rw [ZR.mul_add' ((((x*x)*(z*z)) + ((9*(y*y))*(x*x))) + ((x*x)*(x*x))) (-(z*z)) ((y*y) + (x*x))]
  rw [ZR.mul_neg' ((((x*x)*(z*z)) + ((9*(y*y))*(x*x))) + ((x*x)*(x*x))) (z*z)]
  rw [ZR.mul_add' ((((x*x)*(z*z)) + ((9*(y*y))*(x*x))) + ((x*x)*(x*x))) (y*y) (x*x)]
  rw [ZR.add_mul' (((x*x)*(z*z)) + ((9*(y*y))*(x*x))) ((x*x)*(x*x)) (y*y)]
  rw [ZR.add_mul' ((x*x)*(z*z)) ((9*(y*y))*(x*x)) (y*y)]
  rw [ZR.add_mul' (((x*x)*(z*z)) + ((9*(y*y))*(x*x))) ((x*x)*(x*x)) (x*x)]
  rw [ZR.add_mul' ((x*x)*(z*z)) ((9*(y*y))*(x*x)) (x*x)]
  rw [ZR.add_mul' (((x*x)*(z*z)) + ((9*(y*y))*(x*x))) ((x*x)*(x*x)) (z*z)]
  rw [ZR.add_mul' ((x*x)*(z*z)) ((9*(y*y))*(x*x)) (z*z)]
  rw [ZR.neg_add' (((x*x)*(z*z))*(z*z) + ((9*(y*y))*(x*x))*(z*z)) (((x*x)*(x*x))*(z*z))]
  rw [ZR.neg_add' (((x*x)*(z*z))*(z*z)) (((9*(y*y))*(x*x))*(z*z))]
  rw [ZR.mul_assoc' (x*x) (z*z) (z*z)]
  rw [ZR.mul_neg' (x*x) ((8*(y*y))*(z*z))]
  rw [ZR.mul_comm' (x*x) ((8*(y*y))*(z*z))]
  rw [ZR.mul_assoc' (8*(y*y)) (z*z) (x*x)]
  rw [ZR.mul_comm' (z*z) (x*x)]
  rw [← ZR.mul_assoc' (8*(y*y)) (x*x) (z*z)]
  rw [ZR.mul_comm' (((x*x)*(z*z))) (y*y)]
  rw [← ZR.mul_assoc' (y*y) (x*x) (z*z)]
  rw [ZR.mul_comm' (((9*(y*y))*(x*x))) (y*y)]
  rw [ZR.mul_left_comm' (y*y) (9*(y*y)) (x*x)]
  rw [← ZR.mul_assoc' (9*(y*y)) (y*y) (x*x)]
  rw [ZR.mul_comm' (((9*(y*y))*(y*y))) (x*x)]
  rw [ZR.mul_comm' (((x*x)*(x*x))) (y*y)]
  rw [← ZR.mul_assoc' (y*y) (x*x) (x*x)]
  rw [ZR.mul_assoc' (x*x) (z*z) (x*x)]
  rw [ZR.mul_comm' (z*z) (x*x)]
  rw [ZR.mul_assoc' (x*x) (x*x) (z*z)]
  rw [ZR.mul_assoc' (x*x) (x*x) (x*x)]
  rw [sqkx' 4 (y*y), ZR.int4_4]
  rw [perm13 ((x*x)*((16*(y*y))*(y*y))) (-((((8*(y*y))*(x*x))*(z*z)))) ((x*x)*((z*z)*(z*z))) ((((16*(y*y))*(x*x))*(z*z))) (-((x*x)*((z*z)*(z*z)))) (-((((9*(y*y))*(x*x))*(z*z)))) (-((x*x)*((x*x)*(z*z)))) (((y*y)*(x*x))*(z*z)) ((x*x)*((9*(y*y))*(y*y))) (((y*y)*(x*x))*(x*x)) ((x*x)*((x*x)*(z*z))) (((9*(y*y))*(x*x))*(x*x)) ((x*x)*((x*x)*(x*x)))]
  rw [← ZR.add_assoc' ((x*x)*((z*z)*(z*z))) (-((x*x)*((z*z)*(z*z)))) ((-((((8*(y*y))*(x*x))*(z*z)))) + ((-((((9*(y*y))*(x*x))*(z*z)))) + (((x*x)*((16*(y*y))*(y*y))) + (((x*x)*((9*(y*y))*(y*y))) + (((((16*(y*y))*(x*x))*(z*z))) + ((((y*y)*(x*x))*(z*z)) + (((x*x)*((x*x)*(z*z))) + ((-((x*x)*((x*x)*(z*z)))) + ((((y*y)*(x*x))*(x*x)) + ((((9*(y*y))*(x*x))*(x*x)) + ((x*x)*((x*x)*(x*x)))))))))))))]
  rw [add_neg_cancel'l ((x*x)*((z*z)*(z*z))) ((-((((8*(y*y))*(x*x))*(z*z)))) + ((-((((9*(y*y))*(x*x))*(z*z)))) + (((x*x)*((16*(y*y))*(y*y))) + (((x*x)*((9*(y*y))*(y*y))) + (((((16*(y*y))*(x*x))*(z*z))) + ((((y*y)*(x*x))*(z*z)) + (((x*x)*((x*x)*(z*z))) + ((-((x*x)*((x*x)*(z*z)))) + ((((y*y)*(x*x))*(x*x)) + ((((9*(y*y))*(x*x))*(x*x)) + ((x*x)*((x*x)*(x*x)))))))))))))]
  rw [← ZR.add_assoc' (-((((8*(y*y))*(x*x))*(z*z)))) (-((((9*(y*y))*(x*x))*(z*z)))) (((x*x)*((16*(y*y))*(y*y))) + (((x*x)*((9*(y*y))*(y*y))) + (((((16*(y*y))*(x*x))*(z*z))) + ((((y*y)*(x*x))*(z*z)) + (((x*x)*((x*x)*(z*z))) + ((-((x*x)*((x*x)*(z*z)))) + ((((y*y)*(x*x))*(x*x)) + ((((9*(y*y))*(x*x))*(x*x)) + ((x*x)*((x*x)*(x*x)))))))))))]
  rw [← ZR.neg_add' ((((8*(y*y))*(x*x))*(z*z))) ((((9*(y*y))*(x*x))*(z*z)))]
  rw [coef_merge ((8*(y*y))*(x*x)) ((9*(y*y))*(x*x)) (z*z)]
  rw [coef_merge (8*(y*y)) (9*(y*y)) (x*x)]
  rw [coef_merge 8 9 (y*y)]
  rw [i8p9]
  rw [← ZR.add_assoc' ((x*x)*((16*(y*y))*(y*y))) ((x*x)*((9*(y*y))*(y*y))) (((((16*(y*y))*(x*x))*(z*z))) + ((((y*y)*(x*x))*(z*z)) + (((x*x)*((x*x)*(z*z))) + ((-((x*x)*((x*x)*(z*z)))) + ((((y*y)*(x*x))*(x*x)) + ((((9*(y*y))*(x*x))*(x*x)) + ((x*x)*((x*x)*(x*x)))))))))]
  rw [← ZR.mul_add' (x*x) ((16*(y*y))*(y*y)) ((9*(y*y))*(y*y))]
  rw [coef_merge (16*(y*y)) (9*(y*y)) (y*y)]
  rw [coef_merge 16 9 (y*y)]
  rw [i16p9]
  rw [← ZR.add_assoc' ((((16*(y*y))*(x*x))*(z*z))) (((y*y)*(x*x))*(z*z)) (((x*x)*((x*x)*(z*z))) + ((-((x*x)*((x*x)*(z*z)))) + ((((y*y)*(x*x))*(x*x)) + ((((9*(y*y))*(x*x))*(x*x)) + ((x*x)*((x*x)*(x*x)))))))]
  rw [coef_merge ((16*(y*y))*(x*x)) ((y*y)*(x*x)) (z*z)]
  rw [coef_merge (16*(y*y)) (y*y) (x*x)]
  rw [coef1 16 (y*y)]
  rw [i16p1]
  rw [← ZR.add_assoc' (((y*y)*(x*x))*(x*x)) (((9*(y*y))*(x*x))*(x*x)) ((x*x)*((x*x)*(x*x)))]
  rw [ZR.add_comm' ((y*y)*(x*x)*(x*x)) (((9*(y*y))*(x*x))*(x*x))]
  rw [coef_merge ((9*(y*y))*(x*x)) ((y*y)*(x*x)) (x*x)]
  rw [coef_merge (9*(y*y)) (y*y) (x*x)]
  rw [coef9 (y*y)]
  rw [ZR.mul_comm' ((10*(y*y))*(x*x)) (x*x)]
  rw [← ZR.add_assoc' ((x*x)*((x*x)*(z*z))) (-((x*x)*((x*x)*(z*z)))) (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x))))]
  rw [ZR.add_neg_cancel' ((x*x)*((x*x)*(z*z)))]
  rw [add_zero'l (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x))))]
  rw [← ZR.add_assoc' (-(((((17*(y*y))*(x*x))*(z*z))))) ((x*x)*((25*(y*y))*(y*y))) (((((17*(y*y))*(x*x))*(z*z))) + (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x)))))]
  rw [ZR.add_comm' (-(((((17*(y*y))*(x*x))*(z*z))))) ((x*x)*((25*(y*y))*(y*y)))]
  rw [ZR.add_assoc' ((x*x)*((25*(y*y))*(y*y))) (-(((((17*(y*y))*(x*x))*(z*z))))) (((((17*(y*y))*(x*x))*(z*z))) + (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x)))))]
  rw [← ZR.add_assoc' (-(((((17*(y*y))*(x*x))*(z*z))))) (((((17*(y*y))*(x*x))*(z*z)))) (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x))))]
  rw [ZR.add_comm' (-(((((17*(y*y))*(x*x))*(z*z))))) (((((17*(y*y))*(x*x))*(z*z))))]
  rw [ZR.add_neg_cancel' (((((17*(y*y))*(x*x))*(z*z))))]
  rw [add_zero'l (((x*x)*((10*(y*y))*(x*x))) + ((x*x)*((x*x)*(x*x))))]

theorem clause3' (x y z : Int) (h : sq (x) + sq (y) = sq (z)) :
    sq (4 * x * y * z) + sq (x * (4 * sq y - sq z)) = sq (x * (sq x + 5 * sq y)) := by
  have h0 : sq (x) + sq (y) - sq (z) = 0 := by
    rw [h, ZR.sub_eq_add_neg' (sq z) (sq z), ZR.add_neg_cancel' (sq z)]
  have h0b : sq (y) + sq (x) - sq (z) = 0 := by
    rw [ZR.add_comm' (sq y) (sq x)]
    exact h0
  have h1 := e3' y x z
  rw [h0b] at h1
  rw [ZR.mul_zero' (((sq x * sq z) + ((9 * sq y) * sq x) + pow4 x))] at h1
  rw [ZR.add_zero' ((sq (x * (4 * sq y - sq z))) + (sq (4 * y * x * z)))] at h1
  rw [ZR.add_comm' (sq (x * (4 * sq y - sq z))) (sq (4 * y * x * z))] at h1
  rw [ZR.mul_comm' (4 * y) x] at h1
  rw [ZR.mul_assoc' x (4 * y) z] at h1
  rw [ZR.mul_assoc' 4 y z] at h1
  rw [← ZR.mul_assoc' x 4 (y * z)] at h1
  rw [ZR.mul_comm' x 4] at h1
  rw [← ZR.mul_assoc' (4 * x) y z] at h1
  rw [ZR.add_comm' (5 * sq y) (sq x)] at h1
  exact h1



theorem tst9 (x y : Int) : y * x * x = x * (x * y) := by
  rw [ZR.mul_comm' y x, ZR.mul_assoc' x y x, ZR.mul_comm' y x]
theorem i416 : (4 * 4 : Int) = 16 := rfl
theorem i8p8 : (8 + 8 : Int) = 16 := rfl
theorem i2p8 : (2 * 8 : Int) = 16 := rfl
theorem i2p16 : (2 + 16 : Int) = 18 := rfl
theorem i16p2 : (16 + 2 : Int) = 18 := rfl

set_option maxHeartbeats 4000000 in
theorem e4' (x y z : Int) :
    (sq z) * (pow4 x + 18 * sq x * sq y + pow4 y)
      + ((-(sq x + sq y) * sq z + 16 * sq x * sq y) * (sq x + sq y - sq z))
      = sq (x * (4 * sq y - sq z)) + sq (y * (4 * sq x - sq z)) + sq (4 * x * y * z) := by
  rw [Lx', Ly', sq4', pow4z', pow4z']
  rw [show sq x = x * x from rfl]
  rw [show sq y = y * y from rfl]
  rw [show sq z = z * z from rfl]
  rw [ZR.sub_eq_add_neg' ((x*x) + (y*y)) (z*z)]
  rw [ZR.add_comm' ((x*x) + (y*y)) (-(z*z))]
  rw [ZR.mul_add' (z*z) (((x*x)*(x*x)) + ((18*(x*x))*(y*y))) ((y*y)*(y*y))]
  rw [ZR.mul_add' (z*z) ((x*x)*(x*x)) ((18*(x*x))*(y*y))]
  rw [ZR.neg_mul' ((x*x)+(y*y)) (z*z)]
  rw [ZR.add_mul' (x*x) (y*y) (z*z)]
  rw [ZR.neg_add' ((x*x)*(z*z)) ((y*y)*(z*z))]
  rw [ZR.mul_add' ((-((x*x)*(z*z)) + -((y*y)*(z*z))) + ((16*(x*x))*(y*y))) (-(z*z)) ((x*x)+(y*y))]
  rw [ZR.mul_neg' ((-((x*x)*(z*z)) + -((y*y)*(z*z))) + ((16*(x*x))*(y*y))) (z*z)]
  rw [ZR.mul_add' ((-((x*x)*(z*z)) + -((y*y)*(z*z))) + ((16*(x*x))*(y*y))) (x*x) (y*y)]
  rw [ZR.add_mul' (-((x*x)*(z*z)) + -((y*y)*(z*z))) ((16*(x*x))*(y*y)) (x*x)]
  rw [ZR.add_mul' (-((x*x)*(z*z))) (-((y*y)*(z*z))) (x*x)]
  rw [ZR.mul_comm' (-((x*x)*(z*z))) (x*x)]
  rw [ZR.mul_neg' (x*x) ((x*x)*(z*z))]
  rw [ZR.mul_comm' (x*x) (z*z)]
  rw [ZR.mul_left_comm' (x*x) (z*z) (x*x)]
  rw [ZR.mul_comm' (-((y*y)*(z*z))) (x*x)]
  rw [ZR.mul_neg' (x*x) ((y*y)*(z*z))]
  rw [← ZR.mul_assoc' (x*x) (y*y) (z*z)]
  rw [ZR.mul_assoc' (16*(x*x)) (y*y) (x*x)]
  rw [ZR.mul_comm' (y*y) (x*x)]
  rw [← ZR.mul_assoc' (16*(x*x)) (x*x) (y*y)]
  rw [ZR.add_mul' (-((z*z)*(x*x)) + -((y*y)*(z*z))) ((16*(x*x))*(y*y)) (y*y)]
  rw [ZR.add_mul' (-((z*z)*(x*x))) (-((y*y)*(z*z))) (y*y)]
  rw [ZR.mul_comm' (-((z*z)*(x*x))) (y*y)]
  rw [ZR.mul_neg' (y*y) ((z*z)*(x*x))]
  rw [ZR.mul_comm' (z*z) (x*x)]
  rw [ZR.mul_left_comm' (y*y) (x*x) (z*z)]
  rw [← ZR.mul_assoc' (x*x) (y*y) (z*z)]
  rw [ZR.mul_comm' (-((y*y)*(z*z))) (y*y)]
  rw [ZR.mul_neg' (y*y) ((y*y)*(z*z))]
  rw [ZR.mul_comm' (y*y) (z*z)]
  rw [ZR.mul_left_comm' (y*y) (z*z) (y*y)]
  rw [ZR.add_mul' (-((x*x)*(z*z)) + -((z*z)*(y*y))) ((16*(x*x))*(y*y)) (z*z)]
  rw [ZR.add_mul' (-((x*x)*(z*z))) (-((z*z)*(y*y))) (z*z)]
  rw [ZR.mul_comm' (-((x*x)*(z*z))) (z*z)]
  rw [ZR.mul_neg' (z*z) ((x*x)*(z*z))]
  rw [ZR.mul_left_comm' (z*z) (x*x) (z*z)]
  rw [ZR.mul_comm' (-((z*z)*(y*y))) (z*z)]
  rw [ZR.mul_neg' (z*z) ((z*z)*(y*y))]
  rw [ZR.mul_comm' (z*z) (y*y)]
  rw [ZR.mul_left_comm' (z*z) (y*y) (z*z)]
  -- LHS norms
  rw [sqkx' 4 (y*y), i416]
  rw [← ZR.mul_assoc' (x*x) (16*(y*y)) (y*y)]
  rw [ZR.mul_comm' (x*x) (16*(y*y))]
  rw [ZR.mul_assoc' 16 (y*y) (x*x)]
  rw [ZR.mul_comm' (y*y) (x*x)]
  rw [ZR.mul_assoc' 16 (x*x) (y*y)]
  rw [sqkx' 4 (x*x), i416]
  rw [ZR.mul_comm' (y*y) ((16*(x*x))*(x*x))]
  rw [ZR.mul_neg' (x*x) ((8*(y*y))*(z*z))]
  rw [← ZR.mul_assoc' (x*x) (8*(y*y)) (z*z)]
  rw [ZR.mul_comm' (x*x) (8*(y*y))]
  rw [ZR.mul_assoc' 8 (y*y) (x*x)]
  rw [ZR.mul_comm' (y*y) (x*x)]
  rw [← ZR.mul_assoc' 8 (x*x) (y*y)]
  rw [ZR.mul_neg' (y*y) ((8*(x*x))*(z*z))]
  rw [ZR.mul_comm' (y*y) ((8*(x*x))*(z*z))]
  rw [ZR.mul_assoc' (8*(x*x)) (z*z) (y*y)]
  rw [ZR.mul_comm' (z*z) (y*y)]
  rw [ZR.mul_assoc' (8*(x*x)) (y*y) (z*z)]
  conv =>
    lhs
    rw [ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) (-(((x*x)*(y*y))*(z*z))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) ((-(((x*x)*(y*y))*(z*z))) + (((16*(x*x))*(x*x))*(y*y))) (((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))) + ((16*((x*x)*(y*y)))*(y*y)))]
    rw [ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) (((16*(x*x))*(x*x))*(y*y)) (((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))) + ((16*((x*x)*(y*y)))*(y*y)))]
    rw [ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) (-((z*z)*((y*y)*(y*y)))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' (-((x*x)*((z*z)*(z*z)))) (-((y*y)*((z*z)*(z*z)))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.neg_add' (-((x*x)*((z*z)*(z*z)))) ((-((y*y)*((z*z)*(z*z)))) + ((16*((x*x)*(y*y)))*(z*z)))]
    rw [ZR.neg_neg' ((x*x)*((z*z)*(z*z)))]
    rw [ZR.neg_add' (-((y*y)*((z*z)*(z*z)))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.neg_neg' ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((z*z)*((x*x)*(x*x))) ((z*z)*((18*(x*x))*(y*y))) ((z*z)*((y*y)*(y*y)))]
    rw [ZR.add_assoc' ((z*z)*((x*x)*(x*x))) (((z*z)*((18*(x*x))*(y*y))) + ((z*z)*((y*y)*(y*y)))) ((((x*x)*((z*z)*(z*z))) + (((y*y)*((z*z)*(z*z))) + (-(((16*((x*x)*(y*y)))*(z*z)))))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))]
    rw [ZR.add_assoc' ((z*z)*((18*(x*x))*(y*y))) ((z*z)*((y*y)*(y*y))) ((((x*x)*((z*z)*(z*z))) + (((y*y)*((z*z)*(z*z))) + (-(((16*((x*x)*(y*y)))*(z*z)))))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))]
    rw [ZR.add_assoc' ((x*x)*((z*z)*(z*z))) (((y*y)*((z*z)*(z*z))) + (-(((16*((x*x)*(y*y)))*(z*z))))) ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))]
    rw [ZR.add_assoc' ((y*y)*((z*z)*(z*z))) (-(((16*((x*x)*(y*y)))*(z*z)))) ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) ((x*x)*((z*z)*(z*z))) (((y*y)*((z*z)*(z*z))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) ((x*x)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((x*x)*((z*z)*(z*z))) ((z*z)*((y*y)*(y*y))) (((y*y)*((z*z)*(z*z))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))]
    rw [← ZR.add_assoc' ((z*z)*((18*(x*x))*(y*y))) ((x*x)*((z*z)*(z*z))) (((z*z)*((y*y)*(y*y))) + (((y*y)*((z*z)*(z*z))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))))]
    rw [ZR.add_comm' ((z*z)*((18*(x*x))*(y*y))) ((x*x)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((x*x)*((z*z)*(z*z))) ((z*z)*((18*(x*x))*(y*y))) (((z*z)*((y*y)*(y*y))) + (((y*y)*((z*z)*(z*z))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))))]
    rw [← ZR.add_assoc' ((z*z)*((x*x)*(x*x))) ((x*x)*((z*z)*(z*z))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + (((y*y)*((z*z)*(z*z))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))))]
    rw [ZR.add_comm' ((z*z)*((x*x)*(x*x))) ((x*x)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((x*x)*((z*z)*(z*z))) ((z*z)*((x*x)*(x*x))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + (((y*y)*((z*z)*(z*z))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) ((y*y)*((z*z)*(z*z))) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((y*y)*((z*z)*(z*z))) ((z*z)*((y*y)*(y*y))) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))]
    rw [← ZR.add_assoc' ((z*z)*((18*(x*x))*(y*y))) ((y*y)*((z*z)*(z*z))) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))]
    rw [ZR.add_comm' ((z*z)*((18*(x*x))*(y*y))) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((y*y)*((z*z)*(z*z))) ((z*z)*((18*(x*x))*(y*y))) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))]
    rw [← ZR.add_assoc' ((z*z)*((x*x)*(x*x))) ((y*y)*((z*z)*(z*z))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))))]
    rw [ZR.add_comm' ((z*z)*((x*x)*(x*x))) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((y*y)*((z*z)*(z*z))) ((z*z)*((x*x)*(x*x))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))))]
    rw [← ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) (((16*(x*x))*(x*x))*(y*y)) ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))]
    rw [ZR.add_comm' (-(((x*x)*(y*y))*(z*z))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) (-(((x*x)*(y*y))*(z*z))) ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))]
    rw [← ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) (((16*(x*x))*(x*x))*(y*y)) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))]
    rw [ZR.add_comm' (-((z*z)*((x*x)*(x*x)))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) (-((z*z)*((x*x)*(x*x)))) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))]
    rw [← ZR.add_assoc' (-(((16*((x*x)*(y*y)))*(z*z)))) (((16*(x*x))*(x*x))*(y*y)) ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))]
    rw [ZR.add_comm' (-(((16*((x*x)*(y*y)))*(z*z)))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) (-(((16*((x*x)*(y*y)))*(z*z)))) ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) (((16*(x*x))*(x*x))*(y*y)) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((z*z)*((y*y)*(y*y))) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))]
    rw [← ZR.add_assoc' ((z*z)*((18*(x*x))*(y*y))) (((16*(x*x))*(x*x))*(y*y)) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))]
    rw [ZR.add_comm' ((z*z)*((18*(x*x))*(y*y))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((z*z)*((18*(x*x))*(y*y))) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y))))))))]
    rw [← ZR.add_assoc' ((z*z)*((x*x)*(x*x))) (((16*(x*x))*(x*x))*(y*y)) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))]
    rw [ZR.add_comm' ((z*z)*((x*x)*(x*x))) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((z*z)*((x*x)*(x*x))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + ((-((z*z)*((y*y)*(y*y)))) + ((16*((x*x)*(y*y)))*(y*y)))))))))]
    rw [ZR.add_comm' (-((z*z)*((y*y)*(y*y)))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [← ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) ((16*((x*x)*(y*y)))*(y*y)) (-((z*z)*((y*y)*(y*y))))]
    rw [ZR.add_comm' (-(((x*x)*(y*y))*(z*z))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) (-(((x*x)*(y*y))*(z*z))) (-((z*z)*((y*y)*(y*y))))]
    rw [← ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) ((16*((x*x)*(y*y)))*(y*y)) ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))]
    rw [ZR.add_comm' (-(((x*x)*(y*y))*(z*z))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) (-(((x*x)*(y*y))*(z*z))) ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))]
    rw [← ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) ((16*((x*x)*(y*y)))*(y*y)) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))]
    rw [ZR.add_comm' (-((z*z)*((x*x)*(x*x)))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) (-((z*z)*((x*x)*(x*x)))) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))]
    rw [← ZR.add_assoc' (-(((16*((x*x)*(y*y)))*(z*z)))) ((16*((x*x)*(y*y)))*(y*y)) ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))]
    rw [ZR.add_comm' (-(((16*((x*x)*(y*y)))*(z*z)))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) (-(((16*((x*x)*(y*y)))*(z*z)))) ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) ((16*((x*x)*(y*y)))*(y*y)) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) ((z*z)*((y*y)*(y*y))) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))))]
    rw [← ZR.add_assoc' ((z*z)*((18*(x*x))*(y*y))) ((16*((x*x)*(y*y)))*(y*y)) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))))]
    rw [ZR.add_comm' ((z*z)*((18*(x*x))*(y*y))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) ((z*z)*((18*(x*x))*(y*y))) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))))]
    rw [← ZR.add_assoc' ((z*z)*((x*x)*(x*x))) ((16*((x*x)*(y*y)))*(y*y)) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))))))]
    rw [ZR.add_comm' ((z*z)*((x*x)*(x*x))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) ((z*z)*((x*x)*(x*x))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-((z*z)*((x*x)*(x*x)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))))))]
    rw [← ZR.add_assoc' (-(((16*((x*x)*(y*y)))*(z*z)))) (-((z*z)*((x*x)*(x*x)))) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))]
    rw [ZR.add_comm' (-(((16*((x*x)*(y*y)))*(z*z)))) (-((z*z)*((x*x)*(x*x))))]
    rw [ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) (-(((16*((x*x)*(y*y)))*(z*z)))) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) (-((z*z)*((x*x)*(x*x)))) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) (-((z*z)*((x*x)*(x*x))))]
    rw [ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) ((z*z)*((y*y)*(y*y))) ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))]
    rw [← ZR.add_assoc' ((z*z)*((18*(x*x))*(y*y))) (-((z*z)*((x*x)*(x*x)))) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))))]
    rw [ZR.add_comm' ((z*z)*((18*(x*x))*(y*y))) (-((z*z)*((x*x)*(x*x))))]
    rw [ZR.add_assoc' (-((z*z)*((x*x)*(x*x)))) ((z*z)*((18*(x*x))*(y*y))) (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))))]
    rw [← ZR.add_assoc' ((z*z)*((x*x)*(x*x))) (-((z*z)*((x*x)*(x*x)))) (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))))]
    rw [ZR.add_neg_cancel' ((z*z)*((x*x)*(x*x)))]
    rw [add_zero'l (((z*z)*((18*(x*x))*(y*y))) + (((z*z)*((y*y)*(y*y))) + ((-(((16*((x*x)*(y*y)))*(z*z)))) + ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) (-(((16*((x*x)*(y*y)))*(z*z)))) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) (-(((16*((x*x)*(y*y)))*(z*z))))]
    rw [ZR.add_assoc' (-(((16*((x*x)*(y*y)))*(z*z)))) ((z*z)*((y*y)*(y*y))) ((-(((x*x)*(y*y))*(z*z))) + ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y))))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) (-(((x*x)*(y*y))*(z*z))) ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) (-(((x*x)*(y*y))*(z*z)))]
    rw [ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) ((z*z)*((y*y)*(y*y))) ((-(((x*x)*(y*y))*(z*z))) + (-((z*z)*((y*y)*(y*y)))))]
    rw [← ZR.add_assoc' ((z*z)*((y*y)*(y*y))) (-(((x*x)*(y*y))*(z*z))) (-((z*z)*((y*y)*(y*y))))]
    rw [ZR.add_comm' ((z*z)*((y*y)*(y*y))) (-(((x*x)*(y*y))*(z*z)))]
    rw [ZR.add_assoc' (-(((x*x)*(y*y))*(z*z))) ((z*z)*((y*y)*(y*y))) (-((z*z)*((y*y)*(y*y))))]
    rw [ZR.add_neg_cancel' ((z*z)*((y*y)*(y*y)))]
    rw [ZR.add_zero' (-(((x*x)*(y*y))*(z*z)))]
    rw [← ZR.neg_add' (((x*x)*(y*y))*(z*z)) (((x*x)*(y*y))*(z*z))]
    rw [← ZR.mul_two' (((x*x)*(y*y))*(z*z))]
    rw [← ZR.neg_add' ((16*((x*x)*(y*y)))*(z*z)) ((((x*x)*(y*y))*(z*z)) * 2)]
    rw [ZR.mul_comm' (((x*x)*(y*y))*(z*z)) 2]
    rw [ZR.mul_assoc' (x*x) (y*y) (z*z)]
    rw [← ZR.mul_assoc' 2 (x*x) ((y*y)*(z*z))]
    rw [ZR.mul_assoc' 16 ((x*x)*(y*y)) (z*z)]
    rw [ZR.mul_assoc' (x*x) (y*y) (z*z)]
    rw [← ZR.mul_assoc' 16 (x*x) ((y*y)*(z*z))]
    rw [coef_merge (16*(x*x)) (2*(x*x)) ((y*y)*(z*z))]
    rw [coef_merge 16 2 (x*x)]
    rw [i16p2]
    rw [ZR.mul_comm' (z*z) ((18*(x*x))*(y*y))]
    rw [ZR.mul_assoc' (18*(x*x)) (y*y) (z*z)]
    rw [ZR.add_neg_cancel' ((18*(x*x))*((y*y)*(z*z)))]
    rw [ZR.add_zero' ((16*((x*x)*(y*y)))*(y*y))]
  conv =>
    rhs
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) ((-((8*(x*x))*((y*y)*(z*z)))) + ((x*x)*((z*z)*(z*z)))) ((((16*(x*x))*(x*x))*(y*y)) + ((-((8*(x*x))*((y*y)*(z*z)))) + ((y*y)*((z*z)*(z*z)))))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) (((-((8*(x*x))*((y*y)*(z*z)))) + ((x*x)*((z*z)*(z*z)))) + ((((16*(x*x))*(x*x))*(y*y)) + ((-((8*(x*x))*((y*y)*(z*z)))) + ((y*y)*((z*z)*(z*z)))))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.add_assoc' ((-((8*(x*x))*((y*y)*(z*z)))) + ((x*x)*((z*z)*(z*z)))) ((((16*(x*x))*(x*x))*(y*y)) + ((-((8*(x*x))*((y*y)*(z*z)))) + ((y*y)*((z*z)*(z*z))))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.add_assoc' (-((8*(x*x))*((y*y)*(z*z)))) ((x*x)*((z*z)*(z*z))) (((((16*(x*x))*(x*x))*(y*y)) + ((-((8*(x*x))*((y*y)*(z*z)))) + ((y*y)*((z*z)*(z*z))))) + ((16*((x*x)*(y*y)))*(z*z)))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((-((8*(x*x))*((y*y)*(z*z)))) + ((y*y)*((z*z)*(z*z)))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.add_assoc' (-((8*(x*x))*((y*y)*(z*z)))) ((y*y)*((z*z)*(z*z))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [← ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) (-((8*(x*x))*((y*y)*(z*z)))) (((y*y)*((z*z)*(z*z))) + ((16*((x*x)*(y*y)))*(z*z)))]
    rw [ZR.add_comm' (((16*(x*x))*(x*x))*(y*y)) (-((8*(x*x))*((y*y)*(z*z))))]
    rw [ZR.add_assoc' (-((8*(x*x))*((y*y)*(z*z)))) (((16*(x*x))*(x*x))*(y*y)) (((y*y)*((z*z)*(z*z))) + ((16*((x*x)*(y*y)))*(z*z)))]
    rw [← ZR.add_assoc' ((x*x)*((z*z)*(z*z))) (-((8*(x*x))*((y*y)*(z*z)))) ((((16*(x*x))*(x*x))*(y*y)) + (((y*y)*((z*z)*(z*z))) + ((16*((x*x)*(y*y)))*(z*z))))]
    rw [ZR.add_comm' ((x*x)*((z*z)*(z*z))) (-((8*(x*x))*((y*y)*(z*z))))]
    rw [ZR.add_assoc' (-((8*(x*x))*((y*y)*(z*z)))) ((x*x)*((z*z)*(z*z))) ((((16*(x*x))*(x*x))*(y*y)) + (((y*y)*((z*z)*(z*z))) + ((16*((x*x)*(y*y)))*(z*z))))]
    rw [← ZR.add_assoc' (-((8*(x*x))*((y*y)*(z*z)))) (-((8*(x*x))*((y*y)*(z*z)))) (((x*x)*((z*z)*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + (((y*y)*((z*z)*(z*z))) + ((16*((x*x)*(y*y)))*(z*z)))))]
    rw [← ZR.neg_add' ((8*(x*x))*((y*y)*(z*z))) ((8*(x*x))*((y*y)*(z*z)))]
    rw [← ZR.mul_two' ((8*(x*x))*((y*y)*(z*z)))]
    rw [ZR.mul_comm' ((8*(x*x))*((y*y)*(z*z))) 2]
    rw [← ZR.mul_assoc' 2 (8*(x*x)) ((y*y)*(z*z))]
    rw [← ZR.mul_assoc' 2 8 (x*x)]
    rw [i2p8]
    rw [ZR.add_comm' ((y*y)*((z*z)*(z*z))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [← ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((16*((x*x)*(y*y)))*(z*z)) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_comm' (((16*(x*x))*(x*x))*(y*y)) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(z*z)) (((16*(x*x))*(x*x))*(y*y)) ((y*y)*((z*z)*(z*z)))]
    rw [← ZR.add_assoc' ((x*x)*((z*z)*(z*z))) ((16*((x*x)*(y*y)))*(z*z)) ((((16*(x*x))*(x*x))*(y*y)) + ((y*y)*((z*z)*(z*z))))]
    rw [ZR.add_comm' ((x*x)*((z*z)*(z*z))) ((16*((x*x)*(y*y)))*(z*z))]
    rw [ZR.add_assoc' ((16*((x*x)*(y*y)))*(z*z)) ((x*x)*((z*z)*(z*z))) ((((16*(x*x))*(x*x))*(y*y)) + ((y*y)*((z*z)*(z*z))))]
    rw [ZR.mul_assoc' 16 ((x*x)*(y*y)) (z*z)]
    rw [ZR.mul_assoc' (x*x) (y*y) (z*z)]
    rw [← ZR.mul_assoc' 16 (x*x) ((y*y)*(z*z))]
    rw [← ZR.add_assoc' (-((16*(x*x))*((y*y)*(z*z)))) ((16*(x*x))*((y*y)*(z*z))) (((x*x)*((z*z)*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((y*y)*((z*z)*(z*z)))))]
    rw [ZR.add_comm' (-((16*(x*x))*((y*y)*(z*z)))) ((16*(x*x))*((y*y)*(z*z)))]
    rw [ZR.add_neg_cancel' ((16*(x*x))*((y*y)*(z*z)))]
    rw [add_zero'l (((x*x)*((z*z)*(z*z))) + ((((16*(x*x))*(x*x))*(y*y)) + ((y*y)*((z*z)*(z*z)))))]
    rw [← ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) ((x*x)*((z*z)*(z*z))) ((((16*(x*x))*(x*x))*(y*y)) + ((y*y)*((z*z)*(z*z))))]
    rw [ZR.add_comm' ((16*((x*x)*(y*y)))*(y*y)) ((x*x)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((x*x)*((z*z)*(z*z))) ((16*((x*x)*(y*y)))*(y*y)) ((((16*(x*x))*(x*x))*(y*y)) + ((y*y)*((z*z)*(z*z))))]
    rw [← ZR.add_assoc' ((16*((x*x)*(y*y)))*(y*y)) (((16*(x*x))*(x*x))*(y*y)) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_comm' ((16*((x*x)*(y*y)))*(y*y)) (((16*(x*x))*(x*x))*(y*y))]
    rw [ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((16*((x*x)*(y*y)))*(y*y)) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_comm' ((16*((x*x)*(y*y)))*(y*y)) ((y*y)*((z*z)*(z*z)))]
    rw [← ZR.add_assoc' (((16*(x*x))*(x*x))*(y*y)) ((y*y)*((z*z)*(z*z))) ((16*((x*x)*(y*y)))*(y*y))]
    rw [ZR.add_comm' (((16*(x*x))*(x*x))*(y*y)) ((y*y)*((z*z)*(z*z)))]
    rw [ZR.add_assoc' ((y*y)*((z*z)*(z*z))) (((16*(x*x))*(x*x))*(y*y)) ((16*((x*x)*(y*y)))*(y*y))]

theorem clause4' (x y z : Int) (h : sq (x) + sq (y) = sq (z)) :
    sq (x * (4 * sq y - sq z)) + sq (y * (4 * sq x - sq z)) + sq (4 * x * y * z)
      = sq (z) * (pow4 x + 18 * sq x * sq y + pow4 y) := by
  have h0 : sq (x) + sq (y) - sq (z) = 0 := by
    rw [h, ZR.sub_eq_add_neg' (sq z) (sq z), ZR.add_neg_cancel' (sq z)]
  have h1 := e4' x y z
  rw [h0] at h1
  rw [ZR.mul_zero' ((-(sq x + sq y) * sq z + 16 * sq x * sq y))] at h1
  rw [ZR.add_zero' ((sq z) * (pow4 x + 18 * sq x * sq y + pow4 y))] at h1
  exact h1.symm
end SAUP

/-- Saunderson's identity: a Pythagorean triple generates an Euler brick
together with its face diagonals. Each clause is the corresponding SAUP
certificate with the hypothesis `sq (x) + sq (y) = sq (z)` substituted. -/
theorem saunderson_identity (x y z : ℤ) (h : sq (x) + sq (y) = sq (z)) :
    sq (x * (4 * sq (y) - sq (z))) + sq (y * (4 * sq (x) - sq (z))) = sq (pow3 (z)) ∧
    sq (y * (4 * sq (x) - sq (z))) + sq (4 * x * y * z) = sq (y * (5 * sq (x) + sq (y))) ∧
    sq (4 * x * y * z) + sq (x * (4 * sq (y) - sq (z))) = sq (x * (sq (x) + 5 * sq (y))) ∧
    sq (x * (4 * sq (y) - sq (z))) + sq (y * (4 * sq (x) - sq (z))) + sq (4 * x * y * z) =
      sq (z) * (pow4 (x) + 18 * sq (x) * sq (y) + pow4 (y)) :=
  ⟨SAUP.clause1' x y z h, SAUP.clause2' x y z h, SAUP.clause3' x y z h, SAUP.clause4' x y z h⟩

/-! ## Part III: Primitive Reduction and Divisor Combinatorics

All arithmetic here is carried on hand-rolled primitives: explicit witnesses,
`omega` over atoms, and core `Nat` lemmas. No Mathlib gcd or power lemmas. -/

private theorem npow2 (x : ℕ) : sq (x) = x * x := rfl

private theorem npos2 {x : ℕ} (h : 0 < x) : 0 < sq (x) := by
  rw [npow2]; exact Nat.mul_pos h h

private theorem mul_cancel_nat {k x y : ℕ} (hk : 0 < k) (h : k * x = k * y) : x = y := by
  rcases Nat.lt_or_ge x y with hlt | hge1
  · exfalso
    have t : k * x < k * y := Nat.mul_lt_mul_of_pos_left hlt hk
    omega
  · rcases Nat.lt_or_ge y x with hlt | hge2
    · exfalso
      have t : k * y < k * x := Nat.mul_lt_mul_of_pos_left hlt hk
      omega
    · exact Nat.le_antisymm hge2 hge1

private theorem mul_eq_one_left {m t : ℕ} (h : m * t = 1) : m = 1 := by
  cases m with
  | zero => rw [Nat.zero_mul] at h; omega
  | succ m' =>
    cases t with
    | zero => rw [Nat.mul_zero] at h; omega
    | succ t' =>
      have e : (m' + 1) * (t' + 1) = m' * t' + m' + t' + 1 := by ring
      rw [e] at h
      omega

private theorem dvd_trans' {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 * k2, by rw [hk2, hk1]; ring⟩

private theorem dvd_sub_nat {n a b c : ℕ} (hn : 0 < n) (habc : a = b + c)
    (h1 : n ∣ a) (h2 : n ∣ b) : n ∣ c := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hji : j ≤ i := by
    have hle : n * j ≤ n * i := by
      have h1' : n * i = a := hi.symm
      have h2' : n * j = b := hj.symm
      omega
    rcases Nat.lt_or_ge j i with hlt | hge
    · exact Nat.le_of_lt hlt
    · rcases Nat.lt_or_ge i j with hlt | hge
      · exfalso
        have t : n * i < n * j := Nat.mul_lt_mul_of_pos_left hlt hn
        omega
      · exact hge
  refine ⟨i - j, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, i = j + s := ⟨i - j, by omega⟩
  subst hs
  rw [Nat.add_sub_cancel_left]
  have hia : n * j + n * s = a := by rw [← Nat.mul_add]; exact hi.symm
  omega

private theorem sq_dvd_sq_of_dvd {k x : ℕ} (h : k ∣ x) : k * k ∣ x * x := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w * w, ?_⟩
  have e1 : x * x = (k * w) * (k * w) := by rw [hw]
  rw [e1]
  ring

private theorem gcd_pos' {a s : ℕ} (ha : 0 < a) : 0 < Nat.gcd a s := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a s) with h0 | hpos
  · exfalso
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left a s
    rw [h0, Nat.zero_mul] at hq
    omega
  · exact hpos

private theorem dvd_of_sq_dvd_sq {k d : ℕ} (hk : 0 < k) (h : k * k ∣ d * d) : k ∣ d := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨g, m1, n1, hg0, hcop, hkm, hdn⟩ := Nat.exists_coprime' (gcd_pos' (s := d) hk)
  have hdd : d * d = (n1 * g) * (n1 * g) := by rw [hdn]
  have hkk : k * k = (m1 * g) * (m1 * g) := by rw [hkm]
  have h1 : (n1 * g) * (n1 * g) = (m1 * g) * (m1 * g) * c := by
    rw [← hdd, ← hkk]; exact hc
  have s1 : g * g * (n1 * n1) = g * g * (m1 * m1 * c) := by
    calc g * g * (n1 * n1) = (n1 * g) * (n1 * g) := by ring
      _ = (m1 * g) * (m1 * g) * c := h1
      _ = g * g * (m1 * m1 * c) := by ring
  have s3 : n1 * n1 = m1 * m1 * c :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg0 hg0) s1
  have s3p : sq (n1) = sq (m1) * c := by rw [npow2, npow2]; exact s3
  have hcop2 : Nat.Coprime (sq (m1)) (sq (n1)) := by
    have h9 : sq (m1) = m1 ^ 2 := by rw [npow2, Nat.pow_succ, Nat.pow_one]
    have h10 : sq (n1) = n1 ^ 2 := by rw [npow2, Nat.pow_succ, Nat.pow_one]
    rw [h9, h10]
    exact (Nat.Coprime.pow_left 2 hcop).pow_right 2
  have one : sq (m1) ∣ 1 :=
    hcop2.dvd_of_dvd_mul_right (by rw [Nat.one_mul]; exact ⟨c, s3p⟩)
  have one2 : m1 * m1 = 1 := by rw [← npow2]; exact Nat.eq_one_of_dvd_one one
  have hm1 : m1 = 1 := mul_eq_one_left (t := m1) one2
  refine ⟨n1, ?_⟩
  rw [hdn, hkm, hm1, Nat.one_mul]
  exact Nat.mul_comm n1 g

set_option maxHeartbeats 1000000 in
theorem primitive_reduction {a b c d e f g : ℕ} (hc : IsPerfectCuboid a b c d e f g) :
    ∃ a' b' c' d' e' f' g' : ℕ,
      IsPerfectCuboid a' b' c' d' e' f' g' ∧ IsPrimitive a' b' c' := by
  obtain ⟨⟨ha, hb, hc0, hd, he, hf, h1, h2, h3⟩, hg, h4⟩ := hc
  have hk_pos : 0 < Nat.gcd a (Nat.gcd b c) := gcd_pos' ha
  have hKa : Nat.gcd a (Nat.gcd b c) ∣ a := Nat.gcd_dvd_left a (Nat.gcd b c)
  have hKb : Nat.gcd a (Nat.gcd b c) ∣ b :=
    dvd_trans' (Nat.gcd_dvd_right a (Nat.gcd b c)) (Nat.gcd_dvd_left b c)
  have hKc : Nat.gcd a (Nat.gcd b c) ∣ c :=
    dvd_trans' (Nat.gcd_dvd_right a (Nat.gcd b c)) (Nat.gcd_dvd_right b c)
  have hKd : Nat.gcd a (Nat.gcd b c) ∣ d := by
    refine dvd_of_sq_dvd_sq hk_pos ?_
    have t : d * d = a * a + b * b := by rw [← npow2, ← npow2, ← npow2]; exact h1.symm
    rw [t]
    exact Nat.dvd_add (sq_dvd_sq_of_dvd hKa) (sq_dvd_sq_of_dvd hKb)
  have hKe : Nat.gcd a (Nat.gcd b c) ∣ e := by
    refine dvd_of_sq_dvd_sq hk_pos ?_
    have t : e * e = b * b + c * c := by rw [← npow2, ← npow2, ← npow2]; exact h2.symm
    rw [t]
    exact Nat.dvd_add (sq_dvd_sq_of_dvd hKb) (sq_dvd_sq_of_dvd hKc)
  have hKf : Nat.gcd a (Nat.gcd b c) ∣ f := by
    refine dvd_of_sq_dvd_sq hk_pos ?_
    have t : f * f = c * c + a * a := by rw [← npow2, ← npow2, ← npow2]; exact h3.symm
    rw [t]
    exact Nat.dvd_add (sq_dvd_sq_of_dvd hKc) (sq_dvd_sq_of_dvd hKa)
  have hKg : Nat.gcd a (Nat.gcd b c) ∣ g := by
    refine dvd_of_sq_dvd_sq hk_pos ?_
    have t : g * g = a * a + b * b + c * c := by
      rw [← npow2, ← npow2, ← npow2, ← npow2]; exact h4.symm
    rw [t]
    exact Nat.dvd_add
      (Nat.dvd_add (sq_dvd_sq_of_dvd hKa) (sq_dvd_sq_of_dvd hKb)) (sq_dvd_sq_of_dvd hKc)
  obtain ⟨a', ha'⟩ := hKa
  obtain ⟨b', hb'⟩ := hKb
  obtain ⟨c', hc'⟩ := hKc
  obtain ⟨d', hd'⟩ := hKd
  obtain ⟨e', he'⟩ := hKe
  obtain ⟨f', hf'⟩ := hKf
  obtain ⟨g', hg'⟩ := hKg
  refine ⟨a', b', c', d', e', f', g', ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos a' with rfl | hp
    · rw [Nat.mul_zero] at ha'; omega
    · exact hp
  · rcases Nat.eq_zero_or_pos b' with rfl | hp
    · rw [Nat.mul_zero] at hb'; omega
    · exact hp
  · rcases Nat.eq_zero_or_pos c' with rfl | hp
    · rw [Nat.mul_zero] at hc'; omega
    · exact hp
  · rcases Nat.eq_zero_or_pos d' with rfl | hp
    · rw [Nat.mul_zero] at hd'; omega
    · exact hp
  · rcases Nat.eq_zero_or_pos e' with rfl | hp
    · rw [Nat.mul_zero] at he'; omega
    · exact hp
  · rcases Nat.eq_zero_or_pos f' with rfl | hp
    · rw [Nat.mul_zero] at hf'; omega
    · exact hp
  · -- sq (a') + sq (b') = sq (d')
    have e0 : sq (Nat.gcd a (Nat.gcd b c) * a') + sq (Nat.gcd a (Nat.gcd b c) * b')
        = sq (Nat.gcd a (Nat.gcd b c) * d') := by
      have s1 : sq (a) = sq (Nat.gcd a (Nat.gcd b c) * a') :=
        congrArg (fun x => sq (x)) ha'
      have s2 : sq (b) = sq (Nat.gcd a (Nat.gcd b c) * b') :=
        congrArg (fun x => sq (x)) hb'
      have s3 : sq (d) = sq (Nat.gcd a (Nat.gcd b c) * d') :=
        congrArg (fun x => sq (x)) hd'
      rw [← s1, ← s2, ← s3]
      exact h1
    have t1 : sq (Nat.gcd a (Nat.gcd b c) * a')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (a') := by
      rw [npow2, npow2]; ring
    have t2 : sq (Nat.gcd a (Nat.gcd b c) * b')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (b') := by
      rw [npow2, npow2]; ring
    have t3 : sq (Nat.gcd a (Nat.gcd b c) * d')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (d') := by
      rw [npow2, npow2]; ring
    rw [t1, t2, t3] at e0
    rw [← Nat.mul_add] at e0
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk_pos hk_pos) e0
  · -- sq (b') + sq (c') = sq (e')
    have e0 : sq (Nat.gcd a (Nat.gcd b c) * b') + sq (Nat.gcd a (Nat.gcd b c) * c')
        = sq (Nat.gcd a (Nat.gcd b c) * e') := by
      have s1 : sq (b) = sq (Nat.gcd a (Nat.gcd b c) * b') :=
        congrArg (fun x => sq (x)) hb'
      have s2 : sq (c) = sq (Nat.gcd a (Nat.gcd b c) * c') :=
        congrArg (fun x => sq (x)) hc'
      have s3 : sq (e) = sq (Nat.gcd a (Nat.gcd b c) * e') :=
        congrArg (fun x => sq (x)) he'
      rw [← s1, ← s2, ← s3]
      exact h2
    have t1 : sq (Nat.gcd a (Nat.gcd b c) * b')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (b') := by
      rw [npow2, npow2]; ring
    have t2 : sq (Nat.gcd a (Nat.gcd b c) * c')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (c') := by
      rw [npow2, npow2]; ring
    have t3 : sq (Nat.gcd a (Nat.gcd b c) * e')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (e') := by
      rw [npow2, npow2]; ring
    rw [t1, t2, t3] at e0
    rw [← Nat.mul_add] at e0
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk_pos hk_pos) e0
  · -- sq (c') + sq (a') = sq (f')
    have e0 : sq (Nat.gcd a (Nat.gcd b c) * c') + sq (Nat.gcd a (Nat.gcd b c) * a')
        = sq (Nat.gcd a (Nat.gcd b c) * f') := by
      have s1 : sq (c) = sq (Nat.gcd a (Nat.gcd b c) * c') :=
        congrArg (fun x => sq (x)) hc'
      have s2 : sq (a) = sq (Nat.gcd a (Nat.gcd b c) * a') :=
        congrArg (fun x => sq (x)) ha'
      have s3 : sq (f) = sq (Nat.gcd a (Nat.gcd b c) * f') :=
        congrArg (fun x => sq (x)) hf'
      rw [← s1, ← s2, ← s3]
      exact h3
    have t1 : sq (Nat.gcd a (Nat.gcd b c) * c')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (c') := by
      rw [npow2, npow2]; ring
    have t2 : sq (Nat.gcd a (Nat.gcd b c) * a')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (a') := by
      rw [npow2, npow2]; ring
    have t3 : sq (Nat.gcd a (Nat.gcd b c) * f')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (f') := by
      rw [npow2, npow2]; ring
    rw [t1, t2, t3] at e0
    rw [← Nat.mul_add] at e0
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk_pos hk_pos) e0
  · rcases Nat.eq_zero_or_pos g' with rfl | hp
    · rw [Nat.mul_zero] at hg'; omega
    · exact hp
  · -- sq (a') + sq (b') + sq (c') = sq (g')
    have e0 : sq (Nat.gcd a (Nat.gcd b c) * a') + sq (Nat.gcd a (Nat.gcd b c) * b')
        + sq (Nat.gcd a (Nat.gcd b c) * c')
        = sq (Nat.gcd a (Nat.gcd b c) * g') := by
      have s1 : sq (a) = sq (Nat.gcd a (Nat.gcd b c) * a') :=
        congrArg (fun x => sq (x)) ha'
      have s2 : sq (b) = sq (Nat.gcd a (Nat.gcd b c) * b') :=
        congrArg (fun x => sq (x)) hb'
      have s3 : sq (c) = sq (Nat.gcd a (Nat.gcd b c) * c') :=
        congrArg (fun x => sq (x)) hc'
      have s4 : sq (g) = sq (Nat.gcd a (Nat.gcd b c) * g') :=
        congrArg (fun x => sq (x)) hg'
      rw [← s1, ← s2, ← s3, ← s4]
      exact h4
    have t1 : sq (Nat.gcd a (Nat.gcd b c) * a')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (a') := by
      rw [npow2, npow2]; ring
    have t2 : sq (Nat.gcd a (Nat.gcd b c) * b')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (b') := by
      rw [npow2, npow2]; ring
    have t3 : sq (Nat.gcd a (Nat.gcd b c) * c')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (c') := by
      rw [npow2, npow2]; ring
    have t4 : sq (Nat.gcd a (Nat.gcd b c) * g')
        = Nat.gcd a (Nat.gcd b c) * Nat.gcd a (Nat.gcd b c) * sq (g') := by
      rw [npow2, npow2]; ring
    rw [t1, t2, t3, t4] at e0
    rw [← Nat.mul_add, ← Nat.mul_add] at e0
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk_pos hk_pos) e0
  · -- primitivity of the reduced triple
    have hma : Nat.gcd a' (Nat.gcd b' c') ∣ a' := Nat.gcd_dvd_left a' (Nat.gcd b' c')
    have hmb : Nat.gcd a' (Nat.gcd b' c') ∣ b' :=
      dvd_trans' (Nat.gcd_dvd_right a' (Nat.gcd b' c')) (Nat.gcd_dvd_left b' c')
    have hmc : Nat.gcd a' (Nat.gcd b' c') ∣ c' :=
      dvd_trans' (Nat.gcd_dvd_right a' (Nat.gcd b' c')) (Nat.gcd_dvd_right b' c')
    have hKma : Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c') ∣ a := by
      obtain ⟨w, hw⟩ := hma
      refine ⟨w, ?_⟩
      calc a = Nat.gcd a (Nat.gcd b c) * a' := ha'
        _ = Nat.gcd a (Nat.gcd b c) * (Nat.gcd a' (Nat.gcd b' c') * w) :=
              congrArg (fun x => Nat.gcd a (Nat.gcd b c) * x) hw
        _ = Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c') * w :=
              (Nat.mul_assoc _ _ _).symm
    have hKmb : Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c') ∣ b := by
      obtain ⟨w, hw⟩ := hmb
      refine ⟨w, ?_⟩
      calc b = Nat.gcd a (Nat.gcd b c) * b' := hb'
        _ = Nat.gcd a (Nat.gcd b c) * (Nat.gcd a' (Nat.gcd b' c') * w) :=
              congrArg (fun x => Nat.gcd a (Nat.gcd b c) * x) hw
        _ = Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c') * w :=
              (Nat.mul_assoc _ _ _).symm
    have hKmc : Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c') ∣ c := by
      obtain ⟨w, hw⟩ := hmc
      refine ⟨w, ?_⟩
      calc c = Nat.gcd a (Nat.gcd b c) * c' := hc'
        _ = Nat.gcd a (Nat.gcd b c) * (Nat.gcd a' (Nat.gcd b' c') * w) :=
              congrArg (fun x => Nat.gcd a (Nat.gcd b c) * x) hw
        _ = Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c') * w :=
              (Nat.mul_assoc _ _ _).symm
    have hKmK : Nat.gcd a (Nat.gcd b c) * Nat.gcd a' (Nat.gcd b' c')
        ∣ Nat.gcd a (Nat.gcd b c) :=
      Nat.dvd_gcd hKma (Nat.dvd_gcd hKmb hKmc)
    obtain ⟨t, ht⟩ := hKmK
    rw [Nat.mul_assoc] at ht
    have hmt : Nat.gcd a' (Nat.gcd b' c') * t = 1 :=
      mul_cancel_nat hk_pos (by rw [Nat.mul_one]; exact ht.symm)
    exact mul_eq_one_left hmt

private theorem dvd_mul_of_bezout {p q M u v : ℤ}
    (hbez : u * p + v * q = 1) (hp : p ∣ M) (hq : q ∣ M) : p * q ∣ M := by
  rcases hp with ⟨k1, rfl⟩
  rcases hq with ⟨k2, hM⟩
  refine ⟨u * k2 + v * k1, ?_⟩
  calc p * k1 = (u * p + v * q) * (p * k1) := by rw [hbez, one_mul]
    _ = u * p * (p * k1) + v * q * (p * k1) := by ring
    _ = u * p * (q * k2) + v * q * (p * k1) := by rw [hM]
    _ = p * q * (u * k2 + v * k1) := by ring

theorem combine_div_12640320 {M : ℤ}
    (h64 : 64 ∣ M) (h27 : 27 ∣ M) (h5 : 5 ∣ M)
    (h7 : 7 ∣ M) (h11 : 11 ∣ M) (h19 : 19 ∣ M) : (12640320 : ℤ) ∣ M := by
  have h1728 : (1728 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := -8) (v := 19) (by decide) h64 h27
  have h8640 : (8640 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := 2) (v := -691) (by decide) h1728 h5
  have h60480 : (60480 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := -3) (v := 3703) (by decide) h8640 h7
  have h665280 : (665280 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := -5) (v := 27491) (by decide) h60480 h11
  exact dvd_mul_of_bezout (u := -4) (v := 140059) (by decide) h665280 h19

/-! ## Part IV: CoreSplitQuartic Formulation -/

def Q1Minus (m n u v : ℤ) : ℤ := sq (m - n) * sq (u) + sq (m + n) * sq (v)
def Q1Plus  (m n u v : ℤ) : ℤ := sq (m + n) * sq (u) + sq (m - n) * sq (v)
def Q2Minus (m n u v : ℤ) : ℤ := sq (m * u - n * v) + sq (m * v - n * u)
def Q2Plus  (m n u v : ℤ) : ℤ := sq (m * u + n * v) + sq (m * v + n * u)

def IsSqFreeNat (d : ℕ) : Prop :=
  0 < d ∧ ∀ k : ℕ, 1 < k → ¬ sq (k) ∣ d

def CoreSplitQuartic (m n u v d1 d2 y1m y1p y2m y2p : ℕ) : Prop :=
  0 < n ∧ n < m ∧ 0 < v ∧ v < u ∧
  0 < y1m ∧ 0 < y1p ∧ 0 < y2m ∧ 0 < y2p ∧
  Nat.gcd m n = 1 ∧ Nat.gcd u v = 1 ∧
  (m + n) % 2 = 1 ∧ (u + v) % 2 = 1 ∧
  IsSqFreeNat d1 ∧ IsSqFreeNat d2 ∧
  d1 % 4 = 1 ∧ d2 % 4 = 1 ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ d1 → p % 4 = 1) ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ d2 → p % 4 = 1) ∧
  Q1Minus m n u v = (d1 : ℤ) * sq (y1m : ℤ) ∧
  Q1Plus  m n u v = (d1 : ℤ) * sq (y1p : ℤ) ∧
  Q2Minus m n u v = (d2 : ℤ) * sq (y2m : ℤ) ∧
  Q2Plus  m n u v = (d2 : ℤ) * sq (y2p : ℤ)

def NoCoreSplit : Prop :=
  ¬ ∃ m n u v d1 d2 y1m y1p y2m y2p : ℕ, CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p

theorem coreSplit_induces_perfectCuboid {m n u v d1 d2 y1m y1p y2m y2p : ℕ}
    (hc : CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p) :
  IsPerfectCuboid
    (2 * m * n * (sq (u) - sq (v)))
    (4 * m * n * u * v)
    ((sq (m) - sq (n)) * (sq (u) + sq (v)))
    (2 * m * n * (sq (u) + sq (v)))
    (d1 * y1m * y1p)
    (d2 * y2m * y2p)
    ((sq (m) + sq (n)) * (sq (u) + sq (v))) := by
  rcases hc with ⟨hn, hnm, hv, hvu, hy1m, hy1p, hy2m, hy2p, _, _, _, _,
    hd1, hd2, _, _, _, _, h1m, h1p, h2m, h2p⟩
  have hm : 0 < m := Nat.lt_trans hn hnm
  have hu : 0 < u := Nat.lt_trans hv hvu
  have hv2 : sq (v) < sq (u) := by
    have t1 : v * v < u * v := Nat.mul_lt_mul_of_pos_right hvu hv
    have t2 : u * v < u * u := Nat.mul_lt_mul_of_pos_left hvu hu
    rw [npow2, npow2]
    exact Nat.lt_trans t1 t2
  have hn2 : sq (n) < sq (m) := by
    have t1 : n * n < m * n := Nat.mul_lt_mul_of_pos_right hnm hn
    have t2 : m * n < m * m := Nat.mul_lt_mul_of_pos_left hnm hm
    rw [npow2, npow2]
    exact Nat.lt_trans t1 t2
  have hsub : 0 < sq (u) - sq (v) := by omega
  have hsub2 : 0 < sq (m) - sq (n) := by omega
  have h2mn : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hAm : 0 < 2 * m * n := Nat.mul_pos h2mn hn
  have hBm : 0 < 4 * m * n := Nat.mul_pos (Nat.mul_pos (by decide) hm) hn
  -- cast helpers for the truncated subtractions
  have coeSub1 : ((sq (m) - sq (n) : ℕ) : ℤ) = (m:ℤ) * (m:ℤ) - (n:ℤ) * (n:ℤ) := by
    have e1 : sq (m) = m * m := npow2 m
    have e2 : sq (n) = n * n := npow2 n
    rw [e1, e2, Int.ofNat_sub (Nat.mul_le_mul hnm.le hnm.le), Int.natCast_mul, Int.natCast_mul]
  have coeSub2 : ((sq (u) - sq (v) : ℕ) : ℤ) = (u:ℤ) * (u:ℤ) - (v:ℤ) * (v:ℤ) := by
    have e1 : sq (u) = u * u := npow2 u
    have e2 : sq (v) = v * v := npow2 v
    rw [e1, e2, Int.ofNat_sub (Nat.mul_le_mul hvu.le hvu.le), Int.natCast_mul, Int.natCast_mul]
  have coepow2 : ∀ X : ℕ, ((sq (X) : ℕ) : ℤ) = (X:ℤ) * (X:ℤ) := by
    intro X
    rw [npow2]
    exact Int.natCast_mul X X
  refine ⟨⟨Nat.mul_pos hAm hsub, Nat.mul_pos (Nat.mul_pos hBm hu) hv,
    Nat.mul_pos hsub2 (by omega), Nat.mul_pos hAm (by omega),
    Nat.mul_pos (Nat.mul_pos hd1.1 hy1m) hy1p,
    Nat.mul_pos (Nat.mul_pos hd2.1 hy2m) hy2p,
    ?_, ?_, ?_⟩, Nat.mul_pos (by omega) (by omega), ?_⟩
  · have hz : ((sq (2 * m * n * (sq (u) - sq (v))) + sq (4 * m * n * u * v) : ℕ) : ℤ)
        = ((sq (2 * m * n * (sq (u) + sq (v))) : ℕ) : ℤ) := by
      rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      rw [coeSub2]
      ring
    exact Nat.cast_injective hz
  · have hprod : Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) * Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
        = ((d1:ℤ) * (y1m:ℤ) * (y1p:ℤ)) * ((d1:ℤ) * (y1m:ℤ) * (y1p:ℤ)) := by
      rw [h1m, h1p]; repeat rw [sqeq]; ring
    have hz : ((sq (4 * m * n * u * v)
        + sq ((sq (m) - sq (n)) * (sq (u) + sq (v))) : ℕ) : ℤ)
        = ((sq (d1 * y1m * y1p) : ℕ) : ℤ) := by
      rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      rw [coeSub1, ← hprod]
      unfold Q1Minus Q1Plus
      repeat rw [sqeq]
      ring
    exact Nat.cast_injective hz
  · have hprod : Q2Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) * Q2Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
        = ((d2:ℤ) * (y2m:ℤ) * (y2p:ℤ)) * ((d2:ℤ) * (y2m:ℤ) * (y2p:ℤ)) := by
      rw [h2m, h2p]; repeat rw [sqeq]; ring
    have hz : ((sq ((sq (m) - sq (n)) * (sq (u) + sq (v)))
        + sq (2 * m * n * (sq (u) - sq (v))) : ℕ) : ℤ)
        = ((sq (d2 * y2m * y2p) : ℕ) : ℤ) := by
      rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      rw [coeSub1, coeSub2, ← hprod]
      unfold Q2Minus Q2Plus
      repeat rw [sqeq]
      ring
    exact Nat.cast_injective hz
  · have hz : (((sq (2 * m * n * (sq (u) - sq (v))) + sq (4 * m * n * u * v)
        + sq ((sq (m) - sq (n)) * (sq (u) + sq (v))) : ℕ) : ℤ))
        = ((sq ((sq (m) + sq (n)) * (sq (u) + sq (v))) : ℕ) : ℤ) := by
      rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      repeat rw [Int.natCast_mul]
      repeat rw [Int.natCast_add]
      repeat rw [coepow2]
      rw [coeSub1, coeSub2]
      ring
    exact Nat.cast_injective hz

def CoprimeOppositeParityQuartic (m n u v E F : ℕ) : Prop :=
  0 < n ∧ n < m ∧ 0 < v ∧ v < u ∧ 0 < E ∧ 0 < F ∧
  Nat.gcd m n = 1 ∧ Nat.gcd u v = 1 ∧
  (m + n) % 2 = 1 ∧ (u + v) % 2 = 1 ∧
  Q1Minus m n u v * Q1Plus m n u v = sq (E : ℤ) ∧
  Q2Minus m n u v * Q2Plus m n u v = sq (F : ℤ)

def UniformQuarticObstruction : Prop :=
  ¬ ∃ m n u v E F : ℕ, CoprimeOppositeParityQuartic m n u v E F

/-- The two square-product hypotheses unfold to Pythagorean equations with the
common hypotenuse `X = (m²+n²)(u²+v²)`: legs `2mn(u²−v²)` and `4mnuv`. -/
theorem quartic_pythagorean_identities (m n u v : ℤ) :
    sq ((sq m + sq n) * (sq u + sq v))
        - sq (2 * m * n * (sq u - sq v)) = Q1Minus m n u v * Q1Plus m n u v ∧
    sq ((sq m + sq n) * (sq u + sq v))
        - sq (4 * m * n * u * v) = Q2Minus m n u v * Q2Plus m n u v := by
  constructor
  · unfold Q1Minus Q1Plus
    repeat rw [sqeq]
    ring
  · unfold Q2Minus Q2Plus
    repeat rw [sqeq]
    ring

/-- A quartic solution is exactly two right triangles with common hypotenuse
`(m²+n²)(u²+v²)`, one on leg `2mn(u²−v²)` and one on leg `4mnuv`. -/
theorem coprimeQuartic_pythagorean {m n u v E F : ℕ}
    (h : CoprimeOppositeParityQuartic m n u v E F) :
    sq ((sq (m:ℤ) + sq (n:ℤ)) * (sq (u:ℤ) + sq (v:ℤ)))
        = sq (2 * (m:ℤ) * (n:ℤ) * (sq (u:ℤ) - sq (v:ℤ))) + sq (E:ℤ) ∧
    sq ((sq (m:ℤ) + sq (n:ℤ)) * (sq (u:ℤ) + sq (v:ℤ)))
        = sq (4 * (m:ℤ) * (n:ℤ) * (u:ℤ) * (v:ℤ)) + sq (F:ℤ) := by
  obtain ⟨i1, i2⟩ := quartic_pythagorean_identities (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2⟩ := h
  constructor
  · rw [← h1]; omega
  · rw [← h2]; omega

#print axioms quartic_pythagorean_identities
#print axioms coprimeQuartic_pythagorean

/-! ## Part IV-bis: Moat classification -/

private theorem  dvd_sq {p a : ℕ} (h : p ∣ a) : p ∣ sq a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * a, by rw [sqeq, hk]; ring⟩

private theorem  prime_dvd_sq {p a : ℕ} (hp : Nat.Prime p) (h : p ∣ sq a) : p ∣ a := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
  · exact h'
  · exact h'

private theorem  gcd_false_of_dvd {p m n : ℕ} (hp : Nat.Prime p)
    (h1 : p ∣ m) (h2 : p ∣ n) (h : Nat.gcd m n = 1) : False := by
  have hd := Nat.dvd_gcd h1 h2
  rw [h] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

private theorem  dvd_mul_of_left {p a b : ℕ} (h : p ∣ a) : p ∣ a * b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * b, by rw [hk]; ring⟩

private theorem  dvd_mul_of_right {p a b : ℕ} (h : p ∣ b) : p ∣ a * b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨a * k, by rw [hk]; ring⟩

private theorem  dvd_cancel_left {p m n : ℕ} (hp : Nat.Prime p)
    (h1 : p ∣ m) (h2 : p ∣ sq m + sq n) : p ∣ n := by
  obtain ⟨k1, hk1⟩ := h2
  obtain ⟨k2, hk2⟩ := dvd_sq h1
  have h4 : m * m + n * n = p * k1 := by
    have e1 : sq m + sq n = p * k1 := hk1
    rw [sqeq m, sqeq n] at e1
    exact e1
  have h5 : m * m = p * k2 := by
    have e2 : sq m = p * k2 := hk2
    rw [sqeq m] at e2
    exact e2
  have key : n * n = p * k1 - p * k2 := by omega
  have key2 : n * n = p * (k1 - k2) := by rw [Nat.mul_sub]; exact key
  exact prime_dvd_sq hp ⟨k1 - k2, key2⟩

private theorem  dvd_cancel_right {p m n : ℕ} (hp : Nat.Prime p)
    (h1 : p ∣ n) (h2 : p ∣ sq m + sq n) : p ∣ m := by
  have h3 : p ∣ sq n + sq m := by rw [Nat.add_comm]; exact h2
  exact dvd_cancel_left hp h1 h3

private theorem  dvd_of_odd_mul {p a b : ℕ} (hp : Nat.Prime p) (hpodd : p % 2 = 1)
    (h : p ∣ 2 * a * b) : p ∣ a * b := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h1' | hb
  · rcases (Nat.Prime.dvd_mul hp).1 h1' with h2' | ha
    · exfalso
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
      have h2le : 2 ≤ p := hp.two_le
      omega
    · exact dvd_mul_of_left ha
  · exact dvd_mul_of_right hb

private theorem  dvd_of_odd_mul2 {p a b : ℕ} (hp : Nat.Prime p) (hpodd : p % 2 = 1)
    (h : p ∣ 2 * (a * b)) : p ∣ a * b := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h2 | h'
  · exfalso
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have h2le : 2 ≤ p := hp.two_le
    omega
  · exact h'

/-- Moat classification, second leg: an odd prime dividing both the common
hypotenuse `X = (m²+n²)(u²+v²)` and the leg `4mnuv` must cross the (m,n)/(u,v)
moat. -/
theorem moat_leg2 {m n u v : ℕ} (hmn : Nat.gcd m n = 1) (huv : Nat.gcd u v = 1)
    {p : ℕ} (hp : Nat.Prime p) (hpodd : p % 2 = 1)
    (hX : p ∣ (sq m + sq n) * (sq u + sq v)) (hY : p ∣ 4 * m * n * u * v) :
    ((p ∣ m ∨ p ∣ n) ∧ p ∣ sq u + sq v) ∨
    ((p ∣ u ∨ p ∣ v) ∧ p ∣ sq m + sq n) := by
  have hY0 : p ∣ 2 * (2 * (m * n * (u * v))) := by
    obtain ⟨k, hk⟩ := hY
    exact ⟨k, by
      calc 2 * (2 * (m * n * (u * v))) = 4 * m * n * u * v := by ring
        _ = p * k := hk⟩
  have step1 : p ∣ 2 * (m * n * (u * v)) := dvd_of_odd_mul2 hp hpodd hY0
  have hY' : p ∣ m * n * (u * v) := dvd_of_odd_mul2 hp hpodd step1
  rcases (Nat.Prime.dvd_mul hp).1 hY' with hpair | hpair
  · rcases (Nat.Prime.dvd_mul hp).1 hpair with hm | hn
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact absurd (dvd_cancel_left hp hm hA) (fun hq => gcd_false_of_dvd hp hm hq hmn)
      · exact Or.inl ⟨Or.inl hm, hB⟩
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact absurd (dvd_cancel_right hp hn hA) (fun hq => gcd_false_of_dvd hp hq hn hmn)
      · exact Or.inl ⟨Or.inr hn, hB⟩
  · rcases (Nat.Prime.dvd_mul hp).1 hpair with hu | hv
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact Or.inr ⟨Or.inl hu, hA⟩
      · exact absurd (dvd_cancel_left hp hu hB) (fun hq => gcd_false_of_dvd hp hu hq huv)
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact Or.inr ⟨Or.inr hv, hA⟩
      · exact absurd (dvd_cancel_right hp hv hB) (fun hq => gcd_false_of_dvd hp hq hv huv)

/-- Moat classification, first leg: an odd prime dividing both the common
hypotenuse and the leg `2mn(u+v)(u−v)` must cross the moat. -/
theorem moat_leg1 {m n u v : ℕ} (hmn : Nat.gcd m n = 1) (huv : Nat.gcd u v = 1)
    (hvu : v < u)
    {p : ℕ} (hp : Nat.Prime p) (hpodd : p % 2 = 1)
    (hX : p ∣ (sq m + sq n) * (sq u + sq v))
    (hY : p ∣ 2 * m * n * (u + v) * (u - v)) :
    ((p ∣ m ∨ p ∣ n) ∧ p ∣ sq u + sq v) ∨
    ((p ∣ u + v ∨ p ∣ u - v) ∧ p ∣ sq m + sq n) := by
  have hY0 : p ∣ 2 * (m * n) * ((u + v) * (u - v)) := by
    obtain ⟨k, hk⟩ := hY
    exact ⟨k, by
      calc 2 * (m * n) * ((u + v) * (u - v)) = 2 * m * n * (u + v) * (u - v) := by ring
        _ = p * k := hk⟩
  have hY' : p ∣ (m * n) * ((u + v) * (u - v)) := dvd_of_odd_mul hp hpodd hY0
  rcases (Nat.Prime.dvd_mul hp).1 hY' with hpair | hpair
  · rcases (Nat.Prime.dvd_mul hp).1 hpair with hm | hn
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact absurd (dvd_cancel_left hp hm hA) (fun hq => gcd_false_of_dvd hp hm hq hmn)
      · exact Or.inl ⟨Or.inl hm, hB⟩
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact absurd (dvd_cancel_right hp hn hA) (fun hq => gcd_false_of_dvd hp hq hn hmn)
      · exact Or.inl ⟨Or.inr hn, hB⟩
  · rcases (Nat.Prime.dvd_mul hp).1 hpair with hsum | hsub
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact Or.inr ⟨Or.inl hsum, hA⟩
      · exfalso
        have key : p ∣ 2 * sq v := by
          have h2' : p ∣ 2 * v * (u + v) := by
            obtain ⟨k, hk⟩ := hsum
            exact ⟨2 * v * k, by rw [hk]; ring⟩
          have h3 : p ∣ (sq u + sq v) + 2 * v * (u + v) := Nat.dvd_add hB h2'
          have e : sq u + sq v + 2 * v * (u + v) = sq (u + v) + 2 * sq v := by
            show u * u + v * v + 2 * v * (u + v) = (u + v) * (u + v) + 2 * (v * v)
            ring
          rw [e] at h3
          have h5 : p ∣ (sq (u + v) + 2 * sq v) - sq (u + v) :=
            Nat.dvd_sub h3 (dvd_sq hsum)
          rw [Nat.add_sub_cancel_left] at h5
          exact h5
        rcases (Nat.Prime.dvd_mul hp).1 key with h2v | h2v
        · exfalso
          have h2le : 2 ≤ p := hp.two_le
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2v
          omega
        · have hpv : p ∣ v := prime_dvd_sq hp h2v
          have hpu : p ∣ u := by
            have hd : p ∣ (u + v) - v := Nat.dvd_sub hsum hpv
            rw [Nat.add_sub_cancel_right] at hd
            exact hd
          exact gcd_false_of_dvd hp hpu hpv huv
    · rcases (Nat.Prime.dvd_mul hp).1 hX with hA | hB
      · exact Or.inr ⟨Or.inr hsub, hA⟩
      · exfalso
        obtain ⟨w, hw⟩ : ∃ w, u = v + w := ⟨u - v, by omega⟩
        have hwdvd : p ∣ w := by
          have hsub' : p ∣ u - v := hsub
          rw [hw, Nat.add_sub_cancel_left] at hsub'
          exact hsub'
        have h2' : p ∣ 2 * v * w := by
          obtain ⟨k, hk⟩ := hwdvd
          exact ⟨2 * v * k, by rw [hk]; ring⟩
        have hB' : p ∣ sq u + sq v := hB
        have e : sq u + sq v = sq w + 2 * v * w + 2 * sq v := by
          rw [hw]
          show (v + w) * (v + w) + v * v = w * w + 2 * v * w + 2 * (v * v)
          ring
        rw [e] at hB'
        have hsum2 : p ∣ sq w + 2 * v * w := Nat.dvd_add (dvd_sq hwdvd) h2'
        have h5 : p ∣ (sq w + 2 * v * w + 2 * sq v) - (sq w + 2 * v * w) :=
          Nat.dvd_sub hB' hsum2
        rw [Nat.add_sub_cancel_left] at h5
        rcases (Nat.Prime.dvd_mul hp).1 h5 with h2v | h2v
        · exfalso
          have h2le : 2 ≤ p := hp.two_le
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2v
          omega
        · have hpv : p ∣ v := prime_dvd_sq hp h2v
          have hpu : p ∣ u := by
            have h6 : p ∣ v + w := Nat.dvd_add hpv hwdvd
            rw [← hw] at h6
            exact h6
          exact gcd_false_of_dvd hp hpu hpv huv

#print axioms moat_leg1
#print axioms moat_leg2

/-- Under the crossed-moat condition the second Pythagorean triple is
primitive: gcd (4mnuv) F = 1. -/
theorem primitive_leg2 {m n u v F : ℕ}
    (hmn : Nat.gcd m n = 1) (huv : Nat.gcd u v = 1)
    (hXodd : ((sq m + sq n) * (sq u + sq v)) % 2 = 1)
    (hcross1 : Nat.gcd (m * n) (sq u + sq v) = 1)
    (hcross2 : Nat.gcd (u * v) (sq m + sq n) = 1)
    (h2 : sq ((sq m + sq n) * (sq u + sq v)) = sq (4 * m * n * u * v) + sq F) :
    Nat.gcd (4 * m * n * u * v) F = 1 := by
  have hFodd : F % 2 = 1 := by
    by_contra hFe
    have hFe0 : F % 2 = 0 := by omega
    obtain ⟨r, hr⟩ : ∃ r, F = 2 * r := ⟨F / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, (sq m + sq n) * (sq u + sq v) = 2 * t + 1 :=
      ⟨((sq m + sq n) * (sq u + sq v)) / 2, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, 4 * m * n * u * v = 2 * s :=
      ⟨2 * m * n * u * v, by ring⟩
    have e1 : sq ((sq m + sq n) * (sq u + sq v)) = 4 * (t * t + t) + 1 := by
      rw [ht]
      show (2 * t + 1) * (2 * t + 1) = _
      ring
    have e2 : sq (4 * m * n * u * v) = 4 * (s * s) := by
      rw [hs]
      show (2 * s) * (2 * s) = _
      ring
    have e3 : sq F = 4 * (r * r) := by
      rw [hr]
      show (2 * r) * (2 * r) = _
      ring
    have hh := h2
    rw [e1, e2, e3] at hh
    omega
  by_contra hg
  have hprime : ∃ q, Nat.Prime q ∧ q ∣ Nat.gcd (4 * m * n * u * v) F :=
    ⟨Nat.minFac (Nat.gcd (4 * m * n * u * v) F), Nat.minFac_prime hg,
      Nat.minFac_dvd _⟩
  obtain ⟨q, hqp, hqd⟩ := hprime
  have hqodd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hqp with h2' | h2'
    · exfalso
      have hqF : q ∣ F := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
      rw [h2'] at hqF
      have : F % 2 = 0 := by omega
      omega
    · exact h2'
  have hqY : q ∣ 4 * m * n * u * v := Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have hqF : q ∣ F := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have hqX : q ∣ (sq m + sq n) * (sq u + sq v) := by
    apply prime_dvd_sq hqp
    rw [h2]
    exact Nat.dvd_add (dvd_sq hqY) (dvd_sq hqF)
  rcases moat_leg2 hmn huv hqp hqodd hqX hqY with ⟨hm | hn, hB⟩ | ⟨hu | hv, hA⟩
  · exfalso
    have hd : q ∣ Nat.gcd (m * n) (sq u + sq v) :=
      Nat.dvd_gcd (dvd_mul_of_left hm) hB
    rw [hcross1] at hd
    exact hqp.ne_one (Nat.dvd_one.mp hd)
  · exfalso
    have hd : q ∣ Nat.gcd (m * n) (sq u + sq v) :=
      Nat.dvd_gcd (dvd_mul_of_right hn) hB
    rw [hcross1] at hd
    exact hqp.ne_one (Nat.dvd_one.mp hd)
  · exfalso
    have hd : q ∣ Nat.gcd (u * v) (sq m + sq n) :=
      Nat.dvd_gcd (dvd_mul_of_left hu) hA
    rw [hcross2] at hd
    exact hqp.ne_one (Nat.dvd_one.mp hd)
  · exfalso
    have hd : q ∣ Nat.gcd (u * v) (sq m + sq n) :=
      Nat.dvd_gcd (dvd_mul_of_right hv) hA
    rw [hcross2] at hd
    exact hqp.ne_one (Nat.dvd_one.mp hd)
#print axioms primitive_leg2

/-! ## Part V: Parity of Products -/

private theorem sq_mod_two_z (k : ℤ) : sq (k) % 2 = k % 2 := by
  have d : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases d with d | d
  · rw [d]
    obtain ⟨t, rfl⟩ : ∃ t : ℤ, k = 2 * t := ⟨k / 2, by omega⟩
    have hk : sq (2 * t) = 2 * (2 * (t * t)) := by show (2 * t) * (2 * t) = _; ring
    omega
  · rw [d]
    obtain ⟨t, rfl⟩ : ∃ t : ℤ, k = 2 * t + 1 := ⟨(k - 1) / 2, by omega⟩
    have hk : sq (2 * t + 1) = 2 * (2 * (t * t + t)) + 1 := by show (2 * t + 1) * (2 * t + 1) = _; ring
    omega

private theorem sq_mod_four_odd_z {k : ℤ} (h : k % 2 = 1) : sq (k) % 4 = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, k = 2 * t + 1 := ⟨(k - 1) / 2, by omega⟩
  have hk : sq (2 * t + 1) = 4 * (t * t + t) + 1 := by show (2 * t + 1) * (2 * t + 1) = _; ring
  omega

private theorem zsq_even {w : ℤ} (h : w % 2 = 0) : sq (w) = 4 * (w / 2 * (w / 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, w = 2 * t := ⟨w / 2, by omega⟩
  have h2 : (2 * t) / 2 = t := by omega
  rw [h2]; show (2 * t) * (2 * t) = _; ring

private theorem odd_mul_odd_mod_two {X Y : ℕ} (hx : X % 2 = 1) (hy : Y % 2 = 1) :
    (X * Y) % 2 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, X = 2 * a + 1 := ⟨X / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, Y = 2 * b + 1 := ⟨Y / 2, by omega⟩
  have h : X * Y = 2 * (2 * a * b + a + b) + 1 := by rw [ha, hb]; ring
  omega

theorem diagonal_product_odd {m n u v : ℕ} (h1 : (m + n) % 2 = 1) (h2 : (u + v) % 2 = 1) :
    ((sq (m) + sq (n)) * (sq (u) + sq (v))) % 2 = 1 := by
  have l1 : sq (m) % 2 = m % 2 := sq_mod_two m
  have l2 : sq (n) % 2 = n % 2 := sq_mod_two n
  have l3 : sq (u) % 2 = u % 2 := sq_mod_two u
  have l4 : sq (v) % 2 = v % 2 := sq_mod_two v
  have o1 : (sq (m) + sq (n)) % 2 = 1 := by omega
  have o2 : (sq (u) + sq (v)) % 2 = 1 := by omega
  exact odd_mul_odd_mod_two o1 o2

/-! ## Part VI: Cuboid Parity Structure, carried by the Prima Logica tables -/

/-- A primitive perfect cuboid would have an odd space diagonal, and exactly one of its
three edges would be odd. The parity content is decided by the Prima Logica residue
tables over the 8 parity states of the edges. -/
private theorem even_of_sq_mod_four_zero {x : ℕ} (h : sq (x) % 4 = 0) : x % 2 = 0 := by
  have d : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases d with d | d
  · exact d
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    have hk : sq (2 * t + 1) = 4 * (t * t + t) + 1 := by show (2 * t + 1) * (2 * t + 1) = _; ring
    omega

theorem perfectCuboid_primitive_diagonal_odd {a b c d e f g : ℕ}
    (hpc : IsPerfectCuboid a b c d e f g) (hprim : IsPrimitive a b c) :
    (¬(2 ∣ g)) ∧
      ((a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0) ∨
       (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0) ∨
       (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1)) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hSum⟩ := hpc
  have hnot : ¬(2 ∣ g) := by
    intro hgd
    obtain ⟨t, ht⟩ := hgd
    have hg4 : sq (g) % 4 = 0 := by
      have hgg : sq (g) = 4 * (t * t) := by rw [ht]; show (2 * t) * (2 * t) = _; ring
      omega
    have h4 : (sq (a) + (sq (b) + sq (c))) % 4 = 0 := by rw [← Nat.add_assoc, hSum, hg4]
    obtain ⟨ha, hb, hcc⟩ := three_sq_residue_zero h4
    have h2a : 2 ∣ a := ⟨a / 2, by omega⟩
    have h2b : 2 ∣ b := ⟨b / 2, by omega⟩
    have h2c : 2 ∣ c := ⟨c / 2, by omega⟩
    have h2g : 2 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h2a (Nat.dvd_gcd h2b h2c)
    have hprim1 : Nat.gcd a (Nat.gcd b c) = 1 := hprim
    rw [hprim1] at h2g
    obtain ⟨k, hk⟩ := h2g
    omega
  refine ⟨hnot, ?_⟩
  have hg : g % 2 = 1 := by
    have d : g % 2 = 0 ∨ g % 2 = 1 := by omega
    rcases d with d | d
    · exact absurd (⟨g / 2, by omega⟩ : 2 ∣ g) hnot
    · exact d
  have hg4 : sq (g) % 4 = 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, g = 2 * t + 1 := ⟨g / 2, by omega⟩
    have hk : sq (2 * t + 1) = 4 * (t * t + t) + 1 := by show (2 * t + 1) * (2 * t + 1) = _; ring
    omega
  have h4 : (sq (a) + (sq (b) + sq (c))) % 4 = 1 := by rw [← Nat.add_assoc, hSum, hg4]
  exact three_sq_residue_one h4

/-- Every core split induces a primitive perfect cuboid, whose space diagonal is then odd. -/
theorem coreSplit_primitive_perfectCuboid {m n u v d1 d2 y1m y1p y2m y2p : ℕ}
    (hc : CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p) :
    ∃ A' B' C' D' E' F' G' : ℕ,
      IsPerfectCuboid A' B' C' D' E' F' G' ∧ IsPrimitive A' B' C' ∧ ¬(2 ∣ G') := by
  obtain ⟨A', B', C', D', E', F', G', hpc', hprim'⟩ :=
    primitive_reduction (coreSplit_induces_perfectCuboid hc)
  exact ⟨A', B', C', D', E', F', G', hpc', hprim',
    (perfectCuboid_primitive_diagonal_odd hpc' hprim').1⟩

/-- Parity trace of a core split: the sum and difference identities for the `Q1` pair,
the oddness of `d1`, `y1m`, `y1p`, the coprime-parity consequences for `m, n, u, v`,
and the resulting `8 ∣ sq (y1p) - sq (y1m)`. -/
theorem coreSplit_parity_trace {m n u v d1 d2 y1m y1p y2m y2p : ℕ}
    (hc : CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p) :
    (d1 : ℤ) * sq (y1p : ℤ) + (d1 : ℤ) * sq (y1m : ℤ)
        = 2 * (sq (m : ℤ) + sq (n : ℤ)) * (sq (u : ℤ) + sq (v : ℤ)) ∧
      (d1 : ℤ) * sq (y1p : ℤ) - (d1 : ℤ) * sq (y1m : ℤ)
        = 4 * (m : ℤ) * (n : ℤ) * (sq (u : ℤ) - sq (v : ℤ)) ∧
      y1m % 2 = 1 ∧ y1p % 2 = 1 ∧ 8 ∣ sq (y1p) - sq (y1m) ∧
      (sq (m) + sq (n)) % 2 = 1 ∧ (sq (u) + sq (v)) % 2 = 1 ∧ d1 % 2 = 1 := by
  rcases hc with ⟨hn, hnm, hv, hvu, hy1m, hy1p, hy2m, hy2p, _, _, hmn_par, huv_par,
    hd1, _, hd1_4, _, _, _, h1m, h1p, _, _⟩
  -- Nat parity of the squares of the bases
  have lm : sq (m) % 2 = m % 2 := sq_mod_two m
  have ln : sq (n) % 2 = n % 2 := sq_mod_two n
  have lu : sq (u) % 2 = u % 2 := sq_mod_two u
  have lv : sq (v) % 2 = v % 2 := sq_mod_two v
  have hmn_odd_sum : (sq (m) + sq (n)) % 2 = 1 := by omega
  have huv_odd_sum : (sq (u) + sq (v)) % 2 = 1 := by omega
  have hd1_odd : d1 % 2 = 1 := by omega
  -- ℤ parity setup
  have hmnz : ((m:ℤ) + (n:ℤ)) % 2 = 1 := by omega
  have hmnz_sub : ((m:ℤ) - (n:ℤ)) % 2 = 1 := by omega
  have huvz : ((u:ℤ) + (v:ℤ)) % 2 = 1 := by omega
  have lzu : sq ((u:ℤ)) % 2 = ((u:ℤ)) % 2 := sq_mod_two_z (u:ℤ)
  have lzv : sq ((v:ℤ)) % 2 = ((v:ℤ)) % 2 := sq_mod_two_z (v:ℤ)
  have e_mp : sq ((m:ℤ) + (n:ℤ)) % 4 = 1 := sq_mod_four_odd_z hmnz
  have e_ms : sq ((m:ℤ) - (n:ℤ)) % 4 = 1 := sq_mod_four_odd_z hmnz_sub
  obtain ⟨A, hA⟩ : ∃ A : ℤ, sq ((m:ℤ) - (n:ℤ)) = 4 * A + 1 := by
    refine ⟨(sq ((m:ℤ) - (n:ℤ)) - 1) / 4, ?_⟩
    omega
  obtain ⟨Bh, hB⟩ : ∃ B : ℤ, sq ((m:ℤ) + (n:ℤ)) = 4 * B + 1 := by
    refine ⟨(sq ((m:ℤ) + (n:ℤ)) - 1) / 4, ?_⟩
    omega
  have hQm : Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
      = 4 * (A * sq (u:ℤ)) + sq (u:ℤ) + (4 * (Bh * sq (v:ℤ)) + sq (v:ℤ)) := by
    unfold Q1Minus; rw [hA, hB]; ring
  have hQp : Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
      = 4 * (Bh * sq (u:ℤ)) + sq (u:ℤ) + (4 * (A * sq (v:ℤ)) + sq (v:ℤ)) := by
    unfold Q1Plus; rw [hA, hB]; ring
  have hQmodM : Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) % 2 = 1 := by
    have h1 : Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) % 2
        = (sq (u:ℤ) + sq (v:ℤ)) % 2 := by rw [hQm]; omega
    rw [h1]
    have h2 : (sq (u:ℤ) + sq (v:ℤ)) % 2 = ((u:ℤ) + (v:ℤ)) % 2 := by omega
    rw [h2]; exact huvz
  have hQmodP : Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) % 2 = 1 := by
    have h1 : Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) % 2
        = (sq (u:ℤ) + sq (v:ℤ)) % 2 := by rw [hQp]; omega
    rw [h1]
    have h2 : (sq (u:ℤ) + sq (v:ℤ)) % 2 = ((u:ℤ) + (v:ℤ)) % 2 := by omega
    rw [h2]; exact huvz
  -- oddness of y1m and y1p
  have hy1m_odd : y1m % 2 = 1 := by
    have d : y1m % 2 = 0 ∨ y1m % 2 = 1 := by omega
    rcases d with d | d
    · exfalso
      have hyz : ((y1m:ℤ)) % 2 = 0 := by omega
      have hsq : sq ((y1m:ℤ)) = 4 * (((y1m:ℤ)) / 2 * (((y1m:ℤ)) / 2)) := zsq_even hyz
      have h4 : Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
          = 4 * ((d1:ℤ) * (((y1m:ℤ)) / 2 * (((y1m:ℤ)) / 2))) := by rw [h1m, hsq]; ring
      omega
    · exact d
  have hy1p_odd : y1p % 2 = 1 := by
    have d : y1p % 2 = 0 ∨ y1p % 2 = 1 := by omega
    rcases d with d | d
    · exfalso
      have hyz : ((y1p:ℤ)) % 2 = 0 := by omega
      have hsq : sq ((y1p:ℤ)) = 4 * (((y1p:ℤ)) / 2 * (((y1p:ℤ)) / 2)) := zsq_even hyz
      have h4 : Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
          = 4 * ((d1:ℤ) * (((y1p:ℤ)) / 2 * (((y1p:ℤ)) / 2))) := by rw [h1p, hsq]; ring
      omega
    · exact d
  -- 8 ∣ sq (y1p) - sq (y1m) in ℕ
  have eP := sq_mod_eight_odd hy1p_odd
  have eM := sq_mod_eight_odd hy1m_odd
  obtain ⟨P, hP⟩ : ∃ P : ℕ, sq (y1p) = 8 * P + 1 := ⟨(sq (y1p) - 1) / 8, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, sq (y1m) = 8 * M + 1 := ⟨(sq (y1m) - 1) / 8, by omega⟩
  have h8 : 8 ∣ sq (y1p) - sq (y1m) := ⟨P - M, by omega⟩
  -- the sum and difference identities
  have hQsum : Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) + Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
      = 2 * (sq (m:ℤ) + sq (n:ℤ)) * (sq (u:ℤ) + sq (v:ℤ)) := by
    unfold Q1Minus Q1Plus; repeat rw [sqeq]; ring
  have hQdiff : Q1Plus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ) - Q1Minus (m:ℤ) (n:ℤ) (u:ℤ) (v:ℤ)
      = 4 * (m:ℤ) * (n:ℤ) * (sq (u:ℤ) - sq (v:ℤ)) := by
    unfold Q1Minus Q1Plus; repeat rw [sqeq]; ring
  refine ⟨?_, ?_, hy1m_odd, hy1p_odd, h8, hmn_odd_sum, huv_odd_sum, hd1_odd⟩
  · rw [← h1p, ← h1m]; exact hQsum
  · rw [← h1p, ← h1m]; exact hQdiff

/-- A core split yields a solution of the coprime opposite-parity quartic system. -/
theorem coreSplit_gives_coprimeOppositeParity {m n u v d1 d2 y1m y1p y2m y2p : ℕ}
    (hc : CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p) :
    CoprimeOppositeParityQuartic m n u v (d1 * y1m * y1p) (d2 * y2m * y2p) := by
  rcases hc with ⟨hn, hnm, hv, hvu, hy1m, hy1p, hy2m, hy2p, hmn_cop, huv_cop, hmn_par,
    huv_par, hd1, hd2, _, _, _, _, h1m, h1p, h2m, h2p⟩
  refine ⟨hn, hnm, hv, hvu, ?_, ?_, hmn_cop, huv_cop, hmn_par, huv_par, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos hd1.1 hy1m) hy1p
  · exact Nat.mul_pos (Nat.mul_pos hd2.1 hy2m) hy2p
  · rw [h1m, h1p, Int.natCast_mul, Int.natCast_mul]
    repeat rw [sqeq]
    ring
  · rw [h2m, h2p, Int.natCast_mul, Int.natCast_mul]
    repeat rw [sqeq]
    ring

/-- The uniform quartic obstruction implies the nonexistence of core splits. -/
theorem noCoreSplit_of_uniformObstruction (h : UniformQuarticObstruction) : NoCoreSplit := by
  rintro ⟨m, n, u, v, d1, d2, y1m, y1p, y2m, y2p, hc⟩
  exact h ⟨m, n, u, v, d1 * y1m * y1p, d2 * y2m * y2p,
    coreSplit_gives_coprimeOppositeParity hc⟩

/-- The absence of a primitive perfect cuboid implies the nonexistence of core splits. -/
theorem noCoreSplit_of_no_primitive_perfectCuboid
    (h : ¬ ∃ A' B' C' D' E' F' G' : ℕ,
      IsPerfectCuboid A' B' C' D' E' F' G' ∧ IsPrimitive A' B' C') :
    NoCoreSplit := by
  rintro ⟨m, n, u, v, d1, d2, y1m, y1p, y2m, y2p, hc⟩
  obtain ⟨A', B', C', D', E', F', G', hpc', hprim', -⟩ :=
    coreSplit_primitive_perfectCuboid hc
  exact h ⟨A', B', C', D', E', F', G', hpc', hprim'⟩

#print axioms Sixteen3.mu2_delta2_id
#print axioms Sixteen3.arev_involutive
#print axioms Sixteen3.delta_mu_not_id
#print axioms Sixteen3.orders_independent
#print axioms Sixteen3.gap_escapes_join_i
#print axioms Sixteen3.glut_escapes_meet_i
#print axioms Sixteen3.paraconsistent
#print axioms Sixteen3.le_i_self
#print axioms join_i_executable
#print axioms execOr_det
#print axioms execJoin_sound
#print axioms reveal_monotone
#print axioms reveal_converges
#print axioms sq_residue
#print axioms residueTable_zero
#print axioms residueTable_one
#print axioms three_sq_residue_zero
#print axioms three_sq_residue_one
#print axioms eulerBrick_44_117_240
#print axioms saunderson_identity
#print axioms primitive_reduction
#print axioms dvd_mul_of_bezout
#print axioms combine_div_12640320
#print axioms coreSplit_induces_perfectCuboid
#print axioms perfectCuboid_primitive_diagonal_odd
#print axioms coreSplit_primitive_perfectCuboid
#print axioms coreSplit_parity_trace

/-! ## The Fermat engine: no right triangle has square area.

Transplanted from the session engine; every theorem below is kernel-discharged,
`#print axioms` census at the end of the file. -/
namespace FermatEngine

theorem dvd_mul_of_dvd_left' {a k m : ℕ} (h : a ∣ k) : a ∣ k * m := by
  obtain ⟨c, hc⟩ := (dvd_def).mp h
  exact ⟨c * m, by rw [hc]; ring⟩

theorem sq_dvd_sq {k e : ℕ} (h : k * k ∣ e * e) : k ∣ e :=
  (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (by simpa [pow_two] using h)

theorem sq_split (x : ℕ) : ∀ y z, Nat.gcd x y = 1 → x * y = z * z →
    ∃ u v, x = u * u ∧ y = v * v := by
  let P : ℕ → Prop := fun x => ∀ y z, Nat.gcd x y = 1 → x * y = z * z →
    ∃ u v, x = u * u ∧ y = v * v
  show P x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y z hxy hsq
  rcases Nat.eq_zero_or_pos x with hx0 | hxpos
  · subst hx0
    rw [Nat.gcd_zero_left] at hxy
    subst hxy
    have hz : z = 0 := by
      have h0 : z * z = 0 := by omega
      exact (Nat.mul_eq_zero.mp h0).elim id id
    subst hz
    exact ⟨0, 1, rfl, rfl⟩
  · rcases Nat.lt_or_ge x 2 with hx1 | hx2
    · have hx : x = 1 := by omega
      subst hx
      exact ⟨1, z, rfl, by omega⟩
    · have hne1 : x ≠ 1 := by omega
      have hqp : Nat.Prime (Nat.minFac x) := Nat.minFac_prime hne1
      have hq2 : 2 ≤ Nat.minFac x := hqp.two_le
      have hmdvd : Nat.minFac x ∣ x := Nat.minFac_dvd x
      obtain ⟨x₁, hq⟩ := (dvd_def).mp hmdvd
      have hd1 : Nat.minFac x ∣ x * y := dvd_mul_of_dvd_left' hmdvd
      have hqzz : Nat.minFac x ∣ z * z := by rw [← hsq]; exact hd1
      obtain ⟨z₁, hz₁⟩ := (dvd_def).mp ((Nat.Prime.dvd_mul hqp).mp hqzz |>.elim id id)
      have hq0 : Nat.minFac x ≠ 0 := Nat.Prime.ne_zero hqp
      have key1 : x₁ * y = Nat.minFac x * (z₁ * z₁) :=
        mul_left_cancel₀ hq0 (by
          calc Nat.minFac x * (x₁ * y) = (Nat.minFac x * x₁) * y := (mul_assoc _ _ _).symm
          _ = (Nat.minFac x * z₁) * (Nat.minFac x * z₁) := by rw [← hz₁, ← hsq, ← hq]
          _ = Nat.minFac x * (Nat.minFac x * (z₁ * z₁)) := by ring)
      have hqy : Nat.gcd (Nat.minFac x) y = 1 := by
        have hqy1 : Nat.gcd (Nat.minFac x) y ∣ Nat.minFac x := Nat.gcd_dvd_left _ _
        have hqy2 : Nat.gcd (Nat.minFac x) y ∣ x := hqy1.trans hmdvd
        have hqy3 : Nat.gcd (Nat.minFac x) y ∣ Nat.gcd x y :=
          Nat.dvd_gcd hqy2 (Nat.gcd_dvd_right _ _)
        rw [hxy] at hqy3
        exact Nat.dvd_one.mp hqy3
      have hqx₁ : Nat.minFac x ∣ x₁ := by
        rcases (Nat.Prime.dvd_mul hqp).mp (⟨z₁ * z₁, key1⟩ : Nat.minFac x ∣ x₁ * y) with h | h
        · exact h
        · exfalso
          have h2' : Nat.minFac x ∣ Nat.gcd (Nat.minFac x) y :=
            Nat.dvd_gcd (Nat.dvd_refl (Nat.minFac x)) h
          rw [hqy] at h2'
          have h3' := Nat.dvd_one.mp h2'
          omega
      obtain ⟨x₂, hx₂⟩ := (dvd_def).mp hqx₁
      have key2 : x₂ * y = z₁ * z₁ :=
        mul_left_cancel₀ hq0 (by
          calc Nat.minFac x * (x₂ * y) = (Nat.minFac x * x₂) * y := (mul_assoc _ _ _).symm
          _ = x₁ * y := by rw [← hx₂]
          _ = Nat.minFac x * (z₁ * z₁) := key1)
      have hgx₂ : Nat.gcd x₂ y = 1 := by
        have hx₂d : x₂ ∣ x := ⟨Nat.minFac x * Nat.minFac x, by
          calc x = Nat.minFac x * x₁ := hq
          _ = Nat.minFac x * (Nat.minFac x * x₂) := by rw [hx₂]
          _ = x₂ * (Nat.minFac x * Nat.minFac x) := by ring⟩
        have hd4 : Nat.gcd x₂ y ∣ Nat.gcd x y :=
          Nat.dvd_gcd ((Nat.gcd_dvd_left x₂ y).trans hx₂d) (Nat.gcd_dvd_right x₂ y)
        rw [hxy] at hd4
        exact Nat.dvd_one.mp hd4
      have hx₂pos : 0 < x₂ := by
        rcases Nat.eq_zero_or_pos x₂ with h0 | hpos
        · exfalso
          rw [hx₂, h0, Nat.mul_zero, Nat.mul_zero] at hq
          omega
        · exact hpos
      have hqq : 4 ≤ Nat.minFac x * Nat.minFac x :=
        calc 4 = 2 * 2 := rfl
        _ ≤ 2 * Nat.minFac x := Nat.mul_le_mul_left _ hq2
        _ ≤ Nat.minFac x * Nat.minFac x := Nat.mul_le_mul_right (Nat.minFac x) hq2
      have hxlt : x₂ < x := by
        have hprod : 4 * x₂ ≤ Nat.minFac x * Nat.minFac x * x₂ :=
          Nat.mul_le_mul_right x₂ hqq
        have hxeq : x = Nat.minFac x * Nat.minFac x * x₂ := by
          calc x = Nat.minFac x * x₁ := hq
          _ = Nat.minFac x * (Nat.minFac x * x₂) := by rw [hx₂]
          _ = Nat.minFac x * Nat.minFac x * x₂ := by ring
        omega
      obtain ⟨u₀, v, hu₀, hv⟩ := ih x₂ hxlt y _ hgx₂ key2
      refine ⟨Nat.minFac x * u₀, v, ?_, hv⟩
      calc x = Nat.minFac x * x₁ := hq
      _ = Nat.minFac x * u₀ * (Nat.minFac x * u₀) := by rw [hx₂, hu₀]; ring

theorem two_sq_split {a b s : ℕ} (hcop : Nat.gcd a b = 1) (h : a * b = 2 * s * s) :
    (∃ α β, a = 2 * α * α ∧ b = β * β) ∨ (∃ α β, a = β * β ∧ b = 2 * α * α) := by
  have h2ab : 2 ∣ a * b := ⟨s * s, h.trans (by ring)⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2ab with h2a | h2b
  · left
    obtain ⟨a₀, ha₀⟩ := (dvd_def).mp h2a
    have hkey : a₀ * b = s * s :=
      mul_left_cancel₀ (by decide : (2:ℕ) ≠ 0) (by
        calc 2 * (a₀ * b) = (2 * a₀) * b := by ring
        _ = a * b := by rw [ha₀]
        _ = 2 * (s * s) := h.trans (by ring))
    have hgc : Nat.gcd a₀ b = 1 := by
      have hd3 : Nat.gcd a₀ b ∣ a := (Nat.gcd_dvd_left a₀ b).trans (⟨2, by rw [ha₀]; ring⟩)
      have hd4 : Nat.gcd a₀ b ∣ Nat.gcd a b := Nat.dvd_gcd hd3 (Nat.gcd_dvd_right a₀ b)
      rw [hcop] at hd4
      exact Nat.dvd_one.mp hd4
    obtain ⟨α, β, hα, hβ⟩ := sq_split a₀ b s hgc hkey
    exact ⟨α, β, by rw [ha₀, hα]; ring, hβ⟩
  · right
    obtain ⟨b₀, hb₀⟩ := (dvd_def).mp h2b
    have hkey : a * b₀ = s * s :=
      mul_left_cancel₀ (by decide : (2:ℕ) ≠ 0) (by
        calc 2 * (a * b₀) = a * (2 * b₀) := by ring
        _ = a * b := by rw [hb₀]
        _ = 2 * (s * s) := h.trans (by ring))
    have hgc : Nat.gcd a b₀ = 1 := by
      have hd3 : Nat.gcd a b₀ ∣ b := (Nat.gcd_dvd_right a b₀).trans (⟨2, by rw [hb₀]; ring⟩)
      have hd4 : Nat.gcd a b₀ ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.gcd_dvd_left a b₀) hd3
      rw [hcop] at hd4
      exact Nat.dvd_one.mp hd4
    obtain ⟨α, β, hα, hβ⟩ := sq_split a b₀ s hgc hkey
    exact ⟨β, α, hα, by rw [hb₀, hβ]; ring⟩

theorem coprime_mul_right {a b c : ℕ} (h1 : Nat.gcd a b = 1) (h2 : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := Nat.Coprime.mul_right h1 h2

theorem three_split {M N T f : ℕ} (hMN : Nat.gcd M N = 1) (hMT : Nat.gcd M T = 1)
    (hNT : Nat.gcd N T = 1) (h : M * (N * T) = f * f) :
    ∃ p q t, M = p * p ∧ N = q * q ∧ T = t * t := by
  obtain ⟨p, w, hM, hw⟩ := sq_split M (N * T) f (coprime_mul_right hMN hMT) h
  obtain ⟨q, t, hN, hT⟩ := sq_split N T w hNT hw
  exact ⟨p, q, t, hM, hN, hT⟩

theorem coprime_sq_sub_left {M N : ℕ} (hMN : Nat.gcd M N = 1) (hge : N ≤ M)
    (hM : 0 < M) : Nat.gcd M (M * M - N * N) = 1 := by
  by_contra hne
  have hge2 : N * N ≤ M * M :=
    (Nat.mul_le_mul hge (Nat.le_refl N)).trans (Nat.mul_le_mul (Nat.le_refl M) hge)
  have hgx : Nat.gcd M (M * M - N * N) ∣ M := Nat.gcd_dvd_left _ _
  have hg0 : Nat.gcd M (M * M - N * N) ≠ 0 := by
    intro h
    rw [h] at hgx
    exact absurd (Nat.eq_zero_of_zero_dvd hgx) (by omega)
  have hd1 : 1 < Nat.gcd M (M * M - N * N) := by omega
  have hdvdMM : Nat.gcd M (M * M - N * N) ∣ M * M := dvd_mul_of_dvd_left' hgx
  have hT : (M * M - N * N) + N * N = M * M :=
    (add_comm (N * N) (M * M - N * N)).symm.trans (Nat.add_sub_cancel' hge2)
  have h2 : Nat.gcd M (M * M - N * N) ∣ M * M - (M * M - N * N) :=
    Nat.dvd_sub hdvdMM (Nat.gcd_dvd_right _ _)
  have h3 : M * M - (M * M - N * N) = N * N := by omega
  have hNN : Nat.gcd M (M * M - N * N) ∣ N * N := by
    have h4 := h2
    rw [h3] at h4
    exact h4
  have hminfac : Nat.minFac (Nat.gcd M (M * M - N * N)) ∣ Nat.gcd M (M * M - N * N) :=
    Nat.minFac_dvd _
  have hqp : Nat.Prime (Nat.minFac (Nat.gcd M (M * M - N * N))) :=
    Nat.minFac_prime (by omega)
  have hqM : Nat.minFac (Nat.gcd M (M * M - N * N)) ∣ M := hminfac.trans hgx
  have hqN : Nat.minFac (Nat.gcd M (M * M - N * N)) ∣ N :=
    ((Nat.Prime.dvd_mul hqp).mp (hminfac.trans hNN)).elim id id
  have hdvdMN : Nat.minFac (Nat.gcd M (M * M - N * N)) ∣ Nat.gcd M N := Nat.dvd_gcd hqM hqN
  rw [hMN] at hdvdMN
  have h5 := Nat.dvd_one.mp hdvdMN
  have h2' : 2 ≤ Nat.minFac (Nat.gcd M (M * M - N * N)) := hqp.two_le
  omega

theorem coprime_sq_sub_right {M N : ℕ} (hMN : Nat.gcd M N = 1) (hge : N ≤ M)
    (hN : 0 < N) : Nat.gcd N (M * M - N * N) = 1 := by
  by_contra hne
  have hge2 : N * N ≤ M * M :=
    (Nat.mul_le_mul hge (Nat.le_refl N)).trans (Nat.mul_le_mul (Nat.le_refl M) hge)
  have hgx : Nat.gcd N (M * M - N * N) ∣ N := Nat.gcd_dvd_left _ _
  have hg0 : Nat.gcd N (M * M - N * N) ≠ 0 := by
    intro h
    rw [h] at hgx
    exact absurd (Nat.eq_zero_of_zero_dvd hgx) (by omega)
  have hd1 : 1 < Nat.gcd N (M * M - N * N) := by omega
  have hdvdT : Nat.gcd N (M * M - N * N) ∣ M * M - N * N := Nat.gcd_dvd_right _ _
  have hT : (M * M - N * N) + N * N = M * M :=
    (add_comm (N * N) (M * M - N * N)).symm.trans (Nat.add_sub_cancel' hge2)
  have hMM : Nat.gcd N (M * M - N * N) ∣ M * M := by
    have hsum : Nat.gcd N (M * M - N * N) ∣ (M * M - N * N) + N * N :=
      Nat.dvd_add hdvdT (dvd_mul_of_dvd_left' hgx)
    rw [hT] at hsum
    exact hsum
  have h2 : Nat.gcd N (M * M - N * N) ∣ M * M - (M * M - N * N) :=
    Nat.dvd_sub hMM hdvdT
  have h3 : M * M - (M * M - N * N) = N * N := by omega
  have hNN : Nat.gcd N (M * M - N * N) ∣ N * N := by
    have h4 := h2
    rw [h3] at h4
    exact h4
  have hminfac : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ Nat.gcd N (M * M - N * N) :=
    Nat.minFac_dvd _
  have hqp : Nat.Prime (Nat.minFac (Nat.gcd N (M * M - N * N))) :=
    Nat.minFac_prime (by omega)
  have hqN : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ N := hminfac.trans hgx
  have hqT : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ M * M - N * N :=
    hminfac.trans hdvdT
  have hqMM : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ M * M := by
    have hsum : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ (M * M - N * N) + N * N :=
      Nat.dvd_add hqT (dvd_mul_of_dvd_left' hqN)
    rw [hT] at hsum
    exact hsum
  have hqM : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ M :=
    ((Nat.Prime.dvd_mul hqp).mp hqMM).elim id id
  have hdvdMN : Nat.minFac (Nat.gcd N (M * M - N * N)) ∣ Nat.gcd M N := Nat.dvd_gcd hqM hqN
  rw [hMN] at hdvdMN
  have h5 := Nat.dvd_one.mp hdvdMN
  have h2' : 2 ≤ Nat.minFac (Nat.gcd N (M * M - N * N)) := hqp.two_le
  omega

theorem abs_sq' (m : ℤ) : m * m = (m.natAbs : ℤ) * (m.natAbs : ℤ) := by
  have h1 : m * m = |m| * |m| := by
    by_cases h : 0 ≤ m
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by omega : m < 0)]; ring
  rw [h1, Int.abs_eq_natAbs]


theorem pos_even_abs (w : ℕ) (hw : 0 < w) (k' m' n' : ℤ) (h : (w:ℤ) = 2 * k' * m' * n') :
    (w:ℤ) = 2 * (k'.natAbs:ℤ) * (m'.natAbs:ℤ) * (n'.natAbs:ℤ) := by
  have hw2 : (w:ℤ) = |(w:ℤ)| := (abs_of_nonneg (by omega : (0:ℤ) ≤ (w:ℤ))).symm
  rw [hw2, h, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℤ) < 2),
    Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]

theorem pos_diff_abs (w : ℕ) (hw : 0 < w) (k' m' n' : ℤ)
    (h : (w:ℤ) = k' * (m' * m' - n' * n')) :
    (w:ℤ) = (k'.natAbs:ℤ) * ((m'.natAbs:ℤ) * (m'.natAbs:ℤ) - (n'.natAbs:ℤ) * (n'.natAbs:ℤ)) ∨
    (w:ℤ) = (k'.natAbs:ℤ) * ((n'.natAbs:ℤ) * (n'.natAbs:ℤ) - (m'.natAbs:ℤ) * (m'.natAbs:ℤ)) := by
  have hw2 : (w:ℤ) = |(w:ℤ)| := (abs_of_nonneg (by omega : (0:ℤ) ≤ (w:ℤ))).symm
  have hAbsEq : |(w:ℤ)| = |k' * (m' * m' - n' * n')| := by rw [h]
  have habsmul : |k' * (m' * m' - n' * n')| = |k'| * |m' * m' - n' * n'| := abs_mul _ _
  have habseq : (m' * m') = ((m'.natAbs:ℤ) * (m'.natAbs:ℤ)) := abs_sq' m'
  have hbseq : (n' * n') = ((n'.natAbs:ℤ) * (n'.natAbs:ℤ)) := abs_sq' n'
  have hkabs : |k'| = ((k'.natAbs : ℤ)) := Int.abs_eq_natAbs k'
  have hsubeq : |m' * m' - n' * n'|
      = |(m'.natAbs:ℤ) * (m'.natAbs:ℤ) - (n'.natAbs:ℤ) * (n'.natAbs:ℤ)| := by
    rw [habseq, hbseq]
  rw [hw2, hAbsEq, habsmul, hkabs, hsubeq]
  rcases Int.le_total ((m'.natAbs:ℤ) * (m'.natAbs:ℤ)) ((n'.natAbs:ℤ) * (n'.natAbs:ℤ)) with hle | hle
  · right
    have hdiff : (m'.natAbs:ℤ) * (m'.natAbs:ℤ) - (n'.natAbs:ℤ) * (n'.natAbs:ℤ) ≤ 0 := by linarith
    rw [abs_of_nonpos hdiff]
    ring
  · left
    have hdiff : (0:ℤ) ≤ (m'.natAbs:ℤ) * (m'.natAbs:ℤ) - (n'.natAbs:ℤ) * (n'.natAbs:ℤ) := by linarith
    rw [abs_of_nonneg hdiff]


theorem param_step (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hsum : (a:ℤ) ^ 2 + (b:ℤ) ^ 2 = (c:ℤ) ^ 2)
    (k m n : ℤ) (hg : m.gcd n = 1)
    (hdiff : (a:ℤ) = k * (m ^ 2 - n ^ 2))
    (hevenf : (b:ℤ) = k * (2 * m * n)) :
    ∃ K M N : ℕ, 0 < K ∧ N < M ∧
      (a:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2) ∧
      (b:ℤ) = 2 * (K:ℤ) * (M:ℤ) * (N:ℤ) ∧
      (c:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2) ∧
      (M:ℤ).gcd (N:ℤ) = 1 := by
  have hbInt : (b:ℤ) = 2 * k * m * n := by rw [hevenf]; ring
  have hdiff' : (a:ℤ) = k * ((m:ℤ) * (m:ℤ) - (n:ℤ) * (n:ℤ)) := by
    rw [hdiff, pow_two, pow_two]
  have hdiff'' : (a:ℤ) = k * ((m.natAbs:ℤ) * (m.natAbs:ℤ) - (n.natAbs:ℤ) * (n.natAbs:ℤ)) := by
    rw [hdiff', abs_sq' m, abs_sq' n]
  have hbK : (b:ℤ) = 2 * (k.natAbs:ℤ) * (m.natAbs:ℤ) * (n.natAbs:ℤ) :=
    pos_even_abs b hb k m n hbInt
  have finish : ∀ M N : ℕ,
      (a:ℤ) = (k.natAbs:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2) →
      (b:ℤ) = 2 * (k.natAbs:ℤ) * (M:ℤ) * (N:ℤ) →
      (M:ℤ).gcd (N:ℤ) = 1 →
      ∃ K M N : ℕ, 0 < K ∧ N < M ∧
        (a:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2) ∧
        (b:ℤ) = 2 * (K:ℤ) * (M:ℤ) * (N:ℤ) ∧
        (c:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2) ∧
        (M:ℤ).gcd (N:ℤ) = 1 := by
    intro M N hA hbI hgc
    rcases Nat.eq_zero_or_pos k.natAbs with hK0 | hKp
    · rw [hK0] at hbI; simp at hbI; omega
    rcases Nat.eq_zero_or_pos M with hM0 | hMp
    · rw [hM0] at hbI; simp at hbI; omega
    rcases Nat.eq_zero_or_pos N with hN0 | hNp
    · rw [hN0] at hbI; simp at hbI; omega
    have hKpos : (0:ℤ) < (k.natAbs:ℤ) := by exact_mod_cast hKp
    have hlt : N < M := by
      by_contra hle
      push_neg at hle
      have hsq : (M:ℤ) ^ 2 ≤ (N:ℤ) ^ 2 := by
        have h := Nat.mul_le_mul hle hle
        have e1 : (M:ℤ) * (M:ℤ) = ((M * M : ℕ) : ℤ) := by rw [Int.natCast_mul]
        have e2 : (N:ℤ) * (N:ℤ) = ((N * N : ℕ) : ℤ) := by rw [Int.natCast_mul]
        rw [pow_two, pow_two, e1, e2]
        exact_mod_cast h
      have hDle : (M:ℤ) ^ 2 - (N:ℤ) ^ 2 ≤ 0 := by linarith
      have hz : (a:ℤ) ≤ 0 := by
        rw [hA]
        nlinarith [hKpos, hDle]
      omega
    have hM1 : (1:ℤ) ≤ (M:ℤ) ^ 2 := by
      nlinarith [show (0:ℤ) < (M:ℤ) by exact_mod_cast hMp]
    have hN1 : (1:ℤ) ≤ (N:ℤ) ^ 2 := by
      nlinarith [show (0:ℤ) < (N:ℤ) by exact_mod_cast hNp]
    have h2 : ((k.natAbs:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2)) ^ 2
        + (2 * (k.natAbs:ℤ) * (M:ℤ) * (N:ℤ)) ^ 2 = (c:ℤ) ^ 2 := by
      rw [← hA, ← hbI]
      exact hsum
    have h3 : ((k.natAbs:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2)) ^ 2
        + (2 * (k.natAbs:ℤ) * (M:ℤ) * (N:ℤ)) ^ 2
        = ((k.natAbs:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2)) ^ 2 := by ring
    have hc2 : (c:ℤ) ^ 2 = ((k.natAbs:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2)) ^ 2 := by
      linarith [h2, h3]
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hc2 with hceq | hceq
    · refine ⟨k.natAbs, M, N, hKp, hlt, hA, hbI, hceq, hgc⟩
    · exfalso
      have hCpos : (0:ℤ) < (k.natAbs:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2) := by
        refine mul_pos hKpos ?_
        linarith
      have hcpos : (0:ℤ) < (c:ℤ) := by exact_mod_cast (by omega : 0 < c)
      linarith
  rcases pos_diff_abs a ha k (m.natAbs : ℤ) (n.natAbs : ℤ) hdiff'' with hA | hA
  · have hA1 : (a:ℤ) = (k.natAbs:ℤ) * ((m.natAbs:ℤ) ^ 2 - (n.natAbs:ℤ) ^ 2) := by
      rw [pow_two, pow_two]; exact hA
    exact finish (m.natAbs) (n.natAbs) hA1 hbK (by exact hg)
  · have hA2 : (a:ℤ) = (k.natAbs:ℤ) * ((n.natAbs:ℤ) ^ 2 - (m.natAbs:ℤ) ^ 2) := by
      rw [pow_two, pow_two]; exact hA
    exact finish (n.natAbs) (m.natAbs) hA2 (by rw [hbK]; ring) (by rw [Int.gcd_comm]; exact hg)

theorem nat_param2 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hsum : (a:ℤ) ^ 2 + (b:ℤ) ^ 2 = (c:ℤ) ^ 2) :
    ∃ K M N : ℕ, 0 < K ∧ N < M ∧
      (((a:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2) ∧ (b:ℤ) = 2 * (K:ℤ) * (M:ℤ) * (N:ℤ)) ∨
       ((a:ℤ) = 2 * (K:ℤ) * (M:ℤ) * (N:ℤ) ∧ (b:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2))) ∧
      (c:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2) ∧
      (M:ℤ).gcd (N:ℤ) = 1 := by
  have hP : PythagoreanTriple (a:ℤ) (b:ℤ) (c:ℤ) := by
    unfold PythagoreanTriple
    rw [← pow_two, ← pow_two, ← pow_two]
    exact hsum
  rcases PythagoreanTriple.classified hP with ⟨k, m, n, hcase, hg⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases param_step a b c ha hb hsum k m n hg h1 h2 with ⟨K, M, N, hK, hlt, hA, hB, hC, hG⟩
    exact ⟨K, M, N, hK, hlt, Or.inl ⟨hA, hB⟩, hC, hG⟩
  · have hsum' : (b:ℤ) ^ 2 + (a:ℤ) ^ 2 = (c:ℤ) ^ 2 := by linarith
    rcases param_step b a c hb ha hsum' k m n hg h2 h1 with ⟨K, M, N, hK, hlt, hA, hB, hC, hG⟩
    exact ⟨K, M, N, hK, hlt, Or.inr ⟨hB, hA⟩, hC, hG⟩

theorem coprime_sq_sq {p q : ℕ} (h : Nat.gcd p q = 1) : Nat.gcd (p * p) (q * q) = 1 := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · subst hp0
    simp at h
    simp [h]
  · rcases Nat.eq_zero_or_pos q with hq0 | hq
    · subst hq0
      simp at h
      simp [h]
    · by_contra hne
      have hp0' : p ≠ 0 := by omega
      have hq0' : q ≠ 0 := by omega
      have hg0 : Nat.gcd (p * p) (q * q) ≠ 0 := by
        rintro h0
        have h1 : Nat.gcd (p * p) (q * q) ∣ p * p := Nat.gcd_dvd_left _ _
        rw [h0] at h1
        have hdd : p * p = 0 := Nat.eq_zero_of_zero_dvd h1
        rcases Nat.mul_eq_zero.mp hdd with hz | hz
        · omega
        · omega
      have hg1 : 1 < Nat.gcd (p * p) (q * q) := by omega
      have hPprime : Nat.Prime (Nat.minFac (Nat.gcd (p * p) (q * q))) := Nat.minFac_prime hne
      have hdP : Nat.minFac (Nat.gcd (p * p) (q * q)) ∣ Nat.gcd (p * p) (q * q) :=
        Nat.minFac_dvd _
      have hpp : Nat.minFac (Nat.gcd (p * p) (q * q)) ∣ p * p := hdP.trans (Nat.gcd_dvd_left _ _)
      have hqq : Nat.minFac (Nat.gcd (p * p) (q * q)) ∣ q * q :=
        hdP.trans (Nat.gcd_dvd_right _ _)
      have hdp : Nat.minFac (Nat.gcd (p * p) (q * q)) ∣ p := by
        rcases (Nat.Prime.dvd_mul hPprime).mp hpp with h1 | h1
        · exact h1
        · exact h1
      have hdq : Nat.minFac (Nat.gcd (p * p) (q * q)) ∣ q := by
        rcases (Nat.Prime.dvd_mul hPprime).mp hqq with h1 | h1
        · exact h1
        · exact h1
      have hd1 : Nat.minFac (Nat.gcd (p * p) (q * q)) ∣ Nat.gcd p q := Nat.dvd_gcd hdp hdq
      rw [h] at hd1
      have h2le : 2 ≤ Nat.minFac (Nat.gcd (p * p) (q * q)) := Nat.Prime.two_le hPprime
      have hle1 : Nat.minFac (Nat.gcd (p * p) (q * q)) ≤ 1 := Nat.le_of_dvd (by omega) hd1
      omega

theorem sq_mod4_even {n : ℕ} (h : n % 2 = 0) : n * n % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  subst hk
  have h4 : (2 * k) * (2 * k) = 4 * (k * k) := by ring
  omega

theorem sq_mod4_odd {n : ℕ} (h : n % 2 = 1) : n * n % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  subst hk
  have h4 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
  omega

theorem sq_mod8_odd {n : ℕ} (h : n % 2 = 1) : n * n % 8 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  subst hk
  show (2 * k + 1) * (2 * k + 1) % 8 = 1
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    subst hm
    have h4 : (2 * (2 * m) + 1) * ((2 * (2 * m) + 1)) = 8 * (2 * m * m + m) + 1 := by ring
    omega
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    subst hm
    have h4 : (2 * (2 * m + 1) + 1) * ((2 * (2 * m + 1) + 1)) = 8 * (2 * m * m + 3 * m + 1) + 1 := by
      ring
    omega

theorem even4_mod4 {i : ℕ} : (2 * i) * (2 * i) * (2 * i) * (2 * i) % 4 = 0 := by
  have h16 : (2 * i) * (2 * i) * (2 * i) * (2 * i) = 16 * (i * i * i * i) := by ring
  omega

theorem nat_sq_lt_sq {a b : ℕ} (h : a < b) : a * a < b * b := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    have hb : 0 < b := h
    have hb2 : 0 < b * b := Nat.mul_pos hb hb
    omega
  · have h1 : a * a < b * a := Nat.mul_lt_mul_of_pos_right h hpos
    have h2 : b * a < b * b := Nat.mul_lt_mul_of_pos_left h (show (0:ℕ) < b by omega)
    have hc : b * a = a * b := Nat.mul_comm b a
    omega

theorem nat_sq_inj {a b : ℕ} (h : a * a = b * b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := nat_sq_lt_sq h1
    omega
  · have := nat_sq_lt_sq h1
    omega

theorem sub_add_sq (a b : ℕ) : (a - b) * (a + b) = a * a - b * b := by
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
  have hc : a * b = b * a := Nat.mul_comm a b
  omega

theorem diff_sq_mul_add_sq (p q : ℕ) :
    (p * p - q * q) * (p * p + q * q) = (p * p) * (p * p) - (q * q) * (q * q) := by
  rcases Nat.le_total (q * q) (p * p) with hle | hle
  · have h4 : (q * q) * (q * q) ≤ (p * p) * (p * p) := Nat.mul_le_mul hle hle
    have h : (((p * p - q * q) * (p * p + q * q) : ℕ) : ℤ)
        = (((p * p) * (p * p) - (q * q) * (q * q) : ℕ) : ℤ) := by
      rw [Nat.cast_mul,
        Nat.cast_sub (show q * q ≤ p * p by omega),
        Nat.cast_sub h4,
        Nat.cast_add]
      push_cast
      ring
    exact Int.ofNat.inj h
  · have e1 : p * p - q * q = 0 := by omega
    have h4 : (p * p) * (p * p) ≤ (q * q) * (q * q) := Nat.mul_le_mul hle hle
    have e2 : (p * p) * (p * p) - (q * q) * (q * q) = 0 := Nat.sub_eq_zero_of_le h4
    rw [e1, e2]
    ring

theorem pq_contra {A B t ii jj : ℕ} (hA : A = 4 * (ii * ii)) (hB : B = 4 * (jj * jj) + 1)
    (hij : jj < ii) (h : A * A - B * B = t * t) : False := by
  obtain ⟨Z, hZ⟩ : ∃ z, z = (ii * ii) * (ii * ii) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ z, z = (jj * jj) * (jj * jj) := ⟨_, rfl⟩
  have hAA : A * A = 16 * Z := by rw [hA, hZ]; ring
  have hBB : B * B = 16 * W + 8 * (jj * jj) + 1 := by rw [hB, hW]; ring
  -- W + 2*j^2 + 1 ≤ Z
  have hiijj : jj * jj ≤ ii * ii := Nat.mul_le_mul (Nat.le_of_lt hij) (Nat.le_of_lt hij)
  have hiipos : 0 < ii * ii := Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega))
  have hZW : W + 2 * (jj * jj) + 1 ≤ Z := by
    rcases Nat.eq_zero_or_pos jj with hj0 | hjp
    · subst hj0
      have h1 : 1 ≤ ii * ii := by omega
      have h2 : (1:ℕ) * 1 ≤ (ii * ii) * (ii * ii) := Nat.mul_le_mul h1 h1
      have h3 : (1:ℕ) * 1 = 1 := rfl
      omega
    · have hge : 2 * jj + 1 ≤ ii * ii - jj * jj := by
        obtain ⟨Pp, hPp⟩ : ∃ z, z = (ii - jj) * (ii + jj) := ⟨_, rfl⟩
        have h1 : ii * ii - jj * jj = Pp := by rw [hPp]; exact (sub_add_sq ii jj).symm
        have h2 : 1 * (2 * jj + 1) ≤ (ii - jj) * (ii + jj) := by
          refine Nat.mul_le_mul ?_ ?_ <;> omega
        rw [← hPp] at h2
        have e := Nat.one_mul (2 * jj + 1)
        omega
      have hZW2 : Z - W = (ii * ii - jj * jj) * (ii * ii + jj * jj) := by
        rw [hZ, hW]
        exact (diff_sq_mul_add_sq ii jj).symm
      obtain ⟨P, hP⟩ : ∃ p', p' = (ii * ii - jj * jj) * (ii * ii + jj * jj) := ⟨_, rfl⟩
      have hZW3 : Z - W = P := by rw [hP]; exact hZW2
      have hprod : (2 * jj + 1) * (jj * jj) ≤ P := by
        have s1 : (2 * jj + 1) * (jj * jj) ≤ (ii * ii - jj * jj) * (jj * jj) :=
          Nat.mul_le_mul_right (jj * jj) hge
        have s2 : (ii * ii - jj * jj) * (jj * jj) ≤ (ii * ii - jj * jj) * (ii * ii + jj * jj) :=
          Nat.mul_le_mul_left (ii * ii - jj * jj)
            (show jj * jj ≤ ii * ii + jj * jj by omega)
        rw [← hP] at s2
        omega
      obtain ⟨j2, hj2def⟩ : ∃ z, z = jj * jj := ⟨_, rfl⟩
      obtain ⟨g2, hg2def⟩ : ∃ z, z = jj * (jj * jj) := ⟨_, rfl⟩
      obtain ⟨f2, hf2def⟩ : ∃ z, z = (2 * jj + 1) * (jj * jj) := ⟨_, rfl⟩
      have hprodF : f2 ≤ P := by rw [hf2def]; exact hprod
      have he3 : f2 = 2 * g2 + j2 := by rw [hf2def, hg2def, hj2def]; ring
      have hgj : j2 ≤ g2 := by
        rw [hg2def, hj2def]
        exact Nat.mul_le_mul (le_refl _) (Nat.le_mul_of_pos_right jj hjp)
      have hj2' : 0 < j2 := by rw [hj2def]; exact Nat.mul_pos hjp hjp
      have hfinal : 2 * j2 + 1 ≤ P := by omega
      have hwle : W ≤ Z := by
        rw [hW, hZ]
        exact Nat.mul_le_mul hiijj hiijj
      have hsum : W + P ≤ Z := by rw [← hZW3]; omega
      rw [← hj2def]
      omega
  have h2 := h
  rw [hAA, hBB] at h2
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    have htk : t * t = 4 * (k * k) := by rw [hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    have htk : t * t = 4 * (k * k + k) + 1 := by rw [hk]; ring
    omega

theorem sq_mod2_odd {n : ℕ} (h : n % 2 = 1) : n * n % 2 = 1 := by
  have h8 := sq_mod8_odd h
  rcases Nat.mod_two_eq_zero_or_one (n * n) with h0 | h1
  · omega
  · exact h1

theorem dvd_sub_nat {a b c : ℕ} (h1 : a ∣ b) (h2 : a ∣ c) (hle : c ≤ b) : a ∣ b - c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨u - v, ?_⟩
  rcases Nat.eq_zero_or_pos a with ha0 | hap
  · subst ha0
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    omega
  · have hvu : v ≤ u := Nat.le_of_mul_le_mul_left (by omega) hap
    have e1 : a * (u - v) = a * u - a * v := Nat.mul_sub a u v
    omega

theorem odd_even_construction (p q t : ℕ)
    (hp : p % 2 = 1) (hq : q % 2 = 0) (hgpq : Nat.gcd p q = 1)
    (hq0 : 0 < q) (hpq : q < p)
    (hT : t * t + (q * q) * (q * q) = (p * p) * (p * p)) :
    ∃ x y f : ℕ, 0 < x ∧ 0 < y ∧ x * x + y * y = p * p ∧ x * y = 2 * f * f := by
  have hqlt : q * q < p * p := nat_sq_lt_sq hpq
  obtain ⟨X, hX⟩ : ∃ z, z = p * p - q * q := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ z, z = p * p + q * q := ⟨_, rfl⟩
  have hXpos : 0 < X := by omega
  have hpp : p * p % 2 = 1 := sq_mod2_odd hp
  have hqq : q * q % 2 = 0 := by
    have h4 := sq_mod4_even hq
    omega
  have hXodd : X % 2 = 1 := by omega
  have hYodd : Y % 2 = 1 := by omega
  have hXYle : X ≤ Y := by omega
  obtain ⟨G, hGdef⟩ : ∃ z, z = Nat.gcd X Y := ⟨_, rfl⟩
  have hGX : G ∣ X := by rw [hGdef]; exact Nat.gcd_dvd_left X Y
  have hGY : G ∣ Y := by rw [hGdef]; exact Nat.gcd_dvd_right X Y
  have hGQ2 : G ∣ 2 * (q * q) := by
    have hd := dvd_sub_nat hGY hGX hXYle
    have e : Y - X = 2 * (q * q) := by omega
    rw [e] at hd
    exact hd
  have hGP2 : G ∣ 2 * (p * p) := by
    have e : Y + X = 2 * (p * p) := by omega
    have hd := Nat.dvd_add hGY hGX
    rw [e] at hd
    exact hd
  have hG2 : G ∣ 2 := by
    have hd := Nat.dvd_gcd hGP2 hGQ2
    rw [Nat.gcd_mul_left 2 (p * p) (q * q), coprime_sq_sq hgpq, Nat.mul_one] at hd
    exact hd
  have hGpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h0 | hp
    · rw [h0] at hGX
      obtain ⟨m, hm⟩ := hGX
      have hX0 : X = 0 := by rw [hm]; exact Nat.zero_mul m
      omega
    · exact hp
  have hGoddd : G % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one G with h0 | h1
    · obtain ⟨k, hk⟩ : ∃ k, G = 2 * k := ⟨G / 2, by omega⟩
      obtain ⟨m, hm⟩ := hGX
      have hXe : X = 2 * (k * m) := by rw [hm, hk]; ring
      have h0' : X % 2 = 0 := by rw [hXe]; exact Nat.mul_mod_right 2 (k * m)
      omega
    · exact h1
  have hG1 : G = 1 := by
    have hle : G ≤ 2 := Nat.le_of_dvd (show 0 < 2 by omega) hG2
    omega
  have hXYgcd : Nat.gcd X Y = 1 := by omega
  have hprodXY : X * Y = t * t := by
    have hXY : X * Y = (p * p) * (p * p) - (q * q) * (q * q) := by
      rw [hX, hY]
      exact diff_sq_mul_add_sq p q
    omega
  obtain ⟨x, y, hx, hy⟩ := sq_split X Y t hXYgcd hprodXY
  have hxodd : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · have he := sq_mod4_even h0
      omega
    · exact h1
  have hyodd : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · have he := sq_mod4_even h0
      omega
    · exact h1
  have hj2q : 0 < q * q := Nat.mul_pos hq0 hq0
  have hxlt : x < y := by
    by_contra hge
    push_neg at hge
    have hsq' : y * y ≤ x * x := Nat.mul_le_mul hge hge
    omega
  have hs2 : (y - x) * (y + x) = 2 * (q * q) := by
    rw [sub_add_sq y x]
    omega
  obtain ⟨u, hu⟩ : ∃ z, 2 * z = y - x := ⟨(y - x) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ z, 2 * z = y + x := ⟨(y + x) / 2, by omega⟩
  have hxuv : x = v - u := by omega
  obtain ⟨s, hsq⟩ : ∃ z, q = 2 * z := ⟨q / 2, by omega⟩
  have hq4 : q * q = 4 * (s * s) := by rw [hsq]; ring
  obtain ⟨UV, hUV⟩ : ∃ z, z = u * v := ⟨_, rfl⟩
  have hUV2 : UV = 2 * (s * s) := by
    have h1 : (2 * u) * (2 * v) = 4 * (u * v) := by ring
    rw [← hUV] at h1
    have h2 : (2 * u) * (2 * v) = 2 * (q * q) := by rw [hu, hv]; exact hs2
    omega
  have hguv : Nat.gcd u v = 1 := by
    have hup : 0 < u := by omega
    have hvpos : 0 < v := by omega
    have hgxy1 : Nat.gcd x y = 1 := by
      have hd1 : Nat.gcd x y ∣ x := Nat.gcd_dvd_left x y
      have hd2 : Nat.gcd x y ∣ y := Nat.gcd_dvd_right x y
      have hdX : Nat.gcd x y ∣ X := by rw [hx]; exact dvd_mul_of_dvd_left' hd1
      have hdY : Nat.gcd x y ∣ Y := by rw [hy]; exact dvd_mul_of_dvd_left' hd2
      have hd := Nat.dvd_gcd hdX hdY
      rw [hXYgcd, Nat.dvd_one] at hd
      exact hd
    have hgpos : 0 < Nat.gcd u v := by
      rcases Nat.eq_zero_or_pos (Nat.gcd u v) with h0 | hp
      · obtain ⟨d1, hd1⟩ := Nat.gcd_dvd_left u v
        rw [h0] at hd1
        have : u = 0 := by rw [hd1]; exact Nat.zero_mul d1
        omega
      · exact hp
    have hd : 2 * Nat.gcd u v ∣ 2 := by
      obtain ⟨d1, hd1⟩ := Nat.gcd_dvd_left u v
      obtain ⟨d2, hd2⟩ := Nat.gcd_dvd_right u v
      have hu1 : u = Nat.gcd u v * d1 := hd1
      have hv1 : v = Nat.gcd u v * d2 := hd2
      have eL : (2 * Nat.gcd u v) * d1 = 2 * (Nat.gcd u v * d1) := by ring
      have eR : (2 * Nat.gcd u v) * d2 = 2 * (Nat.gcd u v * d2) := by ring
      have hyx1 : y - x = (2 * Nat.gcd u v) * d1 := by omega
      have hyx2 : y + x = (2 * Nat.gcd u v) * d2 := by omega
      have hdvd1 : (2 * Nat.gcd u v) ∣ y - x := ⟨d1, hyx1⟩
      have hdvd2 : (2 * Nat.gcd u v) ∣ y + x := ⟨d2, hyx2⟩
      have hdvdsum : (2 * Nat.gcd u v) ∣ 2 * y := by
        have hd := Nat.dvd_add hdvd1 hdvd2
        have e : (y - x) + (y + x) = 2 * y := by omega
        rw [e] at hd
        exact hd
      have hdvddiff : (2 * Nat.gcd u v) ∣ 2 * x := by
        have hd := dvd_sub_nat hdvd2 hdvd1 (by omega)
        have e : (y + x) - (y - x) = 2 * x := by omega
        rw [e] at hd
        exact hd
      have hd := Nat.dvd_gcd hdvddiff hdvdsum
      rw [Nat.gcd_mul_left 2 x y, hgxy1, Nat.mul_one] at hd
      exact hd
    have hle : 2 * Nat.gcd u v ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  have hUVs : u * v = 2 * s * s := by rw [← hUV, hUV2]; ring
  rcases two_sq_split (s := s) hguv hUVs with ⟨α, β, huα, hvβ⟩ | ⟨α, β, huα, hvβ⟩
  · have hup2 : 0 < u := by omega
    have hvp2 : 0 < v := by omega
    have hsab : s * s = (α * β) * (α * β) := by
      have hUVcase : u * v = 2 * (s * s) := by rw [hUVs]; ring
      rw [huα, hvβ] at hUVcase
      have e : 2 * (s * s) = 2 * ((α * β) * (α * β)) := by rw [← hUVcase]; ring
      omega
    have hab : s = α * β := nat_sq_inj hsab
    have hqab : q = 2 * (α * β) := by
      have e1 : q * q = (2 * (α * β)) * (2 * (α * β)) := by rw [hq4, hsab]; ring
      exact nat_sq_inj e1
    have hα : 0 < α := by
      rcases Nat.eq_zero_or_pos α with h0 | hp
      · rw [h0] at huα; omega
      · exact hp
    have hβ : 0 < β := by
      rcases Nat.eq_zero_or_pos β with h0 | hp
      · rw [h0] at hvβ; omega
      · exact hp
    have huα2 : u = 2 * (α * α) := by rw [huα]; ring
    have kpos : 0 < α * α := Nat.mul_pos hα hα
    have fpos : 0 < β * β := Nat.mul_pos hβ hβ
    have hp2' : p * p = x * x + q * q := by omega
    have hqq2 : q * q = 4 * ((α * α) * (β * β)) := by rw [hq4, hsab]; ring
    have hb2 : β * β = 2 * (α * α) + x := by omega
    refine ⟨β * β, 2 * (α * α), α * β, fpos, by omega, ?_, ?_⟩
    · rw [hp2', hqq2, hb2]; ring
    · ring
  · have hup2 : 0 < u := by omega
    have hvp2 : 0 < v := by omega
    have hsab : s * s = (α * β) * (α * β) := by
      have hUVcase : u * v = 2 * (s * s) := by rw [hUVs]; ring
      rw [huα, hvβ] at hUVcase
      have e : 2 * (s * s) = 2 * ((α * β) * (α * β)) := by rw [← hUVcase]; ring
      omega
    have hab : s = α * β := nat_sq_inj hsab
    have hqab : q = 2 * (α * β) := by
      have e1 : q * q = (2 * (α * β)) * (2 * (α * β)) := by rw [hq4, hsab]; ring
      exact nat_sq_inj e1
    have hα : 0 < α := by
      rcases Nat.eq_zero_or_pos α with h0 | hp
      · rw [h0] at hvβ; omega
      · exact hp
    have hβ : 0 < β := by
      rcases Nat.eq_zero_or_pos β with h0 | hp
      · rw [h0] at huα; omega
      · exact hp
    have hvβ2 : v = 2 * (α * α) := by rw [hvβ]; ring
    have kpos : 0 < α * α := Nat.mul_pos hα hα
    have fpos : 0 < β * β := Nat.mul_pos hβ hβ
    have hp2' : p * p = x * x + q * q := by omega
    have hqq2 : q * q = 4 * ((α * α) * (β * β)) := by rw [hq4, hsab]; ring
    have hb2' : 2 * (α * α) = β * β + x := by omega
    have hqq2' : q * q = 2 * (β * β + x) * (β * β) := by
      rw [hqq2]
      rw [show (4:ℕ) * ((α * α) * (β * β)) = 2 * (2 * (α * α)) * (β * β) from by ring]
      rw [hb2']
    refine ⟨2 * (α * α), β * β, α * β, by omega, fpos, ?_, ?_⟩
    · rw [hp2', hqq2', hb2']; ring
    · ring

theorem halves_area (L1 L2 x0 p q x : ℕ)
    (e4 : (p + q) * (p - q) = p * p - q * q)
    (e5 : (2 * L1) * (2 * L2) = (p + q) * (p - q))
    (e6 : (2 * L1) * (2 * L2) = 4 * (L1 * L2))
    (e7 : 2 * (x * x) = p * p - q * q)
    (e9 : x * x = 4 * (x0 * x0)) :
    L1 * L2 = 2 * (x0 * x0) := by omega

theorem halves_sum (L1 L2 y p q : ℕ)
    (e1 : 2 * (y * y) = p * p + q * q)
    (e2 : (2 * L1) * (2 * L1) + (2 * L2) * (2 * L2) = 2 * (p * p + q * q))
    (e3a : (2 * L1) * (2 * L1) = 4 * (L1 * L1))
    (e3b : (2 * L2) * (2 * L2) = 4 * (L2 * L2)) :
    L1 * L1 + L2 * L2 = y * y := by omega

theorem odd_odd_construction (p q t : ℕ)
    (hp : p % 2 = 1) (hq : q % 2 = 1) (hgpq : Nat.gcd p q = 1)
    (hq0 : 0 < q) (hpq : q < p)
    (hT : t * t + (q * q) * (q * q) = (p * p) * (p * p)) :
    ∃ x y z f : ℕ, 0 < x ∧ 0 < y ∧ x * x + y * y = z * z ∧ x * y = 2 * f * f ∧
      2 * (z * z) = p * p + q * q := by
  have hqlt : q * q < p * p := nat_sq_lt_sq hpq
  have hpp8 : p * p % 8 = 1 := sq_mod8_odd hp
  have hqq8 : q * q % 8 = 1 := sq_mod8_odd hq
  obtain ⟨A, hA⟩ : ∃ z, 2 * z = p * p - q * q := ⟨(p * p - q * q) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ z, 2 * z = p * p + q * q := ⟨(p * p + q * q) / 2, by omega⟩
  have hAB : t * t = 4 * (A * B) := by
    have e1 : (p * p - q * q) * (p * p + q * q) = (p * p) * (p * p) - (q * q) * (q * q) :=
      diff_sq_mul_add_sq p q
    have e2 : (2 * A) * (2 * B) = (p * p - q * q) * (p * p + q * q) := by rw [← hA, ← hB]
    have e3 : (p * p) * (p * p) - (q * q) * (q * q) = t * t := by omega
    rw [← e3, ← e1, ← e2]
    ring
  obtain ⟨t0, ht0⟩ : ∃ z, t = 2 * z := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · exact ⟨t / 2, by omega⟩
    · have hodd := sq_mod4_odd h1
      omega
  have hAB2 : A * B = t0 * t0 := by
    have h4 : 4 * (A * B) = 4 * (t0 * t0) := by rw [← hAB]; rw [ht0]; ring
    exact mul_left_cancel₀ (show (4:ℕ) ≠ 0 by decide) h4
  have hApos : 0 < A := by omega
  have hgcdAB : Nat.gcd A B = 1 := by
    obtain ⟨d1, hd1⟩ := Nat.gcd_dvd_left A B
    obtain ⟨d2, hd2⟩ := Nat.gcd_dvd_right A B
    have hA1 : A = Nat.gcd A B * d1 := hd1
    have hB1 : B = Nat.gcd A B * d2 := hd2
    have eL : (2 * Nat.gcd A B) * d1 = 2 * (Nat.gcd A B * d1) := by ring
    have eR : (2 * Nat.gcd A B) * d2 = 2 * (Nat.gcd A B * d2) := by ring
    have hX1 : p * p - q * q = (2 * Nat.gcd A B) * d1 := by omega
    have hX2 : p * p + q * q = (2 * Nat.gcd A B) * d2 := by omega
    have hdvd1 : (2 * Nat.gcd A B) ∣ p * p - q * q := ⟨d1, hX1⟩
    have hdvd2 : (2 * Nat.gcd A B) ∣ p * p + q * q := ⟨d2, hX2⟩
    have hdvdP : (2 * Nat.gcd A B) ∣ 2 * (p * p) := by
      have hd := Nat.dvd_add hdvd2 hdvd1
      have e : (p * p + q * q) + (p * p - q * q) = 2 * (p * p) := by omega
      rw [e] at hd
      exact hd
    have hdvdQ : (2 * Nat.gcd A B) ∣ 2 * (q * q) := by
      have hd := dvd_sub_nat hdvd2 hdvd1 (by omega)
      have e : (p * p + q * q) - (p * p - q * q) = 2 * (q * q) := by omega
      rw [e] at hd
      exact hd
    have hd := Nat.dvd_gcd hdvdP hdvdQ
    rw [Nat.gcd_mul_left 2 (p * p) (q * q), coprime_sq_sq hgpq, Nat.mul_one] at hd
    have hgpos : 0 < Nat.gcd A B := by
      rcases Nat.eq_zero_or_pos (Nat.gcd A B) with h0 | hp'
      · rw [h0] at hd1
        have : A = 0 := by rw [hd1]; exact Nat.zero_mul d1
        omega
      · exact hp'
    have hle : 2 * Nat.gcd A B ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨x, y, hx, hy⟩ := sq_split A B t0 hgcdAB hAB2
  have hAmod4 : A % 4 = 0 := by omega
  obtain ⟨x0, hx0⟩ : ∃ z, x = 2 * z := by
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · exact ⟨x / 2, by omega⟩
    · have hodd := sq_mod4_odd h1
      omega
  obtain ⟨L1, hL1⟩ : ∃ z, 2 * z = p + q := ⟨(p + q) / 2, by omega⟩
  obtain ⟨L2, hL2⟩ : ∃ z, 2 * z = p - q := ⟨(p - q) / 2, by omega⟩
  have e1 : 2 * (y * y) = p * p + q * q := by omega
  have hp' : p = q + 2 * L2 := by omega
  have hl1' : 2 * L1 = 2 * q + 2 * L2 := by omega
  have e2 : (2 * L1) * (2 * L1) + (2 * L2) * (2 * L2) = 2 * (p * p + q * q) := by
    rw [hp', hl1']
    ring
  clear hp' hl1'
  have e3a : (2 * L1) * (2 * L1) = 4 * (L1 * L1) := by ring
  have e3b : (2 * L2) * (2 * L2) = 4 * (L2 * L2) := by ring
  have e4 : (p + q) * (p - q) = p * p - q * q := by
    rw [Nat.mul_comm (p + q) (p - q)]
    exact sub_add_sq p q
  have e5 : (2 * L1) * (2 * L2) = (p + q) * (p - q) := by rw [hL1, hL2]
  have e6 : (2 * L1) * (2 * L2) = 4 * (L1 * L2) := by ring
  have e7 : 2 * (x * x) = p * p - q * q := by omega
  have e9 : x * x = 4 * (x0 * x0) := by rw [hx0]; ring
  refine ⟨L1, L2, y, x0, ?_, ?_, ?_, ?_, e1⟩
  · omega
  · omega
  · exact halves_sum L1 L2 y p q e1 e2 e3a e3b
  · rw [halves_area L1 L2 x0 p q x e4 e5 e6 e7 e9]
    ring

theorem pq_contra2 {A B t i j : ℕ} (hA : A = 4 * (i * i))
    (hB : B = 4 * (j * j) + 4 * j + 1) (hBA : B < A)
    (h : A * A - B * B = t * t) : False := by
  obtain ⟨n, hnv⟩ : ∃ n, A = 4 * n := ⟨i * i, by rw [hA]⟩
  have hA4 : A * A % 4 = 0 := by
    have e1 : A * A = (4 * n) * (4 * n) := by rw [hnv]
    have e2 : (4 * n) * (4 * n) = 16 * (n * n) := by ring
    rw [e1, e2]; omega
  obtain ⟨m, hmv⟩ : ∃ m, B = 4 * m + 1 := ⟨j * j + j, by rw [hB]; ring⟩
  have hB4 : B * B % 4 = 1 := by
    have e1 : B * B = (4 * m + 1) * (4 * m + 1) := by rw [hmv]
    have e2 : (4 * m + 1) * (4 * m + 1) = 4 * (4 * m * m + 2 * m) + 1 := by ring
    rw [e1, e2]; omega
  have hApos : 0 < A := by rw [hnv]; omega
  have hBpos : 0 < B := by rw [hmv]; omega
  have hBB : B * B < A * A :=
    lt_trans (Nat.mul_lt_mul_of_pos_right hBA hBpos)
      (Nat.mul_lt_mul_of_pos_left hBA hApos)
  rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
  · have h4 : t * t % 4 = 0 := sq_mod4_even ht0
    omega
  · have h4 : t * t % 4 = 1 := sq_mod4_odd ht1
    omega

theorem descent_step {K M N e a b c : ℕ} (hK : 0 < K) (hlt : N < M)
    (hG : (M:ℤ).gcd (N:ℤ) = 1) (hbpos : 0 < b)
    (hA : (a:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 - (N:ℤ) ^ 2))
    (hB : (b:ℤ) = 2 * (K:ℤ) * (M:ℤ) * (N:ℤ))
    (hC : (c:ℤ) = (K:ℤ) * ((M:ℤ) ^ 2 + (N:ℤ) ^ 2))
    (hab : a * b = 2 * e * e) :
    ∃ a' b' c' e' : ℕ, 0 < a' ∧ 0 < b' ∧ a' * a' + b' * b' = c' * c' ∧
      a' * b' = 2 * e' * e' ∧ c' < c := by
  have hM1 : 0 < M := by omega
  have hsub : ((M * M - N * N : ℕ) : ℤ) = (M:ℤ) ^ 2 - (N:ℤ) ^ 2 := by
    rw [Nat.cast_sub (Nat.mul_le_mul hlt.le hlt.le)]
    push_cast
    ring
  have hsub2 : ((M * M - N * N : ℕ) : ℤ)
      = (M:ℤ) * (M:ℤ) - (N:ℤ) * (N:ℤ) := by
    rw [hsub, pow_two, pow_two]
  have haN : a = K * (M * M - N * N) := by
    have h1 : (a:ℤ) = (K:ℤ) * ((M * M - N * N : ℕ) : ℤ) := by
      rw [hsub2]
      rw [pow_two, pow_two] at hA
      exact hA
    exact Int.ofNat.inj h1
  have hbN : b = 2 * K * M * N := by
    exact_mod_cast hB
  have hcN : c = K * (M * M + N * N) := by
    rw [pow_two, pow_two] at hC
    exact_mod_cast hC
  have hGN : Nat.gcd M N = 1 := by
    rw [Int.gcd_natCast_natCast] at hG
    exact_mod_cast hG
  have hN1 : 0 < N := by
    by_contra hN0
    rw [show N = 0 by omega, Nat.mul_zero] at hbN
    omega
  have hprod : K * K * (M * (N * (M * M - N * N))) = e * e := by
    rw [haN, hbN] at hab
    have hee : 2 * (e * e) = 2 * e * e := by ring
    have h2 : 2 * (K * K * (M * (N * (M * M - N * N)))) = 2 * (e * e) := by
      rw [hee, ← hab]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : (0:ℕ) < 2) h2
  obtain ⟨f, hf⟩ : K ∣ e :=
    sq_dvd_sq ⟨M * (N * (M * M - N * N)), by rw [← hprod]⟩
  rw [hf] at hprod
  have hne : (K:ℕ) * K ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hfe : M * (N * (M * M - N * N)) = f * f :=
    mul_left_cancel₀ hne (by rw [hprod]; ring)
  have hMT : Nat.gcd M (M * M - N * N) = 1 := coprime_sq_sub_left hGN hlt.le hM1
  have hNT : Nat.gcd N (M * M - N * N) = 1 := coprime_sq_sub_right hGN hlt.le hN1
  obtain ⟨p, q, t, hMp, hNq, hTt⟩ := three_split hGN hMT hNT hfe
  subst hMp
  subst hNq
  clear hfe hprod hf
  have hgpq : Nat.gcd p q = 1 := by
    have h3 : Nat.gcd p q ∣ Nat.gcd (p * p) (q * q) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left' (Nat.gcd_dvd_left p q))
        (dvd_mul_of_dvd_left' (Nat.gcd_dvd_right p q))
    rw [hGN] at h3
    exact Nat.dvd_one.mp h3
  have hq1 : 0 < q := by
    by_contra h0
    rw [show q = 0 by omega] at hN1
    simp at hN1
  have hp2 : 2 ≤ p := by
    by_contra h1
    have hpp : p * p ≤ 1 := Nat.mul_le_mul (show p ≤ 1 by omega) (show p ≤ 1 by omega)
    have hqq1 : 0 < q * q := Nat.mul_pos hq1 hq1
    omega
  have hpq : q < p := by
    by_contra h1
    have hle : p ≤ q := by omega
    have h2 : p * p ≤ q * q := Nat.mul_le_mul hle hle
    omega
  have hA4 : (q * q) * (q * q) ≤ (p * p) * (p * p) := Nat.mul_le_mul hlt.le hlt.le
  have hTT : t * t + (q * q) * (q * q) = (p * p) * (p * p) := by
    rw [← hTt]; omega
  have hcge : (p * p) * (p * p) + (q * q) * (q * q) ≤ c := by
    rw [hcN]; exact Nat.le_mul_of_pos_left _ hK
  have hP1 : p * p ≤ (p * p) * (p * p) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
  · rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1o
    · obtain ⟨i, hi⟩ : ∃ i, p = 2 * i := ⟨p / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
      have h2d : (2:ℕ) ∣ Nat.gcd p q := Nat.dvd_gcd ⟨i, hi⟩ ⟨j, hj⟩
      rw [hgpq] at h2d
      have := Nat.dvd_one.mp h2d
      omega
    · obtain ⟨i, hi⟩ : ∃ i, p = 2 * i := ⟨p / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
      exact (pq_contra2 (A := p * p) (B := q * q) (i := i) (j := j)
        (by rw [hi]; ring) (by rw [hj]; ring) hlt hTt).elim
  · rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1o
    · obtain ⟨x, y, f', hx, hy, hsum, harea⟩ :=
        odd_even_construction p q t hp1 hq0 hgpq hq1 hpq hTT
      refine ⟨x, y, p, f', hx, hy, hsum, harea, ?_⟩
      have hppl0 : p * 1 < p * p :=
        Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) (show 0 < p by omega)
      have hppl : p < p * p := by omega
      omega
    · obtain ⟨x, y, z, f', hx, hy, hsum, harea, hzz⟩ :=
        odd_odd_construction p q t hp1 hq1o hgpq hq1 hpq hTT
      refine ⟨x, y, z, f', hx, hy, hsum, harea, ?_⟩
      have hp3 : 3 ≤ p := by omega
      have hpp9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
      have hqq1 : 0 < q * q := Nat.mul_pos hq1 hq1
      have hzzle : z * z ≤ p * p + q * q := by omega
      have a1 : p * p ≤ (p * p) * (p * p) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
      have a2 : q * q ≤ (q * q) * (q * q) :=
        Nat.le_mul_of_pos_left _ hqq1
      have hz2 : 2 ≤ z := by
        by_contra h1
        have hz1 : z * z ≤ 1 := Nat.mul_le_mul (show z ≤ 1 by omega) (show z ≤ 1 by omega)
        have hz5 : 5 ≤ z * z := by omega
        omega
      have hzz2 : z * 2 ≤ z * z := Nat.mul_le_mul_left z hz2
      have h1 : z < z * z := by omega
      have h2 : z * z ≤ (p * p) * (p * p) + (q * q) * (q * q) := by omega
      omega

theorem fermat_no_right_triangle :
    ¬ ∃ a b c e : ℕ, 0 < a ∧ 0 < b ∧ a * a + b * b = c * c ∧ a * b = 2 * e * e := by
  rintro ⟨a, b, c, e, ha, hb, hsum, harea⟩
  have hsq2 : ∀ x : ℕ, (x:ℤ) ^ 2 = ((x * x : ℕ) : ℤ) := by
    intro x
    rw [pow_two, ← Nat.cast_mul]
  have main : ∀ n : ℕ, ∀ a b c e : ℕ, c = n → 0 < a → 0 < b →
      a * a + b * b = c * c → a * b = 2 * e * e → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b c e hc ha hb hsum harea
      subst hc
      rcases nat_param2 a b c ha hb (by rw [hsq2 a, hsq2 b, hsq2 c]; exact_mod_cast hsum) with
        ⟨K, M, N, hK, hlt, hdisj, hC, hG⟩
      rcases hdisj with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · obtain ⟨a', b', c', e', ha', hb', hsum', harea', hlt'⟩ :=
          descent_step hK hlt hG hb hA hB hC harea
        exact ih c' hlt' a' b' c' e' rfl ha' hb' hsum' harea'
      · obtain ⟨a', b', c', e', ha', hb', hsum', harea', hlt'⟩ :=
          descent_step hK hlt hG ha hA hB hC (by rw [Nat.mul_comm b a]; exact harea)
        exact ih c' hlt' a' b' c' e' rfl ha' hb' hsum' harea'
  exact main c a b c e rfl ha hb hsum harea

/-! ## Quartic interface: the exact form the descent step consumes. -/

theorem quartic_interface (m n u v E F : ℕ) (hvu : v < u)
    (h1 : ((m*m + n*n) * (u*u + v*v)) * ((m*m + n*n) * (u*u + v*v))
        = (2*m*n*(u*u - v*v)) * (2*m*n*(u*u - v*v)) + E * E)
    (h2 : ((m*m + n*n) * (u*u + v*v)) * ((m*m + n*n) * (u*u + v*v))
        = (4*m*n*u*v) * (4*m*n*u*v) + F * F) :
    ((m*m + n*n) * (u*u + v*v) - 2*m*n*(u*u - v*v))
      * ((m*m + n*n) * (u*u + v*v) + 2*m*n*(u*u - v*v)) = E * E ∧
    ((m*m + n*n) * (u*u + v*v) - 4*m*n*u*v)
      * ((m*m + n*n) * (u*u + v*v) + 4*m*n*u*v) = F * F ∧
    (2*m*n*(u*u - v*v)) * (2*m*n*(u*u - v*v)) + (4*m*n*u*v) * (4*m*n*u*v)
      = (2*m*n*(u*u + v*v)) * (2*m*n*(u*u + v*v)) := by
  have hXge1 : 2*m*n*(u*u - v*v) ≤ (m*m + n*n) * (u*u + v*v) := by
    by_contra hlt
    have hlt2 : (m*m + n*n) * (u*u + v*v) < 2*m*n*(u*u - v*v) := by omega
    have := nat_sq_lt_sq hlt2
    omega
  have hXge2 : 4*m*n*u*v ≤ (m*m + n*n) * (u*u + v*v) := by
    by_contra hlt
    have hlt2 : (m*m + n*n) * (u*u + v*v) < 4*m*n*u*v := by omega
    have := nat_sq_lt_sq hlt2
    omega
  refine ⟨?_, ?_, ?_⟩
  · have e := sub_add_sq ((m*m + n*n) * (u*u + v*v)) (2*m*n*(u*u - v*v))
    rw [e]
    omega
  · have e := sub_add_sq ((m*m + n*n) * (u*u + v*v)) (4*m*n*u*v)
    rw [e]
    omega
  · have hge : v*v ≤ u*u := Nat.mul_le_mul (Nat.le_of_lt hvu) (Nat.le_of_lt hvu)
    have e3 : (2*u*v)*(2*u*v) = 4 * ((u*v)*(u*v)) := by ring
    have hk2 : (u*v)*(u*v) = (u*u)*(v*v) := by ring
    obtain ⟨k, hk⟩ : ∃ k, u * u = v * v + k := ⟨u*u - v*v, by omega⟩
    have s1 : v*v + k - v*v = k := by omega
    have diff2 : (u*u - v*v)*(u*u - v*v) + (2*u*v)*(2*u*v) = (u*u + v*v)*(u*u + v*v) := by
      rw [e3, hk2, hk, s1]; ring
    have expand : (2*m*n*(u*u - v*v))*(2*m*n*(u*u - v*v)) + (4*m*n*u*v)*(4*m*n*u*v)
        = (2*m*n)*(2*m*n)*((u*u - v*v)*(u*u - v*v) + (2*u*v)*(2*u*v)) := by ring
    rw [expand, diff2]
    ring


end FermatEngine

open FermatEngine in
/-- The interface form consumed by the quartic descent. -/
theorem quartic_interface' (m n u v E F : ℕ) (hvu : v < u)
    (h1 : ((m*m + n*n) * (u*u + v*v)) * ((m*m + n*n) * (u*u + v*v))
        = (2*m*n*(u*u - v*v)) * (2*m*n*(u*u - v*v)) + E * E)
    (h2 : ((m*m + n*n) * (u*u + v*v)) * ((m*m + n*n) * (u*u + v*v))
        = (4*m*n*u*v) * (4*m*n*u*v) + F * F) :
    ((m*m + n*n) * (u*u + v*v) - 2*m*n*(u*u - v*v))
      * ((m*m + n*n) * (u*u + v*v) + 2*m*n*(u*u - v*v)) = E * E ∧
    ((m*m + n*n) * (u*u + v*v) - 4*m*n*u*v)
      * ((m*m + n*n) * (u*u + v*v) + 4*m*n*u*v) = F * F ∧
    (2*m*n*(u*u - v*v)) * (2*m*n*(u*u - v*v)) + (4*m*n*u*v) * (4*m*n*u*v)
      = (2*m*n*(u*u + v*v)) * (2*m*n*(u*u + v*v)) :=
  quartic_interface m n u v E F hvu h1 h2



/-- Congruent-number-one transport, forward direction: a right triangle with
square area yields three squares in arithmetic progression whose common
difference is a square. -/
theorem square_area_to_ap {a b c e : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hsum : a * a + b * b = c * c) (harea : a * b = 2 * e * e) :
    ∃ r s t d : ℕ, r * r + t * t = 2 * s * s ∧ s * s - r * r = d * d ∧ r < s ∧ s < t := by
  obtain ⟨k, hk⟩ : ∃ k, a = b + k := ⟨a - b, by omega⟩
  have hab : a - b = k := by omega
  have hab2 : a + b = b + b + k := by omega
  have hsum' : (b + k) * (b + k) + b * b = c * c := by rw [← hk]; exact hsum
  have harea' : (b + k) * b = 2 * e * e := by rw [← hk]; exact harea
  refine ⟨a - b, c, a + b, 2 * e, ?_, ?_, ?_, ?_⟩
  · rw [hab, hab2]
    have e2 : k * k + (b + b + k) * (b + b + k)
        = 2 * ((b + k) * (b + k) + b * b) := by ring
    rw [e2, hsum']
    ring_nf
  · rw [hab]
    have e2 : (b + k) * (b + k) + b * b = k * k + 2 * ((b + k) * b) := by ring
    rw [← hsum', e2, Nat.add_sub_cancel_left, harea']
    ring
  · have hac : a < c := by
      by_contra hle
      have hle2 : c ≤ a := by omega
      have hcc : c * c ≤ a * a := Nat.mul_le_mul hle2 hle2
      have hbb : 0 < b * b := Nat.mul_pos hb hb
      omega
    omega
  · have hexp : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by ring
    have hlt : c < a + b := by
      by_contra hle
      have hle2 : a + b ≤ c := by omega
      have := Nat.mul_le_mul hle2 hle2
      have hbb : 0 < a * b := Nat.mul_pos ha hb
      omega
    omega

/-- Congruent-number-one transport, backward direction: three squares in
arithmetic progression whose common difference is a square yield a right
triangle with square area. -/
theorem ap_to_square_area {r s t e : ℕ} (hrs : r < s) (hst : s < t)
    (hap : r * r + t * t = 2 * s * s) (hd : s * s - r * r = e * e) :
    ∃ a b c e' : ℕ, 0 < a ∧ 0 < b ∧ a * a + b * b = c * c ∧ a * b = 2 * e' * e' := by
  obtain ⟨k, hk⟩ : ∃ k, t = r + k := ⟨t - r, by omega⟩
  rw [hk] at hap
  refine ⟨k, r + k + r, 2 * s, e, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have e3 : (r + k + r) * (r + k + r)
        = (r + k) * (r + k) + r * r + 2 * r * (r + k) := by ring
    have e4 : k * k + ((r + k) * (r + k) + r * r + 2 * r * (r + k))
        = 2 * (r * r + (r + k) * (r + k)) := by ring
    rw [e3, e4, hap]
    ring
  · have hrk2 : r * r ≤ s * s := Nat.mul_le_mul (Nat.le_of_lt hrs) (Nat.le_of_lt hrs)
    have hE : e * e + r * r = s * s := by rw [← hd, Nat.sub_add_cancel hrk2]
    have hE2 : 2 * (e * e) + 2 * (r * r) = 2 * s * s := by
      have h1 : 2 * (e * e) + 2 * (r * r) = 2 * (e * e + r * r) := by rw [← Nat.mul_add]
      rw [h1, hE, Nat.mul_assoc]
    have hap' : (r + k) * (r + k) + r * r = 2 * s * s := by
      rw [Nat.add_comm]
      exact hap
    have e_final : k * (r + k + r) + 2 * (r * r) = 2 * s * s := by
      have ex4 : k * (r + k + r) + 2 * (r * r)
          = (r + k) * (r + k) + r * r := by ring
      rw [ex4, hap']
    have hb : 2 * e * e = 2 * (e * e) := by ring
    omega

#print axioms square_area_to_ap
#print axioms ap_to_square_area
#print axioms EulerBrickPrimaLogicaComplete.FermatEngine.descent_step
#print axioms EulerBrickPrimaLogicaComplete.FermatEngine.nat_param2
#print axioms EulerBrickPrimaLogicaComplete.FermatEngine.quartic_interface
#print axioms coreSplit_gives_coprimeOppositeParity
#print axioms noCoreSplit_of_uniformObstruction
#print axioms noCoreSplit_of_no_primitive_perfectCuboid
#print axioms diagonal_product_odd

end EulerBrickPrimaLogicaComplete
