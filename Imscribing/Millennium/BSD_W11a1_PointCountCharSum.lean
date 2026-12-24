/-
BSD_W11a1_PointCountCharSum.lean

O(p log p) evaluation of the Frobenius trace of the curve `11a1`
(`W11a1_int : y² + y = x³ − x²`) via the quadratic character of `𝔽_p`.

Main results, for every odd prime `p ≠ 11`:

* `w11a1_pointCount_charSum` :
  `w11a1PointCountMod p = p + ∑ x : 𝔽_p, χ_p(4·(x³ − x²) + 1)`
* `W11a1_frobeniusTrace_charSum` :
  `frobeniusTraceAtPrime W11a1_int p = −∑ x : 𝔽_p, χ_p(4·(x³ − x²) + 1)`

The reduction uses the bijection `y ↦ 2y + 1` (valid since `p` is odd), turning
`y² + y = x³ − x²` into `v² = 4·(x³ − x²) + 1`, and Euler's criterion for the
per-column count `#{v : v² = a} = 1 + χ_p(a)`.  Nonsingularity of curve points
is automatic modulo odd `p ≠ 11`: the only simultaneous vanishing of
`2y + 1` and `3x² − 2x` on the curve forces `27 = 16`, i.e. `p = 11`.
-/
import Imscribing.Millennium.TrilatticeBSDUnconditional
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace Imscribing.Millennium.TrilatticeBSD

section Aux

variable {p : ℕ} [Fact (Nat.Prime p)]

private theorem prime_p : Nat.Prime p := Fact.out

private instance factNeZero : NeZero p := ⟨prime_p.pos.ne'⟩

/-- `p ∣ 2` contradicts `Odd p` (for prime `p`). -/
private theorem prime_dvd_two (hdvd : p ∣ 2) (hp2 : Odd p) : False := by
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := prime_p.two_le
  rw [Nat.le_antisymm hle hge] at hp2
  obtain ⟨k, hk⟩ := hp2
  omega

/-- `(2 : 𝔽_p) ≠ 0` for odd prime `p`. -/
theorem two_ne_zero' (hp2 : Odd p) : (2 : ZMod p) ≠ 0 := fun h =>
  prime_dvd_two ((ZMod.natCast_eq_zero_iff 2 p).mp h) hp2

/-- `(4 : 𝔽_p) ≠ 0` for odd prime `p`. -/
theorem four_ne_zero (hp2 : Odd p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
  rw [show (4 : ℕ) = 2 * 2 from rfl] at hdvd
  rcases (Nat.Prime.dvd_mul prime_p).mp hdvd with h2 | h2
  · exact prime_dvd_two h2 hp2
  · exact prime_dvd_two h2 hp2

/-- For odd prime `p`, every `𝔽_p`-point of `y² + y = x³ − x²` is nonsingular,
unless `p = 11`. -/
theorem onCurve_nonsing (hp11 : p ≠ 11) {x y : ZMod p}
    (heq : y ^ 2 + y = x ^ 3 - x ^ 2) : 3 * x ^ 2 - 2 * x ≠ 0 ∨ 2 * y + 1 ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hx0 : x * (3 * x - 2) = 0 := by
    linear_combination hx
  rcases mul_eq_zero.mp hx0 with hx1 | hx2
  · subst hx1
    have h4 : (2 * y + 1) ^ 2 = 0 := by
      rw [hy, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    have h6 : (2 * y + 1) ^ 2 = 1 := by
      have hid : (2 * y + 1) ^ 2 = 4 * (y ^ 2 + y) + 1 := by ring
      rw [hid, heq]
      norm_num
    rw [h4] at h6
    exact absurd h6.symm (fun h0 => by
      have h1 : (1 : ℕ) < p := prime_p.one_lt
      have h2 : p = 1 := ZMod.one_eq_zero_iff.mp h0
      rw [h2] at h1
      omega)
  · have hx2' : (3 : ZMod p) * x = 2 := eq_of_sub_eq_zero hx2
    have h9 : (9 : ZMod p) * x ^ 2 = 4 := by
      have hsq : ((3 : ZMod p) * x) ^ 2 = 2 ^ 2 := by rw [hx2']
      rw [mul_pow] at hsq
      norm_num at hsq ⊢
      exact hsq
    have h273 : (27 : ZMod p) * x ^ 3 = 8 := by
      have hcu : ((3 : ZMod p) * x) ^ 3 = 2 ^ 3 := by rw [hx2']
      rw [mul_pow] at hcu
      norm_num at hcu ⊢
      exact hcu
    have h272 : (27 : ZMod p) * x ^ 2 = 12 := by
      have h1 : (3 : ZMod p) * (9 * x ^ 2) = 12 := by rw [h9]; norm_num
      rw [show (27 : ZMod p) * x ^ 2 = 3 * (9 * x ^ 2) from by ring]
      exact h1
    have h27 : (27 : ZMod p) * (x ^ 3 - x ^ 2) = -4 := by
      rw [mul_sub, h273, h272]; norm_num
    have hneg1 : (4 : ZMod p) * (y ^ 2 + y) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      have hid : (2 * y + 1) ^ 2 = 4 * (y ^ 2 + y) + 1 := by ring
      have hz : (2 * y + 1) ^ 2 = 0 := by rw [hy, zero_pow (by norm_num)]
      rw [← hid, hz]
    rw [heq] at hneg1
    have hA : (27 : ZMod p) * (4 * (x ^ 3 - x ^ 2)) = -27 := by rw [hneg1]; ring
    have hB : (27 : ZMod p) * (4 * (x ^ 3 - x ^ 2)) = -16 := by
      rw [← mul_assoc, mul_comm 27 4, mul_assoc, h27]; ring
    have h1611 : (27 : ZMod p) = 16 := neg_inj.mp (hA.symm.trans hB)
    have h11 : (11 : ZMod p) = 0 := by
      rw [show (11 : ZMod p) = 27 - 16 from by norm_num, h1611, sub_self]
    have h11dvd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp h11
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_eleven p h11dvd with h | h
    · have h1 : (1 : ℕ) < p := prime_p.one_lt
      rw [h] at h1
      omega
    · exact hp11 h

end Aux

section QuadChar

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The quadratic character `χ_p` of `𝔽_p`, defined through Euler's criterion.
For odd prime `p` and `a ≠ 0`, `χ_p(a) = 1` iff `a` is a square, and
`χ_p(a) = −1` otherwise. -/
def quadChar (a : ZMod p) : ℤ :=
  if a = 0 then 0 else if a ^ (p / 2) = 1 then 1 else -1

theorem quadChar_zero : quadChar p 0 = 0 := by simp [quadChar]

private theorem neg_one_ne_one (hp2 : Odd p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2z : (2 : ZMod p) = 0 := by
    have key : (1 : ZMod p) - (-1) = (1 : ZMod p) - 1 := by rw [h]
    rw [sub_neg_eq_add, sub_self] at key
    rw [show (2 : ZMod p) = (1 : ZMod p) + 1 from by norm_num]
    exact key
  exact two_ne_zero' hp2 h2z

theorem quadChar_eq_one_iff {a : ZMod p} (ha : a ≠ 0) :
    quadChar p a = 1 ↔ IsSquare a := by
  rw [quadChar, if_neg ha]
  by_cases h : IsSquare a
  · rw [(ZMod.euler_criterion p ha).mp h, if_pos rfl]
    simp [h]
  · rw [if_neg ((ZMod.euler_criterion p ha).not.mp h)]
    simp [h]

theorem quadChar_eq_neg_one_iff {a : ZMod p} (ha : a ≠ 0) :
    quadChar p a = -1 ↔ ¬ IsSquare a := by
  rw [quadChar, if_neg ha]
  by_cases h : IsSquare a
  · rw [(ZMod.euler_criterion p ha).mp h, if_pos rfl]
    simp [h]
  · rw [if_neg ((ZMod.euler_criterion p ha).not.mp h)]
    simp [h]

theorem quadChar_pow_neg_one {a : ZMod p} (ha : a ≠ 0)
    (hns : ¬ IsSquare a) : a ^ (p / 2) = -1 := by
  rcases ZMod.pow_div_two_eq_neg_one_or_one p ha with h | h
  · exact absurd ((ZMod.euler_criterion p ha).mpr h) hns
  · exact h

/-- Multiplicativity of the quadratic character. -/
theorem quadChar_mul (hp2 : Odd p) {a b : ZMod p} :
    quadChar p (a * b) = quadChar p a * quadChar p b := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [quadChar]
  by_cases hb : b = 0
  · subst hb; simp [quadChar]
  by_cases hsa : IsSquare a <;> by_cases hsb : IsSquare b
  · obtain ⟨w, rfl⟩ := hsa
    obtain ⟨v, rfl⟩ := hsb
    have hab : IsSquare (w * w * (v * v)) := ⟨w * v, by ring⟩
    rw [(quadChar_eq_one_iff p (mul_ne_zero ha hb)).2 hab,
      (quadChar_eq_one_iff p ha).2 ⟨w, rfl⟩, (quadChar_eq_one_iff p hb).2 ⟨v, rfl⟩]
    ring
  · have hpa : a ^ (p / 2) = 1 := (ZMod.euler_criterion p ha).mp hsa
    have hpb : b ^ (p / 2) = -1 := quadChar_pow_neg_one p hb hsb
    have hn : ¬ IsSquare (a * b) := by
      intro hsq
      have habs : (a * b) ^ (p / 2) = 1 :=
        (ZMod.euler_criterion p (mul_ne_zero ha hb)).mp hsq
      rw [mul_pow, hpa, hpb, one_mul] at habs
      exact absurd habs (neg_one_ne_one p hp2)
    rw [(quadChar_eq_neg_one_iff p (mul_ne_zero ha hb)).2 hn,
      (quadChar_eq_one_iff p ha).2 hsa, (quadChar_eq_neg_one_iff p hb).2 hsb]
    ring
  · have hpa : a ^ (p / 2) = -1 := quadChar_pow_neg_one p ha hsa
    have hpb : b ^ (p / 2) = 1 := (ZMod.euler_criterion p hb).mp hsb
    have hn : ¬ IsSquare (a * b) := by
      intro hsq
      have habs : (a * b) ^ (p / 2) = 1 :=
        (ZMod.euler_criterion p (mul_ne_zero ha hb)).mp hsq
      rw [mul_pow, hpa, hpb, mul_one] at habs
      exact absurd habs (neg_one_ne_one p hp2)
    rw [(quadChar_eq_neg_one_iff p (mul_ne_zero ha hb)).2 hn,
      (quadChar_eq_neg_one_iff p ha).2 hsa, (quadChar_eq_one_iff p hb).2 hsb]
    ring
  · have hpa : a ^ (p / 2) = -1 := quadChar_pow_neg_one p ha hsa
    have hpb : b ^ (p / 2) = -1 := quadChar_pow_neg_one p hb hsb
    have hab : IsSquare (a * b) := by
      refine (ZMod.euler_criterion p (mul_ne_zero ha hb)).mpr ?_
      rw [mul_pow, hpa, hpb]
      norm_num
    rw [(quadChar_eq_one_iff p (mul_ne_zero ha hb)).2 hab,
      (quadChar_eq_neg_one_iff p ha).2 hsa, (quadChar_eq_neg_one_iff p hb).2 hsb]
    ring

end QuadChar

section Count

variable (p : ℕ) [Fact (Nat.Prime p)]

private theorem filter_card_eq_subtype_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = Fintype.card {x // P x} :=
  (Fintype.card_of_subtype (Finset.univ.filter P) (fun _ => by simp)).symm

/-- `#{v ∈ 𝔽_p : v² = a} = 1 + χ_p(a)` for odd prime `p`. -/
theorem card_sq_roots (hp2 : Odd p) (a : ZMod p) :
    (Finset.univ.filter fun v : ZMod p => v ^ 2 = a).card = 1 + quadChar p a := by
  classical
  by_cases ha : a = 0
  · subst ha
    have hset : Finset.univ.filter (fun v : ZMod p => v ^ 2 = 0) = {0} := by
      ext v
      simp
    rw [hset, Finset.card_singleton]
    simp [quadChar]
  by_cases hsq : IsSquare a
  · obtain ⟨w, rfl⟩ := hsq
    have hw0 : w ≠ 0 := by
      intro h
      simp [h] at ha
    have hwd : ¬(-w ∈ ({w} : Finset (ZMod p))) := by
      simp only [Finset.mem_singleton]
      intro h
      have hzero : w - (-w) = 0 := by rw [h, sub_self]
      rw [sub_neg_eq_add] at hzero
      have hww : (2 : ZMod p) * w = 0 := by
        rw [show ((2 : ZMod p) * w) = w + w from by ring]
        exact hzero
      rcases mul_eq_zero.mp hww with h2 | hw
      · exact absurd h2 (two_ne_zero' hp2)
      · exact hw0 hw
    have hset : Finset.univ.filter (fun v : ZMod p => v ^ 2 = w * w) =
        insert (-w) {w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hv
        have h0 : (v - w) * (v + w) = 0 := by
          rw [show (v - w) * (v + w) = v ^ 2 - w ^ 2 from by ring, hv,
            show (w * w - w ^ 2 : ZMod p) = 0 from by ring]
        rcases mul_eq_zero.mp h0 with h1 | h1
        · right
          exact sub_eq_zero.mp h1
        · left
          exact eq_neg_iff_add_eq_zero.mpr h1
      · rintro (rfl | rfl)
        · rw [show (-w : ZMod p) ^ 2 = w ^ 2 from by ring, pow_two]
        · rw [pow_two]
    rw [(quadChar_eq_one_iff p (mul_ne_zero hw0 hw0)).2 ⟨w, rfl⟩]
    rw [hset, Finset.card_insert_of_notMem hwd, Finset.card_singleton]
    norm_num
  · have hset : Finset.univ.filter (fun v : ZMod p => v ^ 2 = a) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hv => (hsq ⟨v, by rw [← hv, pow_two]⟩).elim, fun hv => ?_⟩
      exact absurd hv (Finset.notMem_empty v)
    rw [(quadChar_eq_neg_one_iff p ha).2 hsq]
    simp [hset]

/-- The bijection `y ↦ 2y + 1` converts solutions of `y² + y = G` into solutions
of `v² = 4·G + 1` (odd `p`). -/
theorem card_y_eq (hp2 : Odd p) (G : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 + y = G).card =
      (Finset.univ.filter fun v : ZMod p => v ^ 2 = 4 * G + 1).card := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp2
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero hp2
  have key : ∀ y : ZMod p, (2 * y + 1) ^ 2 = 4 * (y ^ 2 + y) + 1 := by intro y; ring
  rw [filter_card_eq_subtype_card, filter_card_eq_subtype_card]
  refine Fintype.card_congr
    ⟨fun y => ⟨2 * y + 1, ?_⟩, fun v => ⟨(v - 1) * (2 : ZMod p)⁻¹, ?_⟩, ?_, ?_⟩
  · rw [key, y.2]
  · set t := (v - 1) * (2 : ZMod p)⁻¹ with htd
    have hK := key t
    have ht : (2 : ZMod p) * t + 1 = v := by
      rw [htd, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ h2, one_mul,
        sub_add_cancel]
    rw [ht, v.2] at hK
    exact mul_left_cancel₀ h4 (add_right_cancel_iff.mp hK.symm)
  · rintro ⟨y, hy⟩
    exact Subtype.ext (show ((2 * y + 1) - 1) * ((2 : ZMod p)⁻¹) = y by
      rw [show ((2 * y + 1) - 1 : ZMod p) = 2 * y from by ring, mul_right_comm,
        mul_inv_cancel₀ h2, one_mul])
  · rintro ⟨v, hv⟩
    exact Subtype.ext (show (2 : ZMod p) * ((v - 1) * (2 : ZMod p)⁻¹) + 1 = v by
      rw [← mul_assoc, mul_right_comm, mul_inv_cancel₀ h2, one_mul,
        sub_add_cancel])

/-- Counting solutions of a decidable relation on `𝔽_p²` column-by-column. -/
theorem card_filter_prod (Q : ZMod p × ZMod p → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p => Q xy)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => Q (x, y))).card := by
  classical
  have e : {xy : ZMod p × ZMod p // Q xy} ≃
      Σ x : ZMod p, {y : ZMod p // Q (x, y)} :=
    ⟨fun ⟨(x, y), h⟩ => ⟨x, ⟨y, h⟩⟩, fun ⟨x, ⟨y, h⟩⟩ => ⟨(x, y), h⟩,
      fun ⟨(x, y), h⟩ => rfl, fun ⟨x, ⟨y, h⟩⟩ => rfl⟩
  rw [filter_card_eq_subtype_card]
  refine Eq.trans (Fintype.card_congr e) (Eq.trans Fintype.card_sigma ?_)
  exact Finset.sum_congr rfl fun x _ =>
    (filter_card_eq_subtype_card (fun y : ZMod p => Q (x, y))).symm

end Count

section Main

variable (p : ℕ) [Fact (Nat.Prime p)] [NeZero p]

/-- Character-sum formula for the `𝔽_p`-point count of `11a1`
(`y² + y = x³ − x²`), for odd `p ≠ 11`. -/
theorem w11a1_pointCount_charSum (hp2 : Odd p) (hp11 : p ≠ 11) :
    (w11a1PointCountMod p : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, quadChar p (4 * (x ^ 3 - x ^ 2) + 1) := by
  classical
  have hbool : ∀ x y : ZMod p,
      (decide (y ^ 2 + y = x ^ 3 - x ^ 2) &&
        decide (3 * x ^ 2 - 2 * x ≠ 0 ∨ 2 * y + 1 ≠ 0)) =
        decide (y ^ 2 + y = x ^ 3 - x ^ 2) := by
    intro x y
    by_cases hE : y ^ 2 + y = x ^ 3 - x ^ 2
    · rw [decide_eq_true hE, decide_eq_true (onCurve_nonsing hp11 hE)]
      rfl
    · rw [decide_eq_false hE]
      rfl
  have hfilter : ∀ x : ZMod p,
      Finset.univ.filter (fun y : ZMod p => isW11a1PointMod p (x, y) = true) =
        Finset.univ.filter (fun y : ZMod p => y ^ 2 + y = x ^ 3 - x ^ 2) := by
    intro x
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isW11a1PointMod]
    rw [hbool x y, decide_eq_true_iff]
  have hcount : w11a1PointCountMod p =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 + y = x ^ 3 - x ^ 2).card := by
    unfold w11a1PointCountMod
    rw [card_filter_prod]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfilter x]
  have hpoint : ∀ x : ZMod p,
      ((Finset.univ.filter fun y : ZMod p => y ^ 2 + y = x ^ 3 - x ^ 2).card : ℤ)
        = 1 + quadChar p (4 * (x ^ 3 - x ^ 2) + 1) := by
    intro x
    rw [card_y_eq p hp2 (x ^ 3 - x ^ 2), card_sq_roots p hp2]
  calc (w11a1PointCountMod p : ℤ)
      = ∑ x : ZMod p,
          ((Finset.univ.filter fun y : ZMod p => y ^ 2 + y = x ^ 3 - x ^ 2).card : ℤ) := by
        rw [hcount]
        exact Nat.cast_sum (R := ℤ) _ _
    _ = ∑ x : ZMod p, (1 + quadChar p (4 * (x ^ 3 - x ^ 2) + 1)) :=
        Finset.sum_congr rfl fun x _ => hpoint x
    _ = (p : ℤ) + ∑ x : ZMod p, quadChar p (4 * (x ^ 3 - x ^ 2) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          Nat.smul_one_eq_cast]

/-- Character-sum formula for the Frobenius trace of `11a1`, for odd `p ≠ 11`. -/
theorem W11a1_frobeniusTrace_charSum (hp2 : Odd p) (hp11 : p ≠ 11) :
    frobeniusTraceAtPrime W11a1_int p =
      -∑ x : ZMod p, quadChar p (4 * (x ^ 3 - x ^ 2) + 1) := by
  rw [W11a1_frobeniusTrace_eq_count, w11a1_pointCount_charSum p hp2 hp11]
  ring

end Main

/-! Kernel-checked cross-validation against the point-count values used in
`TrilatticeBSDUnconditional` (`t_3 = −1`, `t_5 = 1`, `t_7 = −2`). -/

example : ∑ x : ZMod 3, @quadChar 3 ⟨by decide⟩ (4 * (x ^ 3 - x ^ 2) + 1) = 1 := by
  decide

example : ∑ x : ZMod 5, @quadChar 5 ⟨by decide⟩ (4 * (x ^ 3 - x ^ 2) + 1) = -1 := by
  decide

example : ∑ x : ZMod 7, @quadChar 7 ⟨by decide⟩ (4 * (x ^ 3 - x ^ 2) + 1) = 2 := by
  decide

end Imscribing.Millennium.TrilatticeBSD
