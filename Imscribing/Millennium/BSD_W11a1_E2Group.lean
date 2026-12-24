import Imscribing.Millennium.BSD_W11a1_FunField
import Mathlib

/-!
# The 2-torsion group structure of `W11a1` over an arbitrary field

The curve `Y² + Y = X³ − X²` as a Mathlib `WeierstrassCurve`, with the
`(ℤ/2)²` closure laws on `E[2](K)`: every 2-torsion point is its own
inverse, the sum of two distinct 2-torsion points is again a 2-torsion
point with `x`-coordinate `1 − a − b`, and distinct 2-torsion points are
distinct as points. No cubic/Vieta analysis is used: the group instances
of Mathlib's `WeierstrassCurve.Affine.Point` carry associativity, and the
only content is the coordinate algebra `2y + 1 = 0`.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open WeierstrassCurve.Affine

section W11a1Group

/-- The Weierstrass model of `Y² + Y = X³ − X²` over `K`. -/
noncomputable def w11a1K (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, -1, 1, 0, 0⟩

lemma a1_w11a1 (K : Type*) [Field K] : (w11a1K K).a₁ = 0 := rfl

lemma a2_w11a1 (K : Type*) [Field K] : (w11a1K K).a₂ = -1 := rfl

lemma a3_w11a1 (K : Type*) [Field K] : (w11a1K K).a₃ = 1 := rfl

lemma a4_w11a1 (K : Type*) [Field K] : (w11a1K K).a₄ = 0 := rfl

lemma a6_w11a1 (K : Type*) [Field K] : (w11a1K K).a₆ = 0 := rfl

variable {K : Type*} [Field K]

lemma negY_w11a1 (x y : K) : (w11a1K K).toAffine.negY x y = -y - 1 := by
  simp only [w11a1K, WeierstrassCurve.Affine.negY]
  ring

/-- A point is a 2-torsion point exactly when `2y + 1 = 0`. -/
lemma torsion2_negY (x y : K) : y = (w11a1K K).toAffine.negY x y ↔ 2 * y + 1 = 0 := by
  rw [negY_w11a1]
  constructor <;> intro h <;> linear_combination h

lemma yEq_of_torsion2 (h2 : (2:K) ≠ 0) {y₁ y₂ : K} (h₁ : 2 * y₁ + 1 = 0)
    (h₂ : 2 * y₂ + 1 = 0) : y₁ = y₂ := by
  have h : 2 * (y₁ - y₂) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 h2
  · exact sub_eq_zero.mp h0

/-- A 2-torsion point of the curve is nonsingular as soon as `3x² − 2x ≠ 0`. -/
lemma nonsingular_torsion2 {x y : K} (hon : y * y + y = x ^ 3 - x ^ 2)
    (hFx : 3 * x ^ 2 - 2 * x ≠ 0) : (w11a1K K).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff, a1_w11a1, a3_w11a1, a2_w11a1, a4_w11a1, a6_w11a1]
    linear_combination hon
  · rw [a1_w11a1, a2_w11a1, a4_w11a1]
    intro h
    apply hFx
    linear_combination (norm := ring_nf) -h

variable [DecidableEq K]

/-- Doubling: a 2-torsion point is its own inverse. -/
lemma torsion2_add_self {x y : K} {h : (w11a1K K).toAffine.Nonsingular x y}
    (hc : 2 * y + 1 = 0) : Point.some h + Point.some h = 0 :=
  Point.add_self_of_Y_eq (torsion2_negY x y |>.mpr hc)

/-- The line through two distinct 2-torsion points is horizontal. -/
lemma slope_torsion2 (h2 : (2:K) ≠ 0) {a b yA yB : K} (hcA : 2 * yA + 1 = 0)
    (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) : (w11a1K K).toAffine.slope a b yA yB = 0 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hab, yEq_of_torsion2 h2 hcA hcB, sub_self, zero_div]

omit [DecidableEq K] in
lemma addX_torsion2 (a b : K) : (w11a1K K).toAffine.addX a b 0 = 1 - a - b := by
  simp only [WeierstrassCurve.Affine.addX, a1_w11a1, a2_w11a1]
  ring

omit [DecidableEq K] in
lemma addY_torsion2 (a b yA : K) (hcA : 2 * yA + 1 = 0) :
    (w11a1K K).toAffine.addY a b yA 0 = yA := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    zero_mul, zero_add]
  rw [negY_w11a1]
  linear_combination -hcA

/-- The sum of two distinct 2-torsion points is again a 2-torsion point, with
`x`-coordinate `1 − a − b` and the common `y`-coordinate. -/
lemma nonsingular_torsion2_add (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) :
    (w11a1K K).toAffine.Nonsingular (1 - a - b) yA := by
  have hxy : ¬(a = b ∧ yA = (w11a1K K).toAffine.negY b yB) := fun hh => hab hh.1
  have hsl := slope_torsion2 h2 hcA hcB hab
  have h1 := WeierstrassCurve.Affine.nonsingular_add hA hB hxy
  rw [hsl] at h1
  rw [addX_torsion2 a b] at h1
  rw [addY_torsion2 a b yA hcA] at h1
  exact h1

lemma torsion2_add_eq (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b)
    (hS : (w11a1K K).toAffine.Nonsingular (1 - a - b) yA) :
    Point.some hA + Point.some hB = Point.some hS := by
  have hxy : ¬(a = b ∧ yA = (w11a1K K).toAffine.negY b yB) := fun hh => hab hh.1
  have hsl := slope_torsion2 h2 hcA hcB hab
  have hx : (w11a1K K).toAffine.addX a b ((w11a1K K).toAffine.slope a b yA yB) = 1 - a - b := by
    rw [hsl]
    exact addX_torsion2 a b
  have hy : (w11a1K K).toAffine.addY a b yA ((w11a1K K).toAffine.slope a b yA yB) = yA := by
    rw [hsl]
    exact addY_torsion2 a b yA hcA
  rw [Point.add_some hxy, Point.some.injEq]
  exact ⟨hx, hy⟩

lemma torsion2_add (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) :
    ∃ hS : (w11a1K K).toAffine.Nonsingular (1 - a - b) yA,
      Point.some hA + Point.some hB = Point.some hS := by
  have hS := nonsingular_torsion2_add (hA := hA) (hB := hB) h2 hcA hcB hab
  exact ⟨hS, torsion2_add_eq h2 hcA hcB hab hS⟩

/-- Translation by a 2-torsion point is an involution. -/
lemma torsion2_add_add (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcB : 2 * yB + 1 = 0) :
    Point.some hA + Point.some hB + Point.some hB = Point.some hA := by
  rw [add_assoc, torsion2_add_self hcB, add_zero]

/-- Distinct 2-torsion points are distinct as points. -/
lemma torsion2_some_ne_of_ne (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) :
    Point.some hA ≠ Point.some hB := by
  intro he
  have h1 : Point.some hA + Point.some hB = 0 := by rw [← he, torsion2_add_self hcA]
  obtain ⟨hS, h2'⟩ := torsion2_add (hA := hA) (hB := hB) h2 hcA hcB hab
  rw [h2'] at h1
  exact Point.some_ne_zero hS h1

end W11a1Group

section Weil2

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Four is nonzero in any field of characteristic not `2`. -/
lemma four_ne_zero' (h2 : (2:K) ≠ 0) : (4:K) ≠ 0 := by
  rw [show (4:K) = 2 * 2 from by norm_num]
  exact mul_ne_zero h2 h2

omit [DecidableEq K] in
/-- Two distinct roots of the 2-torsion cubic satisfy the Vieta sum identity. -/
lemma vieta_sum2 (h2 : (2:K) ≠ 0) {x₁ x₂ : K}
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 = x₁ + x₂ := by
  have h4 := four_ne_zero' h2
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero_of_ne hd₁₂
  have hsum4 : 4 * ((x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (x₁ + x₂))) = 0 := by
    linear_combination (norm := ring_nf) h₁ - h₂
  have hsum : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (x₁ + x₂)) = 0 :=
    (mul_eq_zero.mp hsum4).resolve_left h4
  have hD : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hd
  linear_combination hD

omit [DecidableEq K] in
/-- The third 2-torsion x-value satisfies the cubic relation. -/
lemma third_root_eq (h2 : (2:K) ≠ 0) {x₁ x₂ : K}
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) : 4 * (1 - x₁ - x₂) ^ 3 - 4 * (1 - x₁ - x₂) ^ 2 + 1 = 0 := by
  have hsq12 := vieta_sum2 h2 h₁ h₂ hd₁₂
  have hthird : x₁ ^ 3 - x₁ ^ 2 + (x₁ + x₂) * (1 - x₁ - x₂) ^ 2 = 0 := by
    linear_combination (norm := ring_nf) (2 * x₁ + x₂ - 1) * hsq12
  linear_combination (norm := ring_nf) h₁ - 4 * hthird

omit [DecidableEq K] in
/-- Evaluation of the split 2-torsion cubic (4-normalized form). -/
lemma eval_prod4 (h2 : (2:K) ≠ 0) (x₁ x₂ u : K)
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) :
    4 * ((u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))) = 4 * u ^ 3 - 4 * u ^ 2 + 1 := by
  have hsq12 := vieta_sum2 h2 h₁ h₂ hd₁₂
  have hq0 : (x₁ + x₂) ^ 2 - x₁ * x₂ - (x₁ + x₂) = 0 := by
    linear_combination hsq12
  have hthird : x₁ ^ 3 - x₁ ^ 2 + (x₁ + x₂) * (1 - x₁ - x₂) ^ 2 = 0 := by
    linear_combination (norm := ring_nf) (2 * x₁ + x₂ - 1) * hsq12
  have h4s : 4 * ((x₁ + x₂) * (1 - x₁ - x₂) ^ 2) = 1 := by
    linear_combination (norm := ring_nf) 4 * hthird - h₁
  have hexp : (u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))
      = u ^ 3 - u ^ 2 + (x₁ * x₂ - (x₁ + x₂) ^ 2 + (x₁ + x₂)) * u
        + x₁ * x₂ * (x₁ + x₂ - 1) := by
    ring
  rw [hexp]
  have hX : 4 * x₁ * x₂ * (x₁ + x₂ - 1) - 1 = 0 := by
    linear_combination (norm := ring_nf) h4s - (4 * ((x₁ + x₂) - 1)) * hq0
  linear_combination (norm := ring_nf) hX - (4 * u) * hq0

/-- **Core algebra of the Weil `2`-pairing.**  The Silverman symmetric ratio
at a point `T = (u, v)` in generic position equals `-1`.  Here `x₃ = 1 − x₁ − x₂`
is the third 2-torsion x-value; `hB` excludes `T + P = Q` (i.e. `T = P + Q`),
which is the only point where the second Miller ratio vanishes. -/
lemma weil2_ratio (h2 : (2:K) ≠ 0) (x₁ x₂ u v yh : K)
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) (hyh : 2 * yh + 1 = 0) (honT : v * v + v = u ^ 3 - u ^ 2)
    (hu1 : u ≠ x₁) (hu2 : u ≠ x₂)
    (hB : ((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂ ≠ 0) :
    (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) / (u - x₁)
      / ((((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) / (u - x₂)) = -1 := by
  have h4 := four_ne_zero' h2
  have hsq : (2 * yh + 1) ^ 2 = 0 := by rw [hyh]; ring
  have hw4 : 4 * (v - yh) ^ 2 = 4 * v ^ 2 + 4 * v + 1 := by
    linear_combination (norm := ring_nf) (-2 * (2 * v + 1)) * hyh + hsq
  have honT4 : 4 * v ^ 2 + 4 * v + 1 = 4 * u ^ 3 - 4 * u ^ 2 + 1 := by
    linear_combination (norm := ring_nf) 4 * honT
  have key4 : 4 * ((u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))) = 4 * (v - yh) ^ 2 := by
    rw [hw4, honT4]
    exact eval_prod4 h2 x₁ x₂ u h₁ h₂ hd₁₂
  have key4d : 4 * (v - yh) ^ 2
      - 4 * ((u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))) = 0 := by
    rw [key4]; ring
  have hA₀ : 1 - u - x₁ - x₂ = -(u - (1 - x₁ - x₂)) := by ring
  have hBu : (u - x₁) * (u - x₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero_of_ne hu1) (sub_ne_zero_of_ne hu2)
  -- the cleared sum identity, in 4-normalized form
  have c1 : ((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₂) ^ 2) * (u - x₁)
      + ((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₁) ^ 2) * (u - x₂) = 0 := by
    have h4c : 4 * (((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₂) ^ 2) * (u - x₁)
        + ((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₁) ^ 2) * (u - x₂)) = 0 := by
      rw [hA₀]
      linear_combination (norm := ring_nf) (2 * u - x₁ - x₂) * key4d
    exact (mul_eq_zero.mp h4c).resolve_left h4
  -- bridges from the divided to the cleared forms
  have e1 : ((v - yh) / (u - x₂)) ^ 2 * (u - x₂) ^ 2 = (v - yh) ^ 2 := by
    field_simp
    rw [mul_comm]
    exact mul_div_cancel_left₀ ((v - yh) ^ 2) (sub_ne_zero_of_ne hu2)
  have e2 : ((v - yh) / (u - x₁)) ^ 2 * (u - x₁) ^ 2 = (v - yh) ^ 2 := by
    field_simp
    rw [mul_comm]
    exact mul_div_cancel_left₀ ((v - yh) ^ 2) (sub_ne_zero_of_ne hu1)
  have d1 : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂) ^ 2
      = (v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₂) ^ 2 := by
    linear_combination (norm := ring_nf) e1
  have d2 : (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) * (u - x₁) ^ 2
      = (v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₁) ^ 2 := by
    linear_combination (norm := ring_nf) e2
  -- the vanishing of the numerator-plus-denominator combination
  have core : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂)
      + (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) * (u - x₁) = 0 := by
    refine mul_right_cancel₀ hBu ?_
    rw [zero_mul]
    linear_combination (norm := ring_nf) d1 * (u - x₁) + d2 * (u - x₂) + c1
  have hAB : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂)
      = -(((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) * (u - x₁) := by
    linear_combination core
  have hz1 : u - x₁ ≠ 0 := sub_ne_zero_of_ne hu1
  have key : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) / (u - x₁)
      / ((((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) / (u - x₂))
      = (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂)
        / ((u - x₁) * (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂)) := by
    field_simp
  rw [key, hAB]
  have hprod : ((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂ ≠ 0 := hB
  rw [neg_mul, neg_div,
    mul_comm (u - x₁) (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂),
    div_self (mul_ne_zero hprod hz1)]

/-- The group-law x-coordinate of `T + Q` is the Miller-ratio abscissa. -/
lemma xcoord_add {u v x₂ yh : K} (hT : (w11a1K K).toAffine.Nonsingular u v)
    (hQ : (w11a1K K).toAffine.Nonsingular x₂ yh) (hu2 : u ≠ x₂) :
    ∃ hS : (w11a1K K).toAffine.Nonsingular
        ((w11a1K K).toAffine.addX u x₂ ((v - yh) / (u - x₂)))
        ((w11a1K K).toAffine.addY u x₂ v ((v - yh) / (u - x₂))),
      Point.some hT + Point.some hQ = Point.some hS := by
  have hxy : ¬(u = x₂ ∧ v = (w11a1K K).toAffine.negY x₂ yh) := fun hh => hu2 hh.1
  have h := Point.add_some hxy (h₁ := hT) (h₂ := hQ)
  simp only [WeierstrassCurve.Affine.slope_of_X_ne hu2] at h
  exact ⟨_, h⟩

/-- **The Weil `2`-pairing ratio through the group law.**  With `P`, `Q` the
2-torsion points `(x₁, yh)`, `(x₂, yh)` and `T = (u, v)` a point in generic
position, the Silverman symmetric ratio

  [f_P(T + Q) / f_P(T)] / [f_Q(T + P) / f_Q(T)],  f_P = x − x₁, f_Q = x − x₂,

evaluated through the group-law coordinates, equals `-1`. -/
lemma weil2_silverman (h2 : (2:K) ≠ 0) (x₁ x₂ u v yh : K)
    (hon₁ : yh * yh + yh = x₁ ^ 3 - x₁ ^ 2) (hon₂ : yh * yh + yh = x₂ ^ 3 - x₂ ^ 2)
    (hyh : 2 * yh + 1 = 0) (hx₁₂ : x₁ ≠ x₂) (hu1 : u ≠ x₁) (hu2 : u ≠ x₂)
    (honT : v * v + v = u ^ 3 - u ^ 2)
    (hS2 : (w11a1K K).toAffine.addX u x₁ ((v - yh) / (u - x₁)) - x₂ ≠ 0) :
    ((w11a1K K).toAffine.addX u x₂ ((v - yh) / (u - x₂)) - x₁) / (u - x₁)
      / (((w11a1K K).toAffine.addX u x₁ ((v - yh) / (u - x₁)) - x₂) / (u - x₂)) = -1 := by
  have hr₁ := curveKey K x₁ yh hon₁ hyh
  have hr₂ := curveKey K x₂ yh hon₂ hyh
  have hxr : (w11a1K K).toAffine.addX u x₂ ((v - yh) / (u - x₂))
      = ((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ := by
    simp only [WeierstrassCurve.Affine.addX, a1_w11a1, a2_w11a1]
    ring
  have hxp : (w11a1K K).toAffine.addX u x₁ ((v - yh) / (u - x₁))
      = ((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ := by
    simp only [WeierstrassCurve.Affine.addX, a1_w11a1, a2_w11a1]
    ring
  rw [hxp] at hS2
  rw [hxr, hxp]
  exact weil2_ratio h2 x₁ x₂ u v yh hr₁ hr₂ hx₁₂ hyh honT hu1 hu2 hS2

end Weil2

section Weil2Pair

variable {K : Type*} [Field K] [DecidableEq K]

/-! ### Pure cubic lemmas -/

omit [DecidableEq K] in
/-- Trichotomy for roots of the 2-torsion cubic. -/
lemma cubic_x_cases (h2 : (2:K) ≠ 0) (u x₁ x₂ : K)
    (hu : 4 * u ^ 3 - 4 * u ^ 2 + 1 = 0) (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0)
    (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0) (hd₁₂ : x₁ ≠ x₂) :
    u = x₁ ∨ u = x₂ ∨ u = 1 - x₁ - x₂ := by
  have hprod := eval_prod4 h2 x₁ x₂ u h₁ h₂ hd₁₂
  rw [hu] at hprod
  have h0 : (u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂))) = 0 := by
    rcases mul_eq_zero.mp hprod with h4 | hp
    · exact absurd h4 (four_ne_zero' h2)
    · exact hp
  rcases mul_eq_zero.mp h0 with hu1 | h0'
  · exact Or.inl (sub_eq_zero.mp hu1)
  rcases mul_eq_zero.mp h0' with hu2 | hu3
  · exact Or.inr (Or.inl (sub_eq_zero.mp hu2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp hu3))

omit [DecidableEq K] in
/-- Pigeonhole for the 2-torsion cubic: a root lands among any three distinct roots. -/
lemma cubic_root_pigeonhole (h2 : (2:K) ≠ 0) {a b c u : K}
    (ha : 4 * a ^ 3 - 4 * a ^ 2 + 1 = 0) (hb : 4 * b ^ 3 - 4 * b ^ 2 + 1 = 0)
    (hc : 4 * c ^ 3 - 4 * c ^ 2 + 1 = 0) (hu : 4 * u ^ 3 - 4 * u ^ 2 + 1 = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    u = a ∨ u = b ∨ u = c := by
  rcases cubic_x_cases h2 u a b hu ha hb hab with hu1 | hu1 | hu1
  · exact Or.inl hu1
  · exact Or.inr (Or.inl hu1)
  · have hc3 : c = 1 - a - b := by
      rcases cubic_x_cases h2 c a b hc ha hb hab with h1 | h1 | h1
      · exact absurd h1 (Ne.symm hac)
      · exact absurd h1 (Ne.symm hbc)
      · exact h1
    exact Or.inr (Or.inr (hu1.trans hc3.symm))

omit [DecidableEq K] in
/-- The y-value at a 2-torsion x-root is determined by the cubic relation. -/
lemma yEq_of_cubic (h2 : (2:K) ≠ 0) {x y : K}
    (hc : 2 * y + 1 = 0) (h₁ : 4 * x ^ 3 - 4 * x ^ 2 + 1 = 0) : y * y + y = x ^ 3 - x ^ 2 := by
  have hs : (2 * y + 1) ^ 2 = 0 := by rw [hc]; ring
  have e1 : 4 * (y * y + y) = -1 := by linear_combination (norm := ring_nf) hs
  have e2 : 4 * (x ^ 3 - x ^ 2) = -1 := by linear_combination (norm := ring_nf) h₁
  have e3 : 4 * (y * y + y) = 4 * (x ^ 3 - x ^ 2) := by rw [e1, e2]
  exact mul_left_cancel₀ (four_ne_zero' h2) e3

/-! ### Point-level helpers -/

/-- A 2-torsion point satisfies the y-condition `2y + 1 = 0`. -/
lemma torsion2_y_of_add {u w : K} {hC : (w11a1K K).toAffine.Nonsingular u w}
    (hC2 : Point.some hC + Point.some hC = 0) : 2 * w + 1 = 0 := by
  by_contra hne
  have hxy : ¬(u = u ∧ w = (w11a1K K).toAffine.negY u w) := fun hh =>
    hne ((torsion2_negY u w).mp hh.2)
  have hsum := Point.add_some hxy (h₁ := hC) (h₂ := hC)
  rw [hC2] at hsum
  exact Point.some_ne_zero _ hsum.symm

omit [DecidableEq K] in
/-- The curve equation at a point, w11a1 form. -/
lemma equation_w11a1 {u w : K} (hC : (w11a1K K).toAffine.Nonsingular u w) :
    w * w + w = u ^ 3 - u ^ 2 := by
  have he := (WeierstrassCurve.Affine.nonsingular_iff' u w).mp hC |>.left
  rw [WeierstrassCurve.Affine.equation_iff'] at he
  rw [a1_w11a1, a3_w11a1, a4_w11a1, a6_w11a1, a2_w11a1] at he
  linear_combination (norm := ring_nf) he

/-- A 2-torsion point's x satisfies the cubic. -/
lemma torsion2_x_cubic {u w : K} {hC : (w11a1K K).toAffine.Nonsingular u w}
    (hC2 : Point.some hC + Point.some hC = 0) : 4 * u ^ 3 - 4 * u ^ 2 + 1 = 0 :=
  curveKey K u w (equation_w11a1 hC) (torsion2_y_of_add hC2)

omit [DecidableEq K] in
/-- 2-torsion points with the same x-coordinate are equal. -/
lemma torsion2_some_eq_of_x (h2 : (2:K) ≠ 0) {xA xB yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular xA yA} {hB : (w11a1K K).toAffine.Nonsingular xB yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hx : xA = xB) :
    Point.some hA = Point.some hB := by
  rw [Point.some.injEq]
  exact ⟨hx, yEq_of_torsion2 h2 hcA hcB⟩

/-- Enumeration: a nonzero 2-torsion point is one of `P₁`, `P₂`, `P₃`. -/
lemma torsion2_point_cases (h2 : (2:K) ≠ 0) {u w : K}
    {hC : (w11a1K K).toAffine.Nonsingular u w}
    (hC2 : Point.some hC + Point.some hC = 0) (x₁ x₂ yh : K)
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) (hyh : 2 * yh + 1 = 0)
    {hP₁ : (w11a1K K).toAffine.Nonsingular x₁ yh} {hP₂ : (w11a1K K).toAffine.Nonsingular x₂ yh}
    {hP₃ : (w11a1K K).toAffine.Nonsingular (1 - x₁ - x₂) yh} :
    Point.some hC = Point.some hP₁ ∨ Point.some hC = Point.some hP₂
      ∨ Point.some hC = Point.some hP₃ := by
  rcases cubic_x_cases h2 u x₁ x₂ (torsion2_x_cubic hC2) h₁ h₂ hd₁₂ with hu | hu | hu
  · exact Or.inl (torsion2_some_eq_of_x h2 (torsion2_y_of_add hC2) hyh hu)
  · exact Or.inr (Or.inl (torsion2_some_eq_of_x h2 (torsion2_y_of_add hC2) hyh hu))
  · exact Or.inr (Or.inr (torsion2_some_eq_of_x h2 (torsion2_y_of_add hC2) hyh hu))

/-! ### The pairing -/

open Classical in
/-- The Weil pairing on `E[2]`: `1` on the diagonal and against `O`, `-1` off it. -/
noncomputable def weilE2 (A B : (w11a1K K).toAffine.Point) : K :=
  if A = 0 ∨ B = 0 ∨ A = B then 1 else -1

omit [DecidableEq K] in
lemma weilE2_zero_left (B : (w11a1K K).toAffine.Point) : weilE2 0 B = 1 :=
  if_pos (Or.inl rfl)

omit [DecidableEq K] in
lemma weilE2_zero_right (A : (w11a1K K).toAffine.Point) : weilE2 A 0 = 1 :=
  if_pos (Or.inr (Or.inl rfl))

omit [DecidableEq K] in
lemma weilE2_self (A : (w11a1K K).toAffine.Point) : weilE2 A A = 1 :=
  if_pos (Or.inr (Or.inr rfl))

omit [DecidableEq K] in
lemma weilE2_of_ne {A B : (w11a1K K).toAffine.Point} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) :
    weilE2 A B = -1 :=
  if_neg (by rintro (h | h | h); exacts [hA h, hB h, hAB h])

omit [DecidableEq K] in
lemma weilE2_sq (A C : (w11a1K K).toAffine.Point) : weilE2 A C * weilE2 A C = 1 := by
  unfold weilE2
  by_cases h : A = 0 ∨ C = 0 ∨ A = C
  · rw [if_pos h]; ring
  · rw [if_neg h]; ring

omit [DecidableEq K] in
lemma weilE2_symm (A B : (w11a1K K).toAffine.Point) : weilE2 A B = weilE2 B A := by
  unfold weilE2
  by_cases h : A = 0 ∨ B = 0 ∨ A = B
  · have h' : B = 0 ∨ A = 0 ∨ B = A := by
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    rw [if_pos h, if_pos h']
  · have h' : ¬(B = 0 ∨ A = 0 ∨ B = A) := by
      rintro (h1 | h1 | h1)
      · exact h (Or.inr (Or.inl h1))
      · exact h (Or.inl h1)
      · exact h (Or.inr (Or.inr h1.symm))
    rw [if_neg h, if_neg h']

/-- Bilinearity of the Weil `2`-pairing (left slot). -/
lemma weilE2_add_left (h2 : (2:K) ≠ 0) {A B C : (w11a1K K).toAffine.Point}
    (hA2 : A + A = 0) (hB2 : B + B = 0) (hC2 : C + C = 0) :
    weilE2 (A + B) C = weilE2 A C * weilE2 B C := by
  rcases eq_or_ne A 0 with hA | hA
  · rw [hA, zero_add]
    simp only [weilE2_zero_left, one_mul]
  rcases eq_or_ne B 0 with hB | hB
  · rw [hB, add_zero]
    simp only [weilE2_zero_left, mul_one]
  rcases eq_or_ne A B with hab | hab
  · rw [← hab, hA2, weilE2_zero_left, weilE2_sq]
  · -- A, B distinct and nonzero: D := A + B is a third distinct nonzero point
    have hD0 : A + B ≠ 0 := by
      intro hD
      exact hab (by
        have hAn : A = -B := eq_neg_of_add_eq_zero_right (by rw [add_comm]; exact hD)
        rw [hAn, neg_eq_iff_add_eq_zero.mpr hB2])
    have hDA : A + B ≠ A := by
      intro h
      have h1 : -A + (A + B) = -A + A := by rw [h]
      rw [neg_add_cancel_left, neg_add_cancel] at h1
      exact hB h1
    have hDB : A + B ≠ B := by
      intro h
      have h1 : (A + B) + -B = B + -B := by rw [h]
      rw [add_neg_cancel_right, add_neg_cancel] at h1
      exact hA h1
    have hDBa : A + B + B = A := by rw [add_assoc, hB2, add_zero]
    cases A with
    | zero => exact absurd rfl hA
    | @some xA yA hAs =>
      cases B with
      | zero => exact absurd rfl hB
      | @some xB yB hBs =>
        have hcA : 2 * yA + 1 = 0 := torsion2_y_of_add hA2
        have hcB : 2 * yB + 1 = 0 := torsion2_y_of_add hB2
        have hxAB : xA ≠ xB := fun hh => hab (torsion2_some_eq_of_x h2 hcA hcB hh)
        obtain ⟨hD, hDsum⟩ := torsion2_add (hA := hAs) (hB := hBs) h2 hcA hcB hxAB
        rw [hDsum] at hD0 hDA hDB ⊢
        have hDne0 : Point.some hD ≠ 0 := hD0
        have hAD : Point.some hAs ≠ Point.some hD := fun h => hDA h.symm
        have hBD : Point.some hBs ≠ Point.some hD := fun h => hDB h.symm
        have hBA : Point.some hBs ≠ Point.some hAs := fun h => hab h.symm
        rcases eq_or_ne C 0 with hC | hC
        · rw [hC]
          simp only [weilE2_zero_right, mul_one]
        cases C with
        | zero => exact absurd rfl hC
        | @some xC yC hCs =>
          have hcC : 2 * yC + 1 = 0 := torsion2_y_of_add hC2
          have cubA := torsion2_x_cubic hA2
          have cubB := torsion2_x_cubic hB2
          have cubC := torsion2_x_cubic hC2
          have cubD : 4 * (1 - xA - xB) ^ 3 - 4 * (1 - xA - xB) ^ 2 + 1 = 0 :=
            third_root_eq h2 cubA cubB hxAB
          have hxAD : xA ≠ 1 - xA - xB := by
            intro hh
            exact hAD (torsion2_some_eq_of_x h2 hcA hcA hh)
          have hxBD : xB ≠ 1 - xA - xB := by
            intro hh
            exact hBD (torsion2_some_eq_of_x h2 hcB hcA hh)
          rcases cubic_root_pigeonhole h2 cubA cubB cubD cubC hxAB hxAD hxBD
              with hx | hx | hx
          · -- C = A
            have hCA : Point.some hCs = Point.some hAs :=
              torsion2_some_eq_of_x h2 hcC hcA hx
            rw [hCA, weilE2_of_ne hDne0 hA hDA, weilE2_self,
              weilE2_of_ne hB hA hBA]
            ring
          · -- C = B
            have hCB : Point.some hCs = Point.some hBs :=
              torsion2_some_eq_of_x h2 hcC hcB hx
            rw [hCB, weilE2_of_ne hDne0 hB hDB, weilE2_of_ne hA hB hab,
              weilE2_self]
            ring
          · -- C = A + B
            have hCD : Point.some hCs = Point.some hD :=
              torsion2_some_eq_of_x h2 hcC hcA hx
            rw [hCD, weilE2_self, weilE2_of_ne hA hDne0 hAD,
              weilE2_of_ne hB hDne0 hBD]
            ring

/-- Bilinearity of the Weil `2`-pairing (right slot). -/
lemma weilE2_add_right (h2 : (2:K) ≠ 0) {A B C : (w11a1K K).toAffine.Point}
    (hA2 : A + A = 0) (hB2 : B + B = 0) (hC2 : C + C = 0) :
    weilE2 A (B + C) = weilE2 A B * weilE2 A C := by
  rw [weilE2_symm, weilE2_add_left h2 hB2 hC2 hA2, weilE2_symm (A := B) (B := A),
    weilE2_symm (A := C) (B := A)]

end Weil2Pair
end Imscribing.Millennium.TrilatticeBSD
