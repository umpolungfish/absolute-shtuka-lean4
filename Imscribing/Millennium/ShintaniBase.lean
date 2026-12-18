module
import Mathlib

/-!
# Shintani Base: Cone Decomposition and Parallelepiped Representatives

Layers 1 and 2 of the Shintani pipeline for a real quadratic field,
assembled from `ig-docs/ShintaniBase.md` (the blueprint's Layer-2 copies of
`HalfOpenCone`/`unitAct` are deduplicated; the Layer-1 definitions stand).

* Layer 1: the half-open Shintani cone `C(ε)` and the theorem
  `existsUnique_shintani_translate` that the `{ε^m}`-translates of the cone
  partition the positive quadrant uniquely.
* Layer 2: the fundamental parallelepiped `P(ε)`, the embedded lattice
  coset structure, the Cramer-rule radius bound `coord_bound`, and the
  finite representative set `parallelepipedReps` with its completeness
  characterization `mem_parallelepipedReps_iff`.
* Ideal bases: `nonzeroIdealZBasis` (every nonzero ideal of `𝓞 F` is a
  free `ℤ`-module of rank `finrank ℚ F`) and `exists_ideal_generators`,
  via `RingOfIntegers.basis` and `Ideal.finrank_eq_finrank`.
-/

namespace Imscribing.Millennium.Shintani

open Real Finset NumberField

/-- The positive quadrant $\mathbb{R}_+^2$. -/
def PosQuad : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ 0 < p.2 }

/-- The 2D half-open Shintani cone spanned by $v_1 = (1, 1)$ and $v_2 = (\varepsilon, \varepsilon^{-1})$. -/
def HalfOpenCone (ε : ℝ) : Set (ℝ × ℝ) :=
  { p | ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 ≤ t₂ ∧
      p.1 = t₁ + t₂ * ε ∧ p.2 = t₁ + t₂ * ε⁻¹ }

/-- Action of $\varepsilon^m$ ($m \in \mathbb{Z}$) on $\mathbb{R}^2$ via the two real embeddings
$(\sigma_1(\varepsilon), \sigma_2(\varepsilon)) = (\varepsilon, \varepsilon^{-1})$. -/
noncomputable def unitAct (ε : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ε ^ m * p.1, ε ^ (-m) * p.2)

/-- **Slope Characterization of the Half-Open Shintani Cone**:
A point $(x, y) \in \mathbb{R}_+^2$ lies in `HalfOpenCone ε` iff $\varepsilon^{-2} < y / x \le 1$. -/
theorem mem_halfOpenCone_iff {ε : ℝ} (hε : 1 < ε) {p : ℝ × ℝ} (hp : p ∈ PosQuad) :
    p ∈ HalfOpenCone ε ↔ ε ^ (-2 : ℤ) < p.2 / p.1 ∧ p.2 / p.1 ≤ 1 := by
  have hε_pos : 0 < ε := by linarith
  have h_diff : ε - ε⁻¹ > 0 := by
    have hinv : ε⁻¹ < 1 := inv_lt_one_of_one_lt₀ hε
    linarith
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, hx, hy⟩
    have hx_pos : 0 < p.1 := hp.1
    rw [div_le_one hx_pos, lt_div_iff₀ hx_pos]
    refine ⟨?_, ?_⟩
    · rw [hx, hy, zpow_neg, zpow_two]
      have h_id : (ε * ε)⁻¹ * (t₁ + t₂ * ε) = (ε * ε)⁻¹ * t₁ + t₂ * ε⁻¹ := by
        field_simp [hε_pos.ne']
      rw [h_id]
      have hlt : (1 : ℝ) < ε * ε := by nlinarith
      have h_inv_lt : (ε * ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
      nlinarith
    · rw [hx, hy]
      have hinv : ε⁻¹ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ hε)
      nlinarith
  · rintro ⟨h_low, h_high⟩
    rw [div_le_one hp.1] at h_high
    rw [lt_div_iff₀ hp.1] at h_low
    -- Solve the linear system $p_1 = t_1 + t_2 \varepsilon, p_2 = t_1 + t_2 \varepsilon^{-1}$ explicitly
    let denom := ε - ε⁻¹
    refine ⟨(p.2 * ε - p.1 * ε⁻¹) / denom, (p.1 - p.2) / denom, ?_, ?_, ?_, ?_⟩
    · apply div_pos _ h_diff
      rw [zpow_neg, zpow_two] at h_low
      have h_mul : p.1 * ε⁻¹ < p.2 * ε := by
        have := mul_lt_mul_of_pos_right h_low hε_pos
        field_simp [hε_pos.ne'] at this ⊢
        linarith
      linarith
    · exact div_nonneg (sub_nonneg.mpr h_high) (le_of_lt h_diff)
    · dsimp [denom]
      have hε2 : (ε : ℝ) ^ 2 - 1 ≠ 0 := by
        have h1 : (1 : ℝ) < ε ^ 2 := by nlinarith
        linarith [h1]
      field_simp [h_diff.ne', hε_pos.ne']
      ring
    · dsimp [denom]
      have hε2 : (ε : ℝ) ^ 2 - 1 ≠ 0 := by
        have h1 : (1 : ℝ) < ε ^ 2 := by nlinarith
        linarith [h1]
      field_simp [h_diff.ne', hε_pos.ne']
      ring

/-- **Existence & Uniqueness of the Shintani Cone Translate**:
Every point $p \in \mathbb{R}_+^2$ lies in `unitAct ε m '' HalfOpenCone ε` for a **unique** $m \in \mathbb{Z}$. -/
theorem existsUnique_shintani_translate {ε : ℝ} (hε : 1 < ε) {p : ℝ × ℝ} (hp : p ∈ PosQuad) :
    ∃! m : ℤ, unitAct ε (-m) p ∈ HalfOpenCone ε := by
  have hε_pos : 0 < ε := by linarith
  have hlog_pos : 0 < 2 * Real.log ε := by
    have := Real.log_pos hε
    linarith
  let m₀ : ℤ := ⌊Real.log (p.1 / p.2) / (2 * Real.log ε)⌋
  have h_pos_act : ∀ m : ℤ, unitAct ε (-m) p ∈ PosQuad := fun m =>
    ⟨mul_pos (zpow_pos hε_pos _) hp.1, mul_pos (zpow_pos hε_pos _) hp.2⟩
  have h_cond : ∀ m : ℤ, unitAct ε (-m) p ∈ HalfOpenCone ε ↔
      (m : ℝ) ≤ Real.log (p.1 / p.2) / (2 * Real.log ε) ∧
      Real.log (p.1 / p.2) / (2 * Real.log ε) < (m : ℝ) + 1 := by
    intro m
    rw [mem_halfOpenCone_iff hε (h_pos_act m)]
    simp only [unitAct, neg_neg]
    have h_ratio : (ε ^ m * p.2) / (ε ^ (-m) * p.1) = ε ^ (2 * m) * (p.2 / p.1) := by
      rw [zpow_neg, two_mul, zpow_add₀ hε_pos.ne']
      field_simp [hε_pos.ne']
    rw [h_ratio]
    -- Equivalence via monotonicity of `Real.log` on $(0, \infty)$
    have h1 : ε ^ (-2 : ℤ) < ε ^ (2 * m) * (p.2 / p.1) ↔
        Real.log (p.1 / p.2) / (2 * Real.log ε) < (m : ℝ) + 1 := by
      have h_pos_lhs : 0 < ε ^ (-2 : ℤ) := zpow_pos hε_pos _
      have h_pos_rhs : 0 < ε ^ (2 * m) * (p.2 / p.1) :=
        mul_pos (zpow_pos hε_pos _) (div_pos hp.2 hp.1)
      rw [← Real.log_lt_log_iff h_pos_lhs h_pos_rhs, Real.log_zpow,
        Real.log_mul (zpow_pos hε_pos _).ne' (div_pos hp.2 hp.1).ne', Real.log_zpow,
        Real.log_div hp.2.ne' hp.1.ne', Real.log_div hp.1.ne' hp.2.ne', div_lt_iff₀ hlog_pos]
      push_cast
      constructor <;> intro hlt <;> linarith
    have h2 : ε ^ (2 * m) * (p.2 / p.1) ≤ 1 ↔
        (m : ℝ) ≤ Real.log (p.1 / p.2) / (2 * Real.log ε) := by
      have h_pos_lhs : 0 < ε ^ (2 * m) * (p.2 / p.1) :=
        mul_pos (zpow_pos hε_pos _) (div_pos hp.2 hp.1)
      rw [← Real.log_le_log_iff h_pos_lhs zero_lt_one, Real.log_one,
        Real.log_mul (zpow_pos hε_pos _).ne' (div_pos hp.2 hp.1).ne', Real.log_zpow,
        Real.log_div hp.2.ne' hp.1.ne', Real.log_div hp.1.ne' hp.2.ne', le_div_iff₀ hlog_pos]
      push_cast
      constructor <;> intro hle <;> linarith
    tauto
  refine ⟨m₀, (h_cond m₀).mpr ⟨Int.floor_le _, Int.lt_floor_add_one _⟩, ?_⟩
  intro m hm
  rcases (h_cond m).mp hm with ⟨hle, hlt⟩
  exact (Int.floor_eq_iff.mpr ⟨hle, hlt⟩).symm

/-- The fundamental parallelepiped $P(v_1, v_2)$ with $0 < t_1 \le 1$ and $0 \le t_2 < 1$. -/
def FundParallelepiped (ε : ℝ) : Set (ℝ × ℝ) :=
  { p | ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ 0 ≤ t₂ ∧ t₂ < 1 ∧
      p.1 = t₁ + t₂ * ε ∧ p.2 = t₁ + t₂ * ε⁻¹ }

/-- Every point in `FundParallelepiped ε` lies inside `HalfOpenCone ε`. -/
theorem fundParallelepiped_subset_cone {ε : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ FundParallelepiped ε) : p ∈ HalfOpenCone ε := by
  rcases hp with ⟨t₁, t₂, ht₁_pos, _, ht₂_nonneg, _, hx, hy⟩
  exact ⟨t₁, t₂, ht₁_pos, ht₂_nonneg, hx, hy⟩

/-- **Explicit Coordinate Box Bounds on $P(v_1, v_2)$**:
For $\varepsilon > 1$, every $p \in P(v_1, v_2)$ satisfies $0 < p_1 \le 1 + \varepsilon$
and $0 < p_2 \le 1 + \varepsilon^{-1}$. -/
theorem fundParallelepiped_bounds {ε : ℝ} (hε : 1 < ε) {p : ℝ × ℝ}
    (hp : p ∈ FundParallelepiped ε) :
    0 < p.1 ∧ p.1 ≤ 1 + ε ∧ 0 < p.2 ∧ p.2 ≤ 1 + ε⁻¹ := by
  have hε_pos : 0 < ε := by linarith
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
  rcases hp with ⟨t₁, t₂, ht₁_pos, ht₁_le, ht₂_nonneg, ht₂_lt, hx, hy⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx]; nlinarith
  · rw [hx]; nlinarith
  · rw [hy]; nlinarith
  · rw [hy]; nlinarith

/-- A rank-2 embedded lattice coset $(\mathbb{Z} b_1 \oplus \mathbb{Z} b_2) + a_0 \subset \mathbb{R}^2$
with non-vanishing discriminant $\det(b_1, b_2) \ne 0$. -/
structure EmbeddedLatticeCoset where
  b₁ : ℝ × ℝ
  b₂ : ℝ × ℝ
  a₀ : ℝ × ℝ
  det_ne_zero : b₁.1 * b₂.2 - b₁.2 * b₂.1 ≠ 0

/-- Evaluate the lattice point $m b_1 + n b_2 + a_0 \in \mathbb{R}^2$. -/
def EmbeddedLatticeCoset.eval (L : EmbeddedLatticeCoset) (mn : ℤ × ℤ) : ℝ × ℝ :=
  ((mn.1 : ℝ) * L.b₁.1 + (mn.2 : ℝ) * L.b₂.1 + L.a₀.1,
   (mn.1 : ℝ) * L.b₁.2 + (mn.2 : ℝ) * L.b₂.2 + L.a₀.2)

/-- **Uniform Integer Radius Bound**:
If $L.\text{eval}(m, n) \in P(v_1, v_2)$, Cramer's rule bounds $|m|$ and $|n|$
by an explicit natural number `L.boxRadius ε`. -/
noncomputable def EmbeddedLatticeCoset.boxRadius (L : EmbeddedLatticeCoset) (ε : ℝ) : ℕ :=
  let Δ := |L.b₁.1 * L.b₂.2 - L.b₁.2 * L.b₂.1|
  let B₁ := max |L.b₁.1| |L.b₁.2|
  let B₂ := max |L.b₂.1| |L.b₂.2|
  let R₁ := (1 + ε) + |L.a₀.1|
  let R₂ := (1 + ε⁻¹) + |L.a₀.2|
  Nat.ceil ((max B₁ B₂ * (R₁ + R₂)) / Δ) + 1

theorem EmbeddedLatticeCoset.coord_bound (L : EmbeddedLatticeCoset) {ε : ℝ} (hε : 1 < ε)
    {mn : ℤ × ℤ} (hmem : L.eval mn ∈ FundParallelepiped ε) :

    |mn.1| ≤ (L.boxRadius ε : ℤ) ∧ |mn.2| ≤ (L.boxRadius ε : ℤ) := by
  obtain ⟨hp1_pos, hp1_le, hp2_pos, hp2_le⟩ := fundParallelepiped_bounds hε hmem
  have hε_pos : 0 < ε := by linarith
  have hεinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
  set Δ := L.b₁.1 * L.b₂.2 - L.b₁.2 * L.b₂.1 with hΔ_def
  have hΔ : Δ ≠ 0 := L.det_ne_zero
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  set dx := (L.eval mn).1 - L.a₀.1 with hdx_def
  set dy := (L.eval mn).2 - L.a₀.2 with hdy_def
  have hdx_eq : dx = (mn.1 : ℝ) * L.b₁.1 + (mn.2 : ℝ) * L.b₂.1 := by
    rw [hdx_def]; simp only [EmbeddedLatticeCoset.eval]; ring
  have hdy_eq : dy = (mn.1 : ℝ) * L.b₁.2 + (mn.2 : ℝ) * L.b₂.2 := by
    rw [hdy_def]; simp only [EmbeddedLatticeCoset.eval]; ring
  have hm_cramer : Δ * (mn.1 : ℝ) = dx * L.b₂.2 - dy * L.b₂.1 := by
    rw [hΔ_def, hdx_eq, hdy_eq]; ring
  have hn_cramer : Δ * (mn.2 : ℝ) = L.b₁.1 * dy - L.b₁.2 * dx := by
    rw [hΔ_def, hdx_eq, hdy_eq]; ring
  have hdx_abs : |dx| ≤ (1 + ε) + |L.a₀.1| := by
    have h1 : |(L.eval mn).1| ≤ 1 + ε := abs_le.mpr ⟨by linarith, hp1_le⟩
    calc |dx| = |(L.eval mn).1 - L.a₀.1| := rfl
      _ ≤ |(L.eval mn).1| + |L.a₀.1| := abs_sub _ _
      _ ≤ (1 + ε) + |L.a₀.1| := by linarith
  have hdy_abs : |dy| ≤ (1 + ε⁻¹) + |L.a₀.2| := by
    have h2 : |(L.eval mn).2| ≤ 1 + ε⁻¹ := abs_le.mpr ⟨by linarith, hp2_le⟩
    calc |dy| = |(L.eval mn).2 - L.a₀.2| := rfl
      _ ≤ |(L.eval mn).2| + |L.a₀.2| := abs_sub _ _
      _ ≤ (1 + ε⁻¹) + |L.a₀.2| := by linarith
  set B₁ := max |L.b₁.1| |L.b₁.2| with hB₁_def
  set B₂ := max |L.b₂.1| |L.b₂.2| with hB₂_def
  set R₁ := (1 + ε) + |L.a₀.1| with hR₁_def
  set R₂ := (1 + ε⁻¹) + |L.a₀.2| with hR₂_def
  have hR₁_nn : 0 ≤ R₁ := by
    rw [hR₁_def]
    have h1 : (0 : ℝ) ≤ 1 + ε := by linarith
    positivity
  have hR₂_nn : 0 ≤ R₂ := by
    rw [hR₂_def]; positivity
  have hB1_nn : 0 ≤ B₁ := by rw [hB₁_def]; exact le_max_of_le_left (abs_nonneg _)
  have hB_nn : 0 ≤ max B₁ B₂ := le_max_of_le_left hB1_nn
  have hB1 : B₁ = max |L.b₁.1| |L.b₁.2| := rfl
  have hB2 : B₂ = max |L.b₂.1| |L.b₂.2| := rfl
  have hR1 : R₁ = (1 + ε) + |L.a₀.1| := rfl
  have hR2 : R₂ = (1 + ε⁻¹) + |L.a₀.2| := rfl
  have hΔabs : |Δ| = |L.b₁.1 * L.b₂.2 - L.b₁.2 * L.b₂.1| := rfl
  have hbox : L.boxRadius ε = Nat.ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) + 1 := rfl
  -- Cramer's rule bound for m
  have hm_bound : |(mn.1 : ℝ)| ≤ (L.boxRadius ε : ℝ) := by
    have h_num : |Δ| * |(mn.1 : ℝ)| ≤ max B₁ B₂ * (R₁ + R₂) := by
      have hb21 : |L.b₂.1| ≤ max B₁ B₂ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hb22 : |L.b₂.2| ≤ max B₁ B₂ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hstep : |dx * L.b₂.2 - dy * L.b₂.1|
          ≤ R₁ * max B₁ B₂ + R₂ * max B₁ B₂ := by
        calc |dx * L.b₂.2 - dy * L.b₂.1|
            ≤ |dx| * |L.b₂.2| + |dy| * |L.b₂.1| := by
              simpa [abs_mul] using abs_sub (dx * L.b₂.2) (dy * L.b₂.1)
          _ ≤ R₁ * max B₁ B₂ + R₂ * max B₁ B₂ := by
              have h1 : |dx| * |L.b₂.2| ≤ R₁ * max B₁ B₂ :=
                mul_le_mul hdx_abs hb22 (abs_nonneg _) hR₁_nn
              have h2 : |dy| * |L.b₂.1| ≤ R₂ * max B₁ B₂ :=
                mul_le_mul hdy_abs hb21 (abs_nonneg _) hR₂_nn
              linarith
          _ = R₁ * max B₁ B₂ + R₂ * max B₁ B₂ := rfl
      have hstep2 : |dx * L.b₂.2 - dy * L.b₂.1| ≤ max B₁ B₂ * (R₁ + R₂) := by
        have : R₁ * max B₁ B₂ + R₂ * max B₁ B₂ = max B₁ B₂ * (R₁ + R₂) := by ring
        rw [this] at hstep; exact hstep
      calc |Δ| * |(mn.1 : ℝ)| = |Δ * (mn.1 : ℝ)| := (abs_mul _ _).symm
        _ = |dx * L.b₂.2 - dy * L.b₂.1| := by rw [hm_cramer]
        _ ≤ max B₁ B₂ * (R₁ + R₂) := hstep2
    have hm_le : |(mn.1 : ℝ)| ≤ ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) :=
      (le_div_iff₀' hΔ_pos).mpr h_num
    have h_ceil := Nat.le_ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|)
    rw [hbox]
    have hcast : ((Nat.ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) + 1 : ℕ) : ℝ)
        = (Nat.ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) : ℝ) + 1 := by simp only [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith
  have hn_bound : |(mn.2 : ℝ)| ≤ (L.boxRadius ε : ℝ) := by
    have h_num : |Δ| * |(mn.2 : ℝ)| ≤ max B₁ B₂ * (R₁ + R₂) := by
      have hb11 : |L.b₁.1| ≤ max B₁ B₂ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hb12 : |L.b₁.2| ≤ max B₁ B₂ := le_trans (le_max_right _ _) (le_max_left _ _)
      have hstep : |L.b₁.1 * dy - L.b₁.2 * dx|
          ≤ max B₁ B₂ * R₂ + max B₁ B₂ * R₁ := by
        calc |L.b₁.1 * dy - L.b₁.2 * dx|
            ≤ |L.b₁.1| * |dy| + |L.b₁.2| * |dx| := by
              simpa [abs_mul] using abs_sub (L.b₁.1 * dy) (L.b₁.2 * dx)
          _ ≤ max B₁ B₂ * R₂ + max B₁ B₂ * R₁ := by
              have h1 : |L.b₁.1| * |dy| ≤ max B₁ B₂ * R₂ :=
                mul_le_mul hb11 hdy_abs (abs_nonneg _) hB_nn
              have h2 : |L.b₁.2| * |dx| ≤ max B₁ B₂ * R₁ :=
                mul_le_mul hb12 hdx_abs (abs_nonneg _) hB_nn
              linarith
      have hstep2 : |L.b₁.1 * dy - L.b₁.2 * dx| ≤ max B₁ B₂ * (R₁ + R₂) := by
        have : max B₁ B₂ * R₂ + max B₁ B₂ * R₁ = max B₁ B₂ * (R₁ + R₂) := by ring
        rwa [this] at hstep
      calc |Δ| * |(mn.2 : ℝ)| = |Δ * (mn.2 : ℝ)| := (abs_mul _ _).symm
        _ = |L.b₁.1 * dy - L.b₁.2 * dx| := by rw [hn_cramer]
        _ ≤ max B₁ B₂ * (R₁ + R₂) := hstep2
    have hn_le : |(mn.2 : ℝ)| ≤ ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) :=
      (le_div_iff₀' hΔ_pos).mpr h_num
    have h_ceil := Nat.le_ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|)
    rw [hbox]
    have hcast : ((Nat.ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) + 1 : ℕ) : ℝ)
        = (Nat.ceil ((max B₁ B₂ * (R₁ + R₂)) / |Δ|) : ℝ) + 1 := by simp only [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith
  exact ⟨by exact_mod_cast hm_bound, by exact_mod_cast hn_bound⟩

/-- **Explicit `Finset` of Parallelepiped Representatives $R(\mathfrak{c})$**:
Filters the bounded integer lattice square by membership in `FundParallelepiped ε`. -/
noncomputable def parallelepipedReps (L : EmbeddedLatticeCoset) (ε : ℝ) : Finset (ℝ × ℝ) :=
  letI : DecidableEq (ℤ × ℤ) := Classical.decEq _
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
  letI : DecidablePred (fun mn => L.eval mn ∈ FundParallelepiped ε) := Classical.decPred _
  let M : ℤ := (L.boxRadius ε : ℤ)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  (box.filter (fun mn => L.eval mn ∈ FundParallelepiped ε)).image L.eval

/-- **Completeness Theorem for $R(\mathfrak{c})$**:
A point $p \in \mathbb{R}^2$ belongs to `parallelepipedReps L ε` if and only if
$p \in (\Lambda + a_0) \cap P(v_1, v_2)$. -/
theorem mem_parallelepipedReps_iff (L : EmbeddedLatticeCoset) {ε : ℝ} (hε : 1 < ε)
    (p : ℝ × ℝ) :
    p ∈ parallelepipedReps L ε ↔ (∃ mn : ℤ × ℤ, L.eval mn = p) ∧ p ∈ FundParallelepiped ε := by
  classical
  simp only [parallelepipedReps, mem_image, mem_filter, mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨mn, ⟨_, hmem⟩, rfl⟩
    exact ⟨⟨mn, rfl⟩, hmem⟩
  · rintro ⟨⟨mn, rfl⟩, hmem⟩
    rcases L.coord_bound hε hmem with ⟨hm, hn⟩
    rw [abs_le] at hm hn
    exact ⟨mn, ⟨⟨hm, hn⟩, hmem⟩, rfl⟩

/-- Every nonzero ideal `I` of the ring of integers of a quadratic field
`F` is free of rank `2` over `ℤ`: it admits a `Basis (Fin 2) ℤ I`. -/
theorem nonzeroIdealZBasis {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    Nonempty (Module.Basis (Fin 2) ℤ I) := by
  have hfin : Module.finrank ℤ (𝓞 F) = 2 := by rw [RingOfIntegers.rank, hdeg]
  haveI : Module.Finite ℤ I := by
    exact Module.Finite.of_injective (M := I) (N := 𝓞 F)
      (Submodule.subtype I) (fun _ _ h => Subtype.ext h)
  have hI2 : Module.finrank ℤ I = 2 := by
    have h := Ideal.finrank_eq_finrank (RingOfIntegers.basis F) I hI
    rw [hfin] at h
    exact h
  let b := Module.Free.chooseBasis ℤ I
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]
    exact hI2
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hcard)⟩

/-- Generators: a nonzero ideal `I` in a quadratic field is generated over
`ℤ` by two elements `β₁, β₂ ∈ 𝓞 F`. -/
theorem exists_ideal_generators {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ β₁ β₂ : 𝓞 F, ∀ x ∈ I, ∃ m n : ℤ, x = m • β₁ + n • β₂ := by
  obtain ⟨b⟩ := nonzeroIdealZBasis hdeg I hI
  refine ⟨(b 0).1, (b 1).1, fun x hx => ?_⟩
  have hrep : (⟨x, hx⟩ : I) = (b.repr ⟨x, hx⟩ 0) • b 0 + (b.repr ⟨x, hx⟩ 1) • b 1 := by
    have hsum := b.sum_repr ⟨x, hx⟩
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm
  refine ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, ?_⟩
  have := congrArg Subtype.val hrep
  simp only [Submodule.coe_add, Submodule.coe_smul] at this
  exact this

end Imscribing.Millennium.Shintani

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.Shintani.EmbeddedLatticeCoset.coord_bound
#print axioms Imscribing.Millennium.Shintani.EmbeddedLatticeCoset.det_ne_zero
#print axioms Imscribing.Millennium.Shintani.existsUnique_shintani_translate
#print axioms Imscribing.Millennium.Shintani.exists_ideal_generators
#print axioms Imscribing.Millennium.Shintani.fundParallelepiped_bounds
#print axioms Imscribing.Millennium.Shintani.fundParallelepiped_subset_cone
#print axioms Imscribing.Millennium.Shintani.mem_halfOpenCone_iff
#print axioms Imscribing.Millennium.Shintani.mem_parallelepipedReps_iff
#print axioms Imscribing.Millennium.Shintani.nonzeroIdealZBasis
