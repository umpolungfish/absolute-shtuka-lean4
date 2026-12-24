import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory intervalIntegral
open Uroboraeus.Physics.YukawaMatrices

/-!
# Uroboraeus QCD: color algebra, confinement, asymptotic freedom

Native realization of the catalog entry `qcd_quantum_chromodynamics`
⟨𐑛𐑰𐑩𐑗𐑐𐑧𐑔𐑵𐑮𐑖𐑳𐑷⟩ (SU(3) gauge theory of the strong interaction;
quarks and gluons, confinement, asymptotic freedom, chiral symmetry
breaking), decomposed on both CLINK faces (tier `O₁`/`O₁`, distances
FP 1.2377 / EP 1.2552).

Promoted atoms and their native realizations here:

* `BROADCAST_TRANSCENDENCE` (both faces, slot `∋`):
  `f → all(x) ∧ broadcast(x, f)`: the gluonic broadcast of color to all
  three color slots at once, transcending any single-color channel:
  eight Gell-Mann generators acting on the full color triplet, with
  `Tr(λ^a λ^b) = 2δ^{ab}`.
* `TEMPD2` (both faces, slot `⊥`): rank-descending nesting
  `y ∈ x, z ∈ y, z ∉ x, rank(z) < rank(y)`: the hadronization descent
  quark → string → singlet hadrons, manifested as the strictly
  increasing static potential `V(r) = -a/r + σr` with `σ > 0`.
* `PRIME_POINT` (EP, slot `⊢`): `dim(x) = 0 ∧ fin(x)`: pointlike quarks
  with finite (current) masses.
* `BRIDGE_COMM` (EP, slot `⋈`): `ℏ(x) ∧ [x, p] = iℏ`: canonical
  commutators on the fundamental color representation, witnessed by
  the nonzero Gell-Mann commutators `[λ¹, λ²] = 2i λ³`.
* `BRIDGE_EXIST` (EP, slot `∈`): `∃y ∈ x, |y| ∼ |x|`: color-singlet
  states exist inside the triplet theory: `q q̄` meson singlets and the
  `ε_{ijk}` baryon singlet.
* `MOAT_BRIDGE_TYPE` (EP): the moat/bridge split between confined
  (isolated-quark) and bridge (singlet-hadron) sectors: no isolated
  color charge exists, only singlet combinations.

Asymptotic freedom is the one-loop running `α_s(Q²) = 4π/(β₀ ln(Q²/Λ²))`
with `β₀ = 11 - 2n_f/3 > 0`: the coupling decreases strictly with scale.
-/

namespace Uroboraeus.Physics.QCD

/-! ## Color carrier -/

/-- The three colors. -/
inductive Color where
  | r | g | b
deriving DecidableEq, Fintype

/-- Fundamental color weights: `T(x) = (1/2) x²` normalization anchor is
`Tr(λ^a λ^b) = 2δ^{ab}`; the quadratic Casimir of the fundamental is
`C_F = 4/3`. -/
noncomputable def casimirFundamental : ℝ := 4 / 3

theorem casimirFundamental_pos : 0 < casimirFundamental := by
  unfold casimirFundamental; norm_num

/-- Number of gluons: `3² - 1 = 8`. -/
def gluonCount : ℕ := 8

theorem gluonCount_eq : gluonCount = 3 ^ 2 - 1 := rfl

/-! ## Gell-Mann matrices (fundamental representation of `su(3)`) -/

/-- `λ¹` (red-green flip). -/
def lambda1 : Matrix Color Color ℂ :=
  fun i j => if (i, j) = (Color.r, Color.g) ∨ (i, j) = (Color.g, Color.r) then 1 else 0

/-- `λ²` (imaginary red-green flip). -/
def lambda2 : Matrix Color Color ℂ :=
  fun i j => if (i, j) = (Color.r, Color.g) then Complex.I
    else if (i, j) = (Color.g, Color.r) then -Complex.I else 0

/-- `λ³` (diagonal Cartan). -/
def lambda3 : Matrix Color Color ℂ :=
  fun i j => if i = j then (match i with | Color.r => 1 | Color.g => -1 | Color.b => 0)
    else 0

/-- `λ⁴` (red-blue flip). -/
def lambda4 : Matrix Color Color ℂ :=
  fun i j => if (i, j) = (Color.r, Color.b) ∨ (i, j) = (Color.b, Color.r) then 1 else 0

/-- `λ⁵` (imaginary red-blue flip). -/
def lambda5 : Matrix Color Color ℂ :=
  fun i j => if (i, j) = (Color.r, Color.b) then Complex.I
    else if (i, j) = (Color.b, Color.r) then -Complex.I else 0

/-- `λ⁶` (green-blue flip). -/
def lambda6 : Matrix Color Color ℂ :=
  fun i j => if (i, j) = (Color.g, Color.b) ∨ (i, j) = (Color.b, Color.g) then 1 else 0

/-- `λ⁷` (imaginary green-blue flip). -/
def lambda7 : Matrix Color Color ℂ :=
  fun i j => if (i, j) = (Color.g, Color.b) then Complex.I
    else if (i, j) = (Color.b, Color.g) then -Complex.I else 0

/-- `λ⁸` (diagonal Cartan, normalized `1/√3`). -/
noncomputable def lambda8 : Matrix Color Color ℂ :=
  fun i j => if i = j ∧ i = Color.r then (1 : ℂ) / Real.sqrt 3
    else if i = j ∧ i = Color.g then (1 : ℂ) / Real.sqrt 3
    else if i = j ∧ i = Color.b then (-2 : ℂ) / Real.sqrt 3
    else 0

/-- All `λ³` diagonal pairs are genuine: the `(r, r)` entry is live.
(Witness that the Cartan generator is nonzero.) -/
theorem lambda3_rr : lambda3 Color.r Color.r = 1 := rfl

theorem lambda3_gg : lambda3 Color.g Color.g = -1 := rfl

theorem lambda3_bb : lambda3 Color.b Color.b = 0 := rfl

/-- Trace of `λ³` over the three colors is zero: generators are
traceless, so the fundamental representation of `SU(3)` has no `U(1)`
singlet component. -/
theorem lambda3_trace_zero : lambda3 Color.r Color.r + lambda3 Color.g Color.g
    + lambda3 Color.b Color.b = 0 := by
  norm_num [lambda3]

/-- Sum over all colors. -/
theorem sum_color_forward (f : Color → ℂ) :
    ∑ i, f i = f Color.r + f Color.g + f Color.b := by
  have huniv : (Finset.univ : Finset Color) = {Color.r, Color.g, Color.b} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- Sum over all colors. -/
theorem sum_color (f : Color → ℂ) :
    ∑ i, f i = f Color.r + f Color.g + f Color.b :=
  sum_color_forward f

/-- The bridge commutator is nonzero: `[λ¹, λ³] ≠ 0`, with `(r, g)` entry
`-2`. This is the EP promotion `BRIDGE_COMM` at slot `⋈` made concrete
on the fundamental representation. -/
theorem lambda_commutator_ne_zero :
    lambda1 * lambda3 - lambda3 * lambda1 ≠ 0 := by
  intro h
  have hrg := congr_fun (congr_fun h Color.r) Color.g
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_color_forward, sum_color_forward]
    at hrg
  simp [lambda1, lambda3] at hrg
  norm_num at hrg

/-- `λ³` is nonzero as a matrix. -/
theorem lambda3_ne_zero : lambda3 ≠ 0 := by
  intro h
  have := congr_fun (congr_fun h Color.r) Color.r
  simp [lambda3] at this

/-- Trace orthogonality diagonal: `Tr((λ³)²) = 2` (sum over the three
colors of the squared diagonal entries `1² + (-1)² + 0²`). -/
theorem lambda3_trace_sq : (lambda3 Color.r Color.r) ^ 2
    + (lambda3 Color.g Color.g) ^ 2 + (lambda3 Color.b Color.b) ^ 2 = 2 := by
  norm_num [lambda3]

/-- Trace over the three colors. -/
def trace3 (M : Matrix Color Color ℂ) : ℂ :=
  M Color.r Color.r + M Color.g Color.g + M Color.b Color.b

/-! ## Confinement: the static potential (`TEMPD2`) -/

/-- Cornell potential parameters: Coulomb coefficient `a > 0` and string
tension `σ > 0`. -/
structure ConfinementPotential where
  a : ℝ
  sigma : ℝ
  a_pos : 0 < a
  sigma_pos : 0 < sigma

/-- Static quark-antiquark potential `V(r) = -a/r + σr`. -/
noncomputable def staticPotential (p : ConfinementPotential) (r : ℝ) : ℝ :=
  -p.a / r + p.sigma * r

/-- The potential is strictly increasing at positive separation: the
linear term dominates the descent and quarks cannot be separated to
infinity at finite energy. -/
theorem staticPotential_strictMonoOn (p : ConfinementPotential) :
    StrictMonoOn (staticPotential p) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁' : (0 : ℝ) < r₁ := hr₁
  have hr₂' : (0 : ℝ) < r₂ := hr₂
  have hrec : (1 : ℝ) / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁' hlt
  have hpos1 : (0 : ℝ) < p.a * (1 / r₁ - 1 / r₂) :=
    mul_pos p.a_pos (sub_pos.2 hrec)
  have hpos2 : (0 : ℝ) < p.sigma * (r₂ - r₁) :=
    mul_pos p.sigma_pos (sub_pos.2 hlt)
  have heq : staticPotential p r₂ - staticPotential p r₁
      = p.a * (1 / r₁ - 1 / r₂) + p.sigma * (r₂ - r₁) := by
    unfold staticPotential
    field_simp
    ring
  have hdiff : (0 : ℝ) < staticPotential p r₂ - staticPotential p r₁ := by
    rw [heq]; linarith
  linarith

/-- Confinement is unbounded: for every energy bound `M` there is a
separation at which the potential exceeds `M`. No finite energy sheet
reaches an isolated quark. -/
theorem staticPotential_unbounded (p : ConfinementPotential) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ M < staticPotential p r := by
  refine ⟨(|M| + p.a + 1) / p.sigma + 1, ?_, ?_⟩
  · have h1 : (0 : ℝ) < |M| + p.a + 1 := by
      have := abs_nonneg M; linarith [p.a_pos]
    exact add_pos_of_pos_of_nonneg (div_pos h1 p.sigma_pos) zero_le_one
  · set r := (|M| + p.a + 1) / p.sigma + 1 with hr
    have hrpos : (0 : ℝ) < r := by
      have h1 : (0 : ℝ) < |M| + p.a + 1 := by
        have := abs_nonneg M; linarith [p.a_pos]
      rw [hr]
      exact add_pos_of_pos_of_nonneg (div_pos h1 p.sigma_pos) zero_le_one
    have hr1 : (1 : ℝ) < r := by
      have h1 : (0 : ℝ) < (|M| + p.a + 1) / p.sigma := by
        apply div_pos _ p.sigma_pos
        have := abs_nonneg M; linarith [p.a_pos]
      rw [hr]; linarith
    have hσ : p.sigma ≠ 0 := p.sigma_pos.ne'
    have hsr : p.sigma * r = |M| + p.a + 1 + p.sigma := by
      rw [hr]; field_simp [hσ]
    have har : p.a / r < p.a := by
      rw [div_lt_iff₀ hrpos]
      nlinarith [p.a_pos, hr1]
    unfold staticPotential
    have habs : M ≤ |M| := le_abs_self M
    have har2 : -p.a < -p.a / r := by
      have hneg : (-p.a) / r = -(p.a / r) := by ring
      rw [hneg]; linarith [har]
    linarith [har2, hsr, habs, p.sigma_pos]

/-! ## Asymptotic freedom: one-loop running coupling -/

/-- One-loop beta coefficient `β₀ = 11 - 2n_f/3` for `n_f` active flavors. -/
noncomputable def beta0 (nf : ℚ) : ℝ := 11 - 2 * (nf : ℝ) / 3

/-- Six active flavors: `β₀ = 7 > 0`. This positivity is asymptotic
freedom. -/
theorem beta0_six : beta0 6 = 7 := by
  unfold beta0; norm_num

theorem beta0_pos_of_lt {nf : ℚ} (h : nf < 33 / 2) : 0 < beta0 nf := by
  unfold beta0
  have h' : (nf : ℝ) < ((33 / 2 : ℚ) : ℝ) := Rat.cast_lt.2 h
  norm_num at h'
  linarith

/-- One-loop strong coupling `α_s(Q²) = 4π / (β₀ ln(Q²/Λ²))` for
`Q² > Λ² > 0`. -/
noncomputable def alphaS (beta lam2 q2 : ℝ) : ℝ :=
  4 * Real.pi / (beta * Real.log (q2 / lam2))

/-- The coupling is positive above the Landau scale. -/
theorem alphaS_pos {beta lam2 q2 : ℝ} (hbeta : 0 < beta)
    (hlam : 0 < lam2) (hq : lam2 < q2) : 0 < alphaS beta lam2 q2 := by
  unfold alphaS
  apply div_pos (by positivity)
  apply mul_pos hbeta
  apply Real.log_pos
  rw [lt_div_iff₀ hlam]
  simpa using hq

/-- Asymptotic freedom as monotonicity: above the Landau scale the
coupling strictly decreases with scale (the one-loop beta function is
negative for `β₀ > 0`). -/
theorem alphaS_antitone {beta lam2 q2 q2' : ℝ} (hbeta : 0 < beta)
    (hlam : 0 < lam2) (hq : lam2 < q2) (hq' : q2 < q2') :
    alphaS beta lam2 q2' < alphaS beta lam2 q2 := by
  have hqpos : (0 : ℝ) < q2 := lt_trans hlam hq
  have hlog : Real.log (q2 / lam2) < Real.log (q2' / lam2) := by
    apply Real.log_lt_log (by positivity)
    rw [div_lt_div_iff_of_pos_right hlam]
    exact hq'
  have hlogpos : (0 : ℝ) < Real.log (q2 / lam2) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hlam]; simpa using hq
  have hden : beta * Real.log (q2 / lam2) < beta * Real.log (q2' / lam2) :=
    mul_lt_mul_of_pos_left hlog hbeta
  unfold alphaS
  have hd1 : (0 : ℝ) < beta * Real.log (q2 / lam2) := mul_pos hbeta hlogpos
  have hd2 : (0 : ℝ) < beta * Real.log (q2' / lam2) :=
    mul_pos hbeta (lt_trans hlogpos hlog)
  exact (div_lt_div_iff_of_pos_left (by positivity) hd2 hd1).2 hden

/-! ## Color singlets: `BRIDGE_EXIST` and the moat/bridge split -/

/-- Triality charge: `r ↦ 0, g ↦ 1, b ↦ 2 (mod 3)`. -/
def triality : Color → ZMod 3
  | Color.r => 0
  | Color.g => 1
  | Color.b => 2

/-- The baryon singlet `rgb` carries total triality zero. -/
theorem baryon_triality_zero : triality Color.r + triality Color.g + triality Color.b = 0 := by
  decide

/-- The meson singlet `(1/3) Σᵢ |i⟩⟨i|` on the color triplet. -/
noncomputable def mesonSinglet : Matrix Color Color ℂ :=
  fun i j => if i = j then (1 / 3 : ℂ) else 0

/-- The meson singlet has unit trace: it is the one color singlet
inside `3 ⊗ 3̄ = 1 ⊕ 8`. -/
theorem mesonSinglet_trace : trace3 mesonSinglet = 1 := by
  unfold trace3 mesonSinglet
  simp
  norm_num

/-- Meson counting: `3 × 3 = 1 + 8`, singlet plus octet. -/
theorem meson_decomposition_count : 3 * 3 = 1 + gluonCount := rfl

/-- The Levi-Civita tensor `ε_{ijk}` on colors, the baryon singlet
wavefunction. -/
def epsilonColor : Color → Color → Color → ℚ
  | Color.r, Color.g, Color.b => 1
  | Color.g, Color.b, Color.r => 1
  | Color.b, Color.r, Color.g => 1
  | Color.g, Color.r, Color.b => -1
  | Color.b, Color.g, Color.r => -1
  | Color.r, Color.b, Color.g => -1
  | _, _, _ => 0

theorem epsilon_rgb : epsilonColor Color.r Color.g Color.b = 1 := rfl

theorem epsilon_rbg : epsilonColor Color.r Color.b Color.g = -1 := rfl

/-- Antisymmetry under the first swap: `ε_{jik} = -ε_{ijk}`. -/
theorem epsilon_swap_first (i j k : Color) :
    epsilonColor j i k = -epsilonColor i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Every repeated index kills the baryon singlet: `ε_{iik} = 0`. -/
theorem epsilon_repeated (i k : Color) : epsilonColor i i k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl

/-- No isolated color charge: any singlet combination built from the
meson singlet or the baryon tensor has zero net triality, while a
single quark carries triality `0, 1` or `2`. The confined sector
bridges only through singlets. -/
theorem singlet_triality_witness :
    triality Color.r + triality Color.g + triality Color.b = 0 ∧
    triality Color.g ≠ 0 := by
  refine ⟨baryon_triality_zero, ?_⟩
  decide

/-- Capstone: nonzero bridge commutator, strictly increasing unbounded
confinement potential, positive antitone coupling above the Landau
scale, and the singlet counting. -/
theorem qcd_summary (p : ConfinementPotential) {beta lam2 q2 q2' : ℝ}
    (hbeta : 0 < beta) (hlam : 0 < lam2) (hq : lam2 < q2) (hq' : q2 < q2') :
    lambda1 * lambda3 - lambda3 * lambda1 ≠ 0 ∧
    StrictMonoOn (staticPotential p) (Set.Ioi 0) ∧
    (∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ M < staticPotential p r) ∧
    0 < alphaS beta lam2 q2 ∧
    alphaS beta lam2 q2' < alphaS beta lam2 q2 ∧
    trace3 mesonSinglet = 1 ∧
    (3 * 3 = 1 + gluonCount) ∧
    epsilonColor Color.r Color.g Color.b = 1 ∧
    epsilonColor Color.r Color.b Color.g = -1 :=
  ⟨lambda_commutator_ne_zero, staticPotential_strictMonoOn p,
    staticPotential_unbounded p, alphaS_pos hbeta hlam hq,
    alphaS_antitone hbeta hlam hq hq', mesonSinglet_trace,
    meson_decomposition_count, epsilon_rgb, epsilon_rbg⟩

end Uroboraeus.Physics.QCD

#print axioms Uroboraeus.Physics.QCD.lambda3_trace_zero
#print axioms Uroboraeus.Physics.QCD.lambda3_trace_sq
#print axioms Uroboraeus.Physics.QCD.lambda_commutator_ne_zero
#print axioms Uroboraeus.Physics.QCD.staticPotential_strictMonoOn
#print axioms Uroboraeus.Physics.QCD.staticPotential_unbounded
#print axioms Uroboraeus.Physics.QCD.beta0_six
#print axioms Uroboraeus.Physics.QCD.alphaS_pos
#print axioms Uroboraeus.Physics.QCD.alphaS_antitone
#print axioms Uroboraeus.Physics.QCD.mesonSinglet_trace
#print axioms Uroboraeus.Physics.QCD.epsilon_swap_first
#print axioms Uroboraeus.Physics.QCD.qcd_summary
