import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate
import Imscribing.Millennium.StarkClassNumberLink

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

open Algebra

/-!
# The class-number lower bound at d = 2048
-/

namespace Imscribing.Millennium.StarkClassNumberLowerBound

open scoped NumberField nonZeroDivisors
open NumberField
open Algebra
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate
open Imscribing.Millennium.StarkClassNumberLink
open Imscribing.Millennium.ClinkStarkBridge

noncomputable section

def candidateX (af ag n : ℤ) : List ℤ :=
  let vpos := 4190205 * n ^ 2 + 4 * af * ag
  let vneg := 4190205 * n ^ 2 - 4 * af * ag
  let roots (v : ℤ) : List ℤ :=
    if v < 0 then []
    else
      let r := Int.ofNat (Nat.sqrt v.natAbs)
      if r * r ≠ v then []
      else if ((-n - r) % 2 != 0) then []
      else if ((-n + r) % 2 != 0) then []
      else [(-n - r) / 2, (-n + r) / 2]
  roots vpos ++ roots vneg

def hasBoundedGenerator (f g : ℕ × ℕ × ℤ) : Bool :=
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  (List.range (2 * 2046 + 1)).any fun k =>
    let n : ℤ := (k : ℤ) - 2046
    (candidateX af ag n).any fun X =>
      if ag ∣ X - n * Bg then
        let numW := X + n * (Bf + 1)
        let numX := X * Bf + 1047551 * n
        if af ∣ numW ∧ af ∣ numX then
          let np := numW / af
          let Xp := numX / af
          ag ∣ Xp - np * Bg
        else false
      else false

/-- Binary-search square root: the offset `pw` halves each step; the invariant
    is `acc ≤ Nat.sqrt v < acc + pw`. Recursion depth equals the bit count.
    Kernel-evaluated twin of `Nat.sqrt` for the bounded-generator scan:
    `Nat.sqrt` costs ~sqrt(v) kernel steps, the binary search ~2 log2 v. -/
def bsqrtGo (v : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel+1, pw, acc =>
    let half := pw / 2
    let cand := acc + half
    if cand * cand ≤ v then bsqrtGo v fuel half cand
    else bsqrtGo v fuel half acc

def bsqrt (v : Nat) : Nat :=
  let F := 2 * (Nat.log2 v + 2)
  bsqrtGo v F (2 ^ F) 0

theorem bsqrtGo_eq (v : Nat) : ∀ fuel acc, acc ≤ Nat.sqrt v →
    Nat.sqrt v < acc + 2 ^ fuel → bsqrtGo v fuel (2 ^ fuel) acc = Nat.sqrt v := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc h1 h2
    have hac : acc = Nat.sqrt v := by omega
    simp [bsqrtGo, hac]
  | succ f ih =>
    intro acc h1 h2
    have hpow : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by rw [Nat.pow_succ]; omega
    have hhalf : 2 ^ (f + 1) / 2 = 2 ^ f := by rw [hpow]; omega
    simp only [bsqrtGo, hhalf]
    by_cases hc : (acc + 2 ^ f) * (acc + 2 ^ f) ≤ v
    · rw [if_pos hc]
      have hcand : acc + 2 ^ f ≤ Nat.sqrt v := (Nat.le_sqrt (m := acc + 2 ^ f) (n := v)).2 hc
      have hbound : Nat.sqrt v < acc + 2 ^ f + 2 ^ f := by omega
      exact ih (acc + 2 ^ f) hcand hbound
    · rw [if_neg hc]
      have hlt2 : v < (acc + 2 ^ f) * (acc + 2 ^ f) := by omega
      have hgt : Nat.sqrt v < acc + 2 ^ f := (Nat.sqrt_lt (m := v) (n := acc + 2 ^ f)).2 hlt2
      exact ih acc h1 hgt

theorem bsqrt_eq (v : Nat) : bsqrt v = Nat.sqrt v := by
  refine bsqrtGo_eq v (2 * (Nat.log2 v + 2)) 0 ?_ ?_
  · exact Nat.zero_le _
  · have hsq : Nat.sqrt v ≤ v := Nat.sqrt_le_self v
    have hlt : v < 2 ^ (Nat.log2 v + 1) := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · subst h0; decide
      · have hne : v ≠ 0 := Ne.symm (Ne.of_gt h0)
        have hx : ¬ (2 ^ (Nat.log2 v + 1) ≤ v) :=
          (Nat.le_log2 hne (k := Nat.log2 v + 1)).not.mp (by omega)
        omega
    have hsplit : 2 * (Nat.log2 v + 2) = Nat.log2 v + 1 + (Nat.log2 v + 3) := by omega
    have hshift : 2 ^ (Nat.log2 v + 1) ≤ 2 ^ (2 * (Nat.log2 v + 2)) := by
      rw [hsplit, Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.one_le_two_pow (n := Nat.log2 v + 3))
    omega

/-- Kernel-fast twin of `candidateX`: identical list, square-root test by a
    bounded binary search instead of `Nat.sqrt`. -/
def candidateXFast (af ag n : ℤ) : List ℤ :=
  let vpos := 4190205 * n ^ 2 + 4 * af * ag
  let vneg := 4190205 * n ^ 2 - 4 * af * ag
  let roots (v : ℤ) : List ℤ :=
    if v < 0 then []
    else
      let r := Int.ofNat (bsqrt v.natAbs)
      if r * r ≠ v then []
      else if ((-n - r) % 2 != 0) then []
      else if ((-n + r) % 2 != 0) then []
      else [(-n - r) / 2, (-n + r) / 2]
  roots vpos ++ roots vneg

theorem candidateXFast_eq (af ag n : ℤ) :
    candidateXFast af ag n = candidateX af ag n := by
  simp only [candidateXFast, candidateX, bsqrt_eq]

def hasBoundedGeneratorFast (f g : ℕ × ℕ × ℤ) : Bool :=
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  (List.range (2 * 2046 + 1)).any fun k =>
    let n : ℤ := (k : ℤ) - 2046
    (candidateXFast af ag n).any fun X =>
      if ag ∣ X - n * Bg then
        let numW := X + n * (Bf + 1)
        let numX := X * Bf + 1047551 * n
        if af ∣ numW ∧ af ∣ numX then
          let np := numW / af
          let Xp := numX / af
          ag ∣ Xp - np * Bg
        else false
      else false

theorem hasBoundedGeneratorFast_eq (f g : ℕ × ℕ × ℤ) :
    hasBoundedGeneratorFast f g = hasBoundedGenerator f g := by
  simp only [hasBoundedGeneratorFast, hasBoundedGenerator, candidateXFast_eq]

/-- The 64 distinct cycle representatives, as a kernel-computable list. -/
def eds : List (ℕ × ℕ × ℤ) := dedupN (reducedForms.map cycleMin)

/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem masterFast :
    (eds.all (fun e1 =>
      let c1 := cycleMin e1
      eds.all (fun e2 =>
        if decide (c1 = cycleMin e2) then true else !hasBoundedGeneratorFast e1 e2)) = true) := by
  decide +kernel

theorem no_bounded_generator_between_distinct_cycles :
    ∀ f ∈ cycleReps, ∀ g ∈ cycleReps,
      cycleMin f ≠ cycleMin g → hasBoundedGenerator f g = false := by
  intro f hf g hg hne
  have hf' : f ∈ reducedForms.map cycleMin := by
    simpa only [cycleReps, List.mem_toFinset] using hf
  have hg' : g ∈ reducedForms.map cycleMin := by
    simpa only [cycleReps, List.mem_toFinset] using hg
  have hfe : f ∈ eds := (mem_dedupN _ _).mpr hf'
  have hge : g ∈ eds := (mem_dedupN _ _).mpr hg'
  have h1 := masterFast
  simp only [List.all_eq_true] at h1
  have hp2 := h1 f hfe g hge
  simp only [decide_eq_true_eq, if_neg hne, Bool.n'] at hp2
  rw [← hasBoundedGeneratorFast_eq f g]
  exact hp2

def Bcoef (f : ℕ × ℕ × ℤ) : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)

def Xcoef (m n : ℤ) (g : ℕ × ℕ × ℤ) : ℤ := m * (g.1 : ℤ) + n * Bcoef g

lemma algebraMap_smul (m : ℤ) (x : 𝓞 F) :
    algebraMap (𝓞 F) F (m • x) = (m : F) * algebraMap (𝓞 F) F x := by
  calc
    algebraMap (𝓞 F) F (m • x)
      = algebraMap (𝓞 F) F ((algebraMap ℤ (𝓞 F) m : 𝓞 F) * x) := by
        have h : m • x = (algebraMap ℤ (𝓞 F) m : 𝓞 F) * x := by
          calc
            m • x = (m : 𝓞 F) * x := by rw [zsmul_eq_mul]
            _ = (algebraMap ℤ (𝓞 F) m : 𝓞 F) * x := by norm_cast
        rw [h]
      _ = algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) m) * algebraMap (𝓞 F) F x := by
        rw [RingHom.map_mul]
      _ = (m : F) * algebraMap (𝓞 F) F x := by
        have h : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) m) = (m : F) := by
          norm_cast
        rw [h]
        <;> ring_nf

lemma h_omega0 : ∀ (a : ℤ), algebraMap (𝓞 F) F (omegaOCoords a 0) = (a : F) := by
  intro a
  rw [coe_omegaOCoords]
  simp [omegaCoords]
  <;> norm_cast
  <;> simp [Complex.ext_iff]
  <;> norm_num

lemma h_omega1 : ∀ (a : ℤ), algebraMap (𝓞 F) F (omegaOCoords a 1) = ((a : ℤ) : F) + omegaF := by
  intro a
  rw [coe_omegaOCoords]
  simp [omegaCoords]
  <;> norm_cast
  <;> simp [Complex.ext_iff]
  <;> norm_num

lemma hw : omegaF * omegaF = omegaF + (1047551 : F) := by
  have h₁ : omegaF ^ 2 - omegaF = (1047551 : F) := by
    have h₂ : omegaF ^ 2 - omegaF = algebraMap ℚ F (1047551 : ℚ) := by
      simp [omegaF_sq_sub_omegaF]
    have h₃ : algebraMap ℚ F (1047551 : ℚ) = (1047551 : F) := by
      norm_cast
    calc
      omegaF ^ 2 - omegaF = algebraMap ℚ F (1047551 : ℚ) := h₂
      _ = (1047551 : F) := by rw [h₃]
  calc
    omegaF * omegaF = omegaF ^ 2 := by ring
    _ = omegaF + (omegaF ^ 2 - omegaF) := by ring
    _ = omegaF + (1047551 : F) := by rw [h₁]

/-- Coefficient extraction: {1, omegaF} is a ℚ-basis of F, so equality in F of
    elements written with integer 1- and omega-coefficients forces the
    coefficients to agree. -/
lemma coef_eq_of_eq {a b c d : ℤ}
    (h : (a : F) + (b : F) * omegaF = (c : F) + (d : F) * omegaF) :
    a = c ∧ b = d := by
  have hb0 : basisOmega 0 = (1 : F) := by
    rw [basisOmega_apply]
    simp [basisOmegaVec]
  have hb1 : basisOmega 1 = omegaF := by
    rw [basisOmega_apply]
    simp [basisOmegaVec]
  have hw1 : omegaF = basisOmega 1 := hb1.symm
  have sm : ∀ (k : ℤ) (x : F), (k : ℚ) • x = ((k : ℤ) : F) * x := by
    intro k x
    simp [Algebra.smul_def]
  have eL : (a : F) + (b : F) * omegaF
      = (a : ℚ) • (basisOmega 0 : F) + (b : ℚ) • omegaF := by
    rw [hb0, sm a (1 : F), sm b omegaF, mul_one]
  have eR : (c : F) + (d : F) * omegaF
      = (c : ℚ) • (basisOmega 0 : F) + (d : ℚ) • omegaF := by
    rw [hb0, sm c (1 : F), sm d omegaF, mul_one]
  rw [eL, eR] at h
  have hrepr : basisOmega.repr ((a : ℚ) • (basisOmega 0 : F) + (b : ℚ) • omegaF)
      = basisOmega.repr ((c : ℚ) • (basisOmega 0 : F) + (d : ℚ) • omegaF) := by
    rw [h]
  simp only [map_add, map_smul, hw1, basisOmega.repr_self] at hrepr
  have h0 : a = c := by
    have h0c := congrArg (fun v => v 0) hrepr
    simp at h0c
    exact h0c
  have h1 : b = d := by
    have h1c := congrArg (fun v => v 1) hrepr
    simp at h1c
    exact h1c
  exact ⟨h0, h1⟩

lemma coord_equations (f g : ℕ × ℕ × ℤ) (z : F) (_hf : f ∈ reducedForms) (m n m' n' : ℤ)
    (h1 : z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) =
      algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1))
    (h2 : z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
      algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1)) :
    Xcoef m n g * Bcoef f + 1047551 * n =
      (f.1 : ℤ) * (Xcoef m' n' g) ∧
    Xcoef m n g + n * (Bcoef f + 1) = (f.1 : ℤ) * n' := by
  have hcomb : ∀ (a b : ℤ) (x y : 𝓞 F),
      algebraMap (𝓞 F) F (a • x + b • y) =
        (a : F) * algebraMap (𝓞 F) F x + (b : F) * algebraMap (𝓞 F) F y := by
    intro a b x y
    rw [RingHom.map_add, algebraMap_smul, algebraMap_smul]
  -- h1 in basis coordinates: z * f₁ = X + n·ω with X = Xcoef m n g
  have h1x : z * ((f.1 : ℤ) : F) =
      ((Xcoef m n g : ℤ) : F) + (n : F) * omegaF := by
    calc z * ((f.1 : ℤ) : F)
        = z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) := by rw [h_omega0]
      _ = algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [h1]
      _ = ((Xcoef m n g : ℤ) : F) + (n : F) * omegaF := by
            rw [hcomb, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  -- h2 in basis coordinates: z * (B_f + ω) = X' + n'·ω with X' = Xcoef m' n' g
  have h2x : z * (((Bcoef f : ℤ) : F) + omegaF) =
      ((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF := by
    calc z * (((Bcoef f : ℤ) : F) + omegaF)
        = z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [Bcoef, h_omega1]
      _ = algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [h2]
      _ = ((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF := by
            rw [hcomb, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  -- cross-multiplication: (z·f₁)(B_f + ω) = f₁·(z·(B_f + ω))
  have hkey : (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) *
      (((Bcoef f : ℤ) : F) + omegaF) =
      ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) := by
    calc (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) * (((Bcoef f : ℤ) : F) + omegaF)
        = (z * ((f.1 : ℤ) : F)) * (((Bcoef f : ℤ) : F) + omegaF) := by rw [h1x]
      _ = ((f.1 : ℤ) : F) * (z * (((Bcoef f : ℤ) : F) + omegaF)) := by ring
      _ = ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) := by rw [h2x]
  -- expand the left side using ω² = ω + 1047551
  have hexp : (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) *
      (((Bcoef f : ℤ) : F) + omegaF) =
      ((Xcoef m n g * Bcoef f + 1047551 * n : ℤ) : F) +
        ((Xcoef m n g + n * (Bcoef f + 1) : ℤ) : F) * omegaF := by
    push_cast
    linear_combination (n : F) * hw
  have hrhs : ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) =
      (((f.1 : ℤ) * Xcoef m' n' g : ℤ) : F) + (((f.1 : ℤ) * n' : ℤ) : F) * omegaF := by
    push_cast
    ring
  have hcoef : ((Xcoef m n g * Bcoef f + 1047551 * n : ℤ) : F) +
      ((Xcoef m n g + n * (Bcoef f + 1) : ℤ) : F) * omegaF =
      (((f.1 : ℤ) * Xcoef m' n' g : ℤ) : F) + (((f.1 : ℤ) * n' : ℤ) : F) * omegaF := by
    rw [← hexp, ← hrhs]
    exact hkey
  exact coef_eq_of_eq hcoef

/-! ### The positive certificate direction

A pair of reduced forms in the same ideal class admits a multiplier `z` with
`z · I(f) = I(g)`.  Because `ε = 1023 + ω` is a unit of norm 1 with
`ε · ε̄ = 1` and `ε − ε̄ = √4190205`, rescaling `z` by a suitable integral power
`εᵏ` of the unit brings the first scaled generator `z·a_f = X + n·ω` into the
archimedean band `√(a_f a_g) ≤ |ι₁(z·a_f)| < √(a_f a_g) · ε`, which forces the
ω-coordinate `n` into the search window `|n| ≤ 2046`.  The coordinate equations
`coord_equations` then exhibit the four divisibilities the bounded-generator
certificate checks, so the search returns `true`. -/

/-- Class equality yields a nonzero multiplier pair together with the
    `(u, v; w, t)` transfer matrix of determinant `±1`. -/
lemma class_eq_unit_det (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (hclass : classOfForm f hf = classOfForm g hg) :
    ∃ x y : 𝓞 F, x ≠ 0 ∧ y ≠ 0 ∧
      Ideal.span ({x} : Set (𝓞 F)) * formIdeal f = Ideal.span ({y} : Set (𝓞 F)) * formIdeal g ∧
      ∃ u v w t : ℤ,
        (u * t - v * w = 1 ∨ u * t - v * w = -1) ∧
        u • (y * omegaOCoords (g.1 : ℤ) 0) +
          v • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) = x * omegaOCoords (f.1 : ℤ) 0 ∧
        w • (y * omegaOCoords (g.1 : ℤ) 0) +
          t • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) =
            x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 := by
  rcases class_eq_exists f g hf hg hclass with ⟨x, y, hx, hy, hxy⟩
  have hfg := formIdeal_generators_mem f hf
  have hgg := formIdeal_generators_mem g hg
  have hy1 : y * omegaOCoords (g.1 : ℤ) 0 ∈ Ideal.span ({y} : Set (𝓞 F)) * formIdeal g := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords (g.1 : ℤ) 0, hgg.1, rfl⟩
  have hy2 : y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1 ∈
      Ideal.span ({y} : Set (𝓞 F)) * formIdeal g := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1, hgg.2, rfl⟩
  rw [← hxy] at hy1 hy2
  rcases (mem_x_formIdeal f hf x _).mp hy1 with ⟨p, q, hpq⟩
  rcases (mem_x_formIdeal f hf x _).mp hy2 with ⟨r, s, hrs⟩
  have hx1 : x * omegaOCoords (f.1 : ℤ) 0 ∈ Ideal.span ({x} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords (f.1 : ℤ) 0, hfg.1, rfl⟩
  have hx2 : x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 ∈
      Ideal.span ({x} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1, hfg.2, rfl⟩
  rw [hxy] at hx1 hx2
  rcases (mem_x_formIdeal g hg y _).mp hx1 with ⟨u, v, huv⟩
  rcases (mem_x_formIdeal g hg y _).mp hx2 with ⟨w, t, hwt⟩
  have h1 : (u * p + v * r - 1 : ℤ) = 0 ∧ (u * q + v * s : ℤ) = 0 := by
    apply int_scaled_form_li f hf x hx
    rw [← hpq, ← hrs] at huv
    simp only [zsmul_eq_mul] at huv
    calc
      ((u * p + v * r - 1 : ℤ) : 𝓞 F) * (x * omegaOCoords (f.1 : ℤ) 0) +
          ((u * q + v * s : ℤ) : 𝓞 F) * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)
          = u * (p * (x * omegaOCoords (f.1 : ℤ) 0) +
              q * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) +
            v * (r * (x * omegaOCoords (f.1 : ℤ) 0) +
              s * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) -
            x * omegaOCoords (f.1 : ℤ) 0 := by push_cast; ring
      _ = 0 := by rw [huv]; ring
  have h2 : (w * p + t * r : ℤ) = 0 ∧ (w * q + t * s - 1 : ℤ) = 0 := by
    apply int_scaled_form_li f hf x hx
    rw [← hpq, ← hrs] at hwt
    simp only [zsmul_eq_mul] at hwt
    calc
      ((w * p + t * r : ℤ) : 𝓞 F) * (x * omegaOCoords (f.1 : ℤ) 0) +
          ((w * q + t * s - 1 : ℤ) : 𝓞 F) * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)
          = w * (p * (x * omegaOCoords (f.1 : ℤ) 0) +
              q * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) +
            t * (r * (x * omegaOCoords (f.1 : ℤ) 0) +
              s * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) -
            x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 := by push_cast; ring
      _ = 0 := by rw [hwt]; ring
  have hdet : (p * s - q * r) * (u * t - v * w) = 1 := by
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨x, y, hx, hy, hxy, u, v, w, t, ?_, huv, hwt⟩
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- Coordinate image of multiplication by an integer scalar. -/
lemma coords_mul_cast (z : 𝓞 F) (k : ℤ) :
    coords (z * algebraMap ℤ (𝓞 F) k) = (k * (coords z).1, k * (coords z).2) := by
  have h : z * algebraMap ℤ (𝓞 F) k =
      omegaOCoords ((coords z).1 * k) ((coords z).2 * k) := by
    have h1 : z * algebraMap ℤ (𝓞 F) k
        = omegaOCoords (coords z).1 (coords z).2 * omegaOCoords k 0 := by
      nth_rewrite 1 [← coords_spec z]
      rw [← omegaOCoords_zero k]
    rw [omegaOCoords_mul] at h1
    simp only [mul_zero, zero_mul, zero_add, add_zero] at h1
    exact h1
  rw [h, coords_unique _ _ _ rfl, mul_comm (coords z).1 k, mul_comm (coords z).2 k]

/-- Coordinate image of multiplication by the second generator `m + ω`. -/
lemma coords_mul_alpha (z : 𝓞 F) (m : ℤ) :
    coords (z * omegaOCoords m 1) =
      ((coords z).1 * m + 1047551 * (coords z).2,
        (coords z).1 + (coords z).2 * m + (coords z).2) := by
  have h := omegaOCoords_mul (coords z).1 (coords z).2 m 1
  rw [coords_spec z] at h
  rw [h]
  simpa using coords_unique _ _ _ rfl

/-- The norm-ratio relation: `a_f · N(x) = (ut − vw) · a_g · N(y)` for the two
    transfer matrices attached to a class equality, where
    `N(a + b·ω) = a² + ab − 1047551·b²`. -/
lemma norm_ratio_classEq (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (x y : 𝓞 F) (u v w t : ℤ)
    (h1 : u • (y * omegaOCoords (g.1 : ℤ) 0) +
        v • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) = x * omegaOCoords (f.1 : ℤ) 0)
    (h2 : w • (y * omegaOCoords (g.1 : ℤ) 0) +
        t • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) =
          x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) :
    (f.1 : ℤ) * ((coords x).1 ^ 2 + (coords x).1 * (coords x).2 -
        1047551 * (coords x).2 ^ 2) =
      (u * t - v * w) * (g.1 : ℤ) * ((coords y).1 ^ 2 + (coords y).1 * (coords y).2 -
        1047551 * (coords y).2 ^ 2) := by
  classical
  set x₀ := (coords x).1 with hxc
  set x₁ := (coords x).2 with hxs
  set y₀ := (coords y).1 with hyc
  set y₁ := (coords y).2 with hys
  set af := (f.1 : ℤ) with haf
  set ag := (g.1 : ℤ) with hag
  set Bf := ((f.2.1 / 2 : ℕ) : ℤ) with hBf
  set Bg := ((g.2.1 / 2 : ℕ) : ℤ) with hBg
  have hc1 : coords (x * omegaOCoords (f.1 : ℤ) 0) = (af * x₀, af * x₁) := by
    rw [omegaOCoords_zero]
    exact coords_mul_cast x af
  have hc2 : coords (x * omegaOCoords Bf 1) =
      (x₀ * Bf + 1047551 * x₁, x₀ + x₁ * Bf + x₁) := coords_mul_alpha x Bf
  have hc3 : coords (y * omegaOCoords (g.1 : ℤ) 0) = (ag * y₀, ag * y₁) := by
    rw [omegaOCoords_zero]
    exact coords_mul_cast y ag
  have hc4 : coords (y * omegaOCoords Bg 1) =
      (y₀ * Bg + 1047551 * y₁, y₀ + y₁ * Bg + y₁) := coords_mul_alpha y Bg
  have hlinL : coords (u • (y * omegaOCoords (g.1 : ℤ) 0) +
      v • (y * omegaOCoords Bg 1)) =
      (u * (ag * y₀) + v * (y₀ * Bg + 1047551 * y₁),
        u * (ag * y₁) + v * (y₀ + y₁ * Bg + y₁)) := by
    rw [coords_add, coords_smul, coords_smul, hc3, hc4]
  have hlinR : coords (w • (y * omegaOCoords (g.1 : ℤ) 0) +
      t • (y * omegaOCoords Bg 1)) =
      (w * (ag * y₀) + t * (y₀ * Bg + 1047551 * y₁),
        w * (ag * y₁) + t * (y₀ + y₁ * Bg + y₁)) := by
    rw [coords_add, coords_smul, coords_smul, hc3, hc4]
  have e1 : af * x₀ = u * (ag * y₀) + v * (y₀ * Bg + 1047551 * y₁) := by
    have hc := congrArg coords h1
    rw [hc1, hlinL] at hc
    exact (congrArg Prod.fst hc).symm
  have e2 : af * x₁ = u * (ag * y₁) + v * (y₀ + y₁ * Bg + y₁) := by
    have hc := congrArg coords h1
    rw [hc1, hlinL] at hc
    exact (congrArg Prod.snd hc).symm
  have e3 : x₀ * Bf + 1047551 * x₁ = w * (ag * y₀) + t * (y₀ * Bg + 1047551 * y₁) := by
    have hc := congrArg coords h2
    rw [hc2, hlinR] at hc
    exact (congrArg Prod.fst hc).symm
  have e4 : x₀ + x₁ * Bf + x₁ = w * (ag * y₁) + t * (y₀ + y₁ * Bg + y₁) := by
    have hc := congrArg coords h2
    rw [hc2, hlinR] at hc
    exact (congrArg Prod.snd hc).symm
  calc (f.1 : ℤ) * (x₀ ^ 2 + x₀ * x₁ - 1047551 * x₁ ^ 2)
      = af * x₀ * (x₀ + x₁ * Bf + x₁) - af * x₁ * (x₀ * Bf + 1047551 * x₁) := by ring
    _ = (u * (ag * y₀) + v * (y₀ * Bg + 1047551 * y₁)) *
          (w * (ag * y₁) + t * (y₀ + y₁ * Bg + y₁)) -
        (u * (ag * y₁) + v * (y₀ + y₁ * Bg + y₁)) *
          (w * (ag * y₀) + t * (y₀ * Bg + 1047551 * y₁)) := by
          rw [e1, e4, e2, e3]
    _ = (u * t - v * w) * ag * (y₀ ^ 2 + y₀ * y₁ - 1047551 * y₁ ^ 2) := by ring

/-- Archimedean band: for every positive real `t` there is an integral power of
    `epsilonReal 2048` (which is `> 1`) landing in `[t, t·ε)`. -/
lemma exists_unit_band (t : ℝ) (ht : 0 < t) :
    ∃ k : ℤ, t ≤ epsilonReal 2048 ^ k ∧ epsilonReal 2048 ^ k < t * epsilonReal 2048 := by
  have hE1 : 1 < epsilonReal 2048 := one_lt_epsilonReal 2048 (by norm_num)
  have hE0 : 0 < epsilonReal 2048 := lt_trans zero_lt_one hE1
  have hlogE : 0 < Real.log (epsilonReal 2048) := Real.log_pos hE1
  refine ⟨Int.ceil (Real.log t / Real.log (epsilonReal 2048)), ?_, ?_⟩
  · rw [Real.le_zpow_iff_log_le ht hE0]
    exact (div_le_iff₀ hlogE).mp (Int.le_ceil (Real.log t / Real.log (epsilonReal 2048)))
  · rw [Real.zpow_lt_iff_lt_log hE0 (mul_pos ht hE0),
      Real.log_mul (ne_of_gt ht) (ne_of_gt hE0)]
    have h1 := Int.ceil_lt_add_one (Real.log t / Real.log (epsilonReal 2048))
    have h2 : (Real.log t / Real.log (epsilonReal 2048) + 1) * Real.log (epsilonReal 2048)
        = Real.log t + Real.log (epsilonReal 2048) := by
      field_simp
    have h3 : (Int.ceil (Real.log t / Real.log (epsilonReal 2048)) : ℝ) *
        Real.log (epsilonReal 2048) < (Real.log t / Real.log (epsilonReal 2048) + 1) *
        Real.log (epsilonReal 2048) := by
      exact mul_lt_mul_of_pos_right h1 hlogE
    linarith

/-- Both real embeddings are injective (they are ring homomorphisms out of the
    field `F`). -/
lemma realEmbedding_inj (φ : F →+* ℝ) : Function.Injective φ := by
  have h0 : ∀ z : F, φ z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    have h1 : φ (z * z⁻¹) = φ z * φ z⁻¹ := map_mul φ z z⁻¹
    rw [mul_inv_cancel₀ hne, map_one] at h1
    rw [hz, zero_mul] at h1
    exact one_ne_zero h1
  intro a b h
  have h2 : φ (a - b) = 0 := by rw [map_sub, h, sub_self]
  have h3 : a - b = 0 := h0 _ h2
  exact sub_eq_zero.mp h3

/-- The product of the two real embeddings on `a + b·ω`. -/
lemma emb_prod_emb_omegaCoords (a b : ℤ) :
    real_embedding_F (omegaCoords a b) * realEmbeddingConj (omegaCoords a b)
      = (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) - 1047551 * (b : ℝ) ^ 2 := by
  have h1 : real_embedding_F (omegaCoords a b)
      = (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 4190205) / 2) := by
    simp only [omegaCoords, map_add, map_mul, realEmbedding_intCast, realEmbedding_omegaF]
  have h2 : realEmbeddingConj (omegaCoords a b)
      = (a : ℝ) + (b : ℝ) * ((1 - Real.sqrt 4190205) / 2) := by
    simp only [omegaCoords, map_add, map_mul, realEmbeddingConj_intCast,
      realEmbeddingConj_omegaF]
  have hω1 : ((1 + Real.sqrt 4190205) / 2) + ((1 - Real.sqrt 4190205) / 2) = 1 := by ring
  have hs : Real.sqrt 4190205 ^ 2 = 4190205 := Real.sq_sqrt (by norm_num)
  have hω2 : ((1 + Real.sqrt 4190205) / 2) * ((1 - Real.sqrt 4190205) / 2) = -1047551 := by
    have hq : ((1 + Real.sqrt 4190205) / 2) * ((1 - Real.sqrt 4190205) / 2)
        = (1 - Real.sqrt 4190205 ^ 2) / 4 := by ring
    rw [hq, hs]
    norm_num
  calc real_embedding_F (omegaCoords a b) * realEmbeddingConj (omegaCoords a b)
      = ((a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 4190205) / 2)) *
        ((a : ℝ) + (b : ℝ) * ((1 - Real.sqrt 4190205) / 2)) := by rw [h1, h2]
    _ = (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) *
          (((1 + Real.sqrt 4190205) / 2) + ((1 - Real.sqrt 4190205) / 2)) +
        (b : ℝ) ^ 2 * (((1 + Real.sqrt 4190205) / 2) * ((1 - Real.sqrt 4190205) / 2)) := by ring
    _ = (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) - 1047551 * (b : ℝ) ^ 2 := by rw [hω1, hω2]; ring

/-- The coordinate description of an element of `𝓞 F` inside `F`. -/
lemma coe_eq_omegaCoords (z : 𝓞 F) :
    (algebraMap (𝓞 F) F) z = omegaCoords (coords z).1 (coords z).2 := by
  rw [← coe_omegaOCoords, coords_spec z]

/-- Closed form of `epsilonReal 2048`. -/
lemma epsReal_2048_val : epsilonReal 2048 = (2047 + Real.sqrt 4190205) / 2 := by
  unfold epsilonReal
  have h : (((2048 : ℕ) : ℝ) - 3) * (((2048 : ℕ) : ℝ) + 1) = 4190205 := by norm_num
  rw [h]
  norm_num

/-- Closed form of `epsilonConjReal 2048`. -/
lemma epsConjReal_2048_val : epsilonConjReal 2048 = (2047 - Real.sqrt 4190205) / 2 := by
  unfold epsilonConjReal
  have h : (((2048 : ℕ) : ℝ) - 3) * (((2048 : ℕ) : ℝ) + 1) = 4190205 := by norm_num
  rw [h]
  norm_num

/-! ### The unconditional direction

Forms in the same class always admit a bounded generator: the multiplier `z`
can be rescaled by an integral power of the fundamental unit so that the first
scaled generator lands in the archimedean band, which pins the omega
coordinate into the search window. -/

/-- The two syntactic forms of an integer scalar in `F` agree. -/
lemma intCast_algebraMap (z : ℤ) : ((z : ℤ) : F) = algebraMap ℤ F z :=
  (map_intCast (algebraMap ℤ F) z).symm

/-- `algebraMap (𝓞 F) F` kills only `0`. -/
lemma algebraMap_eq_zero {z : 𝓞 F} (h : (algebraMap (𝓞 F) F) z = 0) : z = 0 := by
  have h1 : real_embedding_F (omegaCoords (coords z).1 (coords z).2) = 0 := by
    rw [← coe_eq_omegaCoords, h, map_zero]
  have h2 : realEmbeddingConj (omegaCoords (coords z).1 (coords z).2) = 0 := by
    rw [← coe_eq_omegaCoords, h, map_zero]
  have h1r : ((coords z).1 : ℝ) + ((coords z).2 : ℝ) * ((1 + Real.sqrt 4190205 : ℝ) / 2) = 0 := by
    simpa [omegaCoords, realEmbedding_intCast, realEmbedding_omegaF] using h1
  have h2r : ((coords z).1 : ℝ) + ((coords z).2 : ℝ) * ((1 - Real.sqrt 4190205 : ℝ) / 2) = 0 := by
    simpa [omegaCoords, realEmbeddingConj_intCast, realEmbeddingConj_omegaF] using h2
  have hAB : ((1 + Real.sqrt 4190205 : ℝ) / 2) - ((1 - Real.sqrt 4190205 : ℝ) / 2)
      = Real.sqrt 4190205 := by ring
  have hABe : ((coords z).2 : ℝ) * Real.sqrt 4190205 = 0 := by
    have hsub : ((coords z).2 : ℝ) * ((1 + Real.sqrt 4190205 : ℝ) / 2)
        - ((coords z).2 : ℝ) * ((1 - Real.sqrt 4190205 : ℝ) / 2) = 0 := by
      linarith
    rwa [← mul_sub, hAB] at hsub
  have hpos : (0:ℝ) < Real.sqrt 4190205 := Real.sqrt_pos.mpr (by norm_num)
  rcases mul_eq_zero.mp hABe with hc2 | hc2
  · have hc1 : ((coords z).1 : ℝ) = 0 := by linarith
    have hcz : coords z = (0, 0) :=
      Prod.ext (by exact_mod_cast hc1) (by exact_mod_cast hc2)
    have hspec := coords_spec z
    rw [hcz] at hspec
    rw [← hspec, omegaOCoords_zero, map_zero]
  · exact absurd hc2 hpos.ne'

/-- Integer scalars under the two real embeddings. -/
lemma realEmbedding_int (z : ℤ) : real_embedding_F ((z : ℤ) : F) = (z : ℝ) := by
  rw [intCast_algebraMap, realEmbedding_intCast]

lemma realEmbeddingConj_int (z : ℤ) : realEmbeddingConj ((z : ℤ) : F) = (z : ℝ) := by
  rw [intCast_algebraMap, realEmbeddingConj_intCast]

/-- The fundamental unit acts on the first real embedding by `εᵏ`. -/
lemma realemb_epsilonUnit_zpow (k : ℤ) :
    real_embedding_F (algebraMap (𝓞 F) F
      ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F)) = epsilonReal 2048 ^ k := by
  have hgen : real_embedding_F (algebraMap (𝓞 F) F ((epsilonUnit : (𝓞 F)ˣ) : 𝓞 F))
      = epsilonReal 2048 := by
    rw [epsilonUnit_val, coe_epsilonO, realEmbedding_epsilonF]
  have hmap := MonoidHom.map_zpow
    ({ toFun := fun u : (𝓞 F)ˣ => real_embedding_F (algebraMap (𝓞 F) F (u : 𝓞 F))
       map_one' := by simp
       map_mul' := by
         intro a b
         rw [Units.val_mul, map_mul, map_mul] } :
      (𝓞 F)ˣ →* ℝ) epsilonUnit k
  rw [← hgen]
  exact hmap

/-- The fundamental unit acts on the conjugate embedding by `ε̄ᵏ`. -/
lemma realembConj_epsilonUnit_zpow (k : ℤ) :
    realEmbeddingConj (algebraMap (𝓞 F) F
      ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F)) = epsilonConjReal 2048 ^ k := by
  have hgen : realEmbeddingConj (algebraMap (𝓞 F) F ((epsilonUnit : (𝓞 F)ˣ) : 𝓞 F))
      = epsilonConjReal 2048 := by
    rw [epsilonUnit_val, coe_epsilonO, realEmbeddingConj_epsilonF]
  have hmap := MonoidHom.map_zpow
    ({ toFun := fun u : (𝓞 F)ˣ => realEmbeddingConj (algebraMap (𝓞 F) F (u : 𝓞 F))
       map_one' := by simp
       map_mul' := by
         intro a b
         rw [Units.val_mul, map_mul, map_mul] } :
      (𝓞 F)ˣ →* ℝ) epsilonUnit k
  rw [← hgen]
  exact hmap

/-- `ε · ε̄ = 1` under the two embeddings, for every integral power. -/
lemma epsilonUnit_zpow_norm (k : ℤ) :
    real_embedding_F (algebraMap (𝓞 F) F
      ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F)) *
      realEmbeddingConj (algebraMap (𝓞 F) F
      ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
  rw [realemb_epsilonUnit_zpow, realembConj_epsilonUnit_zpow]
  have hne : epsilonReal 2048 ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (one_lt_epsilonReal 2048 (by norm_num)))
  have hE : epsilonConjReal 2048 = (epsilonReal 2048)⁻¹ := by
    have h1 := epsilonReal_mul_conj 2048 (by norm_num : (4 : ℕ) ≤ 2048)
    rw [mul_comm] at h1
    exact eq_inv_of_mul_eq_one_left h1
  rw [hE, inv_zpow]
  exact mul_inv_cancel₀ (zpow_ne_zero k hne)

/-- Divide a scaled membership equation through by `y` in `F`. -/
lemma hcomb_F (x y g1 g2 f1 : 𝓞 F) (u v : ℤ)
    (huv : u • (y * g1) + v • (y * g2) = x * f1)
    (hy : (algebraMap (𝓞 F) F) y ≠ 0) (z : F)
    (hz : z * (algebraMap (𝓞 F) F) y = (algebraMap (𝓞 F) F) x) :
    z * (algebraMap (𝓞 F) F) f1 =
      (algebraMap (𝓞 F) F) (u • g1 + v • g2) := by
  have h1 := congrArg (algebraMap (𝓞 F) F) huv
  simp only [map_add, algebraMap_smul, map_mul] at h1
  rw [map_add, algebraMap_smul, algebraMap_smul]
  apply mul_left_cancel₀ hy
  calc (algebraMap (𝓞 F) F) y * (z * (algebraMap (𝓞 F) F) f1)
      = (algebraMap (𝓞 F) F) y * z * (algebraMap (𝓞 F) F) f1 := by ring
    _ = (z * (algebraMap (𝓞 F) F) y) * (algebraMap (𝓞 F) F) f1 := by
          rw [mul_comm ((algebraMap (𝓞 F) F) y) z]
    _ = (algebraMap (𝓞 F) F) x * (algebraMap (𝓞 F) F) f1 := by rw [hz]
    _ = (u : F) * ((algebraMap (𝓞 F) F) y * (algebraMap (𝓞 F) F) g1)
          + (v : F) * ((algebraMap (𝓞 F) F) y * (algebraMap (𝓞 F) F) g2) := h1.symm
    _ = (algebraMap (𝓞 F) F) y * ((u : F) * (algebraMap (𝓞 F) F) g1
          + (v : F) * (algebraMap (𝓞 F) F) g2) := by
        ring

/-- Root extraction: if `(2X+n)² = v ≥ 0` then `X` is produced by the
    candidate roots list for `v`. -/
lemma roots_mem_aux (n X v : ℤ) (hv : 0 ≤ v) (hX : (2 * X + n) ^ 2 = v) :
    X ∈ (let r := Int.ofNat (Nat.sqrt v.natAbs)
         if r * r ≠ v then []
         else if ((-n - r) % 2 != 0) then []
         else if ((-n + r) % 2 != 0) then []
         else [(-n - r) / 2, (-n + r) / 2]) := by
  simp only []
  have hnat : v.natAbs = (2 * X + n).natAbs * (2 * X + n).natAbs := by
    rw [← hX, pow_two, Int.natAbs_mul]
  have hsqr : Nat.sqrt v.natAbs = (2 * X + n).natAbs := by
    rw [hnat]; exact Nat.sqrt_eq _
  obtain he | he := Int.natAbs_eq (2 * X + n)
  · have hrEq : Int.ofNat (Nat.sqrt v.natAbs) = 2 * X + n := by
      rw [hsqr]; exact he.symm
    rw [hrEq]
    rw [if_neg (not_not_intro (by rw [← hX, pow_two]))]
    rw [if_neg (by
      have hz : (-n - (2 * X + n)) % 2 = 0 := by omega
      simp [hz])]
    rw [if_neg (by
      have hz : (-n + (2 * X + n)) % 2 = 0 := by omega
      simp [hz])]
    right
    have hlist : (-n + (2 * X + n)) / 2 = X := by omega
    rw [hlist]
    exact List.mem_singleton_self X
  · have hrEq : Int.ofNat (Nat.sqrt v.natAbs) = -(2 * X + n) := by
      rw [hsqr]
      have h10 := congrArg Neg.neg he.symm
      simp only [neg_neg] at h10
      exact h10
    rw [hrEq]
    rw [if_neg (not_not_intro (by rw [← hX, pow_two]; ring))]
    rw [if_neg (by
      intro hc
      have hz : (-n - -(2 * X + n)) % 2 = 0 := by omega
      rw [hz] at hc
      exact absurd hc (by decide))]
    rw [if_neg (by
      intro hc
      have hz : (-n + -(2 * X + n)) % 2 = 0 := by omega
      rw [hz] at hc
      exact absurd hc (by decide))]
    have hlist : (-n - -(2 * X + n)) / 2 = X := by omega
    rw [hlist]
    exact List.mem_cons_self

/-- Unconditional positive certificate: two reduced forms in the same class
    always admit a bounded generator. -/
theorem hasBoundedGenerator_of_classEq (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms)
    (hg : g ∈ reducedForms) (hclass : classOfForm f hf = classOfForm g hg) :
    hasBoundedGenerator f g = true := by
  classical
  -- basic bounds
  have haf : (0:ℤ) < (f.1 : ℤ) := by exact_mod_cast (leading_pos f hf)
  have hag : (0:ℤ) < (g.1 : ℤ) := by exact_mod_cast (leading_pos g hg)
  have haf0 : (f.1 : ℤ) ≠ 0 := ne_of_gt haf
  have hag0 : (g.1 : ℤ) ≠ 0 := ne_of_gt hag
  have hsD : Nat.sqrt D = 2046 := by rw [← s_eq_sqrt]; rfl
  have hafle : (f.1 : ℤ) ≤ 2045 := by
    have h1 := holobound f hf
    have h2 : (f.1 : ℤ) < ((Nat.sqrt D : ℕ) : ℤ) := by exact_mod_cast h1
    rw [hsD] at h2
    omega
  have hagle : (g.1 : ℤ) ≤ 2045 := by
    have h1 := holobound g hg
    have h2 : (g.1 : ℤ) < ((Nat.sqrt D : ℕ) : ℤ) := by exact_mod_cast h1
    rw [hsD] at h2
    omega
  -- unpack the class equality
  obtain ⟨x, y, hx, hy, hxy, u, v, w, t, hdet, huv, hwt⟩ :=
    class_eq_unit_det f g hf hg hclass
  -- the embeddings never vanish on x and y
  have hyF : (algebraMap (𝓞 F) F) y ≠ 0 := fun hc => hy (algebraMap_eq_zero hc)
  have hxF : (algebraMap (𝓞 F) F) x ≠ 0 := fun hc => hx (algebraMap_eq_zero hc)
  have hιy : real_embedding_F ((algebraMap (𝓞 F) F) y) ≠ 0 :=
    fun hc => hyF (realEmbedding_inj real_embedding_F (by rw [hc, map_zero]))
  have hιCy : realEmbeddingConj ((algebraMap (𝓞 F) F) y) ≠ 0 :=
    fun hc => hyF (realEmbedding_inj realEmbeddingConj (by rw [hc, map_zero]))
  have hιyy : real_embedding_F ((algebraMap (𝓞 F) F) y) *
      realEmbeddingConj ((algebraMap (𝓞 F) F) y) ≠ 0 := mul_ne_zero hιy hιCy
  -- coordinate-to-embedding bridge for the norm form
  have hNx : ((coords x).1 : ℝ) ^ 2 + ((coords x).1 : ℝ) * ((coords x).2 : ℝ)
      - 1047551 * ((coords x).2 : ℝ) ^ 2
      = real_embedding_F ((algebraMap (𝓞 F) F) x) *
        realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    rw [coe_eq_omegaCoords, emb_prod_emb_omegaCoords]
  have hNy : ((coords y).1 : ℝ) ^ 2 + ((coords y).1 : ℝ) * ((coords y).2 : ℝ)
      - 1047551 * ((coords y).2 : ℝ) ^ 2
      = real_embedding_F ((algebraMap (𝓞 F) F) y) *
        realEmbeddingConj ((algebraMap (𝓞 F) F) y) := by
    rw [coe_eq_omegaCoords, emb_prod_emb_omegaCoords]
  -- divide through by y
  set z₀ : F := (algebraMap (𝓞 F) F) x / (algebraMap (𝓞 F) F) y with hz₀def
  have hz₀y : z₀ * (algebraMap (𝓞 F) F) y = (algebraMap (𝓞 F) F) x := by
    rw [hz₀def]
    exact div_mul_cancel₀ _ hyF
  have h1₀ := hcomb_F x y (omegaOCoords (g.1 : ℤ) 0)
      (omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) (omegaOCoords (f.1 : ℤ) 0) u v huv hyF z₀ hz₀y
  have h2₀ := hcomb_F x y (omegaOCoords (g.1 : ℤ) 0)
      (omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1)
      (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) w t hwt hyF z₀ hz₀y
  have hnr := norm_ratio_classEq f g hf hg x y u v w t huv hwt
  set s : ℤ := u * t - v * w with hs_def
  -- the norm relation in ℝ
  have hnrR : ((f.1 : ℤ) : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) x) *
      realEmbeddingConj ((algebraMap (𝓞 F) F) x))
      = (s : ℝ) * ((g.1 : ℤ) : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) y) *
          realEmbeddingConj ((algebraMap (𝓞 F) F) y)) := by
    rw [← hNx, ← hNy]
    exact_mod_cast hnr
  -- the archimedean band
  set C2 : ℝ := ((f.1 : ℤ) : ℝ) * ((g.1 : ℤ) : ℝ) with hC2_def
  have hC2pos : (0:ℝ) < C2 := by rw [hC2_def]; exact_mod_cast (mul_pos haf hag)
  set C : ℝ := |real_embedding_F (z₀ * ((f.1 : ℤ) : F))| with hC_def
  have hz₀ne : z₀ ≠ 0 := by
    intro hc
    exact hxF (by rw [← hz₀y, hc, zero_mul])
  have hz₀ιne : real_embedding_F (z₀ * ((f.1 : ℤ) : F)) ≠ 0 := by
    intro hc
    rw [map_mul, realEmbedding_int, mul_eq_zero] at hc
    rcases hc with hc | hc
    · exact hz₀ne (realEmbedding_inj real_embedding_F (by rw [hc, map_zero]))
    · exact absurd hc (by exact_mod_cast haf0)
  have hCpos : (0:ℝ) < C := by
    rw [hC_def]
    exact abs_pos.mpr hz₀ιne
  obtain ⟨k, hk1, hk2⟩ := exists_unit_band (Real.sqrt C2 / C)
    (div_pos (Real.sqrt_pos.mpr hC2pos) hCpos)
  -- rescale the multiplier by εᵏ
  set xu : 𝓞 F := ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F) * x with hxu_def
  have hspan : Ideal.span ({xu} : Set (𝓞 F))
      = Ideal.span ({x} : Set (𝓞 F)) := by
    rw [hxu_def, le_antisymm_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F), mul_comm _ _⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      refine ⟨Units.val ((epsilonUnit ^ (k : ℤ))⁻¹ : (𝓞 F)ˣ), ?_⟩
      rw [mul_assoc, mul_comm x (Units.val ((epsilonUnit ^ (k : ℤ))⁻¹ : (𝓞 F)ˣ)), ← mul_assoc,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hgfx1 : xu * omegaOCoords (f.1 : ℤ) 0
      ∈ Ideal.span ({xu} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords (f.1 : ℤ) 0, (formIdeal_generators_mem f hf).1, rfl⟩
  rw [hspan, hxy] at hgfx1
  obtain ⟨u', v', huv'⟩ := (mem_x_formIdeal g hg y _).mp hgfx1
  have hgfx2 : xu * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1
      ∈ Ideal.span ({xu} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1, (formIdeal_generators_mem f hf).2, rfl⟩
  rw [hspan, hxy] at hgfx2
  obtain ⟨w', t', hwt'⟩ := (mem_x_formIdeal g hg y _).mp hgfx2
  -- the rescaled multiplier and its coordinate equations
  set z' : F := (algebraMap (𝓞 F) F) xu / (algebraMap (𝓞 F) F) y with hz'def
  have hz'y : z' * (algebraMap (𝓞 F) F) y = (algebraMap (𝓞 F) F) xu := by
    rw [hz'def]
    exact div_mul_cancel₀ _ hyF
  have hz'yC : realEmbeddingConj z' * realEmbeddingConj ((algebraMap (𝓞 F) F) y)
      = realEmbeddingConj ((algebraMap (𝓞 F) F) xu) := by
    rw [hz'def, map_div₀]
    exact div_mul_cancel₀ _ hιCy
  have h1' := hcomb_F xu y (omegaOCoords (g.1 : ℤ) 0)
      (omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) (omegaOCoords (f.1 : ℤ) 0) u' v' huv' hyF z' hz'y
  have h2' := hcomb_F xu y (omegaOCoords (g.1 : ℤ) 0)
      (omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1)
      (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) w' t' hwt' hyF z' hz'y
  obtain ⟨heq1', heq2'⟩ := coord_equations f g z' hf u' v' w' t' h1' h2'
  have heq1r : Xcoef u' v' g * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * v'
      = (f.1 : ℤ) * Xcoef w' t' g := heq1'
  have heq2r : Xcoef u' v' g + v' * (((f.2.1 / 2 : ℕ) : ℤ) + 1)
      = (f.1 : ℤ) * t' := heq2'
  -- z' is the unit-rescaled z₀
  have hz'eq : z' = (algebraMap (𝓞 F) F
      ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F)) * z₀ := by
    rw [hz'def, hxu_def, map_mul, hz₀def]
    field_simp [hyF]
  have hz₀ι : real_embedding_F (z₀ * ((f.1 : ℤ) : F))
      = real_embedding_F z₀ * ((f.1 : ℤ) : ℝ) := by
    rw [map_mul, realEmbedding_int]
  have e1 : real_embedding_F (z' * ((f.1 : ℤ) : F))
      = epsilonReal 2048 ^ k * real_embedding_F (z₀ * ((f.1 : ℤ) : F)) := by
    rw [hz'eq, map_mul, map_mul, realemb_epsilonUnit_zpow, realEmbedding_int, hz₀ι]
    ring
  have hEpos : (0:ℝ) < epsilonReal 2048 :=
    lt_trans zero_lt_one (one_lt_epsilonReal 2048 (by norm_num))
  have hCk : C * epsilonReal 2048 ^ k
      = |real_embedding_F (z' * ((f.1 : ℤ) : F))| := by
    rw [e1, abs_mul, abs_of_pos (zpow_pos hEpos k), hC_def]
    ring
  have hb1 : Real.sqrt C2 ≤ |real_embedding_F (z' * ((f.1 : ℤ) : F))| := by
    rw [← hCk]
    have h1 : C * (Real.sqrt C2 / C) = Real.sqrt C2 := by
      field_simp
    calc Real.sqrt C2 = C * (Real.sqrt C2 / C) := h1.symm
      _ ≤ C * epsilonReal 2048 ^ k := mul_le_mul_of_nonneg_left hk1 hCpos.le
  have hb2 : |real_embedding_F (z' * ((f.1 : ℤ) : F))|
      < Real.sqrt C2 * epsilonReal 2048 := by
    rw [← hCk]
    calc C * epsilonReal 2048 ^ k
        < C * (Real.sqrt C2 / C * epsilonReal 2048) :=
          mul_lt_mul_of_pos_left hk2 hCpos
      _ = Real.sqrt C2 * epsilonReal 2048 := by
          rw [← mul_assoc C (Real.sqrt C2 / C) (epsilonReal 2048),
            mul_div_cancel₀ (Real.sqrt C2) (ne_of_gt hCpos)]
  -- the norm identity ι·ῑ = s·a_g·a_f for the rescaled multiplier
  have hIexu : real_embedding_F ((algebraMap (𝓞 F) F) xu)
      = epsilonReal 2048 ^ k * real_embedding_F ((algebraMap (𝓞 F) F) x) := by
    rw [hxu_def, map_mul, map_mul, realemb_epsilonUnit_zpow]
  have hCexu : realEmbeddingConj ((algebraMap (𝓞 F) F) xu)
      = epsilonConjReal 2048 ^ k * realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    rw [hxu_def, map_mul, map_mul, realembConj_epsilonUnit_zpow]
  have hxuNx : real_embedding_F ((algebraMap (𝓞 F) F) xu) *
      realEmbeddingConj ((algebraMap (𝓞 F) F) xu)
      = real_embedding_F ((algebraMap (𝓞 F) F) x) *
        realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    have h1 : (epsilonReal 2048 ^ k) * (epsilonConjReal 2048 ^ k) = 1 := by
      rw [← realemb_epsilonUnit_zpow, ← realembConj_epsilonUnit_zpow]
      exact epsilonUnit_zpow_norm k
    rw [hIexu, hCexu]
    calc (epsilonReal 2048 ^ k * real_embedding_F ((algebraMap (𝓞 F) F) x)) *
        (epsilonConjReal 2048 ^ k * realEmbeddingConj ((algebraMap (𝓞 F) F) x))
        = (epsilonReal 2048 ^ k * epsilonConjReal 2048 ^ k) *
          (real_embedding_F ((algebraMap (𝓞 F) F) x) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) x)) := by ring
      _ = real_embedding_F ((algebraMap (𝓞 F) F) x) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by rw [h1, one_mul]
  have hN2 : real_embedding_F (z' * ((f.1 : ℤ) : F)) *
      realEmbeddingConj (z' * ((f.1 : ℤ) : F))
      = (s : ℝ) * ((g.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ) := by
    have e1' : real_embedding_F (z' * ((f.1 : ℤ) : F))
        = real_embedding_F z' * ((f.1 : ℤ) : ℝ) := by
      rw [map_mul, realEmbedding_int]
    have e2' : realEmbeddingConj (z' * ((f.1 : ℤ) : F))
        = realEmbeddingConj z' * ((f.1 : ℤ) : ℝ) := by
      rw [map_mul, realEmbeddingConj_int]
    apply mul_left_cancel₀ hιyy
    calc (real_embedding_F ((algebraMap (𝓞 F) F) y) *
          realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
        (real_embedding_F (z' * ((f.1 : ℤ) : F)) *
          realEmbeddingConj (z' * ((f.1 : ℤ) : F)))
        = (real_embedding_F z' * real_embedding_F ((algebraMap (𝓞 F) F) y)) *
            (realEmbeddingConj z' * realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
          (((f.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ)) := by rw [e1', e2']; ring
      _ = (real_embedding_F (z' * ((algebraMap (𝓞 F) F) y)) *
            realEmbeddingConj (z' * ((algebraMap (𝓞 F) F) y))) *
          (((f.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ)) := by rw [map_mul, map_mul]
      _ = (real_embedding_F ((algebraMap (𝓞 F) F) xu) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) xu)) *
          (((f.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ)) := by rw [hz'y]
      _ = (real_embedding_F ((algebraMap (𝓞 F) F) x) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) x)) *
          (((f.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ)) := by rw [hxuNx]
      _ = (real_embedding_F ((algebraMap (𝓞 F) F) y) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
          ((s : ℝ) * ((g.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ)) := by
          have h1' : real_embedding_F ((algebraMap (𝓞 F) F) x) *
              realEmbeddingConj ((algebraMap (𝓞 F) F) x) * ((f.1 : ℤ) : ℝ)
              = (s : ℝ) * ((g.1 : ℤ) : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) y) *
                  realEmbeddingConj ((algebraMap (𝓞 F) F) y)) := by
            rw [mul_comm]; exact hnrR
          calc _ = (real_embedding_F ((algebraMap (𝓞 F) F) x) *
                realEmbeddingConj ((algebraMap (𝓞 F) F) x) * ((f.1 : ℤ) : ℝ)) *
              ((f.1 : ℤ) : ℝ) := by ring
            _ = (s : ℝ) * ((g.1 : ℤ) : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) y) *
                  realEmbeddingConj ((algebraMap (𝓞 F) F) y)) * ((f.1 : ℤ) : ℝ) := by rw [h1']
            _ = (real_embedding_F ((algebraMap (𝓞 F) F) y) *
                  realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
                ((s : ℝ) * ((g.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ)) := by ring
  -- F-coordinates of z'·a_f and the two embeddings
  have h1xF : z' * ((f.1 : ℤ) : F) =
      ((Xcoef u' v' g : ℤ) : F) + (v' : F) * omegaF := by
    calc z' * ((f.1 : ℤ) : F)
        = z' * (algebraMap (𝓞 F) F) (omegaOCoords (f.1 : ℤ) 0) := by rw [h_omega0]
      _ = (algebraMap (𝓞 F) F) (u' • omegaOCoords (g.1 : ℤ) 0 +
            v' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := h1'
      _ = ((Xcoef u' v' g : ℤ) : F) + (v' : F) * omegaF := by
            rw [RingHom.map_add, algebraMap_smul, algebraMap_smul, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  have h1re : real_embedding_F (z' * ((f.1 : ℤ) : F))
      = (Xcoef u' v' g : ℝ) + (v' : ℝ) * ((1 + Real.sqrt 4190205) / 2) := by
    rw [h1xF]
    simp only [map_add, map_mul, realEmbedding_int, realEmbedding_omegaF]
  have h1cj : realEmbeddingConj (z' * ((f.1 : ℤ) : F))
      = (Xcoef u' v' g : ℝ) + (v' : ℝ) * ((1 - Real.sqrt 4190205) / 2) := by
    rw [h1xF]
    simp only [map_add, map_mul, realEmbeddingConj_int, realEmbeddingConj_omegaF]
  have hN1 : real_embedding_F (z' * ((f.1 : ℤ) : F)) *
      realEmbeddingConj (z' * ((f.1 : ℤ) : F))
      = (Xcoef u' v' g : ℝ) ^ 2 + (Xcoef u' v' g : ℝ) * (v' : ℝ)
          - 1047551 * (v' : ℝ) ^ 2 := by
    have hsum : ((1 + Real.sqrt 4190205 : ℝ) / 2) + ((1 - Real.sqrt 4190205) / 2) = 1 := by
      ring
    have hprod : ((1 + Real.sqrt 4190205 : ℝ) / 2) * ((1 - Real.sqrt 4190205) / 2)
        = -1047551 := by
      have hsD2 : Real.sqrt 4190205 ^ 2 = 4190205 := Real.sq_sqrt (by norm_num)
      have hq : ((1 + Real.sqrt 4190205 : ℝ) / 2) * ((1 - Real.sqrt 4190205) / 2)
          = (1 - Real.sqrt 4190205 ^ 2) / 4 := by ring
      rw [hq, hsD2]
      norm_num
    rw [h1re, h1cj]
    linear_combination ((Xcoef u' v' g : ℝ) * (v' : ℝ)) * hsum
      + ((v' : ℝ) ^ 2) * hprod
  -- |ι·ῑ| = a_f·a_g and the conjugate bound
  have hprodabs : |real_embedding_F (z' * ((f.1 : ℤ) : F)) *
      realEmbeddingConj (z' * ((f.1 : ℤ) : F))| = C2 := by
    rw [hN2, abs_mul]
    rcases hdet with hs1 | hs1
    · rw [hs1]
      simp [hC2_def,
        abs_of_pos (by exact_mod_cast haf : (0:ℝ) < ((f.1:ℤ):ℝ)),
        abs_of_pos (by exact_mod_cast hag : (0:ℝ) < ((g.1:ℤ):ℝ))]
      ring
    · rw [hs1]
      simp [hC2_def, abs_neg,
        abs_of_pos (by exact_mod_cast haf : (0:ℝ) < ((f.1:ℤ):ℝ)),
        abs_of_pos (by exact_mod_cast hag : (0:ℝ) < ((g.1:ℤ):ℝ))]
      ring
  have habsne : |real_embedding_F (z' * ((f.1 : ℤ) : F))| ≠ 0 := by
    intro hc
    rw [hc] at hb1
    exact absurd hb1 (not_le.mpr (Real.sqrt_pos.mpr hC2pos))
  have habspos : (0:ℝ) < |real_embedding_F (z' * ((f.1 : ℤ) : F))| :=
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm habsne)
  have hdiv : |realEmbeddingConj (z' * ((f.1 : ℤ) : F))|
      = C2 / |real_embedding_F (z' * ((f.1 : ℤ) : F))| := by
    rw [eq_div_iff habsne]
    have hsplit := hprodabs
    rw [abs_mul] at hsplit
    rw [mul_comm]
    exact hsplit
  have hb3 : |realEmbeddingConj (z' * ((f.1 : ℤ) : F))| ≤ Real.sqrt C2 := by
    calc |realEmbeddingConj (z' * ((f.1 : ℤ) : F))|
        = C2 / |real_embedding_F (z' * ((f.1 : ℤ) : F))| := hdiv
      _ ≤ Real.sqrt C2 := by
          rw [div_le_iff₀ habspos]
          calc C2 = Real.sqrt C2 * Real.sqrt C2 := (Real.mul_self_sqrt hC2pos.le).symm
            _ ≤ Real.sqrt C2 * |real_embedding_F (z' * ((f.1 : ℤ) : F))| :=
                  mul_le_mul_of_nonneg_left hb1 (Real.sqrt_nonneg C2)
  -- the omega coordinate lands in the search window
  have hdreal : real_embedding_F (z' * ((f.1 : ℤ) : F))
      - realEmbeddingConj (z' * ((f.1 : ℤ) : F)) = (v' : ℝ) * Real.sqrt 4190205 := by
    rw [h1re, h1cj]
    ring
  have hvsqrt : |(v' : ℝ)| * Real.sqrt 4190205
      ≤ |real_embedding_F (z' * ((f.1 : ℤ) : F))|
        + |realEmbeddingConj (z' * ((f.1 : ℤ) : F))| := by
    have h1 : |(v' : ℝ)| * Real.sqrt 4190205
        = |real_embedding_F (z' * ((f.1 : ℤ) : F))
            - realEmbeddingConj (z' * ((f.1 : ℤ) : F))| := by
      rw [hdreal, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    rw [h1]
    have h2 := abs_add_le (real_embedding_F (z' * ((f.1 : ℤ) : F)))
      (-realEmbeddingConj (z' * ((f.1 : ℤ) : F)))
    rw [← sub_eq_add_neg, abs_neg] at h2
    exact h2
  have heps1 : epsilonReal 2048 + 1 = (2049 + Real.sqrt 4190205) / 2 := by
    rw [epsReal_2048_val]; ring
  have hsqrtb : Real.sqrt 4190205 < 2048 := by
    calc Real.sqrt 4190205 < Real.sqrt (4194304 : ℝ) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2048 := by norm_num
  have hC2le : C2 ≤ (2045:ℝ) * (2045:ℝ) := by
    have h1 : ((f.1 : ℤ) : ℝ) ≤ (2045:ℝ) := by exact_mod_cast hafle
    have h2 : ((g.1 : ℤ) : ℝ) ≤ (2045:ℝ) := by exact_mod_cast hagle
    have h3 : (0:ℝ) ≤ ((f.1 : ℤ) : ℝ) := by exact_mod_cast (le_of_lt haf)
    calc C2 = ((f.1 : ℤ) : ℝ) * ((g.1 : ℤ) : ℝ) := by rw [hC2_def]
      _ ≤ (2045:ℝ) * ((g.1 : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by exact_mod_cast (le_of_lt hag))
      _ ≤ (2045:ℝ) * (2045:ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ (2045:ℝ))
  have hsqrtC2le : Real.sqrt C2 ≤ 2045 := by
    calc Real.sqrt C2 ≤ Real.sqrt ((2045:ℝ) * (2045:ℝ)) := Real.sqrt_le_sqrt hC2le
      _ = 2045 := by
          rw [show (2045:ℝ) * (2045:ℝ) = (2045:ℝ) ^ 2 from by ring]
          exact Real.sqrt_sq (by norm_num)
  have hkey : |(v' : ℝ)| * Real.sqrt 4190205 < (2046.5 : ℝ) * Real.sqrt 4190205 := by
    have h1 : |(v' : ℝ)| * Real.sqrt 4190205
        < Real.sqrt C2 * (epsilonReal 2048 + 1) := by
      calc |(v' : ℝ)| * Real.sqrt 4190205
          ≤ |real_embedding_F (z' * ((f.1 : ℤ) : F))|
            + |realEmbeddingConj (z' * ((f.1 : ℤ) : F))| := hvsqrt
        _ < Real.sqrt C2 * epsilonReal 2048 + Real.sqrt C2 := by linarith
        _ = Real.sqrt C2 * (epsilonReal 2048 + 1) := by ring
    have h2 : Real.sqrt C2 * (epsilonReal 2048 + 1)
        ≤ (2045:ℝ) * (epsilonReal 2048 + 1) :=
      mul_le_mul_of_nonneg_right hsqrtC2le (by linarith)
    have h3 : (2045:ℝ) * (epsilonReal 2048 + 1)
        = (2045:ℝ) * ((2049 + Real.sqrt 4190205) / 2) := by rw [heps1]
    have h4 : (2045:ℝ) * ((2049 + Real.sqrt 4190205) / 2)
        < (2046.5 : ℝ) * Real.sqrt 4190205 := by
      have hsD2 : Real.sqrt 4190205 ^ 2 = 4190205 := Real.sq_sqrt (by norm_num)
      have hcert : (0:ℝ) < Real.sqrt 4190205 * (2048 - Real.sqrt 4190205) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
      have hexp : (2045:ℝ) * ((2049 + Real.sqrt 4190205) / 2)
          = ((2045:ℝ) * 2049 + (2045:ℝ) * Real.sqrt 4190205) / 2 := by ring
      have h2045 : (2045:ℝ) * 2049 = 4190205 := by norm_num
      rw [hexp, h2045]
      nlinarith [hsD2, hcert]
    calc |(v' : ℝ)| * Real.sqrt 4190205
        < Real.sqrt C2 * (epsilonReal 2048 + 1) := h1
      _ ≤ (2045:ℝ) * (epsilonReal 2048 + 1) := h2
      _ = (2045:ℝ) * ((2049 + Real.sqrt 4190205) / 2) := h3
      _ < (2046.5 : ℝ) * Real.sqrt 4190205 := h4
  have hvabs : |(v' : ℝ)| < 2046.5 :=
    lt_of_mul_lt_mul_right hkey (Real.sqrt_nonneg 4190205)
  have hvle : v' ≤ 2046 := by
    rcases le_or_gt v' 2046 with h | h
    · exact h
    · exfalso
      have hvpos : (0:ℝ) < (v' : ℝ) := by
        exact_mod_cast (lt_trans (by norm_num : (0:ℤ) < 2046) h)
      rw [abs_of_pos hvpos] at hvabs
      have h1 : ((v' : ℤ) : ℝ) < 2047 :=
        lt_of_lt_of_le hvabs (by norm_num : (2046.5:ℝ) ≤ 2047)
      have h2 : v' < (2047:ℤ) := Int.cast_lt.mp h1
      omega
  have hvge : -2046 ≤ v' := by
    rcases le_or_gt (-2046) v' with h | h
    · exact h
    · exfalso
      have hvneg : (v' : ℝ) < 0 := by
        exact_mod_cast (lt_trans h (by norm_num : (-2046:ℤ) < 0))
      rw [abs_of_neg hvneg] at hvabs
      have h1 : ((v' : ℤ) : ℝ) ≤ ((-2047 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
      rw [Int.cast_neg] at h1
      have h2047 : ((2047 : ℤ) : ℝ) = 2047 := by norm_num
      linarith [h2047]
  -- the norm identity in ℤ and the square identity for the search
  have hR : (Xcoef u' v' g : ℝ) ^ 2 + (Xcoef u' v' g : ℝ) * (v' : ℝ)
      - 1047551 * (v' : ℝ) ^ 2 = (s : ℝ) * ((g.1 : ℤ) : ℝ) * ((f.1 : ℤ) : ℝ) := by
    rw [← hN1, ← hN2]
  have hnormZ : Xcoef u' v' g ^ 2 + Xcoef u' v' g * v' - 1047551 * v' ^ 2
      = s * ((f.1 : ℤ) * (g.1 : ℤ)) := by
    have hkey : ((Xcoef u' v' g ^ 2 + Xcoef u' v' g * v' - 1047551 * v' ^ 2 : ℤ) : ℝ)
        = ((s * ((f.1 : ℤ) * (g.1 : ℤ)) : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
        mul_comm (((f.1 : ℤ) : ℝ)) (((g.1 : ℤ) : ℝ)), ← mul_assoc]
      exact hR
    exact Int.cast_injective hkey
  have hW : (2 * Xcoef u' v' g + v') ^ 2
      = 4190205 * v' ^ 2 + 4 * s * ((f.1 : ℤ) * (g.1 : ℤ)) := by
    calc (2 * Xcoef u' v' g + v') ^ 2
        = 4 * (Xcoef u' v' g ^ 2 + Xcoef u' v' g * v' - 1047551 * v' ^ 2)
          + 4190205 * v' ^ 2 := by ring
      _ = 4 * s * ((f.1 : ℤ) * (g.1 : ℤ)) + 4190205 * v' ^ 2 := by rw [hnormZ]; ring
      _ = 4190205 * v' ^ 2 + 4 * s * ((f.1 : ℤ) * (g.1 : ℤ)) := by ring
  -- assembly
  simp only [hasBoundedGenerator]
  rw [List.any_eq_true]
  refine ⟨(v' + 2046).natAbs, List.mem_range.mpr (by omega), ?_⟩
  have hKv : (((v' + 2046).natAbs : ℕ) : ℤ) - 2046 = v' := by
    rw [Int.natAbs_of_nonneg (by omega)]
    omega
  simp only [hKv]
  rw [List.any_eq_true]
  refine ⟨Xcoef u' v' g, ?_, ?_⟩
  · -- candidateX membership
    simp only [candidateX, List.mem_append]
    obtain hs1 | hs1 := hdet
    · left
      rw [hs1] at hW
      have hvpos : 0 ≤ 4190205 * v' ^ 2 + 4 * (f.1 : ℤ) * (g.1 : ℤ) := by
        linarith [hW, sq_nonneg (2 * Xcoef u' v' g + v')]
      rw [if_neg (by omega)]
      exact roots_mem_aux v' (Xcoef u' v' g) _ hvpos (by linear_combination hW)
    · right
      rw [hs1] at hW
      have hvneg : 0 ≤ 4190205 * v' ^ 2 - 4 * (f.1 : ℤ) * (g.1 : ℤ) := by
        linarith [hW, sq_nonneg (2 * Xcoef u' v' g + v')]
      rw [if_neg (by omega)]
      exact roots_mem_aux v' (Xcoef u' v' g) _ hvneg (by linear_combination hW)
  · -- the divisibility chain
    have hdvd1 : (g.1 : ℤ) ∣ Xcoef u' v' g - v' * ((g.2.1 / 2 : ℕ) : ℤ) :=
      ⟨u', by rw [Xcoef, Bcoef]; ring⟩
    have hdvdW : (f.1 : ℤ) ∣ Xcoef u' v' g + v' * (((f.2.1 / 2 : ℕ) : ℤ) + 1) :=
      ⟨t', heq2r⟩
    have hdvdX : (f.1 : ℤ) ∣ Xcoef u' v' g * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * v' :=
      ⟨Xcoef w' t' g, heq1r⟩
    have hcond : (f.1 : ℤ) ∣ Xcoef u' v' g + v' * (((f.2.1 / 2 : ℕ) : ℤ) + 1) ∧
        (f.1 : ℤ) ∣ Xcoef u' v' g * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * v' :=
      ⟨hdvdW, hdvdX⟩
    rw [if_pos hdvd1, if_pos hcond]
    rw [heq2r, heq1r]
    rw [Int.mul_ediv_cancel_left t' haf0, Int.mul_ediv_cancel_left (Xcoef w' t' g) haf0]
    rw [decide_eq_true_eq]
    refine Dvd.intro w' ?_
    rw [Xcoef, Bcoef]
    ring

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.algebraMap_eq_zero
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.algebraMap_smul
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.class_eq_unit_det
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.coe_eq_omegaCoords
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.coef_eq_of_eq
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.coord_equations
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.coords_mul_alpha
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.coords_mul_cast
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.emb_prod_emb_omegaCoords
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.epsConjReal_2048_val
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.epsReal_2048_val
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.epsilonUnit_zpow_norm
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.exists_unit_band
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.h_omega0
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.h_omega1
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.hasBoundedGenerator_of_classEq
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.hcomb_F
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.hw
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.intCast_algebraMap
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.no_bounded_generator_between_distinct_cycles
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.norm_ratio_classEq
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.realEmbeddingConj_int
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.realEmbedding_inj
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.realEmbedding_int
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.realembConj_epsilonUnit_zpow
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.realemb_epsilonUnit_zpow
#print axioms Imscribing.Millennium.StarkClassNumberLowerBound.roots_mem_aux
