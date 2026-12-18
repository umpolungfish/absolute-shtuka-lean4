module
namespace Hilbert12MixedBridge

/-! 1. Shtuka Mixed-Signature Inertia Disjointness (`I_∞₁ ∩ I_∞₂ = {1}`) -/

structure SignPair where
  inf1 : Bool
  inf2 : Bool
  deriving DecidableEq, Repr

def SignPair.id : SignPair := ⟨false, false⟩
def SignPair.onlyInf1 : SignPair := ⟨true, false⟩
def SignPair.onlyInf2 : SignPair := ⟨false, true⟩
def SignPair.bothNeg : SignPair := ⟨true, true⟩

def SignPair.mul (s₁ s₂ : SignPair) : SignPair :=
  ⟨xor s₁.inf1 s₂.inf1, xor s₁.inf2 s₂.inf2⟩

def RayEquiv {R : Type} (mulR : R → R → R) (neg : R) (Upos : R → Prop)
    (x y : R × SignPair) : Prop :=
  (∃ u, Upos u ∧ x.1 = mulR u y.1 ∧ x.2 = y.2) ∨
  (∃ u, Upos u ∧ x.1 = mulR neg (mulR u y.1) ∧ x.2 = SignPair.mul y.2 SignPair.bothNeg)

theorem inertia_disjoint_of_neg1_not_unit {R : Type}
    (mulR : R → R → R) (oneR neg : R) (Upos : R → Prop)
    (h_one_r : ∀ u, mulR u oneR = u)
    (h_sep : ∀ u, Upos u → mulR neg u ≠ oneR) :
    ¬ RayEquiv mulR neg Upos (oneR, SignPair.onlyInf1) (oneR, SignPair.onlyInf2) ∧
    ¬ RayEquiv mulR neg Upos (oneR, SignPair.onlyInf1) (oneR, SignPair.id) ∧
    ¬ RayEquiv mulR neg Upos (oneR, SignPair.onlyInf2) (oneR, SignPair.id) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨_, _, _, hs⟩ | ⟨u, hu, hfin, _⟩)
    · cases hs
    · rw [h_one_r] at hfin
      exact h_sep u hu hfin.symm
  · rintro (⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩) <;> cases hs
  · rintro (⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩) <;> cases hs

/-! 2. Auxiliary `p ≡ 3 (mod 4)` Separation Witness (`-1 ∉ ⟨ε⁺⟩ mod P`) -/

private theorem pow_mul_mod (s k p : Nat) :
    ((s * s) ^ k) % p = ((s ^ k) * (s ^ k)) % p := by
  rw [Nat.mul_pow]

theorem no_neg1_in_even_powers_mod_p (p epsPos s k : Nat)
    (h_no_i : ∀ x : Nat, (x * x) % p ≠ p - 1)
    (h_sq : epsPos % p = (s * s) % p) :
    (epsPos ^ k) % p ≠ p - 1 := by
  have hpow : (epsPos ^ k) % p = ((epsPos % p) ^ k) % p := Nat.pow_mod epsPos k p
  rw [hpow, h_sq]
  have hpow2 : (((s * s) % p) ^ k) % p = ((s * s) ^ k) % p := (Nat.pow_mod (s * s) k p).symm
  rw [hpow2, pow_mul_mod]
  exact h_no_i (s ^ k)

theorem mod3_no_sqrt_neg1 : ∀ x : Nat, (x * x) % 3 ≠ 2 := by
  intro x
  rw [Nat.mul_mod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  cases h with
  | inl h0 => rw [h0]; decide
  | inr h12 =>
      cases h12 with
      | inl h1 => rw [h1]; decide
      | inr h2 => rw [h2]; decide

/-! 3. Feshbach–Schur 2×2 Block Positivity (`Ω` wide vs `Ω⊥` `∞₁`-odd) -/

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  match Int.decLe 0 z with
  | isTrue h => exact Int.mul_nonneg h h
  | isFalse h =>
      have hneg : 0 ≤ -z := by omega
      have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
      rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul

private theorem int_sq_pos {z : Int} (hz : z ≠ 0) : 0 < z * z := by
  match Int.decLt 0 z with
  | isTrue h => exact Int.mul_pos h h
  | isFalse h =>
      have hneg : 0 < -z := by omega
      have hmul : 0 < (-z) * (-z) := Int.mul_pos hneg hneg
      rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul

private theorem feshbach_poly_id (a b d x y : Int) :
    a * (a * (x * x) + 2 * (b * (x * y)) + d * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y) := by
  have h1 : (a * x) * (a * x) = a * (a * (x * x)) := by
    rw [Int.mul_assoc a x (a * x), ← Int.mul_assoc x a x, Int.mul_comm x a,
        Int.mul_assoc a x x, ← Int.mul_assoc]
  have h2 : (a * x) * (b * y) = a * (b * (x * y)) := by
    rw [Int.mul_assoc a x (b * y), ← Int.mul_assoc x b y, Int.mul_comm x b,
        Int.mul_assoc b x y]
  have h3 : (b * y) * (a * x) = a * (b * (x * y)) := by
    rw [Int.mul_comm (b * y) (a * x), h2]
  have h4 : (b * y) * (b * y) = (b * b) * (y * y) := by
    rw [Int.mul_assoc b y (b * y), ← Int.mul_assoc y b y, Int.mul_comm y b,
        Int.mul_assoc b y y, ← Int.mul_assoc]
  have h5 : (a * x + b * y) * (a * x + b * y) =
      a * (a * (x * x)) + 2 * (a * (b * (x * y))) + (b * b) * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4]
    omega
  have h6 : a * (d * (y * y)) = (a * d) * (y * y) := (Int.mul_assoc a d (y * y)).symm
  have h7 : (a * d - b * b) * (y * y) = (a * d) * (y * y) - (b * b) * (y * y) :=
    Int.sub_mul (a * d) (b * b) (y * y)
  have h8 : a * (2 * (b * (x * y))) = 2 * (a * (b * (x * y))) := by
    rw [← Int.mul_assoc a 2 _, Int.mul_comm a 2, Int.mul_assoc 2 a _]
  rw [Int.mul_add, Int.mul_add, h5, h6, h7, h8]
  omega

theorem feshbach_schur_positive {a b d x y : Int}
    (ha : 0 < a) (hschur : b * b < a * d) (hnz : x ≠ 0 ∨ y ≠ 0) :
    0 < a * (x * x) + 2 * (b * (x * y)) + d * (y * y) := by
  have hprod : 0 < a * (a * (x * x) + 2 * (b * (x * y)) + d * (y * y)) := by
    rw [feshbach_poly_id]
    have hsq1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := int_sq_nonneg _
    have hgap : 0 < a * d - b * b := by omega
    match Int.decEq y 0 with
    | isTrue hy =>
        subst hy
        have hx : x ≠ 0 := by cases hnz with | inl h => exact h | inr h => exact absurd rfl h
        have hxx : 0 < x * x := int_sq_pos hx
        have hax : 0 < a * (a * (x * x)) := Int.mul_pos ha (Int.mul_pos ha hxx)
        have heq : (a * x + b * 0) * (a * x + b * 0) + (a * d - b * b) * (0 * 0) =
            a * (a * (x * x)) := by
          simp only [Int.mul_zero, Int.add_zero]
          rw [Int.mul_assoc a x (a * x), ← Int.mul_assoc x a x, Int.mul_comm x a,
              Int.mul_assoc a x x, ← Int.mul_assoc]
        rw [heq]
        exact hax
    | isFalse hy =>
        have hy2 : 0 < y * y := int_sq_pos hy
        have hterm2 : 0 < (a * d - b * b) * (y * y) := Int.mul_pos hgap hy2
        omega
  match Int.decLt 0 (a * (x * x) + 2 * (b * (x * y)) + d * (y * y)) with
  | isTrue hQ => exact hQ
  | isFalse hQ =>
      have hneg : 0 ≤ -(a * (x * x) + 2 * (b * (x * y)) + d * (y * y)) := by omega
      have ha_le : 0 ≤ a := by omega
      have hmul : 0 ≤ a * -(a * (x * x) + 2 * (b * (x * y)) + d * (y * y)) :=
        Int.mul_nonneg ha_le hneg
      rw [Int.mul_neg] at hmul
      omega

/-! 4. Spectral Weld Contraction Constant (`q_4D = (27/52)² < 1`) -/

theorem weld_contraction_lt_one : 27 * 27 < 52 * 52 := by decide

end Hilbert12MixedBridge