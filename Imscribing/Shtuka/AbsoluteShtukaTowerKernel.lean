module
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Imscribing.Shtuka.AbsoluteShtukaTower

namespace Imscribing.Millennium.AbsoluteShtukaTower
namespace AdelicSpecZFlow

open SpecZFlowShtuka

/-- Extensionality for the two Boolean coordinates of `WalkPolarity`. -/
@[ext] theorem walkPolarity_ext {a b : WalkPolarity}
    (hT : a.negT = b.negT) (hF : a.negF = b.negF) : a = b := by
  cases a
  cases b
  simp_all

/-! ### Exact four-leg exponent formula and coordinate kernel relations -/

/-- The four selected prime legs act through two independent V₄ coordinates:
    the first two exponents combine on the T-axis, and the last two on the F-axis. -/
theorem foldFrob_2048_pair_power_formula (e : Fin 4 → ℤ) :
    foldFrob ps2048 (starkLegFrob 2048) e =
      (polarityMulPerm (⟨true, false⟩ : WalkPolarity)) ^ (e 0 + e 1) *
      (polarityMulPerm (⟨false, true⟩ : WalkPolarity)) ^ (e 2 + e 3) := by
  rcases starkLeg2048_eval with ⟨h5, h409, h3, h683, _⟩
  let T : Equiv.Perm WalkPolarity := polarityMulPerm ⟨true, false⟩
  let F : Equiv.Perm WalkPolarity := polarityMulPerm ⟨false, true⟩
  have hT0 : starkLegFrob 2048 (ps2048 0) = T := by
    simp [starkLegFrob, ps2048, T, h5]
  have hT1 : starkLegFrob 2048 (ps2048 1) = T := by
    simp [starkLegFrob, ps2048, T, h409]
  have hF2 : starkLegFrob 2048 (ps2048 2) = F := by
    simp [starkLegFrob, ps2048, F, h3]
  have hF3 : starkLegFrob 2048 (ps2048 3) = F := by
    simp [starkLegFrob, ps2048, F, h683]
  change (starkLegFrob 2048 (ps2048 0)) ^ (e 0) *
      ((starkLegFrob 2048 (ps2048 1)) ^ (e 1) *
        ((starkLegFrob 2048 (ps2048 2)) ^ (e 2) *
          ((starkLegFrob 2048 (ps2048 3)) ^ (e 3) * 1))) = _
  simp only [mul_one]
  rw [hT0, hT1, hF2, hF3]
  change T ^ (e 0) * (T ^ (e 1) * (F ^ (e 2) * F ^ (e 3))) = _
  calc
    T ^ (e 0) * (T ^ (e 1) * (F ^ (e 2) * F ^ (e 3)))
        = (T ^ (e 0) * T ^ (e 1)) * (F ^ (e 2) * F ^ (e 3)) := by
            simp only [mul_assoc]
    _ = T ^ (e 0 + e 1) * F ^ (e 2 + e 3) := by
          rw [← zpow_add, ← zpow_add]

/-- The left-regular permutation representation of `WalkPolarity` as a group hom. -/
def polarityMulPermHom : WalkPolarity →* Equiv.Perm WalkPolarity where
  toFun := polarityMulPerm
  map_one' := polarityMulPerm_one
  map_mul' := polarityMulPerm_mul

/-- The composite prime-leg Frobenius factors through the two compressed polarities. -/
theorem adelicGalois2048_polarity_formula (e : Fin 4 → ℤ) :
    adelicGalois2048 e =
      clinkToStark2048
        ((⟨true, false⟩ : WalkPolarity) ^ (e 0 + e 1) *
         (⟨false, true⟩ : WalkPolarity) ^ (e 2 + e 3)) := by
  unfold adelicGalois2048
  rw [foldFrob_2048_pair_power_formula]
  have hperm :
      (polarityMulPerm (⟨true, false⟩ : WalkPolarity)) ^ (e 0 + e 1) *
      (polarityMulPerm (⟨false, true⟩ : WalkPolarity)) ^ (e 2 + e 3) =
      polarityMulPerm
        ((⟨true, false⟩ : WalkPolarity) ^ (e 0 + e 1) *
         (⟨false, true⟩ : WalkPolarity) ^ (e 2 + e 3)) := by
    change (polarityMulPermHom (⟨true, false⟩ : WalkPolarity)) ^ (e 0 + e 1) *
      (polarityMulPermHom (⟨false, true⟩ : WalkPolarity)) ^ (e 2 + e 3) = _
    rw [← map_zpow, ← map_zpow, ← map_mul]
    rfl
  change clinkToStark2048
    (((polarityMulPerm (⟨true, false⟩ : WalkPolarity)) ^ (e 0 + e 1) *
      (polarityMulPerm (⟨false, true⟩ : WalkPolarity)) ^ (e 2 + e 3)) 1) = _
  rw [hperm]
  simp [polarityMulPerm]

/-- Exact kernel criterion: the compressed T/F polarity product is the identity. -/
theorem adelicGalois2048_kernel_iff (e : Fin 4 → ℤ) :
    adelicGalois2048 e = 1 ↔
      (⟨true, false⟩ : WalkPolarity) ^ (e 0 + e 1) *
      (⟨false, true⟩ : WalkPolarity) ^ (e 2 + e 3) = 1 := by
  rw [adelicGalois2048_polarity_formula]
  constructor
  · intro h
    apply clinkToStark2048.injective
    simpa using h
  · intro h
    simpa using congrArg clinkToStark2048 h

/-- Doubling any one of the four prime-leg coordinates lies in the Frobenius kernel. -/
theorem foldFrob_2048_double_basis (i : Fin 4) :
    foldFrob ps2048 (starkLegFrob 2048)
      (basisVec i + basisVec i) = 1 := by
  rw [foldFrob_add (starkLegFrob 2048) (starkLegFrob_comm 2048)]
  rw [foldFrob_basisVec]
  change polarityMulPerm (starkLegPolarity 2048 (ps2048 i)) *
      polarityMulPerm (starkLegPolarity 2048 (ps2048 i)) = 1
  rw [← polarityMulPerm_mul]
  have hpol :
      starkLegPolarity 2048 (ps2048 i) * starkLegPolarity 2048 (ps2048 i) = 1 := by
    fin_cases i <;> decide
  rw [hpol, polarityMulPerm_one]

/-- The doubled exponent of any one prime leg is in the actual Galois kernel. -/
theorem adelicGalois2048_double_basis_trivial (i : Fin 4) :
    adelicGalois2048 (basisVec i + basisVec i) = 1 := by
  simp [adelicGalois2048, foldFrob_2048_double_basis]

/-- Adding twice any coordinate exponent leaves the composite Frobenius unchanged. -/
theorem foldFrob_2048_double_basis_periodic (e : Fin 4 → ℤ) (i : Fin 4) :
    foldFrob ps2048 (starkLegFrob 2048)
      (e + (basisVec i + basisVec i)) =
      foldFrob ps2048 (starkLegFrob 2048) e := by
  rw [foldFrob_add (starkLegFrob 2048) (starkLegFrob_comm 2048),
      foldFrob_2048_double_basis]
  simp

/-- The actual Stark Galois map is periodic modulo twice each coordinate vector. -/
theorem adelicGalois2048_double_basis_periodic (e : Fin 4 → ℤ) (i : Fin 4) :
    adelicGalois2048 (e + (basisVec i + basisVec i)) =
      adelicGalois2048 e := by
  unfold adelicGalois2048
  rw [foldFrob_2048_double_basis_periodic]


/-! ### Complete parity-kernel and first-isomorphism completion -/

/-- The parity bit of an integer, represented by its least nonnegative residue modulo `2`. -/
def intParityBit2048 (n : ℤ) : Bool := if n % 2 = 1 then true else false

/-- Integer parity is additive modulo two. -/
theorem intParityBit2048_add (a b : ℤ) :
    intParityBit2048 (a + b) = xor (intParityBit2048 a) (intParityBit2048 b) := by
  unfold intParityBit2048
  by_cases ha : a % 2 = 1
  · by_cases hb : b % 2 = 1
    · have hs : (a + b) % 2 ≠ 1 := by omega
      simp [ha, hb, hs]
    · have hb0 : b % 2 = 0 := by omega
      have hs : (a + b) % 2 = 1 := by omega
      simp [ha, hb, hb0, hs]
  · have ha0 : a % 2 = 0 := by omega
    by_cases hb : b % 2 = 1
    · have hs : (a + b) % 2 = 1 := by omega
      simp [ha, ha0, hb, hs]
    · have hb0 : b % 2 = 0 := by omega
      have hs : (a + b) % 2 = 0 := by omega
      simp [ha, ha0, hb, hb0, hs]

/-- The four-leg parity map: `(e₀+e₁, e₂+e₃) mod 2`, as a `WalkPolarity`. -/
def parityPolarity2048 (e : Fin 4 → ℤ) : WalkPolarity :=
  ⟨intParityBit2048 (e 0 + e 1), intParityBit2048 (e 2 + e 3)⟩

theorem parityPolarity2048_add (e f : Fin 4 → ℤ) :
    parityPolarity2048 (e + f) = parityPolarity2048 e * parityPolarity2048 f := by
  ext
  · change intParityBit2048 ((e 0 + f 0) + (e 1 + f 1)) =
      xor (intParityBit2048 (e 0 + e 1)) (intParityBit2048 (f 0 + f 1))
    calc
      intParityBit2048 ((e 0 + f 0) + (e 1 + f 1)) =
          intParityBit2048 ((e 0 + e 1) + (f 0 + f 1)) := by
            congr 1 <;> ring
      _ = xor (intParityBit2048 (e 0 + e 1))
          (intParityBit2048 (f 0 + f 1)) := intParityBit2048_add _ _
  · change intParityBit2048 ((e 2 + f 2) + (e 3 + f 3)) =
      xor (intParityBit2048 (e 2 + e 3)) (intParityBit2048 (f 2 + f 3))
    calc
      intParityBit2048 ((e 2 + f 2) + (e 3 + f 3)) =
          intParityBit2048 ((e 2 + e 3) + (f 2 + f 3)) := by
            congr 1 <;> ring
      _ = xor (intParityBit2048 (e 2 + e 3))
          (intParityBit2048 (f 2 + f 3)) := intParityBit2048_add _ _

private theorem intParityBit2048_eq_false_iff_even (n : ℤ) :
    intParityBit2048 n = false ↔ Even n := by
  constructor
  · intro h
    have hmod : n % 2 = 0 := by
      by_contra hne
      have hone : n % 2 = 1 := by omega
      simp [intParityBit2048, hone] at h
    refine ⟨n / 2, ?_⟩
    omega
  · rintro ⟨k, hk⟩
    have hmod : n % 2 = 0 := by omega
    simp [intParityBit2048, hmod]

theorem parityPolarity2048_eq_one_iff_even_pair_sums (e : Fin 4 → ℤ) :
    parityPolarity2048 e = 1 ↔
      Even (e 0 + e 1) ∧ Even (e 2 + e 3) := by
  constructor
  · intro h
    constructor
    · have ht := congrArg WalkPolarity.negT h
      change intParityBit2048 (e 0 + e 1) = false at ht
      exact (intParityBit2048_eq_false_iff_even _).mp ht
    · have hf := congrArg WalkPolarity.negF h
      change intParityBit2048 (e 2 + e 3) = false at hf
      exact (intParityBit2048_eq_false_iff_even _).mp hf
  · rintro ⟨ht, hf⟩
    ext
    · change intParityBit2048 (e 0 + e 1) = false
      exact (intParityBit2048_eq_false_iff_even _).mpr ht
    · change intParityBit2048 (e 2 + e 3) = false
      exact (intParityBit2048_eq_false_iff_even _).mpr hf

private def polarityT2048 : WalkPolarity := ⟨true, false⟩
private def polarityF2048 : WalkPolarity := ⟨false, true⟩

private theorem polarityT2048_orderOf : orderOf polarityT2048 = 2 := by
  have hpow : polarityT2048 ^ (2 : ℕ) = 1 := by decide
  have hdiv : orderOf polarityT2048 ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
  have hne : orderOf polarityT2048 ≠ 1 := by
    intro h
    have hT : polarityT2048 = 1 := (orderOf_eq_one_iff).mp h
    have hbit : true = false := by
      simpa [polarityT2048, walkPolarity_one_def] using
        congrArg WalkPolarity.negT hT
    cases hbit
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdiv with h | h
  · exact (hne h).elim
  · exact h

private theorem polarityF2048_orderOf : orderOf polarityF2048 = 2 := by
  have hpow : polarityF2048 ^ (2 : ℕ) = 1 := by decide
  have hdiv : orderOf polarityF2048 ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
  have hne : orderOf polarityF2048 ≠ 1 := by
    intro h
    have hF : polarityF2048 = 1 := (orderOf_eq_one_iff).mp h
    have hbit : true = false := by
      simpa [polarityF2048, walkPolarity_one_def] using
        congrArg WalkPolarity.negF hF
    cases hbit
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdiv with h | h
  · exact (hne h).elim
  · exact h

private theorem polarityT2048_zpow (n : ℤ) :
    polarityT2048 ^ n = if intParityBit2048 n then polarityT2048 else 1 := by
  have hred := zpow_mod_orderOf polarityT2048 n
  rw [polarityT2048_orderOf] at hred
  rw [← hred]
  have hmod : n % (2 : ℤ) = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [intParityBit2048, h0]
  · simp [intParityBit2048, h1]

private theorem polarityF2048_zpow (n : ℤ) :
    polarityF2048 ^ n = if intParityBit2048 n then polarityF2048 else 1 := by
  have hred := zpow_mod_orderOf polarityF2048 n
  rw [polarityF2048_orderOf] at hred
  rw [← hred]
  have hmod : n % (2 : ℤ) = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [intParityBit2048, h0]
  · simp [intParityBit2048, h1]

/-- The compressed T/F exponent expression is exactly the two-bit parity polarity. -/
theorem compressedParity2048_eq (e : Fin 4 → ℤ) :
    (⟨true, false⟩ : WalkPolarity) ^ (e 0 + e 1) *
      (⟨false, true⟩ : WalkPolarity) ^ (e 2 + e 3) = parityPolarity2048 e := by
  change polarityT2048 ^ (e 0 + e 1) * polarityF2048 ^ (e 2 + e 3) = _
  rw [polarityT2048_zpow, polarityF2048_zpow]
  cases ht : intParityBit2048 (e 0 + e 1) <;>
    cases hf : intParityBit2048 (e 2 + e 3) <;>
    simp [parityPolarity2048, polarityT2048, polarityF2048, ht, hf]

/-- **Exact action kernel:** an exponent vector acts trivially iff both paired sums are even. -/
theorem adelicGalois2048_kernel_iff_even_pair_sums (e : Fin 4 → ℤ) :
    adelicGalois2048 e = 1 ↔
      Even (e 0 + e 1) ∧ Even (e 2 + e 3) := by
  rw [adelicGalois2048_kernel_iff, compressedParity2048_eq,
    parityPolarity2048_eq_one_iff_even_pair_sums]

/-- The parity polarity as a group homomorphism from the multiplicative wrapper of `ℤ⁴`. -/
def parityPolarity2048Hom : Multiplicative (Fin 4 → ℤ) →* WalkPolarity where
  toFun x := parityPolarity2048 (Multiplicative.toAdd x)
  map_one' := by
    change parityPolarity2048 0 = 1
    ext <;> simp [parityPolarity2048, intParityBit2048]
  map_mul' x y := by
    change parityPolarity2048
      (Multiplicative.toAdd x + Multiplicative.toAdd y) =
        parityPolarity2048 (Multiplicative.toAdd x) *
          parityPolarity2048 (Multiplicative.toAdd y)
    exact parityPolarity2048_add _ _

/-- The parity map is onto all four polarities, witnessed by prime legs 5 and 3. -/
theorem parityPolarity2048Hom_surjective : Function.Surjective parityPolarity2048Hom := by
  intro w
  rcases w with ⟨t, f⟩
  let e : Fin 4 → ℤ :=
    (if t then basisVec (0 : Fin 4) else 0) +
    (if f then basisVec (2 : Fin 4) else 0)
  refine ⟨Multiplicative.ofAdd e, ?_⟩
  cases t <;> cases f <;>
    simp [parityPolarity2048Hom, parityPolarity2048, intParityBit2048, e, basisVec]

theorem parityPolarity2048Hom_mem_ker_iff (e : Fin 4 → ℤ) :
    Multiplicative.ofAdd e ∈ parityPolarity2048Hom.ker ↔
      Even (e 0 + e 1) ∧ Even (e 2 + e 3) := by
  change parityPolarity2048 e = 1 ↔ _
  exact parityPolarity2048_eq_one_iff_even_pair_sums e

/-- First isomorphism theorem: the exponent lattice modulo its parity kernel is `V₄`. -/
noncomputable def parityKernel2048QuotientEquiv :
    Multiplicative (Fin 4 → ℤ) ⧸ parityPolarity2048Hom.ker ≃* WalkPolarity :=
  QuotientGroup.quotientKerEquivOfSurjective
    parityPolarity2048Hom parityPolarity2048Hom_surjective

/-- The actual Stark Galois action, now bundled as a group homomorphism from `ℤ⁴`. -/
noncomputable def adelicGalois2048Hom :
    Multiplicative (Fin 4 → ℤ) →*
      (AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
        AdjoinRoot (generalStarkPoly 2048)) :=
  (clinkToStark2048.toMonoidHom).comp parityPolarity2048Hom

@[simp] theorem adelicGalois2048Hom_apply (e : Fin 4 → ℤ) :
    adelicGalois2048Hom (Multiplicative.ofAdd e) = adelicGalois2048 e := by
  change clinkToStark2048 (parityPolarity2048 e) = adelicGalois2048 e
  rw [adelicGalois2048_polarity_formula, compressedParity2048_eq]

theorem adelicGalois2048Hom_surjective :
    Function.Surjective adelicGalois2048Hom := by
  intro g
  obtain ⟨w, hw⟩ := clinkToStark2048.surjective g
  obtain ⟨x, hx⟩ := parityPolarity2048Hom_surjective w
  refine ⟨x, ?_⟩
  change clinkToStark2048 (parityPolarity2048Hom x) = g
  rw [hx]
  exact hw

theorem adelicGalois2048Hom_mem_ker_iff (e : Fin 4 → ℤ) :
    Multiplicative.ofAdd e ∈ adelicGalois2048Hom.ker ↔
      Even (e 0 + e 1) ∧ Even (e 2 + e 3) := by
  change adelicGalois2048Hom (Multiplicative.ofAdd e) = 1 ↔ _
  rw [adelicGalois2048Hom_apply]
  exact adelicGalois2048_kernel_iff_even_pair_sums e

/-- **Completed quotient theorem:** the four-leg exponent lattice modulo the
    exact action kernel is isomorphic to the full Galois automorphism group of the
    concrete Stark field at `d = 2048`. -/
noncomputable def adelicGalois2048KernelQuotientEquiv :
    Multiplicative (Fin 4 → ℤ) ⧸ adelicGalois2048Hom.ker ≃*
      (AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
        AdjoinRoot (generalStarkPoly 2048)) :=
  QuotientGroup.quotientKerEquivOfSurjective
    adelicGalois2048Hom adelicGalois2048Hom_surjective

end AdelicSpecZFlow
end Imscribing.Millennium.AbsoluteShtukaTower
