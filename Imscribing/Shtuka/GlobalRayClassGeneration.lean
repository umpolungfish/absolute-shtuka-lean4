module
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Global generation of a finite abelian ray class field by its Stark orbit

This file formalizes the global field-generation deduction for a single finite
abelian ray class field.  The inputs are the Artin reciprocity isomorphism, the
full Stark Artin action, the Fourier formula for the logarithms of the Stark
units, and nonvanishing of the mixed-sign Hecke derivatives.  From these
inputs the file proves that the Stark-unit orbit is injective and that its
values generate the entire ray class field.

The analytic hypotheses are exposed as data of `StarkRayOrbit`; they are not
introduced as axioms.  In particular, the exact analytic obligation is
`lprime_nonzero`, while `fourier_formula` is the identity

  ∑ c, χ(c) log(ε_c) = (1 - χ(r)) L'_{f}(0, χ).

All finite Fourier and Galois-correspondence arguments below are proved.
-/

noncomputable section

open scoped BigOperators

namespace Imscribing.Millennium.StarkRayClassGeneration

variable {C K H : Type*}
variable [CommGroup C] [Fintype C]
variable [Field K] [Field H] [Algebra K H]

/-- The character-weighted Fourier coefficient of a function on a finite
    abelian ray class group. -/
def characterCoefficient (f : C → ℂ) (χ : MulChar C ℂ) : ℂ :=
  ∑ c : C, χ c * f c

/-- Complex multiplicative characters separate points of a finite abelian
group. This is Mathlib's finite-duality theorem. -/
theorem exists_character_ne_one [HasEnoughRootsOfUnity ℂ (Monoid.exponent Cˣ)]
    {a : C} (ha : a ≠ 1) : ∃ χ : MulChar C ℂ, χ a ≠ 1 := by
  exact MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity C ℂ ha

/-- A character takes only the signs `±1` on an element of order two. -/
theorem character_sign_of_involution (r : C) (hr : r * r = 1)
    (χ : MulChar C ℂ) : χ r = 1 ∨ χ r = -1 := by
  have hsq : χ r * χ r = 1 := by
    calc
      χ r * χ r = χ (r * r) := (map_mul χ r r).symm
      _ = χ 1 := by rw [hr]
      _ = 1 := χ.map_one
  have hfac : (χ r - 1) * (χ r + 1) = 0 := by
    calc
      (χ r - 1) * (χ r + 1) = χ r * χ r - 1 := by ring
      _ = 1 - 1 := by rw [hsq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)

/-- Translation of the argument of a function multiplies its Fourier
coefficient by the inverse character value. -/
theorem characterCoefficient_translate (f : C → ℂ) (a : C)
    (χ : MulChar C ℂ) :
    characterCoefficient (fun c => f (a * c)) χ =
      χ (a⁻¹) * characterCoefficient f χ := by
  classical
  unfold characterCoefficient
  calc
    (∑ b : C, χ b * f (a * b)) =
        ∑ b : C, χ (a⁻¹ * (a * b)) * f (a * b) := by
      apply Fintype.sum_congr
      intro b
      simp [mul_assoc]
    _ = ∑ c : C, χ (a⁻¹ * c) * f c := by
      exact Fintype.sum_equiv (Equiv.mulLeft a)
        (fun b => χ (a⁻¹ * (a * b)) * f (a * b))
        (fun c => χ (a⁻¹ * c) * f c)
        (fun _ => rfl)
    _ = ∑ c : C, χ (a⁻¹) * (χ c * f c) := by
      apply Fintype.sum_congr
      intro c
      rw [map_mul]
      ring
    _ = χ (a⁻¹) * ∑ c : C, χ c * f c := by
      rw [← Finset.mul_sum]

/-- If a translation fixes `f`, every character with nonzero Fourier
coefficient is trivial on the translating element. -/
theorem translation_fixed_character (f : C → ℂ) (a : C)
    (hfix : ∀ c : C, f (a * c) = f c)
    (χ : MulChar C ℂ) (hcoeff : characterCoefficient f χ ≠ 0) :
    χ a = 1 := by
  have hEq : characterCoefficient f χ =
      χ (a⁻¹) * characterCoefficient f χ := by
    calc
      characterCoefficient f χ =
          characterCoefficient (fun c => f (a * c)) χ := by
        unfold characterCoefficient
        apply Fintype.sum_congr
        intro c
        dsimp only; rw [hfix]
      _ = χ (a⁻¹) * characterCoefficient f χ :=
        characterCoefficient_translate f a χ
  have hzero : (χ (a⁻¹) - 1) * characterCoefficient f χ = 0 := by
    calc
      (χ (a⁻¹) - 1) * characterCoefficient f χ =
          χ (a⁻¹) * characterCoefficient f χ - characterCoefficient f χ := by ring
      _ = characterCoefficient f χ - characterCoefficient f χ := by first | rw [← hEq] | (congr 1; exact hEq.symm) | linear_combination -hEq
      _ = 0 := by ring
  have hinv : χ (a⁻¹) = 1 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact sub_eq_zero.mp h
    · exact (hcoeff h).elim
  have hmul : χ a * χ (a⁻¹) = 1 := by
    calc
      χ a * χ (a⁻¹) = χ (a * a⁻¹) := (map_mul χ a a⁻¹).symm
      _ = χ 1 := by rw [mul_inv_cancel]
      _ = 1 := χ.map_one
  rw [hinv, mul_one] at hmul
  exact hmul

/-- Fourier kernels associated to the mixed-sign characters. -/
def mixedCharacterKernel (r : C) (f : C → ℂ) : Subgroup C where
  carrier := {a | ∀ χ : MulChar C ℂ, χ r = -1 →
    characterCoefficient f χ ≠ 0 → χ a = 1}
  one_mem' := by
    intro χ hχ hcoeff
    exact χ.map_one
  mul_mem' := by
    intro a b ha hb χ hχ hcoeff
    rw [map_mul, ha χ hχ hcoeff, hb χ hχ hcoeff, one_mul]
  inv_mem' := by
    intro a ha χ hχ hcoeff
    have hmul : χ (a⁻¹) * χ a = 1 := by
      calc
        χ (a⁻¹) * χ a = χ (a⁻¹ * a) := (map_mul χ a⁻¹ a).symm
        _ = χ 1 := by rw [inv_mul_cancel]
        _ = 1 := χ.map_one
    rw [ha χ hχ hcoeff, mul_one] at hmul
    exact hmul

/-- The Fourier identity and mixed-sign nonvanishing force the common
character kernel to be trivial. -/
theorem mixedCharacterKernel_eq_bot
    (r : C) (hr : r * r = 1) (hrne : r ≠ 1)
    (f : C → ℂ)
    (hnonzero : ∀ χ : MulChar C ℂ, χ r = -1 →
      characterCoefficient f χ ≠ 0)
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent Cˣ)] :
    mixedCharacterKernel r f = ⊥ := by
  classical
  have hmixed : ∃ χ : MulChar C ℂ, χ r = -1 := by
    obtain ⟨χ, hχ⟩ := exists_character_ne_one (C := C) hrne
    rcases character_sign_of_involution r hr χ with h | h
    · exact (hχ h).elim
    · exact ⟨χ, h⟩
  ext a
  constructor
  · intro ha
    by_contra hne
    obtain ⟨χ, hχa⟩ := exists_character_ne_one (C := C) hne
    rcases character_sign_of_involution r hr χ with hplus | hminus
    · obtain ⟨χ₀, hχ₀⟩ := hmixed
      have hχ₀coeff := hnonzero χ₀ hχ₀
      have hχ₀a : χ₀ a = 1 := ha χ₀ hχ₀ hχ₀coeff
      have hprodSign : (χ₀ * χ) r = -1 := by
        rw [MulChar.mul_apply, hχ₀, hplus]
        ring
      have hprodCoeff := hnonzero (χ₀ * χ) hprodSign
      have hprodA := ha (χ₀ * χ) hprodSign hprodCoeff
      have hχaEq : χ a = 1 := by
        have hmul : χ₀ a * χ a = 1 := by
          simpa only [MulChar.mul_apply] using hprodA
        rw [hχ₀a, one_mul] at hmul
        exact hmul
      exact hχa hχaEq
    · exact hχa (ha χ hminus (hnonzero χ hminus))
  · intro ha
    simp only [Subgroup.mem_bot] at ha
    subst a
    exact Subgroup.one_mem _

/-- The Stark orbit attached to one finite abelian ray class field.

`artin` is the Artin reciprocity isomorphism from the ray class group to the
Galois group. `action` is the full Stark reciprocity law. `fourier_formula`
is the logarithmic Fourier identity. `lprime_nonzero` is the analytic
nonvanishing input for primitive mixed-sign Hecke characters. -/
structure StarkRayOrbit where
  artin : C ≃* (H ≃ₐ[K] H)
  unit : C → Hˣ
  action : ∀ a b : C,
    artin a (unit b : H) = (unit (a * b) : H)
  logValue : H → ℂ
  signClass : C
  signClass_sq : signClass * signClass = 1
  signClass_ne_one : signClass ≠ 1
  lprime : MulChar C ℂ → ℂ
  fourier_formula : ∀ χ : MulChar C ℂ,
    (∑ c : C, χ c * logValue (unit c : H)) =
      (1 - χ signClass) * lprime χ
  lprime_nonzero : ∀ χ : MulChar C ℂ,
    χ signClass = -1 → lprime χ ≠ 0

variable [FiniteDimensional K H] [IsGalois K H]

namespace StarkRayOrbit

/-- Every mixed-sign Fourier coefficient is nonzero, by the Stark Fourier
formula and the Hecke `L'` nonvanishing input. -/
theorem fourierCoefficient_ne_zero (D : StarkRayOrbit (C := C) (K := K) (H := H))
    (χ : MulChar C ℂ) (hχ : χ D.signClass = -1) :
    characterCoefficient (fun c => D.logValue (D.unit c : H)) χ ≠ 0 := by
  change (∑ c : C, χ c * D.logValue (D.unit c : H)) ≠ 0
  rw [D.fourier_formula χ]
  have hfactor : (1 - χ D.signClass : ℂ) ≠ 0 := by
    rw [hχ]
    norm_num
  exact mul_ne_zero hfactor (D.lprime_nonzero χ hχ)

/-- Translation invariance forces membership in the mixed-character kernel. -/
theorem translation_mem_mixedKernel
    (D : StarkRayOrbit (C := C) (K := K) (H := H)) (a : C)
    (hfix : ∀ c : C,
      D.logValue (D.unit (a * c) : H) = D.logValue (D.unit c : H)) :
    a ∈ mixedCharacterKernel D.signClass
      (fun c => D.logValue (D.unit c : H)) := by
  intro χ hχ hcoeff
  exact translation_fixed_character
    (fun c => D.logValue (D.unit c : H)) a hfix χ hcoeff

/-- **Injectivity of the Stark-unit orbit.** If two conjugate Stark units are
 equal, their quotient translation fixes every logarithm. Fourier
nonvanishing then forces the translating ray class to be trivial. -/
theorem unit_injective
    (D : StarkRayOrbit (C := C) (K := K) (H := H))
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent Cˣ)] :
    Function.Injective D.unit := by
  intro a b hab
  by_contra hne
  let d : C := a * b⁻¹
  have hmul : a = d * b := by
    dsimp [d]
    group
  have hdne : d ≠ 1 := by
    intro hd
    apply hne
    calc
      a = d * b := hmul
      _ = 1 * b := by rw [hd]
      _ = b := one_mul _
  have hfix : ∀ c : C,
      D.logValue (D.unit (d * c) : H) = D.logValue (D.unit c : H) := by
    intro c
    let c' : C := c * b⁻¹
    have hunit : D.unit (c' * a) = D.unit (c' * b) := by
      apply Units.ext
      calc
        (D.unit (c' * a) : H) = D.artin c' (D.unit a : H) :=
          (D.action c' a).symm
        _ = D.artin c' (D.unit b : H) := by rw [hab]
        _ = (D.unit (c' * b) : H) := D.action c' b
    have hda : d * c = c' * a := by
      exact (mul_right_comm a b⁻¹ c).trans
        ((congrArg (· * b⁻¹) (mul_comm a c)).trans (mul_right_comm c a b⁻¹))
    have hcb : c = c' * b := by
      dsimp [c']
      group
    change D.logValue (D.unit (d * c) : H) =
      D.logValue (D.unit c : H)
    rw [hda, hcb]
    exact congrArg (fun u : Hˣ => D.logValue (u : H)) hunit
  have hkernel : d ∈ mixedCharacterKernel D.signClass
      (fun c => D.logValue (D.unit c : H)) :=
    D.translation_mem_mixedKernel d hfix
  have hkernelEq := mixedCharacterKernel_eq_bot D.signClass D.signClass_sq
    D.signClass_ne_one (fun c => D.logValue (D.unit c : H))
    D.fourierCoefficient_ne_zero
  have hbot : d ∈ (⊥ : Subgroup C) := by
    rw [← hkernelEq]
    exact hkernel
  have hd : d = 1 := by simpa using hbot
  apply hne
  calc
    a = d * b := hmul
    _ = 1 * b := by rw [hd]
    _ = b := one_mul _

/-- **Global ray-class-field generation by Stark units.** The field generated
by all Stark conjugates is the entire ray class field. No field-generation
claim is assumed: the proof computes the fixing subgroup to be trivial and
then applies the finite Galois correspondence. -/
theorem rayClassField_eq_adjoin_stark_units
    (D : StarkRayOrbit (C := C) (K := K) (H := H))
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent Cˣ)] :
    IntermediateField.adjoin K (Set.range fun c => (D.unit c : H)) = ⊤ := by
  let M : IntermediateField K H :=
    IntermediateField.adjoin K (Set.range fun c => (D.unit c : H))
  have hfix : M.fixingSubgroup = ⊥ := by
    ext σ
    constructor
    · intro hσ
      have hU : (D.unit 1 : H) ∈ M := by
        dsimp [M]
        exact IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
      have hσ0 : σ (D.unit 1 : H) = (D.unit 1 : H) :=
        (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ _ hU
      let c : C := D.artin.symm σ
      have hcArtin : D.artin c = σ := D.artin.apply_symm_apply σ
      have hcUnit : D.unit (c * 1) = D.unit 1 := by
        apply Units.ext
        calc
          (D.unit (c * 1) : H) = D.artin c (D.unit 1 : H) := (D.action c 1).symm
          _ = σ (D.unit 1 : H) := by rw [hcArtin]
          _ = (D.unit 1 : H) := hσ0
      have hc : c = 1 := D.unit_injective (by simpa using hcUnit)
      have hσone : σ = 1 := by
        calc
          σ = D.artin c := hcArtin.symm
          _ = D.artin 1 := by rw [hc]
          _ = 1 := D.artin.map_one
      simpa [hσone]
    · intro hσ
      have hσone : σ = 1 := by simpa using hσ
      subst σ
      exact Subgroup.one_mem _
  have hfixed : IntermediateField.fixedField M.fixingSubgroup = M :=
    IsGalois.fixedField_fixingSubgroup M
  calc
    IntermediateField.adjoin K (Set.range fun c => (D.unit c : H)) =
        IntermediateField.fixedField M.fixingSubgroup := hfixed.symm
    _ = ⊤ := by rw [hfix]; simp

end StarkRayOrbit

end Imscribing.Millennium.StarkRayClassGeneration
