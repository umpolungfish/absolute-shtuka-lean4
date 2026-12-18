module
import Mathlib

/-!
# Finite Fourier stabilizers

For a finite abelian group and a finite complete orthogonal table of complex
characters, Fourier inversion identifies the translation stabilizer of a
function with the common kernel of the characters having nonzero Fourier
coefficient.

The orthogonality relation is supplied by the table. Concrete tables are
constructed and their orthogonality proved in the Shtuka integration module.
-/

noncomputable section

namespace StarkFourier

variable {B : Type*} [CommGroup B] [Fintype B]

/-- A finite complete table of complex characters of `B`.

The `DecidableEq` instance is an explicit parameter: the orthogonality
identity uses the diagonal indicator `if x = y then ... else ...`. -/
structure CharacterTable [DecidableEq B] where
  chars : Finset (B →* ℂˣ)
  orthogonality : ∀ x y : B,
    (∑ χ ∈ chars, ((χ x : ℂ)⁻¹ * (χ y : ℂ))) =
      if x = y then (Fintype.card B : ℂ) else 0

variable [DecidableEq B]

/-- The Fourier coefficient of `f` at the character `χ`. -/
def coefficient (f : B → ℂ) (χ : B →* ℂˣ) : ℂ :=
  ∑ b : B, (χ b : ℂ) * f b

/-- Fourier inversion, derived from character orthogonality. -/
theorem inversion (T : CharacterTable (B := B)) (f : B → ℂ) (x : B) :
    (Fintype.card B : ℂ) * f x =
      ∑ χ ∈ T.chars, ((χ x : ℂ)⁻¹ * coefficient f χ) := by
  classical
  have hdouble :
      (∑ χ ∈ T.chars,
        (χ x : ℂ)⁻¹ * (∑ y : B, (χ y : ℂ) * f y)) =
      ∑ y : B,
        (∑ χ ∈ T.chars, (χ x : ℂ)⁻¹ * (χ y : ℂ)) * f y := by
    calc
      (∑ χ ∈ T.chars,
          (χ x : ℂ)⁻¹ * (∑ y : B, (χ y : ℂ) * f y))
          = ∑ χ ∈ T.chars, ∑ y : B,
              (χ x : ℂ)⁻¹ * ((χ y : ℂ) * f y) := by
                apply Finset.sum_congr rfl
                intro χ hχ
                rw [Finset.mul_sum]
      _ = ∑ y : B, ∑ χ ∈ T.chars,
              (χ x : ℂ)⁻¹ * ((χ y : ℂ) * f y) := by
                exact Finset.sum_comm
      _ = ∑ y : B,
              (∑ χ ∈ T.chars, (χ x : ℂ)⁻¹ * (χ y : ℂ)) * f y := by
                apply Finset.sum_congr rfl
                intro y hy
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro χ hχ
                ring
  calc
    (Fintype.card B : ℂ) * f x =
        ∑ y : B, (if x = y then (Fintype.card B : ℂ) else 0) * f y := by
          simp
    _ = ∑ y : B,
        (∑ χ ∈ T.chars, (χ x : ℂ)⁻¹ * (χ y : ℂ)) * f y := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [T.orthogonality x y]
    _ = ∑ χ ∈ T.chars,
        (χ x : ℂ)⁻¹ * (∑ y : B, (χ y : ℂ) * f y) := hdouble.symm
    _ = ∑ χ ∈ T.chars, (χ x : ℂ)⁻¹ * coefficient f χ := by
          rfl

/-- Translation by `a` multiplies the `χ`-Fourier coefficient by `χ(a)⁻¹`. -/
theorem coefficient_translate (f : B → ℂ) (a : B) (χ : B →* ℂˣ) :
    coefficient (fun b => f (a * b)) χ =
      (χ a : ℂ)⁻¹ * coefficient f χ := by
  classical
  unfold coefficient
  calc
    (∑ b : B, (χ b : ℂ) * f (a * b)) =
        ∑ b : B, (χ (a⁻¹ * b) : ℂ) * f b := by
          apply Fintype.sum_equiv (Equiv.mulLeft a)
          intro b
          simp [mul_assoc]
    _ = ∑ b : B, ((χ a : ℂ)⁻¹ * (χ b : ℂ)) * f b := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [map_mul, map_inv, mul_assoc]
    _ = (χ a : ℂ)⁻¹ * ∑ b : B, (χ b : ℂ) * f b := by
          calc
            (∑ b : B, ((χ a : ℂ)⁻¹ * (χ b : ℂ)) * f b) =
                ∑ b : B, (χ a : ℂ)⁻¹ * ((χ b : ℂ) * f b) := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  ring
            _ = (χ a : ℂ)⁻¹ * ∑ b : B, (χ b : ℂ) * f b := by
                  rw [← Finset.mul_sum]

/-- The elements fixing `f` under left translation. -/
def translationStabilizer (f : B → ℂ) : Subgroup B where
  carrier := {a | ∀ b, f (a * b) = f b}
  one_mem' := by
    intro b
    simp
  mul_mem' := by
    intro a c ha hc b
    calc
      f ((a * c) * b) = f (a * (c * b)) := by rw [mul_assoc]
      _ = f (c * b) := ha (c * b)
      _ = f b := hc b
  inv_mem' := by
    intro a ha b
    have h := ha (a⁻¹ * b)
    simpa [mul_assoc] using h.symm

/-- The common kernel of all characters with nonzero Fourier coefficient. -/
def coefficientKernel (T : CharacterTable (B := B)) (f : B → ℂ) : Subgroup B where
  carrier := {a | ∀ χ ∈ T.chars, coefficient f χ ≠ 0 → χ a = 1}
  one_mem' := by
    intro χ hχ hne
    simp
  mul_mem' := by
    intro a c ha hc χ hχ hne
    rw [map_mul, ha χ hχ hne, hc χ hχ hne, one_mul]
  inv_mem' := by
    intro a ha χ hχ hne
    rw [map_inv, ha χ hχ hne, inv_one]

/-- **Fourier stabilizer theorem.** A translation fixes `f` exactly when it lies
in the common kernel of the characters with nonzero Fourier coefficient. -/
theorem translationStabilizer_eq_coefficientKernel
    (T : CharacterTable (B := B)) (f : B → ℂ) :
    translationStabilizer f = coefficientKernel T f := by
  classical
  ext a
  constructor
  · intro ha χ hχ hcoeff
    have htranslate :
        coefficient (fun b => f (a * b)) χ = coefficient f χ := by
      unfold coefficient
      apply Finset.sum_congr rfl
      intro b hb
      change (χ b : ℂ) * f (a * b) = (χ b : ℂ) * f b
      rw [ha b]
    have hmul :
        (χ a : ℂ)⁻¹ * coefficient f χ = coefficient f χ := by
      calc
        (χ a : ℂ)⁻¹ * coefficient f χ =
            coefficient (fun b => f (a * b)) χ :=
              (coefficient_translate f a χ).symm
        _ = coefficient f χ := htranslate
    have hzero : ((χ a : ℂ)⁻¹ - 1) * coefficient f χ = 0 := by
      calc
        ((χ a : ℂ)⁻¹ - 1) * coefficient f χ =
            ((χ a : ℂ)⁻¹ * coefficient f χ) - coefficient f χ := by ring
        _ = 0 := by rw [hmul, sub_self]
    have hsub : (χ a : ℂ)⁻¹ - 1 = 0 :=
      (mul_eq_zero.mp hzero).resolve_right hcoeff
    have hinv : (χ a : ℂ)⁻¹ = 1 := sub_eq_zero.mp hsub
    have hval : (χ a : ℂ) = 1 := inv_eq_one.mp hinv
    apply Units.ext
    exact hval
  · intro ha
    have hcoeff (χ : B →* ℂˣ) (hχ : χ ∈ T.chars) :
        coefficient (fun b => f (a * b)) χ = coefficient f χ := by
      calc
        coefficient (fun b => f (a * b)) χ =
            (χ a : ℂ)⁻¹ * coefficient f χ := coefficient_translate f a χ
        _ = coefficient f χ := by
          by_cases hz : coefficient f χ = 0
          · simp [hz]
          · have hk : χ a = 1 := ha χ hχ hz
            simp [hk]
    intro b
    have hleft := inversion T (fun c => f (a * c)) b
    have hright := inversion T f b
    have hsum :
        (∑ χ ∈ T.chars, (χ b : ℂ)⁻¹ * coefficient (fun c => f (a * c)) χ) =
        ∑ χ ∈ T.chars, (χ b : ℂ)⁻¹ * coefficient f χ := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [hcoeff χ hχ]
    have hcard : (Fintype.card B : ℂ) ≠ 0 := by
      have hp : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨1⟩
      exact_mod_cast (Nat.ne_of_gt hp)
    have hscaled :
        (Fintype.card B : ℂ) * f (a * b) =
          (Fintype.card B : ℂ) * f b := by
      calc
        (Fintype.card B : ℂ) * f (a * b) =
            ∑ χ ∈ T.chars,
              (χ b : ℂ)⁻¹ * coefficient (fun c => f (a * c)) χ := hleft
        _ = ∑ χ ∈ T.chars, (χ b : ℂ)⁻¹ * coefficient f χ := hsum
        _ = (Fintype.card B : ℂ) * f b := hright.symm
    exact (mul_left_cancel₀ hcard) hscaled

end StarkFourier
