/-
  Layer 4 of the Shintani Stark-unit construction for a real quadratic field.

  This module collects the final passage from the Barnes double-zeta
  derivative values (Layer 3, `ShintaniBarnesLayer3`) to the Stark unit:
  the partial product `S₂`, its logarithm, the character-weighted unit
  `∏ c, (∏ r ∈ R c, S₂ r.1) ^ (χ c)`, and the identity
  `exp(L'(0,χ)) = that unit`.  It also packages the Galois realization
  data (Artin action on the unit algebra) used by the master closure.

  The ideal-generator extraction below is the blueprint's
  `extractIdealGenerators`: a concrete pair of elements of `𝓞 F`
  generating a nonzero ideal `I` as `ℤ`-module, with the multiplicity
  and independence clauses stated in `𝓞 F` arithmetic.
-/
module
import Mathlib
import Imscribing.Millennium.ShintaniBase
import Imscribing.Millennium.ShintaniBarnesLayer3

namespace Imscribing.Millennium.Shintani

open Real Finset NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The two `𝓞 F`-generators of a nonzero ideal `I` of a real quadratic
field: they span `I` over `ℤ` and form an independent pair. -/
noncomputable def extractIdealGenerators
    (hdeg : Module.finrank ℚ F = 2) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    { p : 𝓞 F × 𝓞 F // p.1 ∈ I ∧ p.2 ∈ I ∧
      (∀ x ∈ I, ∃ m n : ℤ, (m : 𝓞 F) * p.1 + (n : 𝓞 F) * p.2 = x) ∧
      (∀ m n : ℤ, (m : 𝓞 F) * p.1 + (n : 𝓞 F) * p.2 = 0 → m = 0 ∧ n = 0) } := by
  let b := Classical.choice (nonzeroIdealZBasis hdeg I hI)
  haveI : Module.Finite ℤ I := Module.Finite.of_injective (M := I) (N := 𝓞 F)
    (Submodule.subtype I) (fun _ _ h => Subtype.ext h)
  refine ⟨((b 0 : I).1, (b 1 : I).1), (b 0 : I).2, (b 1 : I).2, ?_, ?_⟩
  · intro x hx
    have hrep : (⟨x, hx⟩ : I) =
        (b.repr ⟨x, hx⟩ 0) • b 0 + (b.repr ⟨x, hx⟩ 1) • b 1 := by
      have hsum := b.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    have hval := congrArg Subtype.val hrep
    refine ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, ?_⟩
    push_cast at hval
    simp only [zsmul_eq_mul] at hval
    exact hval.symm
  · intro m n hmn
    have h0 : m • (b 0 : I) + n • (b 1 : I) = 0 := by
      apply Subtype.ext
      push_cast
      simp only [zsmul_eq_mul]
      exact hmn
    have hsum : ∑ i : Fin 2, ![m, n] i • b i = 0 := by
      rw [Fin.sum_univ_two]
      simpa using h0
    have hcoord :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) ![m, n] hsum
    exact ⟨by simpa using hcoord 0, by simpa using hcoord 1⟩

/-- The partial product of double-sine values over one ray-class
representative set. -/
noncomputable def shintaniPartialUnit (S₂ : ℝ → ℝ) (R_c : Finset (ℝ × ℝ)) : ℝ :=
  ∏ r ∈ R_c, S₂ r.1

theorem shintaniPartialUnit_pos {S₂ : ℝ → ℝ} {R_c : Finset (ℝ × ℝ)}
    (h_pos : ∀ r ∈ R_c, 0 < S₂ r.1) : 0 < shintaniPartialUnit S₂ R_c :=
  Finset.prod_pos h_pos

theorem log_shintaniPartialUnit {S₂ : ℝ → ℝ} {R_c : Finset (ℝ × ℝ)}
    (h_pos : ∀ r ∈ R_c, 0 < S₂ r.1) :
    Real.log (shintaniPartialUnit S₂ R_c) = ∑ r ∈ R_c, Real.log (S₂ r.1) := by
  unfold shintaniPartialUnit
  exact Real.log_prod (fun r hr => (h_pos r hr).ne')

/-- The character-weighted Stark unit built from the partial products. -/
noncomputable def shintaniCharacterStarkUnit {C : Type*} [Fintype C]
    (χ : C → ℝ) (S₂ : ℝ → ℝ) (R : C → Finset (ℝ × ℝ)) : ℝ :=
  ∏ c : C, (shintaniPartialUnit S₂ (R c)) ^ (χ c)

theorem shintaniCharacterStarkUnit_pos {C : Type*} [Fintype C] {χ : C → ℝ}
    {S₂ : ℝ → ℝ} {R : C → Finset (ℝ × ℝ)}
    (h_pos : ∀ c, ∀ r ∈ R c, 0 < S₂ r.1) :
    0 < shintaniCharacterStarkUnit χ S₂ R :=
  Finset.prod_pos fun c _ =>
    Real.rpow_pos_of_pos (shintaniPartialUnit_pos (h_pos c)) _

/-- Layer 4 identity: exponentiating the Layer-3 derivative formula
recovers the character-weighted Stark unit. -/
theorem exp_L_deriv_zero_eq_starkUnit {C : Type*} [Fintype C]
    (χ : C → ℝ) (S₂ : ℝ → ℝ) (R : C → Finset (ℝ × ℝ))
    (L_deriv_zero : ℝ)
    (h_pos : ∀ c, ∀ r ∈ R c, 0 < S₂ r.1)
    (h_layer3 : L_deriv_zero = ∑ c : C, χ c * ∑ r ∈ R c, Real.log (S₂ r.1)) :
    Real.exp L_deriv_zero = shintaniCharacterStarkUnit χ S₂ R := by
  have hpos : 0 < shintaniCharacterStarkUnit χ S₂ R :=
    shintaniCharacterStarkUnit_pos h_pos
  have h_log : Real.log (shintaniCharacterStarkUnit χ S₂ R) = L_deriv_zero := by
    unfold shintaniCharacterStarkUnit
    rw [Real.log_prod (fun c _ =>
      (Real.rpow_pos_of_pos (shintaniPartialUnit_pos (h_pos c)) _).ne')]
    rw [h_layer3]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.log_rpow (shintaniPartialUnit_pos (h_pos c)),
      log_shintaniPartialUnit (h_pos c)]
  rw [← h_log]
  exact Real.exp_log hpos

/-- Package of the data of a Galois realization of the Stark unit:
a finite abelian group `C` of ray classes, a ℚ-algebra field `H`, the
unit valued in `Hˣ`, and its Artin action with the covariance law
`artin b (unit c) = unit (b⁻¹ c)`. -/
structure ShintaniGaloisRealization (C : Type*) [CommGroup C] [Fintype C]
    (H : Type*) [Field H] [Algebra ℚ H] where
  unitAlg : C → Hˣ
  artin : C →* (H ≃ₐ[ℚ] H)
  artin_action : ∀ b c : C, artin b (unitAlg c : H) = (unitAlg (b⁻¹ * c) : H)

/-- The Artin action transports a character-weighted product of units
by relabelling the class index. -/
theorem artin_map_starkCombination {C : Type*} [CommGroup C] [Fintype C]
    {H : Type*} [Field H] [Algebra ℚ H]
    (G : ShintaniGaloisRealization C H) (a : C → ℤ) (b : C) :
    G.artin b (∏ c : C, ((G.unitAlg c : H) ^ (a c))) =
      ∏ c : C, ((G.unitAlg (b⁻¹ * c) : H) ^ (a c)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun c _ => by
    rw [map_zpow₀, G.artin_action b c]

end Imscribing.Millennium.Shintani

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.Shintani.ShintaniGaloisRealization.artin_action
#print axioms Imscribing.Millennium.Shintani.artin_map_starkCombination
#print axioms Imscribing.Millennium.Shintani.exp_L_deriv_zero_eq_starkUnit
#print axioms Imscribing.Millennium.Shintani.log_shintaniPartialUnit
#print axioms Imscribing.Millennium.Shintani.shintaniCharacterStarkUnit_pos
#print axioms Imscribing.Millennium.Shintani.shintaniPartialUnit_pos
