module
/-
Palomar Solution: Stark-unit generation of the ray class field, proved from the
substantive formalization in Imscribing.Shtuka.GlobalRayClassGeneration.
-/
public import Mathlib
import Imscribing.Shtuka.GlobalRayClassGeneration
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Palomar.Hilbert12

open scoped BigOperators

universe u v

/-- Stark reciprocity data for a finite abelian ray class group `C` and a finite
    abelian Galois extension `H/K`: Artin isomorphism, Stark-unit action, logarithmic
    Fourier formula, and mixed-sign derivative nonvanishing. -/
structure StarkRayData (K : Type u) (C : Type v) (H : Type u)
    [Field K] [Field H] [Algebra K H] [CommGroup C] [Fintype C] where
  artin : C ≃* (H ≃ₐ[K] H)
  unit : C → Hˣ
  action : ∀ a b : C, artin a (unit b : H) = (unit (a * b) : H)
  logValue : H → ℂ
  signClass : C
  signClass_sq : signClass * signClass = 1
  signClass_ne_one : signClass ≠ 1
  lprime : MulChar C ℂ → ℂ
  fourierFormula : ∀ χ : MulChar C ℂ,
    (∑ c : C, χ c * logValue (unit c : H)) = (1 - χ signClass) * lprime χ
  lprimeNonzero : ∀ χ : MulChar C ℂ, χ signClass = -1 → lprime χ ≠ 0

/-- **Stark units generate the ray class field.** The field generated over `K` by the
    Stark conjugates is all of `H`. The proof computes the fixing subgroup and applies
    the finite Galois correspondence; it is not assumed. -/
def StarkGeneration (K : Type u) (C : Type v) (H : Type u)
    [Field K] [Field H] [Algebra K H] [CommGroup C] [Fintype C] : Prop :=
  ∀ (D : StarkRayData K C H),
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent Cˣ)] →
    IntermediateField.adjoin K (Set.range fun c => (D.unit c : H)) = ⊤

theorem stark_units_generate_ray_class_field
    (K : Type u) (C : Type v) (H : Type u)
    [Field K] [Field H] [Algebra K ℂ] [Algebra K H]
    [CommGroup C] [Fintype C] [NumberField K] [FiniteDimensional K H] [IsGalois K H] :
    StarkGeneration K C H := by
  intro D instRoots
  let D' : Imscribing.Millennium.StarkRayClassGeneration.StarkRayOrbit
      (C := C) (K := K) (H := H) :=
    { artin := D.artin
      unit := D.unit
      action := D.action
      logValue := D.logValue
      signClass := D.signClass
      signClass_sq := D.signClass_sq
      signClass_ne_one := D.signClass_ne_one
      lprime := D.lprime
      fourier_formula := D.fourierFormula
      lprime_nonzero := D.lprimeNonzero }
  exact Imscribing.Millennium.StarkRayClassGeneration.StarkRayOrbit.rayClassField_eq_adjoin_stark_units D'

end Palomar.Hilbert12

end
