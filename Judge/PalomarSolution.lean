module
/-
Palomar Solution: the Challenge statement is proved from the substantive
formalization in Imscribing.Millennium.Hilbert12Closure.
-/
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.Galois.Basic
import Imscribing.Millennium.GeneralStarkHilbert12Contract
import Imscribing.Millennium.Hilbert12Closure
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Palomar.Hilbert12

open scoped NumberField

universe u v

/-- Genuine arithmetic Frobenius characterization: `frob_p ∈ Gal(L/K)` induces `x ↦ x^(N p)`
    modulo every prime `P` of `𝓞 L` lying over `p`. -/
def IsFrobeniusAt (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (frob_p : L ≃ₐ[K] L) : Prop :=
  ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
    ∀ x : 𝓞 L,
      Ideal.Quotient.mk P.asIdeal
        (NumberField.RingOfIntegers.mapRingEquiv frob_p.toRingEquiv x) =
      (Ideal.Quotient.mk P.asIdeal x) ^ (Nat.card (𝓞 K ⧸ p.asIdeal))

/-- Ray modulus `𝔭 = (𝔭₀, 𝔭_∞)` of `K`: an integral ideal `𝔭₀ ⊆ 𝓞 K` and a set of real places. -/
structure RayModulus (K : Type u) [Field K] [NumberField K] where
  finitePart : Ideal (𝓞 K)
  finitePart_ne_bot : finitePart ≠ ⊥
  infinitePart : Set (NumberField.InfinitePlace K)
  infinitePart_real : ∀ w ∈ infinitePart, w.IsReal

/-- Explicit class field theory package: a ray-modulus indexed generator whose
    generated intermediate fields are abelian and Galois over `K`, and whose
    index action matches genuine residue-field Frobenius. -/
structure ExplicitCFTPackage (K : Type u) [Field K] [NumberField K]
    [Algebra K ℂ] where
  Index : RayModulus K → Type
  evalGen : (m : RayModulus K) → Index m → ℂ
  frobIndex : (m : RayModulus K) →
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Index m → Index m

/-- Hilbert's Twelfth Problem: explicit class field theory for an arbitrary number field.
    The contract: a ray-modulus indexed generator package whose generated intermediate
    fields are abelian and Galois over `K`, whose index action matches genuine residue-field
    Frobenius, and whose generated fields exhaust all abelian extensions of `K`. -/
def Hilbert12thExplicitCFT
    (K : Type u) [instF_K : Field K] [instNF_K : NumberField K] [instAlg_KC : Algebra K ℂ] : Prop :=
  ∃ pkg : ExplicitCFTPackage K,
    (∀ (m : RayModulus K),
      ∃ (_ : Fintype (pkg.Index m)),
      let H : IntermediateField K ℂ :=
        @IntermediateField.adjoin K instF_K ℂ (inferInstance : Field ℂ) instAlg_KC
          (Set.range (pkg.evalGen m))
      ∃ (hFD : FiniteDimensional K H),
        let instFD_QH : FiniteDimensional ℚ H :=
          @FiniteDimensional.trans ℚ K H
            (inferInstance : DivisionRing ℚ)
            (inferInstance : DivisionRing K)
            (inferInstance : AddCommGroup H)
            (inferInstance : Module ℚ K)
            (inferInstance : Module K H)
            (inferInstance : Module ℚ H)
            (inferInstance : IsScalarTower ℚ K H)
            instNF_K.to_finiteDimensional
            hFD
        let instF_H : Field H := inferInstance
        let instAlg_KH : Algebra K H := inferInstance
        let instCZ_H : CharZero H :=
          ⟨fun a b hab => Nat.cast_injective (R := ℂ) (congrArg Subtype.val hab)⟩
        let instNF_H : NumberField H :=
          @NumberField.mk H instF_H instCZ_H instFD_QH
        ∃ (instGal_KH : IsGalois K H),
          (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
          (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
            ¬ (m.finitePart ≤ p.asIdeal) →
            ∃ frob_p : H ≃ₐ[K] H,
              @IsFrobeniusAt K H instF_K instF_H instAlg_KH instNF_K instNF_H p frob_p ∧
              ∀ idx : pkg.Index m,
                (frob_p ⟨pkg.evalGen m idx,
                  @IntermediateField.subset_adjoin K instF_K ℂ (inferInstance : Field ℂ) instAlg_KC
                    (Set.range (pkg.evalGen m)) (pkg.evalGen m idx) ⟨idx, rfl⟩⟩ : ℂ) =
                  pkg.evalGen m (pkg.frobIndex m p idx))) ∧
    (∀ (L : Type u) [instF_L : Field L] [instAlg_KL : Algebra K L] [instNF_L : NumberField L]
      [instGal_KL : IsGalois K L] (hcomm_KL : ∀ g h : Gal(L/K), g.trans h = h.trans g),
      ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
        ∀ y : L, ι y ∈ IntermediateField.adjoin K (Set.range (pkg.evalGen m)))

private def toRepoRay (K : Type u) [Field K] [NumberField K]
    (m : RayModulus K) : Imscribing.Millennium.GeneralStark.RayModulus K where
  finitePart := m.finitePart
  finitePart_ne_bot := m.finitePart_ne_bot
  infinitePart := m.infinitePart
  infinitePart_real := m.infinitePart_real

private def fromRepoRay (K : Type u) [Field K] [NumberField K]
    (m : Imscribing.Millennium.GeneralStark.RayModulus K) : RayModulus K where
  finitePart := m.finitePart
  finitePart_ne_bot := m.finitePart_ne_bot
  infinitePart := m.infinitePart
  infinitePart_real := m.infinitePart_real

private theorem toRepoRay_fromRepoRay (K : Type u) [Field K] [NumberField K]
    (m : Imscribing.Millennium.GeneralStark.RayModulus K) :
    toRepoRay K (fromRepoRay K m) = m := by
  cases m
  rfl

private def fromRepoPkg (K : Type u) [Field K] [NumberField K] [Algebra K ℂ]
    (p : Imscribing.Millennium.GeneralStark.ExplicitCFTPackage K) : ExplicitCFTPackage K where
  Index m := p.Index (toRepoRay K m)
  evalGen m := p.evalGen (toRepoRay K m)
  frobIndex m q i := p.frobIndex (toRepoRay K m) q i

/-- Hilbert's Twelfth Problem, proved from the substantive formalization. -/
theorem hilbert_twelfth_explicit_cft (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] :
    Hilbert12thExplicitCFT K := by
  obtain ⟨p, hp₁, hp₂⟩ :=
    Imscribing.Millennium.GeneralStark.hilbert12th_explicit_cft_finite K
  refine ⟨fromRepoPkg K p, ?_, ?_⟩
  · intro m
    obtain ⟨hfin, hrest⟩ := hp₁ (toRepoRay K m)
    refine ⟨hfin, ?_⟩
    dsimp [fromRepoPkg, toRepoRay, IsFrobeniusAt,
      Imscribing.Millennium.GeneralStark.IsFrobeniusAt] at hrest ⊢
    exact hrest
  · intro L _ _ _ _ hAb
    obtain ⟨m, ι, hm⟩ := hp₂ L hAb
    refine ⟨fromRepoRay K m, ι, ?_⟩
    intro y
    dsimp [fromRepoPkg]
    rw [toRepoRay_fromRepoRay K m]
    exact hm y

end Palomar.Hilbert12

end
