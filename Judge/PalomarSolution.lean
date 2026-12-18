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
public import Judge.PalomarStatement
import Imscribing.Millennium.GeneralStarkHilbert12Contract
import Imscribing.Millennium.Hilbert12Closure

@[expose] public section

namespace Palomar.Hilbert12

open scoped NumberField

universe u v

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
    Imscribing.Millennium.GeneralStark.hilbert12th_explicit_cft_closed K
  refine ⟨fromRepoPkg K p, ?_, ?_⟩
  · intro m
    dsimp [fromRepoPkg, toRepoRay, IsFrobeniusAt,
      Imscribing.Millennium.GeneralStark.IsFrobeniusAt]
    exact hp₁ (toRepoRay K m)
  · intro L _ _ _ _ hAb
    obtain ⟨m, ι, hm⟩ := hp₂ L hAb
    refine ⟨fromRepoRay K m, ι, ?_⟩
    intro y
    dsimp [fromRepoPkg]
    rw [toRepoRay_fromRepoRay K m]
    exact hm y

end Palomar.Hilbert12

end
