module
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Meromorphic.Basic
import Imscribing.Millennium.GeneralStarkHilbert12Contract

/-!
# Emptiness / Refutation Audit for the Unconstrained Dec 15 Stark Contracts

Proves that without Euler-product pinning on `AbelianLFunctionData` and regulator pinning on
`RubinStarkConjecture`, the unconstrained Dec 15 formulations `LegacyAbelianStarkRank1 ℚ` and
`LegacyRubinStark ℚ` are refutable in Lean (`0 sorry`, standard axioms only), motivating the
hardened contracts in `GeneralStarkHilbert12Contract.lean`.
-/

noncomputable section

namespace Imscribing.Millennium.GeneralStarkEmptiness

open scoped NumberField
open Classical
open Imscribing.Millennium.GeneralStark

/-- Unconstrained Dec 15 `AbelianLFunctionData`: `eval` is not pinned to an Euler product. -/
structure LegacyAbelianLFunctionData (K L : Type) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S : Finset (Place K)) where
  eval : (Gal(L/K) →* ℂˣ) → ℂ → ℂ
  meromorphic : ∀ χ, MeromorphicAt (eval χ) 0
  order_at_zero : (Gal(L/K) →* ℂˣ) → ℕ
  leading_coeff : (Gal(L/K) →* ℂˣ) → ℂ

/-- Unconstrained Dec 15 `STUnits`. -/
structure LegacySTUnits (K L : Type) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S T : Finset (Place K)) where
  carrier : Subgroup Lˣ
  is_S_unit : ∀ u ∈ carrier, ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
    (w.adicValued (K := L)).v (u : L) = 1
  torsion_free : ∀ u ∈ carrier, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1

/-- Unconstrained Dec 15 `AbelianStarkConjectureRank1`. -/
def LegacyAbelianStarkRank1 (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [NumberField L]
    [IsGalois K L] [CommGroup Gal(L/K)]
    (S : Finset (Place K)) (LData : LegacyAbelianLFunctionData K L S)
    (v₀ : Place K) (_ : v₀ ∈ S)
    (w₀ : Place L) (_ : PlaceLiesOver w₀ v₀)
    (wL : ℕ) (_ : 0 < wL),
    (∀ w : NumberField.InfinitePlace K, Place.infinite w ∈ S) →
    2 ≤ S.card →
    ∃ ε : Lˣ,
      (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
        (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
        (w.adicValued (K := L)).v (ε : L) = 1) ∧
      (∀ χ : Gal(L/K) →* ℂˣ,
        deriv (LData.eval χ) 0 =
          - (1 / (wL : ℂ)) * ∑ σ : Gal(L/K),
            (χ σ : ℂ) * (Real.log (placeAbs w₀ (σ (ε : L))) : ℂ)) ∧
      (∃ (E : Type) (_ : Field E) (_ : Algebra L E) (_ : Algebra K E)
        (_ : IsScalarTower K L E) (_ : IsGalois K E),
        (∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g) ∧
        (∃ root : E, root ^ wL = algebraMap L E (ε : L)))

/-- Unconstrained Dec 15 `RubinStarkConjecture`. -/
def LegacyRubinStark (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [NumberField L]
    [IsGalois K L] [CommGroup Gal(L/K)]
    (r : ℕ) (S T : Finset (Place K))
    (_ : Disjoint S T)
    (_ : r + 1 ≤ S.card)
    (U : LegacySTUnits K L S T)
    (LData_ST : LegacyAbelianLFunctionData K L S)
    (_ : Fin r → Place L)
    (regulator : (⋀[ℤ]^r (Additive U.carrier)) → (Gal(L/K) →* ℂˣ) → ℂ),
    ∃ (ε_r : ⋀[ℤ]^r (Additive U.carrier)),
      ∀ χ : Gal(L/K) →* ℂˣ,
        regulator ε_r χ = iteratedDeriv r (LData_ST.eval χ) 0

private def ratInfPlace : NumberField.InfinitePlace ℚ :=
  NumberField.InfinitePlace.mk (algebraMap ℚ ℂ)

private theorem ratInfPlace_unique (w : NumberField.InfinitePlace ℚ) :
    w = ratInfPlace := by
  rw [← NumberField.InfinitePlace.mk_embedding w]
  congr 1
  ext q
  simp

private noncomputable def ratPrimeTwo : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(2 : ℤ)})
  isPrime := by
    have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    exact Ideal.IsPrime.comap _
  ne_bot := by
    intro hbot
    have hmem : (2 : 𝓞 ℚ) ∈
        Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(2 : ℤ)}) := by
      rw [Ideal.mem_comap, map_ofNat]
      exact Ideal.subset_span rfl
    rw [hbot, Ideal.mem_bot] at hmem
    have h2 : (2 : ℤ) = 0 := by
      have := congrArg (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) hmem
      simp at this
    norm_num at h2

private noncomputable def ratTestFinset : Finset (Place ℚ) :=
  {Place.infinite ratInfPlace, Place.finite ratPrimeTwo}

private theorem ratTestFinset_inf (w : NumberField.InfinitePlace ℚ) :
    Place.infinite w ∈ ratTestFinset := by
  rw [ratInfPlace_unique w]
  simp [ratTestFinset]

private theorem ratTestFinset_card : 2 ≤ ratTestFinset.card := by
  have hne : Place.infinite ratInfPlace ≠ Place.finite ratPrimeTwo := by simp
  rw [ratTestFinset, Finset.card_pair hne]

private instance : Subsingleton Gal(ℚ/ℚ) := ⟨fun σ τ => by ext x; simp⟩

private instance : CommGroup Gal(ℚ/ℚ) where
  mul_comm a b := Subsingleton.elim (a * b) (b * a)

/-- Refutation of unconstrained `LegacyAbelianStarkRank1 ℚ`: taking `LData.eval _ s = I * s`
    gives `deriv = I` while the Stark RHS is purely real. -/
theorem legacyAbelianStarkRank1_false : ¬ LegacyAbelianStarkRank1 ℚ := by
  intro h
  let LData : LegacyAbelianLFunctionData ℚ ℚ ratTestFinset :=
    { eval := fun _ s => Complex.I * s
      meromorphic := fun _ => (analyticAt_const.mul analyticAt_id).meromorphicAt
      order_at_zero := fun _ => 1
      leading_coeff := fun _ => Complex.I }
  have hlies : PlaceLiesOver (K := ℚ) (L := ℚ)
      (Place.infinite ratInfPlace) (Place.infinite ratInfPlace) := by
    simp [PlaceLiesOver, ratInfPlace, NumberField.InfinitePlace.mk_embedding]
  obtain ⟨ε, _, hderiv, _⟩ :=
    h ℚ ratTestFinset LData (Place.infinite ratInfPlace)
      (ratTestFinset_inf ratInfPlace) (Place.infinite ratInfPlace) hlies
      1 one_pos ratTestFinset_inf ratTestFinset_card
  have h1 := hderiv 1
  have hLHS : deriv (LData.eval 1) 0 = Complex.I := by
    have hf : LData.eval 1 = fun s : ℂ => Complex.I * s := rfl
    rw [hf]
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I |>.deriv
  rw [hLHS] at h1
  have him := congrArg Complex.im h1
  have hRHS_im :
      (-((1 : ℂ) / (1 : ℕ)) *
        ∑ σ : Gal(ℚ/ℚ), (((1 : Gal(ℚ/ℚ) →* ℂˣ) σ : ℂ) *
          (Real.log (placeAbs (Place.infinite ratInfPlace) (σ (ε : ℚ))) : ℂ))).im = 0 := by
    simp [Complex.mul_im, Complex.neg_im]
  rw [Complex.I_im, hRHS_im] at him
  norm_num at him

/-- Refutation of unconstrained `LegacyRubinStark ℚ`: taking `regulator = 0` and
    `LData_ST.eval _ s = s` yields `0 = 1`. -/
theorem legacyRubinStark_false : ¬ LegacyRubinStark ℚ := by
  intro h
  let U : LegacySTUnits ℚ ℚ ratTestFinset ∅ :=
    { carrier := ⊥
      is_S_unit := fun u hu w _ => by
        rw [Subgroup.mem_bot] at hu
        subst hu
        simp
      torsion_free := fun u hu _ _ _ => by
        rw [Subgroup.mem_bot] at hu
        exact hu }
  let LData_ST : LegacyAbelianLFunctionData ℚ ℚ ratTestFinset :=
    { eval := fun _ s => s
      meromorphic := fun _ => analyticAt_id.meromorphicAt
      order_at_zero := fun _ => 1
      leading_coeff := fun _ => 1 }
  obtain ⟨ε_r, hreg⟩ :=
    h ℚ 1 ratTestFinset ∅ (Finset.disjoint_empty_right _) ratTestFinset_card U LData_ST
      (fun _ => Place.infinite ratInfPlace) (fun _ _ => 0)
  have h1 := hreg 1
  have hderiv : iteratedDeriv 1 (LData_ST.eval 1) 0 = 1 := by
    rw [iteratedDeriv_one]
    exact (hasDerivAt_id (0 : ℂ)).deriv
  rw [hderiv] at h1
  norm_num at h1

end Imscribing.Millennium.GeneralStarkEmptiness
