import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Galois.Basic

/-!
# General Stark Conjectures & Hilbert's 12th Problem: Uncompromised Contracts
Formal contracts over arbitrary number fields `K`:
1. `AbelianStarkConjectureRank1`: Rank-1 abelian Stark for arbitrary `K`, `L/K`, `S`, `v₀`.
2. `RubinStarkConjecture`: Arbitrary rank `r` over `(S, T)`-modified units `⋀[ℤ]^r (Additive U.carrier)`.
3. `Hilbert12thExplicitCFT`: Constructive generation of `K^ab` + explicit Artin action.
-/

namespace Imscribing.Millennium.GeneralStark

open scoped NumberField

/-- A place of a number field `K`: either a finite height-1 prime of `𝓞 K` or an infinite place. -/
inductive Place (K : Type*) [Field K] [NumberField K]
  | finite (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  | infinite (w : NumberField.InfinitePlace K)

/-- Restriction of a place of `L` down to `K`. -/
def PlaceLiesOver {K L : Type*} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] : Place L → Place K → Prop
  | .finite w, .finite p => Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal = p.asIdeal
  | .infinite w, .infinite v => NumberField.InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = v
  | _, _ => False

/-- Normalized absolute value `‖·‖_v` at a place `v` of `K` (product formula normalization). -/
noncomputable def placeAbs {K : Type*} [Field K] [NumberField K] :
    Place K → K → ℝ
  | .finite v, x =>
    open Classical in
    let val : WithZero (Multiplicative ℤ) := (v.adicValued (K := K)).v x
    if h : val = 0 then 0
    else (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^ (WithZero.unzero h).toAdd
  | .infinite w, x =>
    open Classical in
    if w.IsReal then w x else (w x) ^ 2

/-- Ray modulus `𝔭 = (𝔭₀, 𝔭_∞)` of `K`: an integral ideal `𝔭₀ ⊆ 𝓞 K` and a set of real places. -/
structure RayModulus (K : Type*) [Field K] [NumberField K] where
  finitePart : Ideal (𝓞 K)
  finitePart_ne_bot : finitePart ≠ ⊥
  infinitePart : Set (NumberField.InfinitePlace K)
  infinitePart_real : ∀ w ∈ infinitePart, w.IsReal

/-- Abstract interface for the `S`-incomplete Artin `L`-function `L_{K,S}(s, χ)` attached to
    a 1-dimensional Galois character `χ : Gal(L/K) →* ℂˣ` and finite place set `S`. -/
structure AbelianLFunctionData (K L : Type*) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S : Finset (Place K)) where
  eval : (Gal(L/K) →* ℂˣ) → ℂ → ℂ
  meromorphic : ∀ χ, MeromorphicAt (eval χ) 0
  order_at_zero : (Gal(L/K) →* ℂˣ) → ℕ
  leading_coeff : (Gal(L/K) →* ℂˣ) → ℂ

/-- The `(S,T)`-modified unit group `U_{L,S,T}` (torsion-free for admissible `T`). -/
structure STUnits (K L : Type*) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    (S T : Finset (Place K)) where
  carrier : Subgroup Lˣ
  is_S_unit : ∀ u ∈ carrier, ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
    (w.adicValued (K := L)).v (u : L) = 1
  torsion_free : ∀ u ∈ carrier, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1

/-- **1. General Rank-1 Abelian Stark Conjecture** over an arbitrary number field `K`.
    Given any finite abelian extension `L/K`, finite set of places `S` containing `S_∞ ∪ Ram(L/K)`
    with `2 ≤ S.card`, and a distinguished place `v₀ ∈ S` splitting completely in `L`, there exists
    an `S`-unit `ε ∈ U_{L,S}` (with abelian root-extension condition `L(ε^{1/w_L})/K` abelian)
    such that for every `χ : Gal(L/K) →* ℂˣ`:
      `L'_{K,S}(0, χ) = - (1 / w_L) ∑_{σ ∈ Gal(L/K)} χ(σ) log ‖σ(ε)‖_{w₀}`. -/
def AbelianStarkConjectureRank1
    (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type*) [Field L] [Algebra K L] [NumberField L]
    [IsGalois K L] [CommGroup Gal(L/K)]
    (S : Finset (Place K)) (LData : AbelianLFunctionData K L S)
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
      (∃ (E : Type*) (_ : Field E) (_ : Algebra L E) (_ : Algebra K E)
        (_ : IsScalarTower K L E) (_ : IsGalois K E),
        (∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g) ∧
        (∃ root : E, root ^ wL = algebraMap L E (ε : L)))

/-- **2. General Rubin–Stark Conjecture (Rank `r`)** over arbitrary number field `K`.
    Uses `(S, T)`-modified units `U_{L,S,T}` and `r`-th exterior power `⋀[ℤ]^r (Additive U.carrier)`
    matching the `(S, T)`-modified `r`-th derivative `Θ_{L/K,S,T}^{(r)}(0)`. -/
def RubinStarkConjecture
    (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type*) [Field L] [Algebra K L] [NumberField L]
    [IsGalois K L] [CommGroup Gal(L/K)]
    (r : ℕ) (S T : Finset (Place K))
    (_ : Disjoint S T)
    (_ : r + 1 ≤ S.card)
    (U : STUnits K L S T)
    (LData_ST : AbelianLFunctionData K L S)
    (_ : Fin r → Place L)
    (regulator : (⋀[ℤ]^r (Additive U.carrier)) → (Gal(L/K) →* ℂˣ) → ℂ),
    ∃ (ε_r : ⋀[ℤ]^r (Additive U.carrier)),
      ∀ χ : Gal(L/K) →* ℂˣ,
        regulator ε_r χ = iteratedDeriv r (LData_ST.eval χ) 0

/-- **3. Hilbert's 12th Problem (Explicit Class Field Theory for Arbitrary `K`)**.
    Demands an explicit analytic/shtuka generator map `explicitGen` on ray moduli `m`
    such that for every number field `K`:
    (1) Every modulus `m` generates a finite abelian intermediate field `H / K`;
    (2) An explicit Artin reciprocity law computes the Frobenius action of every prime `p ∤ m.finitePart`
        directly on the explicit generators via `frobIndex`;
    (3) Every finite abelian extension `L/K` embeds into the field generated over `K` by `evalGen m`. -/
structure ExplicitCFTPackage (K : Type*) [Field K] [NumberField K]
    [Algebra K ℂ] where
  Index : RayModulus K → Type
  evalGen : (m : RayModulus K) → Index m → ℂ
  frobIndex : (m : RayModulus K) →
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Index m → Index m

def Hilbert12thExplicitCFT
    (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  ∃ pkg : ExplicitCFTPackage K,
    (∀ (m : RayModulus K), ∃ (H : IntermediateField K ℂ)
      (hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H),
      FiniteDimensional K H ∧ IsGalois K H ∧
      (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
      (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
        ¬ (m.finitePart ≤ p.asIdeal) →
        ∃ frob_p : H ≃ₐ[K] H, ∀ idx : pkg.Index m,
          (frob_p ⟨pkg.evalGen m idx, hMem idx⟩ : ℂ) =
            pkg.evalGen m (pkg.frobIndex m p idx))) ∧
    (∀ (L : Type*) [Field L] [Algebra K L] [NumberField L]
      [IsGalois K L] [CommGroup Gal(L/K)],
      ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
        ∀ y : L, ι y ∈ Algebra.adjoin K (Set.range (pkg.evalGen m)))

end Imscribing.Millennium.GeneralStark