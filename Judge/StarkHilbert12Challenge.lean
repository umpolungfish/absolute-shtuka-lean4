import Imscribing.Millennium.GeneralStarkHilbert12Contract

namespace Judge.Challenge

open Imscribing.Millennium.GeneralStark

/-- Clean restatement of Hilbert's 12th Problem without inline `sorry` in the statement. -/
def Hilbert12thContract
    (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  ∃ pkg : ExplicitCFTPackage K,
    (∀ (m : RayModulus K), ∃ (H : Subfield ℂ)
      (hK : ∀ x : K, algebraMap K ℂ x ∈ H)
      (hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H),
      ∃ (_ : FiniteDimensional K H) (_ : IsGalois K H),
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

/-- Challenge 1: General Rank-1 Abelian Stark Conjecture for every number field `K`. -/
theorem general_abelian_stark_rank1
    (K : Type*) [Field K] [NumberField K] :
    AbelianStarkConjectureRank1 K := by
  sorry

/-- Challenge 2: General Rubin-Stark Conjecture (arbitrary rank `r`) for every number field `K`. -/
theorem general_rubin_stark
    (K : Type*) [Field K] [NumberField K] :
    RubinStarkConjecture K := by
  sorry

/-- Challenge 3: Hilbert's 12th Problem (Explicit Class Field Theory) for every number field `K`. -/
theorem hilbert_twelfth_explicit_cft
    (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] :
    Hilbert12thContract K := by
  sorry

end Judge.Challenge