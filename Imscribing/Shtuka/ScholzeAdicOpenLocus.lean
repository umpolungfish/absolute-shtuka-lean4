import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# The Frobenius-stable open locus `[ϖ] ≠ 0` in `Spet W(R)`

Affinoid algebraic core of lift 2. For a characteristic-`p` ring `R` and
`ϖ ∈ R`, the open locus `[ϖ] ≠ 0` inside `Spa W(R)` is represented by
`W(R)[1/[ϖ]]`. Witt Frobenius sends `[ϖ]` to `[ϖ]^p`, so it preserves the
open locus and induces an endomorphism of `W(R)[1/[ϖ]]`.
-/

namespace ScholzeAdicOpenLocus

open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

/-- The `p`-typical Witt vectors `W(R)`, affine ring of `Spa W(R)`. -/
abbrev Ainf (p : ℕ) (R : Type*) := WittVector p R

/-- Teichmüller lift `[ϖ] ∈ W(R)`. -/
noncomputable def adicTeich (ϖ : R) : Ainf p R := WittVector.teichmuller p ϖ

/-- Witt Frobenius sends `[ϖ]` to `[ϖ]^p` in characteristic `p`. -/
theorem frobenius_teichmuller_pow (ϖ : R) :
    WittVector.frobenius (p := p) (R := R) (adicTeich ϖ) = (adicTeich ϖ) ^ p := by
  dsimp [adicTeich]
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
    frobenius_def, map_pow]

theorem adicTeich_ne_zero [IsReduced R] {ϖ : R} (hϖ : ϖ ≠ 0) :
    adicTeich (p := p) ϖ ≠ (0 : Ainf p R) := by
  intro h
  have h0 := congrArg (fun x : Ainf p R => x.coeff 0) h
  exact hϖ (by simpa [adicTeich, WittVector.teichmuller] using h0)

/-- The affine ring of the open locus `[ϖ] ≠ 0 ⊂ Spa W(R)`. -/
abbrev AdicOpenRing (ϖ : R) := Localization.Away (adicTeich (p := p) ϖ)

/-- Frobenius preserves `[ϖ] ≠ 0` because `[ϖ]^p` is a unit in `W(R)[1/[ϖ]]`. -/
noncomputable def adicOpenFrob (ϖ : R) : AdicOpenRing (p := p) ϖ →+* AdicOpenRing (p := p) ϖ :=
  Localization.awayLift
    ((algebraMap (Ainf p R) (AdicOpenRing (p := p) ϖ)).comp
      (WittVector.frobenius (p := p) (R := R)))
    (adicTeich (p := p) ϖ)
    (by
      change IsUnit ((algebraMap (Ainf p R) (AdicOpenRing (p := p) ϖ))
        (WittVector.frobenius (p := p) (R := R) (adicTeich (p := p) ϖ)))
      rw [frobenius_teichmuller_pow, map_pow]
      exact IsUnit.pow p (IsLocalization.Away.algebraMap_isUnit
        (S := AdicOpenRing (p := p) ϖ) (x := adicTeich (p := p) ϖ)))

/-- Frobenius maps `[ϖ]` to `[ϖ]^p` inside the open ring. -/
theorem adicOpenFrob_teich (ϖ : R) :
    adicOpenFrob ϖ (algebraMap (Ainf p R) (AdicOpenRing (p := p) ϖ) (adicTeich ϖ)) =
      (algebraMap (Ainf p R) (AdicOpenRing (p := p) ϖ) (adicTeich ϖ)) ^ p := by
  simp [adicOpenFrob, Localization.awayLift, frobenius_teichmuller_pow, map_pow]

/-- Frobenius preserves the distinguished open `D([ϖ])` on prime ideals:
    if `[ϖ] ∉ P`, then `[ϖ] ∉ P.comap φ`. -/
theorem frobenius_preserves_open (ϖ : R) (P : Ideal (Ainf p R)) [P.IsPrime]
    (h : adicTeich (p := p) ϖ ∉ P) :
    adicTeich (p := p) ϖ ∉ P.comap (WittVector.frobenius (p := p) (R := R)) := by
  intro hp
  have hp_pow : (adicTeich (p := p) ϖ) ^ p ∈ P := by
    rw [← frobenius_teichmuller_pow]
    exact hp
  exact h ((inferInstance : P.IsPrime).mem_of_pow_mem p hp_pow)

#print axioms ScholzeAdicOpenLocus.frobenius_teichmuller_pow
#print axioms ScholzeAdicOpenLocus.adicOpenFrob
#print axioms ScholzeAdicOpenLocus.frobenius_preserves_open

end ScholzeAdicOpenLocus
