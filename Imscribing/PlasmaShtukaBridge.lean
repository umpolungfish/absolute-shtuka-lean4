-- Imscribing/PlasmaShtukaBridge.lean
import Imscribing.PlasmaInclosure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Imscribing.PlasmaBridge

open PlasmaShtuka

/-- Kernel-pure cardinality of the Belnap `FOUR` plasma `Powerset 2` (`4 = 2^2`). -/
theorem card_powerset2 : Fintype.card (Powerset 2) = 4 := by
  dsimp [Powerset]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Kernel-pure cardinality of the `Sixteen3` plasma `Powerset 4` (`16 = 2^4`). -/
theorem card_powerset4 : Fintype.card (Powerset 4) = 16 := by
  dsimp [Powerset]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Kernel-pure general cardinality `Fintype.card (Powerset n × Powerset n) = 4 ^ n`,
    matching `Fintype.card (WHIdx n)` and `(mlOrbit n).card` for every `n : ℕ`. -/
theorem card_powerset_sq (n : ℕ) :
    Fintype.card (Powerset n × Powerset n) = 4 ^ n := by
  dsimp [Powerset]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_mul, h22]

/-- Kernel-pure cardinality of the `d = 2048` phase-space plasma `Powerset 11 × Powerset 11`
    (`2048^2 = 4^11`), eliminating `native_decide` from phase-space cardinality checks. -/
theorem card_powerset11_sq :
    Fintype.card (Powerset 11 × Powerset 11) = 2048 ^ 2 := by
  dsimp [Powerset]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- `2`-dimensional Segal horn composition (`k = 0`, inner horn `j = 1`) in `Powerset n`:
    given two coherent Frobenius transitions `x ⊞ s₀₁ ∋ y` and `y ⊞ s₁₂ ∋ z`,
    `segal_weak_kan_horn_filling` produces the composite `2`-simplex witnessing `x ⊞ step₀₂ ∋ z`
    with exact face matching (`∂₂ σ = f₀₁`, `∂₀ σ = f₁₂`). -/
theorem frobenius_cocycle_compose {n : Nat} [NeZero n]
    (x y z s₀₁ s₁₂ : Powerset n)
    (h₀₁ : y ∈ₚ PlasmaAlgebra.hadd x s₀₁)
    (h₁₂ : z ∈ₚ PlasmaAlgebra.hadd y s₁₂) :
    ∃ (σ : NerveSimplex (Powerset n) 2),
      σ.vertices ⟨0, by omega⟩ = x ∧
      σ.vertices ⟨1, by omega⟩ = y ∧
      σ.vertices ⟨2, by omega⟩ = z ∧
      σ.step ⟨0, by omega⟩ ⟨1, by omega⟩ = s₀₁ ∧
      σ.step ⟨1, by omega⟩ ⟨2, by omega⟩ = s₁₂ ∧
      z ∈ₚ PlasmaAlgebra.hadd x (σ.step ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  let f₀₁ : NerveSimplex (Powerset n) 1 := {
    vertices := fun i => if i.val = 0 then x else y
    step := fun p q => if p.val = 0 ∧ q.val = 1 then s₀₁ else Powerset.empty n
    coherent := by
      intro p q hpq
      fin_cases p <;> fin_cases q
      · exact PlasmaAlgebra.hadd_weak_unit x
      · exact h₀₁
      · exfalso; exact absurd hpq (by decide)
      · exact PlasmaAlgebra.hadd_weak_unit y
  }
  let f₁₂ : NerveSimplex (Powerset n) 1 := {
    vertices := fun i => if i.val = 0 then y else z
    step := fun p q => if p.val = 0 ∧ q.val = 1 then s₁₂ else Powerset.empty n
    coherent := by
      intro p q hpq
      fin_cases p <;> fin_cases q
      · exact PlasmaAlgebra.hadd_weak_unit y
      · exact h₁₂
      · exfalso; exact absurd hpq (by decide)
      · exact PlasmaAlgebra.hadd_weak_unit z
  }
  let horn : Horn (Powerset n) 0 ⟨1, by omega⟩ := {
    faces := fun fidx _ =>
      if fidx.val = 0 then f₁₂ else f₀₁
    compat_vertices := by
      intro a b ha hb ia ib hab
      fin_cases a <;> fin_cases b
      all_goals try exact False.elim (ha rfl)
      all_goals try exact False.elim (hb rfl)
      all_goals fin_cases ia <;> fin_cases ib
      all_goals
        have hval := congrArg Fin.val hab
        simp [faceSkip] at hval
      all_goals simp [f₀₁, f₁₂]
    compat_steps := by
      intro a b ha hb pa qa pb qb hpa hqa
      fin_cases a <;> fin_cases b
      all_goals try exact False.elim (ha rfl)
      all_goals try exact False.elim (hb rfl)
      all_goals fin_cases pa <;> fin_cases qa <;> fin_cases pb <;> fin_cases qb
      all_goals
        have hpv := congrArg Fin.val hpa
        have hqv := congrArg Fin.val hqa
        simp [faceSkip] at hpv hqv
      all_goals simp [f₀₁, f₁₂]
  }
  obtain ⟨σ, hσ⟩ := segal_weak_kan_horn_filling n 0 ⟨1, by omega⟩ horn
  have hf2 : NerveSimplex.face σ ⟨2, by omega⟩ = f₀₁ := hσ ⟨2, by omega⟩ (by decide)
  have hf0 : NerveSimplex.face σ ⟨0, by omega⟩ = f₁₂ := hσ ⟨0, by omega⟩ (by decide)
  have hv0 : σ.vertices ⟨0, by omega⟩ = x := by
    have h := congrArg (fun τ => τ.vertices ⟨0, by omega⟩) hf2
    simpa [NerveSimplex.face, faceSkip, f₀₁] using h
  have hv1 : σ.vertices ⟨1, by omega⟩ = y := by
    have h := congrArg (fun τ => τ.vertices ⟨1, by omega⟩) hf2
    simpa [NerveSimplex.face, faceSkip, f₀₁] using h
  have hv2 : σ.vertices ⟨2, by omega⟩ = z := by
    have h := congrArg (fun τ => τ.vertices ⟨1, by omega⟩) hf0
    simpa [NerveSimplex.face, faceSkip, f₁₂] using h
  have hs01 : σ.step ⟨0, by omega⟩ ⟨1, by omega⟩ = s₀₁ := by
    have h := congrArg (fun τ => τ.step ⟨0, by omega⟩ ⟨1, by omega⟩) hf2
    simpa [NerveSimplex.face, faceSkip, f₀₁] using h
  have hs12 : σ.step ⟨1, by omega⟩ ⟨2, by omega⟩ = s₁₂ := by
    have h := congrArg (fun τ => τ.step ⟨0, by omega⟩ ⟨1, by omega⟩) hf0
    simpa [NerveSimplex.face, faceSkip, f₁₂] using h
  refine ⟨σ, hv0, hv1, hv2, hs01, hs12, ?_⟩
  rw [← hv0, ← hv2]
  exact σ.coherent ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)

#print axioms card_powerset2
#print axioms card_powerset4
#print axioms card_powerset_sq
#print axioms card_powerset11_sq
#print axioms frobenius_cocycle_compose

end Imscribing.PlasmaBridge