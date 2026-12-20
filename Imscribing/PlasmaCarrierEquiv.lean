-- Imscribing/PlasmaCarrierEquiv.lean
import Imscribing.Init.Paraconsistent
import Imscribing.PlasmaShtukaBridge

namespace Imscribing.PlasmaCarrier

open PlasmaShtuka Imscribing.PlasmaBridge Paraconsistent


/-- Embed `Sixteen3` (`N, T, F, B`) into `Powerset 4` (`Fin 4 → Bool`). -/
def sixteen3ToPowerset4 (x : Sixteen3) : Powerset 4 := fun i =>
  match i with
  | ⟨0, _⟩ => x.hasN
  | ⟨1, _⟩ => x.hasT
  | ⟨2, _⟩ => x.hasF
  | ⟨3, _⟩ => x.hasB

/-- Project `Powerset 4` back to `Sixteen3`. -/
def powerset4ToSixteen3 (p : Powerset 4) : Sixteen3 :=
  ⟨p ⟨0, by omega⟩, p ⟨1, by omega⟩, p ⟨2, by omega⟩, p ⟨3, by omega⟩⟩

/-- Exact equivalence `Sixteen3 ≃ Powerset 4` preserving cardinality `16` and `μ ∘ δ = id` strata. -/
def sixteen3EquivPowerset4 : Sixteen3 ≃ Powerset 4 where
  toFun := sixteen3ToPowerset4
  invFun := powerset4ToSixteen3
  left_inv x := by
    cases x with
    | mk hN hT hF hB => rfl
  right_inv p := by
    funext i
    fin_cases i <;> simp [sixteen3ToPowerset4, powerset4ToSixteen3]

instance : Fintype Sixteen3 :=
  Fintype.ofEquiv (Powerset 4) sixteen3EquivPowerset4.symm

theorem card_sixteen3 : Fintype.card Sixteen3 = 16 := by
  rw [Fintype.card_congr sixteen3EquivPowerset4, card_powerset4]

/-- Lift `frobenius_cocycle_compose` directly onto `Sixteen3` transitions
    in `P4raShtukaCarrier` and `P4raBSDCarrier`. -/
theorem sixteen3_cocycle_compose (x y z s₀₁ s₁₂ : Sixteen3)
    (h₀₁ : sixteen3ToPowerset4 y ∈ₚ PlasmaAlgebra.hadd (sixteen3ToPowerset4 x) (sixteen3ToPowerset4 s₀₁))
    (h₁₂ : sixteen3ToPowerset4 z ∈ₚ PlasmaAlgebra.hadd (sixteen3ToPowerset4 y) (sixteen3ToPowerset4 s₁₂)) :
    ∃ (σ : NerveSimplex (Powerset 4) 2),
      powerset4ToSixteen3 (σ.vertices ⟨0, by omega⟩) = x ∧
      powerset4ToSixteen3 (σ.vertices ⟨1, by omega⟩) = y ∧
      powerset4ToSixteen3 (σ.vertices ⟨2, by omega⟩) = z ∧
      sixteen3ToPowerset4 z ∈ₚ
        PlasmaAlgebra.hadd (sixteen3ToPowerset4 x) (σ.step ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  obtain ⟨σ, hv0, hv1, hv2, _, _, hcoh⟩ :=
    frobenius_cocycle_compose (sixteen3ToPowerset4 x) (sixteen3ToPowerset4 y)
      (sixteen3ToPowerset4 z) (sixteen3ToPowerset4 s₀₁) (sixteen3ToPowerset4 s₁₂) h₀₁ h₁₂
  exact ⟨σ, by rw [hv0]; exact sixteen3EquivPowerset4.left_inv x,
    by rw [hv1]; exact sixteen3EquivPowerset4.left_inv y,
    by rw [hv2]; exact sixteen3EquivPowerset4.left_inv z, hcoh⟩

#print axioms sixteen3EquivPowerset4
#print axioms card_sixteen3
#print axioms sixteen3_cocycle_compose

end Imscribing.PlasmaCarrier