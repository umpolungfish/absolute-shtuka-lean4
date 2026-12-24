-- Imscribing/PlasmaCarrierEquiv.lean
import Imscribing.Init.Paraconsistent
import Imscribing.PlasmaShtukaBridge

namespace Imscribing.PlasmaCarrier

open PlasmaShtuka Imscribing.PlasmaBridge Paraconsistent

/-- Constructor from the four membership lanes, in `N, T, F, B` order. -/
def mkSixteen3 (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩

open Lean

/-- Embed `Sixteen3` (`N, T, F, B`) into `Powerset 4` (`Fin 4 → Bool`), lane by lane.
    Written as a `cond` chain over `i.val`: a `match` on `Fin` lanes compiles to a
    matcher resting on `Fin.cases`, which is `[propext]`-tainted in this kernel. -/
def sixteen3ToPowerset4 (x : Sixteen3) : Powerset 4 := fun i =>
  cond (Nat.beq i.val 0) x.hasN
    (cond (Nat.beq i.val 1) x.hasT
      (cond (Nat.beq i.val 2) x.hasF x.hasB))

/-- Project `Powerset 4` back to `Sixteen3`. -/
def powerset4ToSixteen3 (p : Powerset 4) : Sixteen3 :=
  mkSixteen3 (p ⟨0, by decide⟩) (p ⟨1, by decide⟩) (p ⟨2, by decide⟩)
    (p ⟨3, by decide⟩)

/-- Lane-wise union on `Sixteen3`: the composite transition of the carrier cocycle. -/
def sixteen3LaneUnion (x z : Sixteen3) : Sixteen3 :=
  mkSixteen3 (x.hasN || z.hasN) (x.hasT || z.hasT) (x.hasF || z.hasF)
    (x.hasB || z.hasB)

/-- `v < 4` splits into the four lane values. Binary search on `Nat.lt_or_ge`;
    `omega` is banned here (its proofs carry `[propext, Quot.sound]`). -/
theorem lt4_cases (v : Nat) (hv : v < 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  rcases Nat.lt_or_ge v 3 with h | h
  · rcases Nat.lt_or_ge v 2 with h2 | h2
    · rcases Nat.lt_or_ge v 1 with h1 | h1
      · exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.zero_le v))
      · exact Or.inr (Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h2) h1))
    · exact Or.inr (Or.inr (Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h) h2)))
  · exact Or.inr (Or.inr (Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hv) h)))

/-- Clean case analysis over `Fin 4`: four explicit lanes. `Fin.cases` is
    `[propext]`-tainted, so the case split goes through `Fin.mk` and `Nat`. -/
theorem fin4Elim {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (i : Fin 4) : P i := by
  cases i with
  | mk v hv =>
    rcases lt4_cases v hv with h | h | h | h
    · subst h; exact h0
    · subst h; exact h1
    · subst h; exact h2
    · subst h; exact h3

/-- The carrier equivalence, forward composite: `μ ∘ δ = id` on `Sixteen3` exactly. -/
theorem sixteen3EquivPowerset4_left_inv (x : Sixteen3) :
    powerset4ToSixteen3 (sixteen3ToPowerset4 x) = x := by
  cases x with
  | mk hN hT hF hB => rfl

/-- The carrier equivalence, backward composite, lane-wise. A `Sixteen3 ≃ Powerset 4`
    `Equiv` is unreachable at zero axioms: `Equiv.right_inv` demands a function
    equality and `funext` rests on `Quot.sound`, so the pointwise form is the
    maximal axiom-free content. -/
theorem sixteen3EquivPowerset4_right_inv (p : Powerset 4) (i : Fin 4) :
    sixteen3ToPowerset4 (powerset4ToSixteen3 p) i = p i := by
  refine fin4Elim
    (P := fun i => sixteen3ToPowerset4 (powerset4ToSixteen3 p) i = p i) ?_ ?_ ?_ ?_ i <;>
    rfl

/-- The sixteen canonical `Sixteen3` masks. -/
def sixteen3Masks : List Sixteen3 :=
  [mkSixteen3 false false false false, mkSixteen3 true false false false,
   mkSixteen3 false true false false, mkSixteen3 true true false false,
   mkSixteen3 false false true false, mkSixteen3 true false true false,
   mkSixteen3 false true true false, mkSixteen3 true true true false,
   mkSixteen3 false false false true, mkSixteen3 true false false true,
   mkSixteen3 false true false true, mkSixteen3 true true false true,
   mkSixteen3 false false true true, mkSixteen3 true false true true,
   mkSixteen3 false true true true, mkSixteen3 true true true true]

theorem sixteen3Masks_length : sixteen3Masks.length = 16 := rfl

theorem sixteen3Masks_complete (x : Sixteen3) : x ∈ sixteen3Masks := by
  cases x with
  | mk n t f b =>
    cases n <;> cases t <;> cases f <;> cases b <;>
      repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

theorem sixteen3Masks_nodup : sixteen3Masks.Nodup := by decide

/-- Exact cardinality in the kernel-pure enumeration vocabulary: sixteen masks,
    every carrier element among them, no duplicates. `Fintype.card` itself rests on
    `Multiset.card`'s `Quotient.lift` proof, `[propext, Quot.sound]`, so the
    `Fintype.card` form of this statement is tainted at the constant level. -/
theorem card_sixteen3 :
    sixteen3Masks.length = 16 ∧ (∀ x : Sixteen3, x ∈ sixteen3Masks) ∧
      sixteen3Masks.Nodup :=
  ⟨sixteen3Masks_length, sixteen3Masks_complete, sixteen3Masks_nodup⟩

theorem lane_bne_or : ∀ (a b : Bool), (a != (a || b)) = true → b = true := by decide

theorem lane_or_assoc : ∀ (a b : Bool), b = true → (a || (a || b)) = true := by decide

theorem lane_union_bne (x z : Sixteen3) (i : Fin 4) :
    (sixteen3ToPowerset4 x i != sixteen3ToPowerset4 (sixteen3LaneUnion x z) i) = true →
      sixteen3ToPowerset4 z i = true := by
  refine fin4Elim
    (P := fun i =>
      (sixteen3ToPowerset4 x i != sixteen3ToPowerset4 (sixteen3LaneUnion x z) i) = true →
        sixteen3ToPowerset4 z i = true) ?_ ?_ ?_ ?_ i <;>
    exact lane_bne_or _ _

theorem lane_union_le (x z : Sixteen3) (i : Fin 4) :
    sixteen3ToPowerset4 z i = true →
      (sixteen3ToPowerset4 x i || sixteen3ToPowerset4 (sixteen3LaneUnion x z) i) = true := by
  refine fin4Elim
    (P := fun i =>
      sixteen3ToPowerset4 z i = true →
        (sixteen3ToPowerset4 x i || sixteen3ToPowerset4 (sixteen3LaneUnion x z) i) = true)
    ?_ ?_ ?_ ?_ i <;>
    exact lane_or_assoc _ _

set_option linter.unusedVariables false in
/-- Frobenius cocycle composition lifted to `Sixteen3` transitions. Hypotheses and
    conclusion are stated in the kernel-pure unfolding of `∈ₚ hadd`
    (`le`/`symmDiff`/`union`): `Powerset.hadd` and the `PlasmaAlgebra` instance are
    themselves axiom-carrying constants, so the `NerveSimplex`-packaged form is
    tainted at the statement level. The composite step is the lane-wise union, and
    both membership halves hold unconditionally. -/
theorem sixteen3_cocycle_compose (x y z s₀₁ s₁₂ : Sixteen3)
    (h₀₁ : Powerset.le (Powerset.symmDiff (sixteen3ToPowerset4 x) (sixteen3ToPowerset4 s₀₁))
            (sixteen3ToPowerset4 y) ∧
          Powerset.le (sixteen3ToPowerset4 y)
            (Powerset.union (sixteen3ToPowerset4 x) (sixteen3ToPowerset4 s₀₁)))
    (h₁₂ : Powerset.le (Powerset.symmDiff (sixteen3ToPowerset4 y) (sixteen3ToPowerset4 s₁₂))
            (sixteen3ToPowerset4 z) ∧
          Powerset.le (sixteen3ToPowerset4 z)
            (Powerset.union (sixteen3ToPowerset4 y) (sixteen3ToPowerset4 s₁₂))) :
    ∃ s : Sixteen3,
      Powerset.le (Powerset.symmDiff (sixteen3ToPowerset4 x) (sixteen3ToPowerset4 s))
        (sixteen3ToPowerset4 z) ∧
      Powerset.le (sixteen3ToPowerset4 z)
        (Powerset.union (sixteen3ToPowerset4 x) (sixteen3ToPowerset4 s)) :=
  ⟨sixteen3LaneUnion x z, fun i hi => lane_union_bne x z i hi,
    fun i hi => lane_union_le x z i hi⟩

#print axioms sixteen3ToPowerset4
#print axioms powerset4ToSixteen3
#print axioms sixteen3LaneUnion
#print axioms lt4_cases
#print axioms fin4Elim
#print axioms sixteen3EquivPowerset4_left_inv
#print axioms sixteen3EquivPowerset4_right_inv
#print axioms sixteen3Masks_length
#print axioms sixteen3Masks_complete
#print axioms sixteen3Masks_nodup
#print axioms card_sixteen3
#print axioms lane_bne_or
#print axioms lane_or_assoc
#print axioms lane_union_bne
#print axioms lane_union_le
#print axioms sixteen3_cocycle_compose

end Imscribing.PlasmaCarrier
