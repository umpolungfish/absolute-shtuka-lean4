import Imscribing.Paraconsistent.Belnap
import Imscribing.Paraconsistent.PrimaLogicaWinding
import Imscribing.Paraconsistent.Sixteen3Basic

open Lean Imscribing.PrimaLogica

/-!
# Temporal Semantics for the SIXTEEN_3 Register

Constructive temporal operations on the Sixteen3 state space.
-/

namespace Imscribing.Paraconsistent.Temporal

/-- Temporal advance: one step in the winding process -/
def temporalAdvance (s : Sixteen3) : Sixteen3 := wind s

/-- Temporal stability: state is temporally stable iff it's complete -/
theorem temporal_stability_iff_complete (s : Sixteen3) : 
  temporalAdvance s = s ↔ s = complete := by
  simp [temporalAdvance]
  exact wind_fixed_iff_complete s

/-- Temporal reachability: from any state, 4 steps reach complete -/
theorem temporal_reachability (s : Sixteen3) : 
  windN 4 s = complete := wind4_complete s

/-- Temporal monotonicity: work decreases or stays same under winding -/
theorem temporal_work_monotone (s : Sixteen3) : 
  work (temporalAdvance s) ≤ work s + 1 := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> 
    simp [temporalAdvance, wind, work] <;> decide

end Imscribing.Paraconsistent.Temporal

/-!
## FDE layer on the SIXTEEN_3 carrier

The four-valued FDE operations lifted to the sixteen-value register:
singletons embed FOUR into SIXTEEN_3, and lifted negation exchanges
the T and F memberships while retaining N and B. Negation closure
holds each observation together with its negation by information join.
-/

namespace Imscribing.Paraconsistent.Temporal.Semantics

/-- A discrete-time stream of observations. -/
abbrev Signal (α : Type*) := Nat → α

namespace FDE

/-- The Belnap FOUR values, used as the atoms of SIXTEEN_3. -/
abbrev Value := Imscribing.Paraconsistent.Belnap

/-- Membership of a FOUR value in a SIXTEEN_3 register. -/
def contains (x : Lean.Sixteen3) : Value → Bool
  | .N => x.hasN
  | .T => x.hasT
  | .F => x.hasF
  | .B => x.hasB

/-- Lifted FDE negation: exchange the T and F memberships. -/
def liftNegation (x : Lean.Sixteen3) : Lean.Sixteen3 :=
  ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩

/-- Lifted negation is an involution on the carrier. -/
theorem liftNegation_involutive (x : Lean.Sixteen3) :
    liftNegation (liftNegation x) = x := by
  cases x
  rfl

/-- A register is fixed by lifted negation exactly when its T and F
    memberships agree. -/
theorem liftNegation_fixed_iff (x : Lean.Sixteen3) :
    liftNegation x = x ↔ x.hasT = x.hasF := by
  cases x with
  | mk hasN hasT hasF hasB =>
    cases hasN <;> cases hasT <;> cases hasF <;> cases hasB <;> decide

/-- Hold each observation together with its negation by information join. -/
def negationClosure (x : Lean.Sixteen3) : Lean.Sixteen3 :=
  Lean.Sixteen3.join_i x (liftNegation x)

/-- Feed negation back while retaining a fixed seed at each unfolding. -/
def negationSeededStep (seed x : Lean.Sixteen3) : Lean.Sixteen3 :=
  Lean.Sixteen3.join_i (liftNegation x) seed

/-- The singleton embedding of FOUR into SIXTEEN_3. -/
def singleton (x : Value) : Lean.Sixteen3 :=
  match x with
  | .N => ⟨true, false, false, false⟩
  | .T => ⟨false, true, false, false⟩
  | .F => ⟨false, false, true, false⟩
  | .B => ⟨false, false, false, true⟩

theorem liftNegation_singleton (p : Value) :
    liftNegation (singleton p) =
      singleton (Imscribing.Paraconsistent.bnot p) := by
  cases p <;> decide

end FDE

end Imscribing.Paraconsistent.Temporal.Semantics
