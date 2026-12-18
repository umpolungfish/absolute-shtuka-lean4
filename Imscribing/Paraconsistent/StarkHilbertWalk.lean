module
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace Imscribing.Paraconsistent.StarkHilbertWalk

/-- Exact 16-state carrier `SIXTEEN_3 = P({N, T, F, B})` with weights 1, 2, 4, 8
    matching `Lean.Sixteen3` in `p4rakernel`. -/
structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving DecidableEq, Repr

namespace Sixteen3

def none : Sixteen3 := ⟨false, false, false, false⟩
def all  : Sixteen3 := ⟨true, true, true, true⟩
def singN : Sixteen3 := ⟨true, false, false, false⟩
def singT : Sixteen3 := ⟨false, true, false, false⟩
def singF : Sixteen3 := ⟨false, false, true, false⟩
def singB : Sixteen3 := ⟨false, false, false, true⟩
def bothTF : Sixteen3 := ⟨false, true, true, false⟩ -- mask 6: {T, F}

def toMask (x : Sixteen3) : Fin 16 :=
  ⟨(if x.hasN then 1 else 0) + (if x.hasT then 2 else 0) +
   (if x.hasF then 4 else 0) + (if x.hasB then 8 else 0), by
    rcases x with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide⟩

def ofMask (m : Nat) : Sixteen3 :=
  ⟨(m % 2 == 1), ((m / 2) % 2 == 1), ((m / 4) % 2 == 1), ((m / 8) % 2 == 1)⟩

/-- Information order `≤_i`: inclusion on all four memberships `{N, T, F, B}`. -/
@[reducible] def le_i (a b : Sixteen3) : Prop :=
  (a.hasN → b.hasN) ∧ (a.hasT → b.hasT) ∧ (a.hasF → b.hasF) ∧ (a.hasB → b.hasB)

/-- Truth order `≤_t`: inclusion on `{T, B}`, reverse inclusion on `{N, F}`. -/
@[reducible] def le_t (a b : Sixteen3) : Prop :=
  (a.hasT → b.hasT) ∧ (a.hasB → b.hasB) ∧ (b.hasN → a.hasN) ∧ (b.hasF → a.hasF)

/-- Falsity order `≤_f`: inclusion on `{F, B}`, reverse inclusion on `{N, T}`. -/
@[reducible] def le_f (a b : Sixteen3) : Prop :=
  (a.hasF → b.hasF) ∧ (a.hasB → b.hasB) ∧ (b.hasN → a.hasN) ∧ (b.hasT → a.hasT)

def join_i (a b : Sixteen3) : Sixteen3 :=
  ⟨a.hasN || b.hasN, a.hasT || b.hasT, a.hasF || b.hasF, a.hasB || b.hasB⟩

def meet_i (a b : Sixteen3) : Sixteen3 :=
  ⟨a.hasN && b.hasN, a.hasT && b.hasT, a.hasF && b.hasF, a.hasB && b.hasB⟩

/-- Split `δ` and Fuse `μ` satisfying the core Frobenius law `μ ∘ δ = id`. -/
def delta (x : Sixteen3) : Bool × Bool × Bool × Bool :=
  (x.hasN, x.hasT, x.hasF, x.hasB)

def mu (p : Bool × Bool × Bool × Bool) : Sixteen3 :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

theorem mu_comp_delta (x : Sixteen3) : mu (delta x) = x := by
  cases x; rfl

/-- Lifted FOUR negation: swaps `T` and `F`, preserves `N` and `B`. -/
def neg4 (x : Sixteen3) : Sixteen3 :=
  ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩

/-- Non-boolean Inclosure operator: absorbs seed, promotes `{T, F}` paradox glut into `B`. -/
def inc (seed x : Sixteen3) : Sixteen3 :=
  let u := join_i x seed
  ⟨u.hasN, u.hasT, u.hasF, u.hasB || (u.hasT && u.hasF)⟩

/-- Distinction Axiom: `Inc(Inc)` never collapses to Void (`none`). -/
theorem inc_self_ne_none : inc singB (inc singB singB) ≠ none := by
  decide

/-- Fixed Point Mandate: `[B]` (`all`) is a fixed point of `inc singB`. -/
theorem inc_all_fixed : inc singB all = all := by
  decide

/-- Monotonicity of `inc` in `≤_i` for every seed. -/
theorem inc_mono_i (seed a b : Sixteen3) (h : le_i a b) :
    le_i (inc seed a) (inc seed b) := by
  rcases h with ⟨hN, hT, hF, hB⟩
  simp only [le_i, inc, join_i, Bool.or_eq_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (ha | hs); exact Or.inl (hN ha); exact Or.inr hs
  · rintro (ha | hs); exact Or.inl (hT ha); exact Or.inr hs
  · rintro (ha | hs); exact Or.inl (hF ha); exact Or.inr hs
  · rintro ((haB | hsB) | ⟨ht, hf⟩)
    · exact Or.inl (Or.inl (hB haB))
    · exact Or.inl (Or.inr hsB)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases ht with haT | hsT; exact Or.inl (hT haT); exact Or.inr hsT
      · rcases hf with haF | hsF; exact Or.inl (hF haF); exact Or.inr hsF

/-- Non-Commutative Re-entry (`retainAfterInject` vs `injectAfterRetain` from `p4rakernel`). -/
def retainTF (x : Sixteen3) : Sixteen3 := ⟨false, x.hasT, x.hasF, false⟩
def injectB  (x : Sixteen3) : Sixteen3 := ⟨x.hasN, x.hasT, x.hasF, true⟩

theorem re_entry_noncommutative :
    retainTF (injectB bothTF) ≠ injectB (retainTF bothTF) := by
  decide

/-- Re-entry idempotency of the closure operator `R(x) := inc singB (join_i x (neg4 x))`. -/
def reentryOp (x : Sixteen3) : Sixteen3 := inc singB (join_i x (neg4 x))

theorem reentry_idempotent (x : Sixteen3) :
    reentryOp (reentryOp x) = reentryOp x := by
  rcases x with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-- Monotonic Informational Walk `W` through the Stark + Hilbert-12th closure phases:
    0: Void `∅` (base field `K` unpartitioned)
    1: `{N}` (ramification & signature modulus `f = f₀ f_∞` distinguished)
    2: `{N, T}` (Shintani / Mellin analytic derivative `L'(0, χ)` certified)
    3: `{N, T, F}` (GLUT: torsion `W_L` & mixed-signature parity contradiction held)
    4: `{N, T, F, B}` (`[B]`: `(S, T)`-modified Rubin-Stark + Explicit CFT Artin reciprocity) -/
def starkHilbertWalk : Fin 5 → Sixteen3
  | 0 => none
  | 1 => singN
  | 2 => ⟨true, true, false, false⟩
  | 3 => ⟨true, true, true, false⟩
  | 4 => all

theorem walk_strict_monotone (k : Fin 4) :
    le_i (starkHilbertWalk k.castSucc) (starkHilbertWalk k.succ) ∧
    starkHilbertWalk k.castSucc ≠ starkHilbertWalk k.succ := by
  fin_cases k <;> decide

end Sixteen3
end Imscribing.Paraconsistent.StarkHilbertWalk