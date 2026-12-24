import Imscribing.Paraconsistent.PrimaLogicaFragments
import Imscribing.Paraconsistent.PrimaLogicaWork
import Imscribing.Paraconsistent.PrimaLogicaNativeExpressivity
import Imscribing.Paraconsistent.PrimaLogicaUniversality

/-!
# Prima Logica Bridge: Expressivity Closure, Trilattice Trajectory,
  Non-Commutative Re-entry, Frobenius Split/Fuse, and Kernel Equivalences
-/

namespace Imscribing.PrimaLogica.Bridge

open Lean
open Imscribing.PrimaLogica

abbrev NS16 := Lean.Sixteen3
abbrev TS16 := Lean.Sixteen3
abbrev LatticeOp := Imscribing.Paraconsistent.CombinatoryReentry.LatticeOp
abbrev LiftNeg := Imscribing.Paraconsistent.Temporal.Semantics.FDE.liftNegation

/-! ## 1. Equivalence between NSReentry.Sixteen3 and Temporal.Semantics.Sixteen3 -/

def nsToTs (x : NS16) : TS16 :=
  Sixteen3.ofBelnap x.hasN x.hasT x.hasF x.hasB

def tsToNs (x : TS16) : NS16 :=
  Sixteen3.ofBelnap x.hasN x.hasT x.hasF x.hasB

theorem ts_ns_roundtrip (x : NS16) : tsToNs (nsToTs x) = x := by
  rcases x with ⟨n, t, f, b⟩
  rfl

theorem ns_ts_roundtrip (x : TS16) : nsToTs (tsToNs x) = x := by
  rcases x with ⟨n, t, f, b⟩
  rfl

/-! ## 2. Exact Unexpressibility of `wind` in {6 LatticeOps, FDE.liftNegation, constants} -/

/-- Unary operations definable from the 6 LatticeOps, FDE.liftNegation, and constants. -/
inductive TFClone : (TS16 → TS16) → Prop
  | id : TFClone (fun x => x)
  | const (c : TS16) : TFClone (fun _ => c)
  | lattice (op : LatticeOp) {f g : TS16 → TS16} :
      TFClone f → TFClone g → TFClone (fun x => op.apply (f x) (g x))
  | neg {f : TS16 → TS16} :
      TFClone f → TFClone (fun x => LiftNeg (f x))

/-- Every function in `TFClone` is (T, F)-determined. -/
theorem tfClone_tf_determined {f : TS16 → TS16} (hf : TFClone f) :
    ∀ x y : TS16, x.hasT = y.hasT → x.hasF = y.hasF →
      (f x).hasT = (f y).hasT ∧ (f x).hasF = (f y).hasF := by
  induction hf with
  | id =>
      intro x y ht hf
      exact ⟨ht, hf⟩
  | const c =>
      intro _ _ _ _
      exact ⟨rfl, rfl⟩
  | lattice op _ _ ihf ihg =>
      intro x y ht hf
      rcases ihf x y ht hf with ⟨hfT, hfF⟩
      rcases ihg x y ht hf with ⟨hgT, hgF⟩
      refine ⟨?_, ?_⟩ <;> cases op <;>
        dsimp only [Imscribing.Paraconsistent.CombinatoryReentry.LatticeOp.apply, Lean.Sixteen3.join_i,
          Lean.Sixteen3.meet_i, Lean.Sixteen3.join_t, Lean.Sixteen3.meet_t,
          Lean.Sixteen3.join_f, Lean.Sixteen3.meet_f] <;>
        first | rw [hfT, hgT] | rw [hfF, hgF]
  | neg _ ihf =>
      rename_i g a
      intro x y ht hf
      rcases ihf x y ht hf with ⟨_, hF⟩
      have hT := (ihf x y ht hf).1
      have hx := Imscribing.PrimaLogica.NativeExpressivityRevised.native_negation_exchanges_T_F (g x)
      have hy := Imscribing.PrimaLogica.NativeExpressivityRevised.native_negation_exchanges_T_F (g y)
      exact ⟨hx.1.trans (hF.trans hy.1.symm), hx.2.trans (hT.trans hy.2.symm)⟩

/-- `wind` (transported to `TS16`) is outside `TFClone`. -/
def windTS (x : TS16) : TS16 := nsToTs (wind (tsToNs x))

theorem wind_not_in_TFClone : ¬ TFClone windTS := by
  intro h
  have hdet := tfClone_tf_determined h
    (nsToTs unmarked) (nsToTs onlyN) rfl rfl
  have hT := hdet.1
  change false = true at hT
  cases hT

/-! ## 3. Single-Primitive Closure: `neg_t` (`truth_swap`) Makes `wind` Branch-Free -/

/-- Shramko-Wansing truth-axis negation `-_t` (`N ↔ T`, `F ↔ B`). -/
def neg_t (x : TS16) : TS16 :=
  Sixteen3.ofBelnap x.hasT x.hasN x.hasB x.hasF

def onlyNTS : TS16 := Sixteen3.ofBelnap true false false false

/-- Exact branch-free algebraic form of `wind` over {join_i, meet_i, LiftNeg, neg_t, onlyN}. -/
def windComb (x : TS16) : TS16 :=
  let nAtT   := neg_t (Sixteen3.meet_i x onlyNTS)
  let ntAtF  := LiftNeg (Sixteen3.meet_i x nAtT)
  let ntfAtB := neg_t (Sixteen3.meet_i x ntAtF)
  Sixteen3.join_i x (Sixteen3.join_i onlyNTS (Sixteen3.join_i nAtT (Sixteen3.join_i ntAtF ntfAtB)))

theorem windComb_eq_wind (x : TS16) : windComb x = windTS x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

/-! ## 4. Full Trilattice Trajectory `(≤_i, ≤_t, ≤_f)` on `stage 0..4` -/

@[inline] private def ble (a b : Bool) : Bool := !a || b

def nsLe_t (x y : NS16) : Bool :=
  ble x.hasT y.hasT && ble x.hasB y.hasB && ble y.hasN x.hasN && ble y.hasF x.hasF

def nsLe_f (x y : NS16) : Bool :=
  ble x.hasF y.hasF && ble x.hasB y.hasB && ble y.hasN x.hasN && ble y.hasT x.hasT

theorem stage_trilattice_trajectory :
    (Sixteen3.le_i (stage 0) (stage 1) = true ∧
      nsLe_t (stage 1) (stage 0) = true ∧ nsLe_f (stage 1) (stage 0) = true) ∧
    (Sixteen3.le_i (stage 1) (stage 2) = true ∧
      nsLe_t (stage 1) (stage 2) = true ∧ nsLe_f (stage 2) (stage 1) = true) ∧
    (Sixteen3.le_i (stage 2) (stage 3) = true ∧
      nsLe_t (stage 3) (stage 2) = true ∧ nsLe_f (stage 2) (stage 3) = true) ∧
    (Sixteen3.le_i (stage 3) (stage 4) = true ∧
      nsLe_t (stage 3) (stage 4) = true ∧ nsLe_f (stage 3) (stage 4) = true) := by
  decide

theorem ns_order_independence :
    (nsLe_t onlyN onlyT = true ∧ Sixteen3.le_i onlyN onlyT = false) ∧
    (Sixteen3.le_i onlyT (Sixteen3.ofBelnap false true true false) = true ∧
      nsLe_t onlyT (Sixteen3.ofBelnap false true true false) = false) ∧
    (nsLe_f onlyN onlyF = true ∧ Sixteen3.le_i onlyN onlyF = false) ∧
    (Sixteen3.le_i onlyF (Sixteen3.ofBelnap false true true false) = true ∧
      nsLe_f onlyF (Sixteen3.ofBelnap false true true false) = false) ∧
    (nsLe_t onlyN onlyT = true ∧ nsLe_f onlyN onlyT = false) ∧
    (nsLe_f onlyN onlyF = true ∧ nsLe_t onlyN onlyF = false) := by
  decide

/-! ## 5. Non-Commutative `Inc`, Frobenius `(δ, μ)` with `μ ∘ δ = id`, & `{T, F}` Oscillation -/

def inc (a b : NS16) : NS16 :=
  Sixteen3.ofBelnap b.hasN a.hasT b.hasF true

theorem inc_noncommutative : inc onlyT onlyF ≠ inc onlyF onlyT := by decide
theorem inc_diag_idempotent (x : NS16) : inc (inc x x) (inc x x) = inc x x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide
theorem inc_diag_nonzero (x : NS16) : inc x x ≠ unmarked := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide
theorem inc_complete_fixed : inc complete complete = complete := by rfl

def delta (x : NS16) : NS16 × NS16 × NS16 :=
  ( Sixteen3.ofBelnap x.hasN false false false
  , Sixteen3.ofBelnap false x.hasT false x.hasB
  , Sixteen3.ofBelnap false false x.hasF x.hasB )

def mu (p : NS16 × NS16 × NS16) : NS16 :=
  Sixteen3.ofBelnap p.1.hasN p.2.1.hasT p.2.2.hasF (p.2.1.hasB && p.2.2.hasB)

theorem mu_delta (x : NS16) : mu (delta x) = x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem delta_mu_not_id : ∃ p : NS16 × NS16 × NS16, delta (mu p) ≠ p :=
  ⟨(onlyT, unmarked, unmarked), by decide⟩

structure WalkOscState where
  reg   : NS16
  phase : Bool
  deriving DecidableEq, Repr

def stepOsc (s : WalkOscState) : WalkOscState :=
  ⟨wind s.reg, if s.reg.hasT && s.reg.hasF then !s.phase else s.phase⟩

theorem stepOsc_paradox_nonhalting :
    let bothTF := Sixteen3.ofBelnap false true true false
    let s0 : WalkOscState := ⟨bothTF, false⟩
    let s1 := stepOsc s0
    s1.phase = true ∧
      Sixteen3.le_i s0.reg s1.reg = true ∧
      work s1.reg + 1 = work s0.reg := by
  decide

/-! ## 6. Subalgebra Escape Theorems for L3 Kleen & TFB Glut Fragments -/

theorem gap_escapes_join_i :
    (Sixteen3.join_i (Imscribing.Paraconsistent.Temporal.Semantics.FDE.singleton .T)
                 (Imscribing.Paraconsistent.Temporal.Semantics.FDE.singleton .F)) =
      Sixteen3.ofBelnap false true true false := by
  decide

theorem glut_escapes_meet_i :
    (Sixteen3.meet_i (Imscribing.Paraconsistent.Temporal.Semantics.FDE.singleton .T)
                 (Imscribing.Paraconsistent.Temporal.Semantics.FDE.singleton .F)) =
      Sixteen3.ofBelnap false false false false := by
  decide

end Imscribing.PrimaLogica.Bridge

#print axioms Imscribing.PrimaLogica.Bridge.ts_ns_roundtrip
#print axioms Imscribing.PrimaLogica.Bridge.ns_ts_roundtrip
#print axioms Imscribing.PrimaLogica.Bridge.tfClone_tf_determined
#print axioms Imscribing.PrimaLogica.Bridge.wind_not_in_TFClone
#print axioms Imscribing.PrimaLogica.Bridge.windComb_eq_wind
#print axioms Imscribing.PrimaLogica.Bridge.stage_trilattice_trajectory
#print axioms Imscribing.PrimaLogica.Bridge.ns_order_independence
#print axioms Imscribing.PrimaLogica.Bridge.inc_noncommutative
#print axioms Imscribing.PrimaLogica.Bridge.inc_diag_idempotent
#print axioms Imscribing.PrimaLogica.Bridge.inc_diag_nonzero
#print axioms Imscribing.PrimaLogica.Bridge.inc_complete_fixed
#print axioms Imscribing.PrimaLogica.Bridge.mu_delta
#print axioms Imscribing.PrimaLogica.Bridge.delta_mu_not_id
#print axioms Imscribing.PrimaLogica.Bridge.stepOsc_paradox_nonhalting
#print axioms Imscribing.PrimaLogica.Bridge.gap_escapes_join_i
#print axioms Imscribing.PrimaLogica.Bridge.glut_escapes_meet_i