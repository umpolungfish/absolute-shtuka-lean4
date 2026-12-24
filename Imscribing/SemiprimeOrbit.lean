/-
  SemiprimeOrbit.lean
  Kernel-verified semiprime factorizer driven by a Sixteen3 / Y-combinator
  membrane clock. Integrated into the MathematicalGarden namespace tree:
  the Gaussian carrier, conjugation, norm, unit associates, orbit step,
  and parity winding are inherited from the parent MathematicalGarden module
  (the Uroboraeus visualizer formalization). Section 7 proves the interface.

  No sorry, no extra axioms.
-/

import Init.Paraconsistent
import Imscribing.Paraconsistent.CombinatoryReentry
import Imscribing.Paraconsistent.CombinatoryDynamics
import Imscribing.UroboraeusFyzziksDecomp.MathematicalGarden
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic

open Lean
open Imscribing.Paraconsistent.CombinatoryReentry
open Imscribing.Paraconsistent.CombinatoryDynamics

namespace MathematicalGarden.P4raFactorizer

local infixl:70 " @@ " => Term.app

/-! §1 Modular Gaussian Integer Arithmetic in Z[i] / N Z[i] -/

-- Gauss and gconj are inherited from the parent namespace
-- MathematicalGarden (Imscribing.UroboraeusFyzziksDecomp.MathematicalGarden).

def gnormMod (z : Gauss) (n : Nat) : Nat :=
  ((z.1 * z.1 + z.2 * z.2).natAbs) % n

def gmulMod (z w : Gauss) (n : Nat) : Gauss :=
  ( ((z.1 * w.1 - z.2 * w.2) % (n : Int) + n) % (n : Int)
  , ((z.1 * w.2 + z.2 * w.1) % (n : Int) + n) % (n : Int) )

/-- Rotate a Gaussian step by one of the four unit associates selected by Sixteen3 memberships. -/
def associateFromSixteen3 (v : Sixteen3) (z : Gauss) : Gauss :=
  match v.hasN, v.hasB with
  | false, false => z                 -- +1
  | true,  false => (-z.2, z.1)       -- +i
  | false, true  => (-z.1, -z.2)      -- -1
  | true,  true  => (z.2, -z.1)       -- -i

/--
Drive `MathematicalGarden.orbStep` using a `Sixteen3` membrane observation:
- `v.hasT` gates outward vs inward winding (`nk`)
- `v.hasF` gates conjugate alternation (`conjFlip`)
- `(v.hasN, v.hasB)` selects the unit associate rotation
-/
def orbStepMembrane (s quantum : Gauss) (v : Sixteen3) (n : Nat) : Gauss :=
  let rot := associateFromSixteen3 v quantum
  let d := if v.hasF then gconj rot else rot
  let dir : Int := if v.hasT then 1 else -1
  ( ((s.1 + dir * d.1) % (n : Int) + n) % (n : Int)
  , ((s.2 + dir * d.2) % (n : Int) + n) % (n : Int) )

/-- Nonlinear Z[i] transition modulated by the Sixteen3 carrier state at tick `k`. -/
def zStepMembrane (s quantum : Gauss) (v : Sixteen3) (n : Nat) : Gauss :=
  orbStepMembrane (gmulMod s s n) quantum v n

/-! §2 Kernel-Verified Semiprime Factorization Certificate -/

structure FactorCert (n : Nat) where
  p : Nat
  q : Nat
  hp : 1 < p
  hq : 1 < q
  prod_eq : p * q = n

def checkFactor (g n : Nat) : Option (FactorCert n) :=
  if h1 : 1 < g then
    if h2 : g < n then
      if hdvd : g ∣ n then
        let q := n / g
        have hprod : g * q = n := Nat.mul_div_cancel' hdvd
        have hq : 1 < q := by
          by_contra hle
          have hq1 : q ≤ 1 := Nat.not_lt.mp hle
          have : g * q ≤ g * 1 := Nat.mul_le_mul_left g hq1
          omega
        some { p := g, q := q, hp := h1, hq := hq, prod_eq := hprod }
      else none
    else none
  else none

/-! §3 Concrete Y-Combinator Membrane Clock (`CombinatoryDynamics.Clock`) -/

/--
Packages a `CombinatoryReentry` combinator `stepComb` driven by `Y` together with
its certified `CombinatoryDynamics.Clock` over `Sixteen3`.
-/
structure YMembraneClock where
  YComb    : Imscribing.Paraconsistent.CombinatoryReentry.Term
  stepComb : Imscribing.Paraconsistent.CombinatoryReentry.Term
  seed     : Lean.Sixteen3
  y_conv   : Conversion (YComb @@ stepComb) (stepComb @@ (YComb @@ stepComb))
  clock    : Clock (YComb @@ stepComb) seed

/-- Every tick read from `YMembraneClock` witnesses one reduction step of `YComb @@ stepComb`. -/
theorem YMembraneClock.tick_step (m : YMembraneClock) (tick : Nat) :
    Steps ((m.YComb @@ m.stepComb) @@ .datum (m.clock.read tick))
          (.datum (m.clock.read (tick + 1))) :=
  m.clock.program_tick tick

/-- Every tick read agrees with the underlying `feedback` orbit at `tick`. -/
theorem YMembraneClock.tick_eq_orbit (m : YMembraneClock) (tick : Nat) :
    m.clock.read tick = m.clock.cycle.orbit tick :=
  m.clock.read_eq_orbit tick

/-- A concrete Y-runnable step functional: Y applied to it reduces to the
    retained native seed. -/
def yStepComb (seed : Sixteen3) : Imscribing.Paraconsistent.CombinatoryReentry.Term :=
  .k @@ (.k @@ .datum seed)

/-- Certified Y membrane clock: the Y fixed point conversion plus a tabulated
    Sixteen3 cycle read from that same program. -/
def yMembraneClock (seed : Sixteen3) (fuel : Nat := 100) : Option YMembraneClock := do
  let cycle ← analyzeOrbit fuel (Y @@ yStepComb seed) seed
  pure
    { YComb := Y
      stepComb := yStepComb seed
      seed := seed
      y_conv := Y_fixedpoint (yStepComb seed)
      clock := cycle.clock }

def tickMembrane (m? : Option YMembraneClock) (tick : Nat) (s : Gauss) : Sixteen3 :=
  match m? with
  | some m => m.clock.read tick
  | none =>
    let odd := ((s.1 + s.2) % 2) == 1
    Sixteen3.ofBelnap (tick % 2 == 1) odd (tick % 3 == 0) ((s.1 % 2) == 0)

/-! §4 Brent Cycle Detection & Batch-GCD Orbit State Machine -/

inductive Phase where
  | init
  | advanceX
  | batch
  | backtrack
  deriving Repr, BEq

structure OrbitState where
  n         : Nat
  maxRounds : Nat
  batchSize : Nat
  phase     : Phase
  roundIdx  : Nat
  x         : Gauss
  y         : Gauss
  ys        : Gauss
  q         : Nat
  r         : Nat
  k         : Nat
  tick      : Nat
  quantum   : Gauss
  deriving Repr

def advanceN (m? : Option YMembraneClock) : Gauss → Gauss → Nat → Nat → Nat → Gauss
  | y, _, _, 0, _ => y
  | y, quantum, tick, count + 1, n =>
    let v := tickMembrane m? tick y
    advanceN m? (zStepMembrane y quantum v n) quantum (tick + 1) count n

def batchAccum (m? : Option YMembraneClock) :
    Gauss → Gauss → Nat → Gauss → Nat → Nat → Nat → Gauss × Nat
  | _, y, q, _, _, 0, _ => (y, q)
  | x, y, q, quantum, tick, limit + 1, n =>
    let v := tickMembrane m? tick y
    let y' := zStepMembrane y quantum v n
    let da := (x.1 - y'.1).natAbs
    let db := (x.2 - y'.2).natAbs
    let nx := gnormMod x n
    let ny := gnormMod y' n
    let dnorm := if nx ≥ ny then nx - ny else ny - nx
    let q1 := if da > 0 then (q * da) % n else q
    let q2 := if db > 0 then (q1 * db) % n else q1
    let q3 := if dnorm > 0 then (q2 * dnorm) % n else q2
    batchAccum m? x y' q3 quantum (tick + 1) limit n

def singleGcd (x ys : Gauss) (n : Nat) : Nat :=
  let da := (x.1 - ys.1).natAbs
  let g1 := if da > 0 then Nat.gcd da n else 1
  if g1 > 1 then g1 else
    let db := (x.2 - ys.2).natAbs
    let g2 := if db > 0 then Nat.gcd db n else 1
    if g2 > 1 then g2 else
      let nx := gnormMod x n
      let ny := gnormMod ys n
      let dnorm := if nx ≥ ny then nx - ny else ny - nx
      if dnorm > 0 then Nat.gcd dnorm n else 1

def roundSeed (roundIdx n : Nat) : Gauss × Gauss :=
  let a : Int := ((roundIdx * 6364136223846793005 + 3) % (n - 2) + 2)
  let b : Int := ((roundIdx * 1442695040888963407 + 5) % (n - 2) + 2)
  let q : Gauss := if roundIdx == 0 then (1, 1) else ((roundIdx % 61 + 1 : Nat), ((roundIdx * 7) % 59 + 1 : Nat))
  ((a, b), q)

/-- Open-recursion Brent + batch-GCD Z[i] transition driven by `YMembraneClock`. -/
def stepF (m? : Option YMembraneClock)
    (self : OrbitState → Option (FactorCert n)) (st : OrbitState) : Option (FactorCert n) :=
  if hN : st.n = n then
    if n < 4 then none
    else if n % 2 == 0 then checkFactor 2 n
    else if st.roundIdx ≥ st.maxRounds then none
    else
      match st.phase with
      | .init =>
        let (y0, q0) := roundSeed st.roundIdx n
        self { st with
          phase := .advanceX, x := y0, y := y0, ys := y0,
          q := 1, r := 1, k := 0, tick := 0, quantum := q0 }
      | .advanceX =>
        let yNext := advanceN m? st.y st.quantum st.tick st.r n
        self { st with
          phase := .batch, x := yNext, y := yNext, ys := yNext,
          q := 1, k := 0, tick := st.tick + st.r }
      | .batch =>
        if st.k ≥ st.r then
          self { st with phase := .advanceX, r := st.r * 2, k := 0 }
        else
          let limit := min st.batchSize (st.r - st.k)
          let (yNew, qNew) := batchAccum m? st.x st.y st.q st.quantum st.tick limit n
          let g := Nat.gcd qNew n
          match checkFactor g n with
          | some cert => some cert
          | none =>
            if g == n then
              self { st with phase := .backtrack, y := yNew, ys := st.y, q := 1 }
            else
              self { st with
                y := yNew, ys := st.y, q := qNew,
                k := st.k + limit, tick := st.tick + limit }
      | .backtrack =>
        let v := tickMembrane m? st.tick st.ys
        let ysNext := zStepMembrane st.ys st.quantum v n
        let g := singleGcd st.x ysNext n
        match checkFactor g n with
        | some cert => some cert
        | none =>
          if g == n then
            self { st with phase := .init, roundIdx := st.roundIdx + 1 }
          else
            self { st with ys := ysNext, tick := st.tick + 1 }
  else none

/-! §5 Flat-Domain Monotonicity & Kleene `Y_conv` Fixed-Point Theorem for `stepF` -/

def OptLe {α : Type} : Option α → Option α → Prop
  | none, _ => True
  | some a, some b => a = b
  | some _, none => False

def ContLe {n : Nat} (f g : OrbitState → Option (FactorCert n)) : Prop :=
  ∀ st, OptLe (f st) (g st)

theorem optLe_refl {α : Type} (x : Option α) : OptLe x x := by
  cases x <;> simp [OptLe]

theorem optLe_trans {α : Type} {x y z : Option α}
    (h1 : OptLe x y) (h2 : OptLe y z) : OptLe x z := by
  cases x <;> cases y <;> cases z <;> simp_all [OptLe]

theorem optLe_some_eq {α : Type} {a : α} {y : Option α}
    (h : OptLe (some a) y) : y = some a := by
  cases y with
  | none => contradiction
  | some b => simp [OptLe] at h; rw [h]

theorem stepF_monotone (m? : Option YMembraneClock) {n : Nat}
    {f g : OrbitState → Option (FactorCert n)} (hfg : ContLe f g) :
    ContLe (stepF m? f) (stepF m? g) := by
  intro st
  rcases st with ⟨nSt, maxRounds, batchSize, phase, roundIdx, x, y, ys, q, r, k, tick, quantum⟩
  by_cases hN : nSt = n
  · subst nSt
    by_cases h4 : n < 4
    · simp [stepF, h4, OptLe]
    · by_cases he : n % 2 == 0
      · simp [stepF, h4, he]
        exact optLe_refl _
      · by_cases hm : roundIdx ≥ maxRounds
        · simp [stepF, h4, he, hm, OptLe]
        · cases phase with
          | init => simpa [stepF, h4, he, hm] using hfg _
          | advanceX => simpa [stepF, h4, he, hm] using hfg _
          | batch =>
            by_cases hk : k ≥ r
            · simpa [stepF, h4, he, hm, hk] using hfg _
            · simp [stepF, h4, he, hm, hk]
              generalize hb : batchAccum m? x y q quantum tick (min batchSize (r - k)) n = bc
              cases bc with
              | mk yNew qNew =>
                cases hcf : checkFactor (Nat.gcd qNew n) n with
                | some cert =>
                  simp [stepF, h4, he, hm, hk, hb, hcf]
                  exact optLe_refl _
                | none =>
                  by_cases heq : Nat.gcd qNew n = n
                  · simpa [stepF, h4, he, hm, hk, hb, hcf, heq] using hfg _
                  · simpa [stepF, h4, he, hm, hk, hb, hcf, heq] using hfg _
          | backtrack =>
            cases hcf : checkFactor (singleGcd x
                (zStepMembrane ys quantum (tickMembrane m? tick ys) n) n) n with
            | some cert =>
              simp [stepF, h4, he, hm, hcf]
              exact optLe_refl _
            | none =>
              by_cases heq : singleGcd x
                  (zStepMembrane ys quantum (tickMembrane m? tick ys) n) n = n
              · have hcf' : checkFactor n n = none := by simpa [heq] using hcf
                simpa [stepF, h4, he, hm, hcf, hcf', heq] using hfg _
              · simpa [stepF, h4, he, hm, hcf, heq] using hfg _
  · simp [stepF, hN, OptLe]

def stepApprox (m? : Option YMembraneClock) (n : Nat) :
    Nat → OrbitState → Option (FactorCert n)
  | 0, _ => none
  | k + 1, st => stepF m? (stepApprox m? n k) st

theorem stepApprox_mono_step (m? : Option YMembraneClock) (n k : Nat) :
    ContLe (stepApprox m? n k) (stepApprox m? n (k + 1)) := by
  induction k with
  | zero => intro st; simp [stepApprox, OptLe]
  | succ k ih => exact stepF_monotone m? ih

/--
Kleene Y-conversion fixed-point property for `stepF`:
Once `stepApprox` reaches `some cert`, it is a true fixed point of `stepF`.
-/
theorem stepF_Y_conv (m? : Option YMembraneClock) {n k : Nat} {st : OrbitState}
    {cert : FactorCert n} (h : stepApprox m? n k st = some cert) :
    stepF m? (stepApprox m? n k) st = stepApprox m? n k st := by
  have hnext := stepApprox_mono_step m? n k st
  rw [h] at hnext
  have heq := optLe_some_eq hnext
  simpa [stepApprox, h] using heq

/-! §6 Entry Points -/

def initialState (n : Nat) (maxRounds := 24) (batchSize := 128) : OrbitState :=
  { n := n, maxRounds := maxRounds, batchSize := batchSize, phase := .init,
    roundIdx := 0, x := (0, 0), y := (0, 0), ys := (0, 0),
    q := 1, r := 1, k := 0, tick := 0, quantum := (1, 1) }

/-- Tail-recursive compiled runner driven by a `YMembraneClock`. -/
partial def factorWithYMembrane (m : YMembraneClock) (n : Nat)
    (maxRounds := 24) (batchSize := 128) : Option (FactorCert n) :=
  let rec loop (st : OrbitState) : Option (FactorCert n) :=
    stepF (some m) loop st
  loop (initialState n maxRounds batchSize)

/-- Standalone compiled runner using the Belnap parity membrane fallback. -/
partial def factorStandalone (n : Nat)
    (maxRounds := 24) (batchSize := 128) : Option (FactorCert n) :=
  let rec loop (st : OrbitState) : Option (FactorCert n) :=
    stepF none loop st
  loop (initialState n maxRounds batchSize)

/-! §7 Integration with the MathematicalGarden visualizer core -/

/-- The Sixteen3-selected rotation is one of the four unit associates in the
    visualizer's radial-orientation algebra. -/
theorem associateFromSixteen3_mem (v : Sixteen3) (z : Gauss) :
    associateFromSixteen3 v z ∈ MathematicalGarden.gassociates z := by
  unfold associateFromSixteen3
  cases v.hasN <;> cases v.hasB <;> simp [MathematicalGarden.gassociates]

/-- Sixteen3 rotation preserves the Gaussian norm, the invariant behind the
    adaptive prime-factor descent. -/
theorem associateFromSixteen3_gnorm (v : Sixteen3) (z : Gauss) :
    MathematicalGarden.gnorm (associateFromSixteen3 v z) = MathematicalGarden.gnorm z :=
  MathematicalGarden.gnorm_of_mem_associates (associateFromSixteen3_mem v z)

/-- The standalone membrane fallback reads the same parity winding bit as the
    visualizer's `parityWinding` (the heartbeat archetype). -/
theorem tickMembrane_hasT_parity (tick : Nat) (s : Gauss) :
    (tickMembrane none tick s).hasT = MathematicalGarden.parityWinding s := by
  simp [tickMembrane, MathematicalGarden.parityWinding, Sixteen3.ofBelnap]
  by_cases h : (s.1 + s.2) % 2 = 1
  · simp [h]
  · have h0 : (s.1 + s.2) % 2 = 0 := by omega
    simp [h, h0]

/-- When the Sixteen3 observation selects the identity associate, the membrane
    step is exactly the visualizer orbit step reduced modulo n. -/
theorem orbStepMembrane_eq_mod (s q : Gauss) (v : Sixteen3) (n : Nat)
    (hN : v.hasN = false) (hB : v.hasB = false) :
    orbStepMembrane s q v n =
      let t := MathematicalGarden.orbStep s q v.hasT v.hasF
      (((t.1 % (n : Int)) + n) % (n : Int),
       ((t.2 % (n : Int)) + n) % (n : Int)) := by
  simp [orbStepMembrane, associateFromSixteen3, MathematicalGarden.orbStep, hN, hB]

/-- Integration summary: the semiprime orbit's membrane gates stay inside the
    MathematicalGarden algebra and its fallback reproduces the visualizer
    winding bit. -/
theorem semiprime_orbit_integration :
    (∀ (v : Sixteen3) (z : Gauss),
      associateFromSixteen3 v z ∈ MathematicalGarden.gassociates z) ∧
    (∀ (v : Sixteen3) (z : Gauss),
      MathematicalGarden.gnorm (associateFromSixteen3 v z) = MathematicalGarden.gnorm z) ∧
    (∀ (t : Nat) (s : Gauss),
      (tickMembrane none t s).hasT = MathematicalGarden.parityWinding s) :=
  ⟨associateFromSixteen3_mem, associateFromSixteen3_gnorm, tickMembrane_hasT_parity⟩

end MathematicalGarden.P4raFactorizer
