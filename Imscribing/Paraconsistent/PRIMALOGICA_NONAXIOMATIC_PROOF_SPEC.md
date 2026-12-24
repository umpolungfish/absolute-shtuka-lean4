# Prima Logica: non-axiomatic Lean proof spec sheet

Audience: models asked to prove new facts in the Prima Logica / SIXTEEN_3 setting.
Goal: every theorem is discharged by the kernel from transparent definitions, with
zero added axioms, zero `sorry`, and zero standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). The Lean kernel is the sole arbiter. A proof
that does not compile is not a proof.

Kernel independence: the method does not need the p4rakernel fork. `Sixteen3` is
an ordinary structure of four `Bool` fields with `deriving DecidableEq`, and every
proof is `structure`, `def`, `rfl`, `decide`, `cases` and induction. Declare the
carrier yourself in any Lean 4 kernel and the same proofs elaborate unchanged.
The fork supplies `Lean.Sixteen3` natively and adds the `reentry` command; both
are conveniences, not requirements.

This sheet is derived from the seven Prima Logica files in this directory:
`PrimaLogicaWinding.lean`, `PrimaLogicaWork.lean`, `PrimaLogicaFragments.lean`,
`PrimaLogicaNativeExpressivity.lean`, `PrimaLogicaUniversality.lean`,
`PrimaLogicaBridge.lean`, `PrimaLogicaAudit.lean`, together with the carrier
definition in `p4rakernel/src/Lean/Sixteen3.lean` and the executable semantics in
`CombinatoryReentry.lean`, `TemporalSemantics.lean`, and `NS_KernelReentry.lean`.

---

## 1. The carrier

`Sixteen3` is the powerset of Belnap FOUR encoded as four membership bits. There
are exactly 16 inhabitants. In the p4rakernel fork it is the built-in
`Lean.Sixteen3` defined in `src/Lean/Sixteen3.lean`. In any other Lean 4 kernel,
declare the same ordinary structure and `deriving DecidableEq` supplies every
decision procedure the proofs need.

```lean
structure Sixteen3 where
  hasN : Bool -- contains N (neither)
  hasT : Bool -- contains T (true)
  hasF : Bool -- contains F (false)
  hasB : Bool -- contains B (both / dialetheia)
deriving Inhabited, BEq, DecidableEq, Repr
```

Constructors and enumerators:

```lean
def none : Sixteen3 := ⟨false, false, false, false⟩
def all  : Sixteen3 := ⟨true, true, true, true⟩
def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩
def ofMask (m : Nat) : Sixteen3 :=
  ⟨m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1⟩
```

`enable_trilattice` and `import Imscribing.NS_KernelReentry` are needed only to
reach the fork's built-in carrier and its `Belnap` atoms. A self-contained file
with the structure above and plain `def`s for the orders needs neither. The
corpus file imports are listed in section 9.

Naming used by Prima Logica for points of the carrier (in `PrimaLogicaWinding`):

```lean
def unmarked  := ofBelnap false false false false
def onlyN     := ofBelnap true  false false false
def onlyT     := ofBelnap false true  false false
def onlyF     := ofBelnap false false true  false
def onlyB     := ofBelnap false false false true
def complete  := ofBelnap true  true  true  true
def unifiedB  := complete          -- the whole register, NOT the singleton B
def stage : Nat → Sixteen3         -- 0=unmarked, 1=N, 2=N,T, 3=N,T,F, _=complete
```

Keep `unifiedB` (all four memberships) distinct from `onlyB` (the singleton
B). The corpus proves `onlyB ≠ complete` and
`unifiedB ≠ FDE.singleton .B`. Conflating them is the central error to avoid.

Pitfall: there is a second, unrelated `Sixteen3` in
`NumbersAsPlasmaTensors.lean` with fields `hasT hasF hast hasf`. Prima Logica
uses the kernel-native one with fields `hasN hasT hasF hasB`. Do not mix them.

---

## 2. The three orders and six lattice operations

All orders are `Bool`-valued functions. `ble a b := !a || b` is the implication
used in the bridge file. Exact definitions, from `src/Lean/Sixteen3.lean`:

```lean
-- information order: subset inclusion (bitwise)
def le_i x y := (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
               (!x.hasF || y.hasF) && (!x.hasB || y.hasB)
def join_i x y := ⟨x.hasN || y.hasN, x.hasT || y.hasT,
                   x.hasF || y.hasF, x.hasB || y.hasB⟩   -- OR, supremum
def meet_i x y := ⟨x.hasN && y.hasN, x.hasT && y.hasT,
                   x.hasF && y.hasF, x.hasB && y.hasB⟩   -- AND, infimum

-- truth order: inclusion on T/B, reverse inclusion on N/F
def le_t x y := (!y.hasN || x.hasN) && (!x.hasT || y.hasT) &&
               (!y.hasF || x.hasF) && (!x.hasB || y.hasB)
def join_t x y := ⟨x.hasN && y.hasN, x.hasT || y.hasT,
                   x.hasF && y.hasF, x.hasB || y.hasB⟩
def meet_t x y := ⟨x.hasN || y.hasN, x.hasT && y.hasT,
                   x.hasF || y.hasF, x.hasB && y.hasB⟩

-- falsity order: inclusion on F/B, reverse inclusion on N/T
def le_f x y := (!y.hasN || x.hasN) && (!y.hasT || x.hasT) &&
               (!x.hasF || y.hasF) && (!x.hasB || y.hasB)
def join_f x y := ⟨x.hasN && y.hasN, x.hasT && y.hasT,
                   x.hasF || y.hasF, x.hasB || y.hasB⟩
def meet_f x y := ⟨x.hasN || y.hasN, x.hasT || y.hasT,
                   x.hasF && y.hasF, x.hasB && y.hasB⟩
```

`LatticeOp` (in `CombinatoryReentry.lean`) packages the six operations and
`LatticeOp.apply op x y` dispatches to the matching function above. The corpus
proves the orders are independent: `ns_order_independence` shows pairs where
`le_t` holds but `le_i` fails, and pairs where `le_i` holds but `le_t`/`le_f`
fails. Never derive one order from another.

Paraconsistency is structural: a value may carry T and F together (the "Both"
state), and no explosion rule is imposed. `gap_escapes_join_i` shows T join F is
the both-state; `glut_escapes_meet_i` shows T meet F is the void.

---

## 3. The proof engine: finite-carrier exhaustion

Every Prima Logica proof is a decision procedure over a finite space. There are
four Boolean coordinates, so 2^4 = 16 states, 256 pairs, 4096 triples. The kernel
reduces these case splits by computation. Three proof shapes cover the whole
corpus.

### Shape A: ground term, no free variables

Use `rfl` when the statement reduces definitionally, otherwise `decide`.

```lean
theorem wind_stage_three : wind (stage 3) = stage 4 := rfl
theorem three_steps_fall_short : Nat.iterate wind 3 unmarked ≠ complete := by decide
theorem inc_noncommutative : inc onlyT onlyF ≠ inc onlyF onlyT := by decide
```

### Shape B: universally quantified carrier elements

Destructure into the four `Bool` fields, case split each, then `decide`, `rfl`,
or `simp`. This is the workhorse.

```lean
theorem work_le_four (s : Sixteen3) : work s ≤ 4 := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide
```

Two-state version, used for monotonicity of `wind` and of negation closure:

```lean
theorem wind_monotone (s t : Sixteen3) :
    le_i s t = true → le_i (wind s) (wind t) = true := by
  rcases s with ⟨sn, st, sf, sb⟩
  rcases t with ⟨tn, tt, tf, tb⟩
  cases sn <;> cases st <;> cases sf <;> cases sb <;>
    cases tn <;> cases tt <;> cases tf <;> cases tb <;> decide
```

Tips:

- `rfl` beats `decide` when both sides reduce to the same constructor; prefer it
  for definitional identities (`roundtrip`, `stage` steps, `mu_delta`).
- When a hypothesis is available, feed it to the simplifier after the case
  split. Example from `PrimaLogicaWork`:
  ```lean
  theorem work_wind_step (s : Sixteen3) (h : s ≠ complete) :
      work (wind s) + 1 = work s := by
    revert h
    rcases s with ⟨n, t, f, b⟩
    cases n <;> cases t <;> cases f <;> cases b <;> decide
  ```
- `rcases` on a subtype exposes `.1` and the property; then `cases` on the
  underlying value (see `gap_values_exhaustive` in `PrimaLogicaFragments`).

### Shape C: inductive predicates

For a property defined by an `inductive`, do structural induction, then exhaust
the carrier in each case. This is how unexpressibility is proved.

```lean
theorem tfClone_tf_determined {f : TS16 → TS16} (hf : TFClone f) :
    ∀ x y, x.hasT = y.hasT → x.hasF = y.hasF →
      (f x).hasT = (f y).hasT ∧ (f x).hasF = (f y).hasF := by
  induction hf with
  | id => ...
  | const c => ...
  | lattice op _ _ ihf ihg =>
      intro x y ht hf
      rcases ihf x y ht hf with ⟨hfT, hfF⟩
      rcases ihg x y ht hf with ⟨hgT, hgF⟩
      cases op <;> simp [LatticeOp.apply, join_i, meet_i, join_t, meet_t,
        join_f, meet_f, hfT, hfF, hgT, hgF]
  | neg _ ihf => ...
```

Kernel caveat on `simp`: on the p4rakernel fork, `simp [join_i, ..., hfT, hgT]`
on Bool equalities prints clean. On stock Lean 4 the same `simp` can pull in
`propext` because it rewrites Bool equalities through iff lemmas. The portable
replacement is an explicit `change` with parenthesized operands followed by
`rw`, which stays axiom free on every kernel:

```lean
      constructor
      · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT)
        rw [hfT, hgT]
      · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF)
        rw [hfF, hgF]
```

Parentheses matter: `change (f x).hasT || (g x).hasT = ...` parses with `=` binding
tighter than `||` in some contexts and fails. Always parenthesize both sides.

To refute a universal claim, give a concrete witness and let `decide` close the
contradiction. Two clean examples:

```lean
theorem wind_not_in_TFClone : ¬ TFClone windTS := by
  intro h
  have hdet := tfClone_tf_determined h (nsToTs unmarked) (nsToTs onlyN) rfl rfl
  change false = true at hdet.1
  cases hdet.1

theorem lifted_negation_not_T_local :
    ¬ (∀ x y, x.hasT = y.hasT →
        (liftNegation x).hasT = (liftNegation y).hasT) := by
  intro h
  have heq := h (ofBelnap false false false false)
                (ofBelnap false false true false) rfl
  change false = true at heq
  cases heq
```

`change false = true at h` followed by `cases h` is the standard way to close a
Bool contradiction with no classical reasoning.

---

## 4. Axiom hygiene: allowed and forbidden moves

Allowed:

- transparent `def` over `Bool` fields and the primitive lattice functions
- `rfl`, `decide`, `rw`, `omega`, `Nat` arithmetic on decidable data
- `simp`/`simp_all` with the caveat in section 3: on stock kernels they may add
  `propext` when simplifying Bool equalities, so prefer `change` plus `rw`
- `rcases`/`cases` on `Sixteen3` and on inductive types; structural induction
- transport between isomorphic carriers by explicit roundtrip functions proved
  with `rfl` (`nsToTs`/`tsToNs` in the bridge)
- least fixed points as transparent `def`s over the finite carrier. The fork's
  `reentry nativeHeld (f : Sixteen3) := join_i f ⟨false,false,false,true⟩` is a
  kernel primitive convenience; in any kernel write
  `def nativeHeld : Sixteen3 := ⟨false,false,false,true⟩` and prove its facts by
  exhaustion. Its `rfl` value `nativeHeld_value` is what the corpus actually uses.

Forbidden:

- `axiom`, `sorry`, `admit`, unsafe/opaque primitives introduced to force a proof
- `propext`, `Classical.choice`, `Quot.sound`, `Classical.decEq` on new types,
  or any reliance on `Classical`. Keep everything decidable and case-split on
  Bools instead.
- asserting a property as an axiom rather than proving it by exhaustion
- widening a statement to a unary/opaque predicate that hides a case split

The audit discipline is explicit. Every file ends with `#print axioms` on its
theorems. A clean result reads:

```
'Name.theorem' does not depend on any axioms
```

If a theorem prints any axiom, the proof is rejected. The corpus also uses
`#eval` as an executable sanity check; `PrimaLogicaAudit` evaluates all 16 masks
and confirms four winding steps reach `complete` with `le_i` preserved.

---

## 5. Available primitives (vocabulary for new statements)

Carrier and orders: `Sixteen3` (four Bool fields), `ofBelnap`, `ofMask`, `none`,
`all`, `mem`, `assertsTrue`, `assertsFalse`, `le_i`, `le_t`, `le_f`, `join_i`,
`meet_i`, `join_t`, `meet_t`, `join_f`, `meet_f`.

Belnap FOUR atoms (`Init.Paraconsistent`): `Belnap.N/T/F/B`, `bnot`, `band`,
`bimply`. `FDE.Value := Belnap`.

FDE lifts (`TemporalSemantics.lean`):

```lean
def liftNegation x := ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩  -- swaps T and F
def singleton : Value → Sixteen3                        -- N/T/F/B as one-hot bits
def designated p : Bool                                 -- true for T, B
def liftBinary op x y                                   -- direct image on the powerset
def negationClosure x := join_i x (liftNegation x)
def negationSeededStep seed x := join_i (liftNegation x) seed
```

Proved facts available for reuse: `liftNegation_involutive`,
`liftNegation_fixed_iff`, `negationClosure_fixed`, `negationClosure_idempotent`,
`negationClosure_extensive`, `negationClosure_monotone`,
`negationClosure_le_iff`, `negationSeededStep_fixed_iff`,
`negationSeededStep_least`, `liftNegation_singleton`, `singleton_injective`.

Closure and re-entry (`NS_KernelReentry.lean`):

```lean
def nativeHeld : Sixteen3 := ofBelnap false false false true  -- via reentry
def kernelSingleton : Belnap → Sixteen3
def heldClosure s := join_i s nativeHeld
```

Proved: `heldClosure_extensive`, `heldClosure_idempotent`,
`heldClosure_fixed_iff` (fixed iff `hasB = true`), `nativeHeld_least_fixed`,
`heldClosure_least`, `heldClosure_monotone`.

Combinatory executable semantics (`CombinatoryReentry.lean`): `Term` (data,
`datum`, `lattice op`, `negation`, `informationJoin`, `app`, I/K/S, Y via
`abstract`), `Step`, `Steps`, `Conversion`, `after`, `duplicate`, `Y`,
`run`, `reduceOnce`, `executionSignal`. Key theorems:
`abstract_apply`, `lattice_apply`, `after_apply`, `Y_unfolds`, `Y_fixedpoint`,
`Y_constant`, `run_reduces`, `run_add`, `hold_apply`, `seededOperator_apply`,
`stripIdentities_reduces`. These let a finitary computation be carried with its
own reduction certificate, which is the non-axiomatic way to claim "this
operation is executable".

---

## 6. What the Prima Logica files prove (reuse before reproving)

- **Winding** (`PrimaLogicaWinding`): `wind` adjoins the first missing member in
  order N, T, F, B. Facts: `wind_four_from_any` (all 16 states reach `complete`
  in four steps), `wind_extensive`, `wind_monotone`,
  `wind_fixed_iff_complete`, `stage` chain, `winding_commutes_with_native_closure`,
  `winding_eq_native_closure_iff`, `winding_differs_from_B_closure_at_unmarked`.
  `lpInclosure` is `wind`; L5 LP is the native register with this dynamics.
- **Work** (`PrimaLogicaWork`): `work s` counts missing members. Facts:
  `work_eq_zero_iff_complete`, `work_wind_step` (one unit per step),
  `wind_reaches_in_work_steps`, `three_steps_fall_short`.
- **Fragments** (`PrimaLogicaFragments`): L3 Kleen = `{v : Belnap // v ≠ B}`,
  L4 FDE = `Belnap`, L5 LP = native register + `lpInclosure`. Inclusions
  `gapIntoFour`, `glutIntoFour` are injective; definite fragment embeds in both.
- **Native expressivity** (`PrimaLogicaNativeExpressivity`): the six lattice ops
  are coordinate-local at T; lifted negation is not. Negation, lattice ops, and
  composition are certified programs via `Steps`.
- **Universality** (`PrimaLogicaUniversality`): `unifiedB_full`,
  `unifiedB_ne_singletonB`, `negation_commutes_with_singleton`,
  `negation_is_program`, `lattice_is_program`, `composition_is_program`,
  `join_singletonB_retains_B`, `unifiedB_absorbs_i`.
- **Bridge** (`PrimaLogicaBridge`): carrier equivalence (`ts_ns_roundtrip`,
  `ns_ts_roundtrip`), `TFClone` unexpressibility of `wind`, branch-free `windComb`
  using `neg_t`, trilattice trajectory `stage_trilattice_trajectory`, order
  independence, non-commutative `Inc` with `inc_diag_idempotent` and
  `inc_complete_fixed`, split/fuse `delta`/`mu` with `mu_delta` (= id) and
  `delta_mu_not_id` (not id), paradox non-halting `stepOsc_paradox_nonhalting`,
  subalgebra escape.
- **Audit** (`PrimaLogicaAudit`): imports bridge and fragments, rechecks
  `#check`/`#print axioms`, runs the 16-mask evaluation.

Before proving a new claim, check these files. Most structural facts about
`wind`, negation, closure, and the orders are already established.

---

## 7. Recipe for a new theorem

1. State the claim over the kernel-native `Lean.Sixteen3`, using `Bool`-valued
   functions (`le_i`, `hasT`, ...) rather than `Prop` coercions where possible.
   Prefer `f x = true` to `f x`.
2. Choose the proof shape: ground term → `rfl`/`decide`; quantified state →
   `rcases` into Bool fields and case-split all of them; quantified predicate →
   induction, then exhaust.
3. Reduce with `decide`, `rfl`, or `simp [defs, hypotheses]`. Avoid any classical
   step. If a hypothesis is a Bool equality, rewrite with it after splitting.
4. Add `#print axioms <name>` and confirm "does not depend on any axioms".
5. If computational content matters, also supply a `Steps` certificate using
   `Steps.single`, `lattice_apply`, or `after_apply`, and optionally an `#eval`
   check over all 16 masks.
6. Keep the statement at full strength. Do not weaken a universal claim to a
   sampled or special-case version to make it pass.

Template:

```lean
theorem new_fact (s : Sixteen3) : P s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

#print axioms new_fact
```

For a definitional identity prefer:

```lean
theorem new_identity (s : Sixteen3) : g s = s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl
```

---

## 8. Pitfalls

- Do not conflate singleton B with the full register `complete`/`unifiedB`.
- Do not derive `le_t` from `le_i` or `le_f`; they are mutually independent.
- Do not add explosion for the both-state. T and F may coexist.
- Do not use `Classical`, `propext`, or `Quot.sound` to close a case split.
- Do not leave `sorry` or an opaque stub to make a build pass.
- Do not use the `NumbersAsPlasmaTensors` Sixteen3 by accident.
- Do not claim a property is executable from a diagram or schedule alone; give
  the `Steps` reduction witness.
- Do not report a proof as verified without running it and reading the
  `#print axioms` output.

---

## 9. Module and import map

`PrimaLogicaWinding` imports `Imscribing.NS_KernelReentry`.
`PrimaLogicaWork`, `PrimaLogicaFragments` import `PrimaLogicaWinding`.
`PrimaLogicaNativeExpressivity`, `PrimaLogicaUniversality` import
`TemporalSemantics` and `CombinatoryReentry`.
`PrimaLogicaBridge` imports fragments, work, native expressivity, universality.
`PrimaLogicaAudit` imports bridge and fragments.

Primary namespaces: `Imscribing.PrimaLogica`,
`Imscribing.PrimaLogica.Universality`,
`Imscribing.PrimaLogica.NativeExpressivityRevised`,
`Imscribing.PrimaLogica.Bridge`. Open `Lean Imscribing.NSReentry` for the native
carrier, or `Imscribing.Paraconsistent.Temporal.Semantics` /
`Imscribing.Paraconsistent.CombinatoryReentry` for the FDE and program layers.

---

## 10. Verified status of this sheet

Fork, toolchain `leanprover/lean4:v4.30.0`, run from `p4rakernel/p4ramill`:

```
lake env lean Imscribing/Paraconsistent/PrimaLogicaWinding.lean
lake env lean Imscribing/Paraconsistent/PrimaLogicaAudit.lean
```

Both complete with no errors. Every `#print axioms` in these files reports
"does not depend on any axioms", and the audit `#eval` prints:
`Prima Logica winding: all 16 starting states reach the full register.`

Any kernel: `PrimaLogicaKernelIndependentTemplate.lean` in this directory is a
self-contained file declaring the four-Bool structure with no fork imports. On
stock `leanprover/lean4:v4.36.0`:

```
elan run leanprover/lean4:v4.36.0 lean PrimaLogicaKernelIndependentTemplate.lean
```

all seven `#print axioms` checks, covering the ground, one-state, two-state,
inductive, and refutation proofs, report "does not depend on any axioms", and the
`#eval` over all 16 masks reports every state reaching `complete`. The same
measurements established the section 3 caveat: a `simp`-based inductive case on
stock Lean reported `[propext]`, while the `change`-plus-`rw` version reported no
axioms. The method therefore works in any Lean 4 kernel, provided the portable
tactics are used.
