# Porting fork-kernel files to the stock kernel: a field guide

How to take a file from the p4rakernel fork corpus (custom Lean, where
`Lean.Sixteen3`, `enable_trilattice`, `reentry`, and
`Init.Paraconsistent` exist) and make it build in this repo
(`absolute-shtuka-lean4`, stock `leanprover/lean4:v4.28.0`, Mathlib
pinned at the v4.28.0 rev in `lakefile.toml`), without removing or
weakening any theorem.

Worked example throughout: `Imscribing/Shtuka/AbsoluteShtukaFormal.lean`
now builds here (8057 jobs) with zero edits to that file.

## 0. Standing rules (non-negotiable)

1. **No `sorry`, ever.** Not to make a build pass, not temporarily.
   A `sorry`d proof is a failed port, not partial progress.
2. **No theorem removed or weakened.** Statements keep their exact
   content. Proof tactics may change. Definitions may move to their
   single correct home. If a statement as written is mathematically
   false, see section 7; never silently weaken it.
3. **The Lean kernel is the sole arbiter.** `lake build` plus the
   `#print axioms` census decide. Plausibility arguments decide
   nothing.
4. **Backup before you touch anything.** Most files here are untracked
   in git; there is no recovery except your backup.
   ```
   cp <file> /tmp/opencode/<name>.orig.lean
   sha256sum <file>   # record this; it is your proof of (un)touched
   ```
5. **Check ownership before editing.** If `ls -l` shows the file owned
   by root and read-only for you, do not fight permissions and never
   truncate it. Move it aside intact, verify the sha256 of your copy
   matches, then put your copy in place:
   ```
   mv <file> /tmp/opencode/<name>.root-original.lean
   cp /tmp/opencode/<name>.orig.lean <file>
   sha256sum <file>   # must match the recorded sha
   ```
6. **Commit and push only when told.** Silence is not authorization.

## 1. Step one: map the dependency chain, bottom-up

`lake build <Module>` stops at the first failing dependency and
reports only that module's errors. Work leaves-to-root:

```
lake build Imscribing.Shtuka.AbsoluteShtukaFormal   # the target
```

Then build each import on its own to catalogue which leaves already
build (builds are cached, so this is cheap after the first pass):

```
for m in Imscribing.Paraconsistent.Sixteen3Basic \
         Imscribing.Paraconsistent.Belnap \
         Imscribing.AbsoluteShtuka.P4raShtukaCarrier \
         Imscribing.Primitives.Imscription \
         Imscribing.Primitives.Crystal \
         Imscribing.Shtuka.AbsoluteShtuka \
         Imscribing.Shtuka.AbsoluteShtukaSpecZ; do
  lake build $m
done
```

In the worked example every leaf except the prima logica chain
already built. The prima logica chain failed at
`PrimaLogicaWinding`, and everything above it (`PrimaLogicaWork`,
`PrimaLogicaFragments`, `TemporalSemantics`, `CombinatoryReentry`,
`PrimaLogicaNativeExpressivity`, `PrimaLogicaUniversality`,
`PrimaLogicaBridge`, then Formal) was blocked behind that one file.
Fix bottom-up; each fix unblocks the next layer's real errors.

Fast iteration: `lake env lean <file>` on a single file (seconds to a
minute) beats a full `lake build` while probing proofs. Scratch
snippets in `/tmp/opencode/*.lean` with `import Mathlib` or imports of
already-built repo modules work the same way. Run lake builds
sequentially; parallel invocations contend on the build lock.

Compare against the fork original whenever semantics are in doubt:

```
diff -u /home/mrnob0dy666/imsgct/p4rakernel/p4ramill/Imscribing/<path> \
        Imscribing/<path>
```

## 2. The carrier: one `Sixteen3`, declared once

The fork's `Lean.Sixteen3` does not exist in stock Init
(`#check Lean.Sixteen3` fails). Declare it yourself, exactly as the
kernel-independent prima logica proof does, as a plain structure:

```lean
namespace Lean
structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving Inhabited, BEq, DecidableEq, Repr
namespace Sixteen3
def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩
-- operations below
end Sixteen3
end Lean
```

This lives in `Imscribing/Paraconsistent/Sixteen3Basic.lean`,
followed by `namespace Imscribing.PrimaLogica` with `open Lean`, holding
`unmarked`, `complete`, the singletons `onlyN/onlyT/onlyF/onlyB`,
`wind`, `windN`, `work`, and `wind4_complete`.

### Naming traps (all hit in practice)

- **Do not alias the carrier under two opened namespaces.**
  `abbrev Sixteen3 := Lean.Sixteen3` inside `Imscribing.PrimaLogica`
  makes `Sixteen3.ofBelnap` fail to resolve (dot notation does not
  unfold the abbrev to find `Lean.Sixteen3.ofBelnap`), and when a
  file opens both `Lean` and `PrimaLogica` every unqualified
  `Sixteen3` becomes **ambiguous** (Lean reports all interpretations:
  `Lean.Sixteen3`, `PrimaLogica.Sixteen3`, `Carrier.Sixteen3`).
  One structure, one namespace (`Lean`), and `open Lean` in every
  file that uses it unqualified. Qualified `Lean.Sixteen3.ofBelnap`,
  `Lean.Sixteen3.join_i`, `Lean.Sixteen3.assertsTrue` then resolve
  everywhere, including in files you must not edit.
- **A second `structure Sixteen3` anywhere in an opened namespace
  (e.g. a carrier file defining its own) reintroduces the ambiguity.**
  Carrier files must use `Lean.Sixteen3` via `open Lean`, never
  redeclare the structure.
- **Duplicate definitions across chain files** (`work` in both
  `Sixteen3Basic` and `PrimaLogicaWork`; `unmarked`/`complete`/`wind`
  in both `Sixteen3Basic` and `PrimaLogicaWinding`) fail with
  "has already been declared" under the second file's namespace.
  Give each definition a single home (section 4) and delete the
  copies, keeping the theorems that use them.

### The operations, with semantics

For `x y : Lean.Sixteen3` with fields `hasN hasT hasF hasB`:

| operation | definition |
|---|---|
| `join_i x y` | componentwise `||` |
| `meet_i x y` | componentwise `&&` |
| `le_i x y` | `(!x.hasN \|\| y.hasN) && (!x.hasT \|\| y.hasT) && (!x.hasF \|\| y.hasF) && (!x.hasB \|\| y.hasB)` |
| `le_t x y` | `(!x.hasT \|\| y.hasT) && (!x.hasB \|\| y.hasB) && (!y.hasN \|\| x.hasN) && (!y.hasF \|\| x.hasF)` |
| `le_f x y` | `(!x.hasF \|\| y.hasF) && (!x.hasB \|\| y.hasB) && (!y.hasN \|\| x.hasN) && (!y.hasT \|\| x.hasT)` |
| `join_t x y` | `ofBelnap (x.hasN && y.hasN) (x.hasT \|\| y.hasT) (x.hasF && y.hasF) (x.hasB \|\| y.hasB)` |
| `meet_t x y` | `ofBelnap (x.hasN \|\| y.hasN) (x.hasT && y.hasT) (x.hasF \|\| y.hasF) (x.hasB && y.hasB)` |
| `join_f x y` | `ofBelnap (x.hasN && y.hasN) (x.hasT && y.hasT) (x.hasF \|\| y.hasF) (x.hasB \|\| y.hasB)` |
| `meet_f x y` | `ofBelnap (x.hasN \|\| y.hasN) (x.hasT \|\| y.hasT) (x.hasF && y.hasF) (x.hasB && y.hasB)` |
| `assertsTrue x` | `x.hasT \|\| x.hasB` |
| `assertsFalse x` | `x.hasF \|\| x.hasB` |
| `none` / `all` | `ofBelnap false false false false` / all true |

`le_t`/`le_f` above are the forms the corpus itself uses
(`nsLe_t`/`nsLe_f` in `PrimaLogicaBridge`); the joins/meets are their
least-upper/greatest-lower bounds. Sanity property every proof in the
chain relies on: **each operation's T-coordinate depends only on the
inputs' T-coordinates, and likewise for F** (e.g. `join_f` takes T by
`&&`). That is what makes the TF-clone determination proofs go
through for all six lattice ops.

Ordered winding, the prima logica motion itself:

```lean
def wind (s : Sixteen3) : Sixteen3 :=
  if s.hasN = false then Sixteen3.join_i s onlyN
  else if s.hasT = false then Sixteen3.join_i s onlyT
  else if s.hasF = false then Sixteen3.join_i s onlyF
  else if s.hasB = false then Sixteen3.join_i s onlyB
  else s
```

## 3. Fork-isms and their stock replacements

| fork form | stock replacement |
|---|---|
| `Lean.Sixteen3` (kernel type) | declare it in `Sixteen3Basic` (section 2) |
| `import Init.Paraconsistent` | `import Imscribing.Paraconsistent.Sixteen3Basic`; Belnap values from `Imscribing.Paraconsistent.Belnap` |
| `_root_.Paraconsistent.Belnap.bnot` | `Imscribing.Paraconsistent.bnot` (Belnap.lean: `¬N=N, ¬T=F, ¬F=T, ¬B=B`) |
| `enable_trilattice` / `enable_paraconsistent` commands | delete; nothing to enable, the definitions carry the content |
| `reentry f : T := body` declarations | plain `def f : T := body` with the same value |
| `open Imscribing.NSReentry` for `heldClosure`, `kernelSingleton` | define locally: `heldClosure s := Sixteen3.join_i s onlyB`; `kernelSingleton` maps each Belnap value to its singleton register |
| `Sixteen3.ofMask n` (bitmask constructor) | `Sixteen3.ofBelnap` with the corresponding four bits (bit0=N, bit1=T, bit2=F, bit3=B) |
| `Nat.iterate` | `import Mathlib.Logic.Function.Iterate` (it is not in Init) |
| `Signal α` from the fork semantics file | `abbrev Signal (α : Type*) := Nat → α` in the Semantics namespace |

## 4. Single-home layout for the prima logica chain

Each concept defined exactly once; files above import, never redefine:

- `Sixteen3Basic`: carrier `Lean.Sixteen3` and ops; `unmarked`,
  `complete`, singletons, `wind`, `windN`, `work`, `wind4_complete`.
- `PrimaLogicaWinding`: `heldClosure`, `unifiedB`, `L5_LP`, `stage`,
  `lpInclosure`, and the winding theorems (`wind_four_from_any`,
  `wind_fixed_iff_complete`, `wind_monotone`, stage lemmas,
  native-closure comparison lemmas).
- `PrimaLogicaWork`: Work theorems only (`work_le_four`,
  `work_eq_zero_iff_complete`, `wind_reaches_in_work_steps`, …).
- `PrimaLogicaFragments`: L3/L4/L5 carriers on `Belnap`, plus
  `kernelSingleton`.
- `TemporalSemantics`: the stub's `Temporal` namespace
  (`temporalAdvance` etc.) **plus** `Temporal.Semantics` with
  `Signal` and `FDE`: `Value := Imscribing.Paraconsistent.Belnap`,
  `singleton`, `liftNegation x := ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩`,
  `negationClosure x := join_i x (liftNegation x)`,
  `negationSeededStep seed x := join_i (liftNegation x) seed`,
  `liftNegation_singleton`, `liftNegation_involutive`,
  `liftNegation_fixed_iff`.
- `CombinatoryReentry`: unchanged once the carrier and FDE exist;
  it consumes `Lean.Sixteen3`, `FDE.liftNegation`,
  `FDE.negationClosure`, `FDE.negationSeededStep`, `Signal`.
- `PrimaLogicaBridge` (namespace `…PrimaLogica.Bridge`): the single
  home of `inc`, `delta`, `mu`, `mu_delta`, `delta_mu_not_id`,
  `TFClone`, `windTS`, `WalkOscState`, `stepOsc`. Do not also define
  `inc`/`delta`/`mu` in Basic: files opening both `PrimaLogica` and
  `Bridge` then hit ambiguous `inc`/`mu`/`delta`.
- Carrier files (`AbsoluteShtuka/P4raShtukaCarrier`): use
  `Lean.Sixteen3` via `open Lean`; never redeclare `structure Sixteen3`.

Minimal-import discipline: a proof should import only what it uses
(see `PlasmaNumberProtocol` for the pattern: three imports, no chain
drag). When a target file needs a Bridge-level name, port the small
core it needs rather than importing a file that drags in the whole
fork surface.

## 5. Proof repair patterns (statements never change)

- **`simp [Sixteen3.join_i]` does not unfold the plain def** on
  symbolic arguments (the fork's kernel defs behaved differently).
  Use `dsimp only [defs…]` to unfold and reduce projections of the
  resulting constructor, then rewrite with coordinate hypotheses:
  ```
  cases op <;>
    rcases x with ⟨xn, xt, xf, xb⟩ <;> rcases x' with ⟨xn', xt', xf', xb'⟩ <;>
    rcases y with ⟨yn, yt, yf, yb⟩ <;> rcases y' with ⟨yn', yt', yf', yb'⟩ <;>
    dsimp only [LatticeOp.apply, Lean.Sixteen3.join_i, …] <;>
    rw [show xt = xt' from hx, show yt = yt' from hy]
  ```
- **`rcases x with ⟨-, xt, -, -⟩` silently drops hypotheses that
  mention `x`** (they become inaccessible or vanish). Name every
  field in the pattern when hypotheses like `hx : x.hasT = x'.hasT`
  must survive.
- **`simp_all` substitutes equalities and clears the hypotheses**,
  and can strand goals reduced to `False` with no hypothesis left.
  Prefer the `dsimp only` + explicit `rw [show … from hx]` shape.
- **Exhaustive Bool proofs** (`rcases` + `cases` on the four fields,
  then `decide` or `rfl`) port unchanged: the carrier is a plain
  structure, `Bool` operations on literals compute, and
  `wind`-style `if s.hasN = false` chains reduce by `rfl` on literal
  registers. `decide` needs `DecidableEq Sixteen3`, which the
  structure derives.
- **`change … at h` shape** (from the kernel-independent proof):
  after destructing, `change false = true at hdet; cases hdet`
  closes by computation. Use it for non-expressibility arguments
  that compare two registers differing in one coordinate.

## 6. Carrier-file restoration (the delta16/mu16 lesson)

When a carrier file was stubbed with its own structure and simplified
definitions, do not port the stub's definitions: evaluate them.

1. Diff against the p4ramill original (`section 1`).
2. Compute a potential counterexample by hand before trusting a
   stubbed definition. The stubbed `delta16`/`mu16` pair dropped the
   `hasN` coordinate, so `mu16 (delta16 x) = x` was false at every
   state with `hasN = true`, and the theorem was simply absent.
3. Restore the original definitions on the stock carrier (here: the
   Frobenius twist `frobTwist16` swapping T/F, `delta16` splitting
   through the twist, `mu16` recombining), and restore the theorem
   (`mu16_comp_delta16`, by `cases x` then `rfl`).
4. Grep the whole repo for other users of anything you remove
   (`mkS`, a carrier-local `join_i`, …) before deleting it:
   ```
   grep -rn "Carrier\.join_i\|Carrier\.mkS" Imscribing/
   ```
   No hits, safe to remove. A `join_i` defined via implication
   `ble a b := !a || b` instead of disjunction is a bug to fix, not
   semantics to preserve.

## 7. When a statement is false as written

Rare, but it happens (in the HodgeCircle coefficient model,
`d (d c) = 0` and `lap c = d (dStar c) + dStar (d c)` are false: the
single coefficient operator squares to `-Δ`, and each mixed
composition is `Δ`, so the sum is `2Δ`).

- Do not `sorry` it, do not weaken it quietly, do not substitute a
  special case.
- Restate it as the true computation (`d (d c) = -lap c`,
  `d (dStar c) = lap c`, `d (dStar c) + dStar (d c) = 2 • lap c`),
  with a comment saying why the original form was the graded
  statement (distinct operators `Ω⁰→Ω¹` vs `Ω¹→Ω²=0`) misapplied to
  the identified coefficient space.
- Grep for downstream uses of the old names before renaming.
- Report the correction explicitly in your final summary, with the
  counterexample (`n = 1, c 1 = 1`).

## 8. Verification checklist (all of it, every time)

1. `lake build <target module>` succeeds end to end.
2. `grep -c sorryAx <build log>` is `0`. The log also carries every
   `#print axioms` census; prima logica theorems should show
   axiom-free or standard only (`propext`, `Classical.choice`,
   `Quot.sound`).
3. `grep -rn sorry <touched files>` hits only comments.
4. If the target file was meant to stay untouched:
   `sha256sum` before and after must match. (Note: `git diff` mixes
   in pre-existing working-tree changes; the sha256 pair is the
   evidence for your own edits.)
5. Review your diff per file for removed theorem lines:
   `diff backup/<file> <file> | grep '^<.*theorem'` — every hit must
   be a definition moved to its single home with the identical
   statement preserved there, or a section-7 correction you report.
6. Rebuild the full chain once more from the target down, not just
   the file you last edited.

## 9. Session skeleton that works

1. Backup + sha256 every file you might touch (section 0).
2. Catalogue leaf builds; identify the first failing module.
3. Diff failing files against p4ramill originals; name the fork-isms.
4. Implement the carrier once (section 2), single-home the chain
   (section 4), replace fork-isms (section 3).
5. Repair proofs with section 5 patterns; keep statements verbatim.
6. Build bottom-up module by module; fix cascades as they surface.
7. Restore stubbed carrier definitions by evaluation, not by faith
   (section 6).
8. Run the section 8 checklist; report exactly what was run and what
   it produced, including any section-7 corrections.
