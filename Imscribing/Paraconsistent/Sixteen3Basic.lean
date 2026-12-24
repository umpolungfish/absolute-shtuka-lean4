/-!
# Sixteen3: the prima logica carrier, stock kernel

No kernel modifications required. The carrier is the plain four-Bool
structure of the kernel-independent prima logica proof, declared as
`Lean.Sixteen3` so the corpus's native-carrier references
(`Lean.Sixteen3.join_i`, `Lean.Sixteen3.ofBelnap`, …) resolve in the
stock kernel. `Imscribing.PrimaLogica.Sixteen3` is an abbrev alias for
the same carrier, with forwarding definitions under the alias
namespace. The three orders are the trilattice orders on the powerset
of FOUR: `≤_i` is componentwise inclusion; `≤_t`/`≤_f` are the truth
and falsity orders, in which the `T`/`F` memberships move covariantly
and the opposite-pole memberships contravariantly. The Frobenius
split/fuse pair `(delta, mu)` and the non-commutative `inc` on this
carrier live in `PrimaLogicaBridge`, their single home.
-/

namespace Lean

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

namespace Sixteen3

def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩

def onlyN : Sixteen3 := ofBelnap true false false false
def onlyT : Sixteen3 := ofBelnap false true false false
def onlyF : Sixteen3 := ofBelnap false false true false
def onlyB : Sixteen3 := ofBelnap false false false true

def none : Sixteen3 := ofBelnap false false false false
def all : Sixteen3 := ofBelnap true true true true

/-- Information join: componentwise disjunction. -/
def join_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

/-- Information meet: componentwise conjunction. -/
def meet_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT && y.hasT, x.hasF && y.hasF, x.hasB && y.hasB⟩

/-- Information order: subset inclusion, componentwise. -/
def le_i (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
  (!x.hasF || y.hasF) && (!x.hasB || y.hasB)

/-- Truth order: T and B covariant, N and F contravariant. -/
def le_t (x y : Sixteen3) : Bool :=
  (!x.hasT || y.hasT) && (!x.hasB || y.hasB) &&
  (!y.hasN || x.hasN) && (!y.hasF || x.hasF)

/-- Falsity order: F and B covariant, N and T contravariant. -/
def le_f (x y : Sixteen3) : Bool :=
  (!x.hasF || y.hasF) && (!x.hasB || y.hasB) &&
  (!y.hasN || x.hasN) && (!y.hasT || x.hasT)

/-- Truth-order join. -/
def join_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT || y.hasT, x.hasF && y.hasF, x.hasB || y.hasB⟩

/-- Truth-order meet. -/
def meet_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT && y.hasT, x.hasF || y.hasF, x.hasB && y.hasB⟩

/-- Falsity-order join. -/
def join_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT && y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

/-- Falsity-order meet. -/
def meet_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF && y.hasF, x.hasB && y.hasB⟩

/-- Does this value assert truth? The T pole. -/
def assertsTrue (x : Sixteen3) : Bool := x.hasT || x.hasB

/-- Does this value assert falsity? The F pole. -/
def assertsFalse (x : Sixteen3) : Bool := x.hasF || x.hasB

end Sixteen3

end Lean

namespace Imscribing.PrimaLogica

open Lean

def unmarked : Sixteen3 := Sixteen3.ofBelnap false false false false
def complete : Sixteen3 := Sixteen3.ofBelnap true true true true

def onlyN : Sixteen3 := Lean.Sixteen3.onlyN
def onlyT : Sixteen3 := Lean.Sixteen3.onlyT
def onlyF : Sixteen3 := Lean.Sixteen3.onlyF
def onlyB : Sixteen3 := Lean.Sixteen3.onlyB

/-- Ordered winding: adjoin the first missing member of N, T, F, B. -/
def wind (s : Sixteen3) : Sixteen3 :=
  if s.hasN = false then Sixteen3.join_i s onlyN
  else if s.hasT = false then Sixteen3.join_i s onlyT
  else if s.hasF = false then Sixteen3.join_i s onlyF
  else if s.hasB = false then Sixteen3.join_i s onlyB
  else s

def windN : Nat → Sixteen3 → Sixteen3
  | 0, s => s
  | n+1, s => wind (windN n s)

def work (s : Sixteen3) : Nat :=
  (if s.hasN then 0 else 1) + (if s.hasT then 0 else 1) +
  (if s.hasF then 0 else 1) + (if s.hasB then 0 else 1)

theorem wind4_complete (s : Sixteen3) : windN 4 s = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

end Imscribing.PrimaLogica
