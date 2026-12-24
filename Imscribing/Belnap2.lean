/-! d = 2: the group law from Belnap operations, and an exact SIC. Lean 4 core only. -/
namespace Belnap2
inductive V | N | T | F | B
  deriving DecidableEq
open V
def all : List V := [N, T, F, B]
def bits : V → Bool × Bool | N => (false,false) | T => (true,false) | F => (false,true) | B => (true,true)
def mk : Bool × Bool → V | (false,false) => N | (true,false) => T | (false,true) => F | (true,true) => B

/- information meet and join, negation (swap T,F), conflation (swap N,B) -/
def meet (a b : V) : V := mk ((bits a).1 && (bits b).1, (bits a).2 && (bits b).2)
def join (a b : V) : V := mk ((bits a).1 || (bits b).1, (bits a).2 || (bits b).2)
def neg : V → V | T => F | F => T | v => v
def conf : V → V | N => B | B => N | v => v
def compl (a : V) : V := neg (conf a)
def add (a b : V) : V := meet (join a b) (compl (meet a b))

/-- The derived operation is the Klein four-group. -/
theorem group : (all.all fun a => add a N == a && add a a == N &&
    all.all fun b => add a b == add b a &&
    all.all fun c => add (add a b) c == add a (add b c)) = true := by decide

/-- `add` is not monotone in the information order, so meet and join alone cannot give it. -/
def le (a b : V) : Bool := meet a b == a
theorem not_monotone : le N T = true ∧ le (add N T) (add T T) = false := by decide

/- numbers p + q√3, and complex pairs of them -/
structure R where
  p : Int
  q : Int
  deriving DecidableEq
def R.add (a b : R) : R := ⟨a.p+b.p, a.q+b.q⟩
def R.sub (a b : R) : R := ⟨a.p-b.p, a.q-b.q⟩
def R.mul (a b : R) : R := ⟨a.p*b.p + 3*a.q*b.q, a.p*b.q + a.q*b.p⟩
structure C where
  re : R
  im : R
def C.add (a b : C) : C := ⟨a.re.add b.re, a.im.add b.im⟩
def C.cmul (a b : C) : C :=  -- conj a * b
  ⟨(a.re.mul b.re).add (a.im.mul b.im), (a.re.mul b.im).sub (a.im.mul b.re)⟩
def C.normSq (a : C) : R := (a.re.mul a.re).add (a.im.mul a.im)

/-- ψ = (√3+1, 1+i) -/
def psi : Bool → C | false => ⟨⟨1,1⟩,⟨0,0⟩⟩ | true => ⟨⟨1,0⟩,⟨1,0⟩⟩
/-- told-true shifts, told-false signs (global phase omitted) -/
def act (g : V) (k : Bool) : C :=
  let src := xor k (bits g).1
  let v := psi src
  if (bits g).2 && src then ⟨⟨-v.re.p,-v.re.q⟩, ⟨-v.im.p,-v.im.q⟩⟩ else v
def overlapSq (g : V) : R :=
  (C.add (C.cmul (psi false) (act g false)) (C.cmul (psi true) (act g true))).normSq

/-- |overlap|² at any g ≠ N is one third of the value at N. -/
theorem sic : (all.all fun g => g == N || R.mul ⟨3,0⟩ (overlapSq g) == overlapSq N) = true := by decide
end Belnap2
#print axioms Belnap2.group
#print axioms Belnap2.sic
