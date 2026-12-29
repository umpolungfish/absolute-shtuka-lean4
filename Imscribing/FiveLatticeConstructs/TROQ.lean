import Init

/-!
TROQ is formalized as a complete unital quantale together with three complete
quantales related by structure-preserving isomorphisms whose composite around
the triangle is the identity. The Boolean witness below is the finite binary
join-multiplication core. The complete structure is kept separate because an
arbitrary indexed supremum is additional data beyond binary join laws.
-/

namespace Imscribing.FiveLatticeConstructs.TROQ

universe u v

structure CompleteQuantale (Q : Type u) where
  le : Q → Q → Prop
  iSup : {ι : Sort v} → (ι → Q) → Q
  mul : Q → Q → Q
  one : Q
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  iSup_upper : ∀ {ι : Sort v} (f : ι → Q) i, le (f i) (iSup f)
  iSup_least : ∀ {ι : Sort v} (f : ι → Q) a,
    (∀ i, le (f i) a) → le (iSup f) a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_iSup_left : ∀ {ι : Sort v} a (f : ι → Q),
    mul a (iSup f) = iSup (fun i => mul a (f i))
  mul_iSup_right : ∀ {ι : Sort v} (f : ι → Q) a,
    mul (iSup f) a = iSup (fun i => mul (f i) a)

structure QuantaleIso {Q R : Type u} (U : CompleteQuantale Q) (V : CompleteQuantale R) where
  toFun : Q → R
  invFun : R → Q
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_le : ∀ x y, U.le x y → V.le (toFun x) (toFun y)
  inv_map_le : ∀ x y, V.le x y → U.le (invFun x) (invFun y)
  map_one : toFun U.one = V.one
  map_mul : ∀ x y, toFun (U.mul x y) = V.mul (toFun x) (toFun y)
  map_iSup : ∀ {ι : Sort v} (f : ι → Q),
    toFun (U.iSup f) = V.iSup (fun i => toFun (f i))

structure TripleRamifiedQuantale where
  A : Type u
  B : Type u
  C : Type u
  qa : CompleteQuantale A
  qb : CompleteQuantale B
  qc : CompleteQuantale C
  alpha : QuantaleIso qa qb
  beta : QuantaleIso qb qc
  gamma : QuantaleIso qc qa
  cycleA : ∀ x, gamma.toFun (beta.toFun (alpha.toFun x)) = x
  cycleB : ∀ x, alpha.toFun (gamma.toFun (beta.toFun x)) = x
  cycleC : ∀ x, beta.toFun (alpha.toFun (gamma.toFun x)) = x

theorem triple_cycle_A (T : TripleRamifiedQuantale) (x : T.A) :
    T.gamma.toFun (T.beta.toFun (T.alpha.toFun x)) = x := T.cycleA x

theorem triple_cycle_B (T : TripleRamifiedQuantale) (x : T.B) :
    T.alpha.toFun (T.gamma.toFun (T.beta.toFun x)) = x := T.cycleB x

theorem triple_cycle_C (T : TripleRamifiedQuantale) (x : T.C) :
    T.beta.toFun (T.alpha.toFun (T.gamma.toFun x)) = x := T.cycleC x

/-! The finite Boolean carrier supplies a concrete join semilattice with
    associative multiplication and distributivity over binary joins. -/
inductive BoolLe : Bool → Bool → Prop where
  | ff : BoolLe false false
  | ft : BoolLe false true
  | tt : BoolLe true true

structure FiniteJoinQuantaleCore (Q : Type) where
  le : Q → Q → Prop
  join : Q → Q → Q
  mul : Q → Q → Q
  one : Q
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  join_ub_left : ∀ a b, le a (join a b)
  join_ub_right : ∀ a b, le b (join a b)
  join_lub : ∀ a b c, le a c → le b c → le (join a b) c
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_join_left : ∀ a b c, mul a (join b c) = join (mul a b) (mul a c)
  mul_join_right : ∀ a b c, mul (join a b) c = join (mul a c) (mul b c)

def boolCore : FiniteJoinQuantaleCore Bool where
  le := BoolLe
  join := (· || ·)
  mul := (· && ·)
  one := true
  le_refl := by intro a; cases a <;> constructor
  le_trans := by intro a b c hab hbc; cases hab <;> cases hbc <;> constructor
  le_antisymm := by intro a b hab hba; cases hab <;> cases hba <;> rfl
  join_ub_left := by intro a b; cases a <;> cases b <;> constructor
  join_ub_right := by intro a b; cases a <;> cases b <;> constructor
  join_lub := by intro a b c hac hbc; cases hac <;> cases hbc <;> constructor
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_join_left := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_join_right := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

structure RightModuleEnd {Q : Type u} (U : CompleteQuantale Q) where
  fn : Q → Q
  map_iSup : ∀ {ι : Sort v} (f : ι → Q),
    fn (U.iSup f) = U.iSup (fun i => fn (f i))
  map_right_action : ∀ x y, fn (U.mul x y) = U.mul (fn x) y

def leftMultiply {Q : Type u} (U : CompleteQuantale Q) (a : Q) : RightModuleEnd U where
  fn := fun x => U.mul a x
  map_iSup := fun f => U.mul_iSup_left a f
  map_right_action := fun x y => (U.mul_assoc a x y).symm

def evaluateAtOne {Q : Type u} {U : CompleteQuantale Q} (f : RightModuleEnd U) : Q :=
  f.fn U.one

theorem leftMultiply_evaluate {Q : Type u} (U : CompleteQuantale Q) (a : Q) :
    evaluateAtOne (leftMultiply U a) = a := U.mul_one a

theorem evaluate_leftMultiply {Q : Type u} (U : CompleteQuantale Q)
    (f : RightModuleEnd U) (x : Q) :
    (leftMultiply U (evaluateAtOne f)).fn x = f.fn x := by
  change U.mul (f.fn U.one) x = f.fn x
  rw [← f.map_right_action, U.one_mul]

/-! Three disjoint Boolean coordinate axes implement the ramified carrier.
    Each axis is a copy of the finite Boolean join-multiplication structure. -/
structure TriSector where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def triJoin (x y : TriSector) : TriSector :=
  ⟨x.a || y.a, x.b || y.b, x.c || y.c⟩
def triMul (x y : TriSector) : TriSector :=
  ⟨x.a && y.a, x.b && y.b, x.c && y.c⟩
def embedA (x : Bool) : TriSector := ⟨x, false, false⟩
def embedB (x : Bool) : TriSector := ⟨false, x, false⟩
def embedC (x : Bool) : TriSector := ⟨false, false, x⟩
def alpha (x : Bool) : Bool := x
def beta (x : Bool) : Bool := x
def gamma (x : Bool) : Bool := x

theorem embedA_join (x y : Bool) : triJoin (embedA x) (embedA y) = embedA (x || y) := by
  cases x <;> cases y <;> rfl
theorem embedB_join (x y : Bool) : triJoin (embedB x) (embedB y) = embedB (x || y) := by
  cases x <;> cases y <;> rfl
theorem embedC_join (x y : Bool) : triJoin (embedC x) (embedC y) = embedC (x || y) := by
  cases x <;> cases y <;> rfl
theorem embedA_mul (x y : Bool) : triMul (embedA x) (embedA y) = embedA (x && y) := by
  cases x <;> cases y <;> rfl
theorem embedB_mul (x y : Bool) : triMul (embedB x) (embedB y) = embedB (x && y) := by
  cases x <;> cases y <;> rfl
theorem embedC_mul (x y : Bool) : triMul (embedC x) (embedC y) = embedC (x && y) := by
  cases x <;> cases y <;> rfl

theorem alpha_cycle (x : Bool) : gamma (beta (alpha x)) = x := rfl
theorem beta_cycle (x : Bool) : alpha (gamma (beta x)) = x := rfl
theorem gamma_cycle (x : Bool) : beta (alpha (gamma x)) = x := rfl
theorem alpha_preserves_join (x y : Bool) : alpha (x || y) = (alpha x || alpha y) := rfl
theorem alpha_preserves_mul (x y : Bool) : alpha (x && y) = (alpha x && alpha y) := rfl
theorem beta_preserves_join (x y : Bool) : beta (x || y) = (beta x || beta y) := rfl
theorem beta_preserves_mul (x y : Bool) : beta (x && y) = (beta x && beta y) := rfl
theorem gamma_preserves_join (x y : Bool) : gamma (x || y) = (gamma x || gamma y) := rfl
theorem gamma_preserves_mul (x y : Bool) : gamma (x && y) = (gamma x && gamma y) := rfl

theorem embedA_injective {x y : Bool} (h : embedA x = embedA y) : x = y := by
  cases x <;> cases y <;> cases h <;> rfl
theorem embedB_injective {x y : Bool} (h : embedB x = embedB y) : x = y := by
  cases x <;> cases y <;> cases h <;> rfl
theorem embedC_injective {x y : Bool} (h : embedC x = embedC y) : x = y := by
  cases x <;> cases y <;> cases h <;> rfl

theorem alpha_embed (x : Bool) : embedB (alpha x) =
    ⟨false, (embedA x).a, false⟩ := rfl
theorem beta_embed (x : Bool) : embedC (beta x) =
    ⟨false, false, (embedB x).b⟩ := rfl
theorem gamma_embed (x : Bool) : embedA (gamma x) =
    ⟨(embedC x).c, false, false⟩ := rfl

#print axioms boolCore
#print axioms triple_cycle_A
#print axioms evaluate_leftMultiply
#print axioms embedA_join
#print axioms embedA_mul

end Imscribing.FiveLatticeConstructs.TROQ
