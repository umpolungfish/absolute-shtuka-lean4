import Init

/-!
DRDA combines a balanced two-point ramification profile (a,-a) with a
finite-dimensional Frobenius algebra. The local algebra is the direct product
F₂[ε]/(ε²) × F₂[δ]/(δ²), one dual-number algebra for each ramification branch.
The counit extracts both first-order coefficients, and λ(ab) is its
nondegenerate associative bilinear pairing.
-/

namespace Imscribing.FiveLatticeConstructs.DRDA

inductive DysonIndex | real | complex | quaternionic deriving DecidableEq, Repr
def DysonIndex.parameter : DysonIndex → Nat
  | .real => 1
  | .complex => 2
  | .quaternionic => 4

structure DoubleRamificationProfile where
  genus : Nat
  positiveOrder : Nat
  firstMark : Nat
  secondMark : Nat
  marks_distinct : firstMark ≠ secondMark
  order_positive : positiveOrder > 0
  deriving Repr

structure BalancedDivisor (P : DoubleRamificationProfile) where
  zeroMultiplicity : Nat
  poleMultiplicity : Nat
  zero_order : zeroMultiplicity = P.positiveOrder
  pole_order : poleMultiplicity = P.positiveOrder

def canonicalBalancedDivisor (P : DoubleRamificationProfile) : BalancedDivisor P where
  zeroMultiplicity := P.positiveOrder
  poleMultiplicity := P.positiveOrder
  zero_order := rfl
  pole_order := rfl

theorem balanced_degree_zero (P : DoubleRamificationProfile) :
    (canonicalBalancedDivisor P).zeroMultiplicity =
      (canonicalBalancedDivisor P).poleMultiplicity := rfl

structure Dual2 where
  constant : Bool
  linear : Bool
  deriving DecidableEq, Repr

def Dual2.zero : Dual2 := ⟨false, false⟩
def Dual2.one : Dual2 := ⟨true, false⟩
def Dual2.add (a b : Dual2) : Dual2 := ⟨xor a.constant b.constant, xor a.linear b.linear⟩
def Dual2.mul (a b : Dual2) : Dual2 :=
  ⟨a.constant && b.constant,
    xor (a.constant && b.linear) (a.linear && b.constant)⟩

theorem Dual2.ext {a b : Dual2} (hc : a.constant = b.constant) (hl : a.linear = b.linear) : a = b := by
  cases a; cases b; cases hc; cases hl; rfl

theorem Dual2.add_assoc (a b c : Dual2) :
    add (add a b) c = add a (add b c) := by
  rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩; rcases c with ⟨c₀, c₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c₀ <;> cases c₁ <;> rfl

theorem Dual2.add_comm (a b : Dual2) : add a b = add b a := by
  rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> rfl

theorem Dual2.add_zero (a : Dual2) : add a zero = a := by
  rcases a with ⟨a₀, a₁⟩; cases a₀ <;> cases a₁ <;> rfl

theorem Dual2.zero_add (a : Dual2) : add zero a = a := by rw [add_comm, add_zero]

theorem Dual2.add_self (a : Dual2) : add a a = zero := by
  rcases a with ⟨a₀, a₁⟩; cases a₀ <;> cases a₁ <;> rfl

theorem Dual2.mul_assoc (a b c : Dual2) :
    mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩; rcases c with ⟨c₀, c₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c₀ <;> cases c₁ <;> rfl

theorem Dual2.mul_comm (a b : Dual2) : mul a b = mul b a := by
  rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> rfl

theorem Dual2.one_mul (a : Dual2) : mul one a = a := by
  rcases a with ⟨a₀, a₁⟩; cases a₀ <;> cases a₁ <;> rfl

theorem Dual2.mul_one (a : Dual2) : mul a one = a := by rw [mul_comm, one_mul]

theorem Dual2.mul_add_left (a b c : Dual2) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩; rcases c with ⟨c₀, c₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c₀ <;> cases c₁ <;> rfl

structure DR2 where
  x : Dual2
  y : Dual2
  deriving DecidableEq, Repr

def zero : DR2 := ⟨Dual2.zero, Dual2.zero⟩
def one : DR2 := ⟨Dual2.one, Dual2.one⟩
def add (a b : DR2) : DR2 := ⟨Dual2.add a.x b.x, Dual2.add a.y b.y⟩
def mul (a b : DR2) : DR2 := ⟨Dual2.mul a.x b.x, Dual2.mul a.y b.y⟩

theorem ext {a b : DR2} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hx; cases hy; rfl

theorem add_assoc (a b c : DR2) : add (add a b) c = add a (add b c) := by
  apply ext <;> exact Dual2.add_assoc _ _ _
theorem add_comm (a b : DR2) : add a b = add b a := by
  apply ext <;> exact Dual2.add_comm _ _
theorem add_zero (a : DR2) : add a zero = a := by
  apply ext <;> exact Dual2.add_zero _
theorem zero_add (a : DR2) : add zero a = a := by rw [add_comm, add_zero]
theorem add_self (a : DR2) : add a a = zero := by
  apply ext <;> exact Dual2.add_self _

theorem mul_assoc (a b c : DR2) : mul (mul a b) c = mul a (mul b c) := by
  apply ext <;> exact Dual2.mul_assoc _ _ _
theorem mul_comm (a b : DR2) : mul a b = mul b a := by
  apply ext <;> exact Dual2.mul_comm _ _
theorem one_mul (a : DR2) : mul one a = a := by
  apply ext <;> exact Dual2.one_mul _
theorem mul_one (a : DR2) : mul a one = a := by rw [mul_comm, one_mul]
theorem mul_add_left (a b c : DR2) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext <;> exact Dual2.mul_add_left _ _ _
theorem mul_add_right (a b c : DR2) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add_left, mul_comm c a, mul_comm c b]

def counit (a : DR2) : Bool := xor a.x.linear a.y.linear
def pair (a b : DR2) : Bool := counit (mul a b)

theorem counit_add (a b : DR2) : counit (add a b) = xor (counit a) (counit b) := by
  cases a with | mk ax ay => cases ax with | mk ax0 ax1 => cases ay with | mk ay0 ay1 =>
    cases b with | mk bx by' => cases bx with | mk bx0 bx1 => cases by' with | mk by0 by1 =>
      cases ax0 <;> cases ax1 <;> cases ay0 <;> cases ay1 <;>
      cases bx0 <;> cases bx1 <;> cases by0 <;> cases by1 <;> rfl

theorem pair_symm (a b : DR2) : pair a b = pair b a := by simp [pair, mul_comm]
theorem pair_frobenius (a b c : DR2) : pair (mul a b) c = pair a (mul b c) := by
  calc
    pair (mul a b) c = counit (mul (mul a b) c) := rfl
    _ = counit (mul a (mul b c)) := congrArg counit (mul_assoc a b c)
    _ = pair a (mul b c) := rfl
theorem pair_add_left (a b c : DR2) : pair (add a b) c = xor (pair a c) (pair b c) := by
  simp [pair, mul_add_right, counit_add]
theorem pair_add_right (a b c : DR2) : pair a (add b c) = xor (pair a b) (pair a c) := by
  rw [pair_symm, pair_add_left, pair_symm a b, pair_symm a c]

def eX : DR2 := ⟨Dual2.one, Dual2.zero⟩
def epsX : DR2 := ⟨⟨false, true⟩, Dual2.zero⟩
def eY : DR2 := ⟨Dual2.zero, Dual2.one⟩
def epsY : DR2 := ⟨Dual2.zero, ⟨false, true⟩⟩

theorem one_is_branch_sum : add eX eY = one := rfl
theorem branch_idempotent_X : mul eX eX = eX := rfl
theorem branch_idempotent_Y : mul eY eY = eY := rfl
theorem branches_orthogonal : mul eX eY = zero := rfl
theorem epsX_square_zero : mul epsX epsX = zero := rfl
theorem epsY_square_zero : mul epsY epsY = zero := rfl
theorem branchX_absorbs_epsilon : mul eX epsX = epsX := rfl
theorem branchY_absorbs_epsilon : mul eY epsY = epsY := rfl

theorem pair_nondegenerate (a : DR2) :
    pair a epsX = false → pair a eX = false →
    pair a epsY = false → pair a eY = false → a = zero := by
  rcases a with ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩
  cases a₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;> decide

theorem split_fuse (a : DR2) : mul a one = a := mul_one a

#print axioms Dual2.mul_assoc
#print axioms mul_assoc
#print axioms pair_frobenius
#print axioms pair_nondegenerate
#print axioms balanced_degree_zero

end Imscribing.FiveLatticeConstructs.DRDA
