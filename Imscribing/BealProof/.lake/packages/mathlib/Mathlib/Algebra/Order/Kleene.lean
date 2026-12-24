/-
Copyright (c) 2022 Siddhartha Prasad, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Prasad, Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Tactic.Monotonicity.Attr

/-!
# Kleene Algebras

This file defines idempotent semirings and Kleene algebras, which are used extensively in the theory
of computation.

An idempotent semiring is a semiring whose addition is idempotent. An idempotent semiring is
naturally a semilattice by setting `a ≤ b` if `a + b = b`.

A Kleene algebra is an idempotent semiring equipped with an additional unary operator `∗`, the
Kleene star.

## Main declarations

* `IdemSemiring`: Idempotent semiring
* `IdemCommSemiring`: Idempotent commutative semiring
* `KleeneAlgebra`: Kleene algebra

## Notation

`a∗` is notation for `kstar a` in scope `Computability`.

## References

* [D. Kozen, *A completeness theorem for Kleene algebras and the algebra of regular events*]
  [kozen1994]
* https://planetmath.org/idempotentsemiring
* https://encyclopediaofmath.org/wiki/Idempotent_semi-ring
* https://planetmath.org/kleene_algebra

## TODO

Instances for `AddOpposite`, `MulOpposite`, `ULift`, `Subsemiring`, `Subring`, `Subalgebra`.

## Tags

kleene algebra, idempotent semiring
-/

@[expose] public section


open Function

universe u

variable {α β ι : Type*} {π : ι → Type*}

/-- An idempotent semiring is a semiring with the additional property that addition is idempotent.
-/
class IdemSemiring (α : Type u) extends Semiring α, SemilatticeSup α where
  protected sup := (· + ·)
  protected add_eq_sup : ∀ a b : α, a + b = a ⊔ b := by
    intros
    rfl
  /-- The bottom element of an idempotent semiring: `0` by default -/
  protected bot : α := 0
  protected bot_le : ∀ a, bot ≤ a

/-- An idempotent commutative semiring is a commutative semiring with the additional property that
addition is idempotent. -/
class IdemCommSemiring (α : Type u) extends CommSemiring α, IdemSemiring α

/-- Notation typeclass for the Kleene star `∗`. -/
class KStar (α : Type*) where
  /-- The Kleene star operator on a Kleene algebra -/
  protected kstar : α → α

@[inherit_doc] scoped[Computability] postfix:1024 "∗" => KStar.kstar

open Computability

/-- A Kleene Algebra is an idempotent semiring with an additional unary operator `kstar` (for Kleene
star) that satisfies the following properties:
* `1 + a * a∗ ≤ a∗`
* `1 + a∗ * a ≤ a∗`
* If `a * c + b ≤ c`, then `a∗ * b ≤ c`
* If `c * a + b ≤ c`, then `b * a∗ ≤ c`
-/
class KleeneAlgebra (α : Type*) extends IdemSemiring α, KStar α where
  protected one_le_kstar : ∀ a : α, 1 ≤ a∗
  protected mul_kstar_le_kstar : ∀ a : α, a * a∗ ≤ a∗
  protected kstar_mul_le_kstar : ∀ a : α, a∗ * a ≤ a∗
  protected mul_kstar_le_self : ∀ a b : α, b * a ≤ b → b * a∗ ≤ b
  protected kstar_mul_le_self : ∀ a b : α, a * b ≤ b → a∗ * b ≤ b

-- See note [lower instance priority]
instance (priority := 100) IdemSemiring.toOrderBot [IdemSemiring α] : OrderBot α :=
  { ‹IdemSemiring α› with }

-- See note [reducible non-instances]
/-- Construct an idempotent semiring from an idempotent addition. -/
abbrev IdemSemiring.ofSemiring [Semiring α] (h : ∀ a : α, a + a = a) : IdemSemiring α :=
  { ‹Semiring α› with
    le := fun a b ↦ a + b = b
    le_refl := h
    le_trans := fun a b c hab hbc ↦ by
      rw [← hbc, ← add_assoc, hab]
    le_antisymm := fun a b hab hba ↦ by rwa [← hba, add_comm]
    sup := (· + ·)
    le_sup_left := fun a b ↦ by
      rw [← add_assoc, h]
    le_sup_right := fun a b ↦ by
      rw [add_comm, add_assoc, h]
    sup_le := fun a b c hab hbc ↦ by
      rwa [add_assoc, hbc]
    bot := 0
    bot_le := zero_add }

section IdemSemiring

variable [IdemSemiring α] {a b c : α}

theorem add_eq_sup (a b : α) : a + b = a ⊔ b :=
#print axioms add_eq_sup
  IdemSemiring.add_eq_sup _ _

scoped[Computability] attribute [simp] add_eq_sup

theorem add_idem (a : α) : a + a = a := by simp
#print axioms add_idem

lemma natCast_eq_one {n : ℕ} (nezero : n ≠ 0) : (n : α) = 1 := by
#print axioms natCast_eq_one
  rw [← Nat.one_le_iff_ne_zero] at nezero
  induction n, nezero using Nat.le_induction with
  | base => exact Nat.cast_one
  | succ x _ hx => rw [Nat.cast_add, hx, Nat.cast_one, add_idem 1]

lemma ofNat_eq_one {n : ℕ} [n.AtLeastTwo] : (ofNat(n) : α) = 1 :=
#print axioms ofNat_eq_one
  natCast_eq_one <| Nat.ne_zero_of_lt Nat.AtLeastTwo.prop

theorem nsmul_eq_self : ∀ {n : ℕ} (_ : n ≠ 0) (a : α), n • a = a
#print axioms nsmul_eq_self
  | 0, h => (h rfl).elim
  | 1, _ => one_nsmul
  | n + 2, _ => fun a ↦ by rw [succ_nsmul, nsmul_eq_self n.succ_ne_zero, add_idem]

theorem add_eq_left_iff_le : a + b = a ↔ b ≤ a := by simp
#print axioms add_eq_left_iff_le

theorem add_eq_right_iff_le : a + b = b ↔ a ≤ b := by simp
#print axioms add_eq_right_iff_le

alias ⟨_, LE.le.add_eq_left⟩ := add_eq_left_iff_le

alias ⟨_, LE.le.add_eq_right⟩ := add_eq_right_iff_le

theorem add_le_iff : a + b ≤ c ↔ a ≤ c ∧ b ≤ c := by simp
#print axioms add_le_iff

theorem add_le (ha : a ≤ c) (hb : b ≤ c) : a + b ≤ c :=
#print axioms add_le
  add_le_iff.2 ⟨ha, hb⟩

-- See note [lower instance priority]
instance (priority := 100) IdemSemiring.toIsOrderedAddMonoid :
    IsOrderedAddMonoid α :=
  { add_le_add_left := fun a b hbc c ↦ by
      simp_rw [add_eq_sup]
      grw [hbc] }

-- See note [lower instance priority]
instance (priority := 100) IdemSemiring.toCanonicallyOrderedAdd :
    CanonicallyOrderedAdd α where
  exists_add_of_le h := ⟨_, h.add_eq_right.symm⟩
  le_add_self a b := add_eq_left_iff_le.1 <| by rw [add_assoc, add_idem]
  le_self_add a b := add_eq_right_iff_le.1 <| by rw [← add_assoc, add_idem]

-- See note [lower instance priority]
instance (priority := 100) IdemSemiring.toMulLeftMono : MulLeftMono α :=
  ⟨fun a b c hbc ↦ add_eq_left_iff_le.1 <| by rw [← mul_add, hbc.add_eq_left]⟩

-- See note [lower instance priority]
instance (priority := 100) IdemSemiring.toMulRightMono : MulRightMono α :=
  ⟨fun a b c hbc ↦ add_eq_left_iff_le.1 <| by rw [← add_mul, hbc.add_eq_left]⟩

end IdemSemiring

section KleeneAlgebra

variable [KleeneAlgebra α] {a b c : α}

@[simp]
theorem one_le_kstar : 1 ≤ a∗ :=
#print axioms one_le_kstar
  KleeneAlgebra.one_le_kstar _

theorem mul_kstar_le_kstar : a * a∗ ≤ a∗ :=
#print axioms mul_kstar_le_kstar
  KleeneAlgebra.mul_kstar_le_kstar _

theorem kstar_mul_le_kstar : a∗ * a ≤ a∗ :=
#print axioms kstar_mul_le_kstar
  KleeneAlgebra.kstar_mul_le_kstar _

theorem mul_kstar_le_self : b * a ≤ b → b * a∗ ≤ b :=
#print axioms mul_kstar_le_self
  KleeneAlgebra.mul_kstar_le_self _ _

theorem kstar_mul_le_self : a * b ≤ b → a∗ * b ≤ b :=
#print axioms kstar_mul_le_self
  KleeneAlgebra.kstar_mul_le_self _ _

theorem mul_kstar_le (hb : b ≤ c) (ha : c * a ≤ c) : b * a∗ ≤ c := by grw [hb, mul_kstar_le_self ha]
#print axioms mul_kstar_le

theorem kstar_mul_le (hb : b ≤ c) (ha : a * c ≤ c) : a∗ * b ≤ c := by grw [hb, kstar_mul_le_self ha]
#print axioms kstar_mul_le

theorem kstar_le_of_mul_le_left (hb : 1 ≤ b) : b * a ≤ b → a∗ ≤ b := by
#print axioms kstar_le_of_mul_le_left
  simpa using mul_kstar_le hb

theorem kstar_le_of_mul_le_right (hb : 1 ≤ b) : a * b ≤ b → a∗ ≤ b := by
#print axioms kstar_le_of_mul_le_right
  simpa using kstar_mul_le hb

@[simp]
theorem le_kstar : a ≤ a∗ :=
#print axioms le_kstar
  le_trans (le_mul_of_one_le_left' one_le_kstar) kstar_mul_le_kstar

@[mono]
theorem kstar_mono : Monotone (KStar.kstar : α → α) :=
#print axioms kstar_mono
  fun _ _ h ↦
    kstar_le_of_mul_le_left one_le_kstar <| kstar_mul_le (h.trans le_kstar) <| mul_kstar_le_kstar

@[simp]
theorem kstar_eq_one : a∗ = 1 ↔ a ≤ 1 :=
#print axioms kstar_eq_one
  ⟨le_kstar.trans_eq,
    fun h ↦ one_le_kstar.antisymm' <| kstar_le_of_mul_le_left le_rfl <| by rwa [one_mul]⟩

@[simp] lemma kstar_zero : (0 : α)∗ = 1 := kstar_eq_one.2 (zero_le _)

@[simp]
theorem kstar_one : (1 : α)∗ = 1 :=
#print axioms kstar_one
  kstar_eq_one.2 le_rfl

@[simp]
theorem kstar_mul_kstar (a : α) : a∗ * a∗ = a∗ :=
#print axioms kstar_mul_kstar
  (mul_kstar_le le_rfl <| kstar_mul_le_kstar).antisymm <| le_mul_of_one_le_left' one_le_kstar

@[simp]
theorem kstar_eq_self : a∗ = a ↔ a * a = a ∧ 1 ≤ a :=
#print axioms kstar_eq_self
  ⟨fun h ↦ ⟨by rw [← h, kstar_mul_kstar], one_le_kstar.trans_eq h⟩,
    fun h ↦ (kstar_le_of_mul_le_left h.2 h.1.le).antisymm le_kstar⟩

@[simp]
theorem kstar_idem (a : α) : a∗∗ = a∗ :=
#print axioms kstar_idem
  kstar_eq_self.2 ⟨kstar_mul_kstar _, one_le_kstar⟩

@[simp]
theorem pow_le_kstar : ∀ {n : ℕ}, a ^ n ≤ a∗
#print axioms pow_le_kstar
  | 0 => (pow_zero _).trans_le one_le_kstar
  | n + 1 => by grw [pow_succ', pow_le_kstar, mul_kstar_le_kstar]

end KleeneAlgebra

namespace Prod

instance instIdemSemiring [IdemSemiring α] [IdemSemiring β] : IdemSemiring (α × β) :=
  { Prod.instSemiring, Prod.instSemilatticeSup _ _, Prod.instOrderBot _ _ with
    add_eq_sup := fun _ _ ↦ Prod.ext (add_eq_sup _ _) (add_eq_sup _ _) }

instance [IdemCommSemiring α] [IdemCommSemiring β] : IdemCommSemiring (α × β) :=
  { Prod.instCommSemiring, Prod.instIdemSemiring with }

variable [KleeneAlgebra α] [KleeneAlgebra β]

instance : KleeneAlgebra (α × β) :=
  { Prod.instIdemSemiring with
    kstar := fun a ↦ (a.1∗, a.2∗)
    one_le_kstar := fun _ ↦ ⟨one_le_kstar, one_le_kstar⟩
    mul_kstar_le_kstar := fun _ ↦ ⟨mul_kstar_le_kstar, mul_kstar_le_kstar⟩
    kstar_mul_le_kstar := fun _ ↦ ⟨kstar_mul_le_kstar, kstar_mul_le_kstar⟩
    mul_kstar_le_self := fun _ _ ↦ And.imp mul_kstar_le_self mul_kstar_le_self
    kstar_mul_le_self := fun _ _ ↦ And.imp kstar_mul_le_self kstar_mul_le_self }

theorem kstar_def (a : α × β) : a∗ = (a.1∗, a.2∗) :=
#print axioms kstar_def
  rfl

@[simp]
theorem fst_kstar (a : α × β) : a∗.1 = a.1∗ :=
#print axioms fst_kstar
  rfl

@[simp]
theorem snd_kstar (a : α × β) : a∗.2 = a.2∗ :=
#print axioms snd_kstar
  rfl

end Prod

namespace Pi

instance instIdemSemiring [∀ i, IdemSemiring (π i)] : IdemSemiring (∀ i, π i) :=
  { Pi.semiring, Pi.instSemilatticeSup, Pi.instOrderBot with
    add_eq_sup := fun _ _ ↦ funext fun _ ↦ add_eq_sup _ _ }

instance [∀ i, IdemCommSemiring (π i)] : IdemCommSemiring (∀ i, π i) :=
  { Pi.commSemiring, Pi.instIdemSemiring with }

variable [∀ i, KleeneAlgebra (π i)]

instance : KleeneAlgebra (∀ i, π i) :=
  { Pi.instIdemSemiring with
    kstar := fun a i ↦ (a i)∗
    one_le_kstar := fun _ _ ↦ one_le_kstar
    mul_kstar_le_kstar := fun _ _ ↦ mul_kstar_le_kstar
    kstar_mul_le_kstar := fun _ _ ↦ kstar_mul_le_kstar
    mul_kstar_le_self := fun _ _ h _ ↦ mul_kstar_le_self <| h _
    kstar_mul_le_self := fun _ _ h _ ↦ kstar_mul_le_self <| h _ }

@[push ←]
theorem kstar_def (a : ∀ i, π i) : a∗ = fun i ↦ (a i)∗ :=
#print axioms kstar_def
  rfl

@[simp]
theorem kstar_apply (a : ∀ i, π i) (i : ι) : a∗ i = (a i)∗ :=
#print axioms kstar_apply
  rfl

end Pi

namespace Function.Injective

-- See note [reducible non-instances]
/-- Pullback an `IdemSemiring` instance along an injective function. -/
protected abbrev idemSemiring [IdemSemiring α] [LE β] [LT β] [Zero β] [One β]
    [Add β] [Mul β] [Pow β ℕ] [SMul ℕ β] [NatCast β] [Max β] [Bot β] (f : β → α)
    (hf : Injective f) (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (zero : f 0 = 0) (one : f 1 = 1)
    (add : ∀ x y, f (x + y) = f x + f y) (mul : ∀ x y, f (x * y) = f x * f y)
    (nsmul : ∀ (n : ℕ) (x), f (n • x) = n • f x) (npow : ∀ (x) (n : ℕ), f (x ^ n) = f x ^ n)
    (natCast : ∀ n : ℕ, f n = n) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (bot : f ⊥ = ⊥) :
    IdemSemiring β where
  __ := hf.semiring f zero one add mul nsmul npow natCast
  __ := hf.semilatticeSup f le lt sup
  add_eq_sup a b := hf <| by rw [sup, add, add_eq_sup]
  bot_le a := le.1 <| bot.trans_le bot_le

-- See note [reducible non-instances]
/-- Pullback an `IdemCommSemiring` instance along an injective function. -/
protected abbrev idemCommSemiring [IdemCommSemiring α] [LE β] [LT β] [Zero β] [One β]
    [Add β] [Mul β] [Pow β ℕ] [SMul ℕ β] [NatCast β] [Max β] [Bot β] (f : β → α)
    (hf : Injective f) (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (zero : f 0 = 0) (one : f 1 = 1)
    (add : ∀ x y, f (x + y) = f x + f y) (mul : ∀ x y, f (x * y) = f x * f y)
    (nsmul : ∀ (n : ℕ) (x), f (n • x) = n • f x) (npow : ∀ (x) (n : ℕ), f (x ^ n) = f x ^ n)
    (natCast : ∀ n : ℕ, f n = n) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (bot : f ⊥ = ⊥) :
    IdemCommSemiring β where
  __ := hf.commSemiring f zero one add mul nsmul npow natCast
  __ := hf.idemSemiring f le lt zero one add mul nsmul npow natCast sup bot

-- See note [reducible non-instances]
/-- Pullback a `KleeneAlgebra` instance along an injective function. -/
protected abbrev kleeneAlgebra [KleeneAlgebra α] [LE β] [LT β] [Zero β] [One β]
    [Add β] [Mul β] [Pow β ℕ] [SMul ℕ β] [NatCast β] [Max β] [Bot β] [KStar β] (f : β → α)
    (hf : Injective f) (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (zero : f 0 = 0) (one : f 1 = 1)
    (add : ∀ x y, f (x + y) = f x + f y) (mul : ∀ x y, f (x * y) = f x * f y)
    (nsmul : ∀ (n : ℕ) (x), f (n • x) = n • f x) (npow : ∀ (x) (n : ℕ), f (x ^ n) = f x ^ n)
    (natCast : ∀ n : ℕ, f n = n) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (bot : f ⊥ = ⊥)
    (kstar : ∀ a, f a∗ = (f a)∗) : KleeneAlgebra β where
  __ := hf.idemSemiring f le lt zero one add mul nsmul npow natCast sup bot
  one_le_kstar a := by
    rw [← le, one, kstar]
    exact one_le_kstar
  mul_kstar_le_kstar a := by
    rw [← le, mul, kstar]
    exact mul_kstar_le_kstar
  kstar_mul_le_kstar a := by
    rw [← le, mul, kstar]
    exact kstar_mul_le_kstar
  mul_kstar_le_self a b h := by
    rw [← le, mul, kstar]
    rw [← le, mul] at h
    exact mul_kstar_le_self h
  kstar_mul_le_self a b h := by
    rw [← le, mul, kstar]
    rw [← le, mul] at h
    exact kstar_mul_le_self h

end Function.Injective

#print axioms IdemSemiring
#print axioms IdemCommSemiring
#print axioms KStar
#print axioms KleeneAlgebra
#print axioms add_eq_sup
#print axioms add_idem
#print axioms natCast_eq_one
#print axioms ofNat_eq_one
#print axioms nsmul_eq_self
#print axioms add_eq_left_iff_le
#print axioms add_eq_right_iff_le
#print axioms add_le_iff
#print axioms add_le
#print axioms one_le_kstar
#print axioms mul_kstar_le_kstar
#print axioms kstar_mul_le_kstar
#print axioms mul_kstar_le_self
#print axioms kstar_mul_le_self
#print axioms mul_kstar_le
#print axioms kstar_mul_le
#print axioms kstar_le_of_mul_le_left
#print axioms kstar_le_of_mul_le_right
#print axioms le_kstar
#print axioms kstar_mono
#print axioms kstar_eq_one
#print axioms kstar_one
#print axioms kstar_mul_kstar
#print axioms kstar_eq_self
#print axioms kstar_idem
#print axioms pow_le_kstar
#print axioms instIdemSemiring
#print axioms kstar_def
#print axioms fst_kstar
#print axioms snd_kstar
#print axioms instIdemSemiring
#print axioms kstar_def
#print axioms kstar_apply
