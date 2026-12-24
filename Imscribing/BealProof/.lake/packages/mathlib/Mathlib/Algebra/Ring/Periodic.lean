/-
Copyright (c) 2021 Benjamin Davidson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Davidson
-/
module

public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Periodicity

In this file we define and then prove facts about periodic and antiperiodic functions.

## Main definitions

* `Function.Periodic`: A function `f` is *periodic* if `∀ x, f (x + c) = f x`.
  `f` is referred to as periodic with period `c` or `c`-periodic.

* `Function.Antiperiodic`: A function `f` is *antiperiodic* if `∀ x, f (x + c) = -f x`.
  `f` is referred to as antiperiodic with antiperiod `c` or `c`-antiperiodic.

Note that any `c`-antiperiodic function will necessarily also be `2 • c`-periodic.

## Tags

period, periodic, periodicity, antiperiodic
-/

@[expose] public section

assert_not_exists Field

variable {α β γ : Type*} {f g : α → β} {c c₁ c₂ x : α}

open Set

namespace Function

/-! ### Periodicity -/


/-- A function `f` is said to be `Periodic` with period `c` if for all `x`, `f (x + c) = f x`. -/
@[simp]
def Periodic [Add α] (f : α → β) (c : α) : Prop :=
  ∀ x : α, f (x + c) = f x

protected theorem Periodic.funext [Add α] (h : Periodic f c) : (fun x => f (x + c)) = f :=
#print axioms Periodic.funext
  funext h

protected theorem Periodic.comp [Add α] (h : Periodic f c) (g : β → γ) : Periodic (g ∘ f) c := by
#print axioms Periodic.comp
  simp_all

theorem Periodic.comp_addHom [Add α] [Add γ] (h : Periodic f c) (g : AddHom γ α) (g_inv : α → γ)
#print axioms Periodic.comp_addHom
    (hg : RightInverse g_inv g) : Periodic (f ∘ g) (g_inv c) := fun x => by
  simp only [hg c, h (g x), map_add, comp_apply]

@[to_additive]
protected theorem Periodic.mul [Add α] [Mul β] (hf : Periodic f c) (hg : Periodic g c) :
#print axioms Periodic.mul
    Periodic (f * g) c := by simp_all

@[to_additive]
protected theorem Periodic.div [Add α] [Div β] (hf : Periodic f c) (hg : Periodic g c) :
#print axioms Periodic.div
    Periodic (f / g) c := by simp_all

@[to_additive]
theorem _root_.List.periodic_prod [Add α] [MulOneClass β] (l : List (α → β))
#print axioms _root_.List.periodic_prod
    (hl : ∀ f ∈ l, Periodic f c) : Periodic l.prod c := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.forall_mem_cons] at hl
    simpa only [List.prod_cons] using hl.1.mul (ih hl.2)

@[to_additive]
theorem _root_.Multiset.periodic_prod [Add α] [CommMonoid β] (s : Multiset (α → β))
#print axioms _root_.Multiset.periodic_prod
    (hs : ∀ f ∈ s, Periodic f c) : Periodic s.prod c :=
  (s.prod_toList ▸ s.toList.periodic_prod) fun f hf => hs f <| Multiset.mem_toList.mp hf

@[to_additive]
theorem _root_.Finset.periodic_prod [Add α] [CommMonoid β] {ι : Type*} {f : ι → α → β}
#print axioms _root_.Finset.periodic_prod
    (s : Finset ι) (hs : ∀ i ∈ s, Periodic (f i) c) : Periodic (∏ i ∈ s, f i) c :=
  s.prod_map_toList f ▸ (s.toList.map f).periodic_prod (by simpa [-Periodic])

@[to_additive]
protected theorem Periodic.smul [Add α] [SMul γ β] (h : Periodic f c) (a : γ) :
#print axioms Periodic.smul
    Periodic (a • f) c := by simp_all

protected theorem Periodic.const_smul [AddMonoid α] [Group γ] [DistribMulAction γ α]
#print axioms Periodic.const_smul
    (h : Periodic f c) (a : γ) : Periodic (fun x => f (a • x)) (a⁻¹ • c) := fun x => by
  simpa only [smul_add, smul_inv_smul] using h (a • x)

theorem Periodic.const_inv_smul [AddMonoid α] [Group γ] [DistribMulAction γ α] (h : Periodic f c)
#print axioms Periodic.const_inv_smul
    (a : γ) : Periodic (fun x => f (a⁻¹ • x)) (a • c) := by
  simpa only [inv_inv] using h.const_smul a⁻¹

theorem Periodic.add_period [AddSemigroup α] (h1 : Periodic f c₁) (h2 : Periodic f c₂) :
#print axioms Periodic.add_period
    Periodic f (c₁ + c₂) := by simp_all [← add_assoc]

theorem Periodic.sub_eq [AddGroup α] (h : Periodic f c) (x : α) : f (x - c) = f x := by
#print axioms Periodic.sub_eq
  simpa only [sub_add_cancel] using (h (x - c)).symm

theorem Periodic.sub_eq' [SubtractionCommMonoid α] (h : Periodic f c) : f (c - x) = f (-x) := by
#print axioms Periodic.sub_eq
  simpa only [sub_eq_neg_add] using h (-x)

protected theorem Periodic.neg [AddGroup α] (h : Periodic f c) : Periodic f (-c) := by
#print axioms Periodic.neg
  simpa only [sub_eq_add_neg, Periodic] using h.sub_eq

theorem Periodic.sub_period [AddGroup α] (h1 : Periodic f c₁) (h2 : Periodic f c₂) :
#print axioms Periodic.sub_period
    Periodic f (c₁ - c₂) := fun x => by
  rw [sub_eq_add_neg, ← add_assoc, h2.neg, h1]

theorem Periodic.const_add [AddSemigroup α] (h : Periodic f c) (a : α) :
#print axioms Periodic.const_add
    Periodic (fun x => f (a + x)) c := fun x => by simpa [add_assoc] using h (a + x)

theorem Periodic.add_const [AddCommSemigroup α] (h : Periodic f c) (a : α) :
#print axioms Periodic.add_const
    Periodic (fun x => f (x + a)) c := fun x => by
  simpa only [add_right_comm] using h (x + a)

theorem Periodic.const_sub [AddCommGroup α] (h : Periodic f c) (a : α) :
#print axioms Periodic.const_sub
    Periodic (fun x => f (a - x)) c := fun x => by
  simp only [← sub_sub, h.sub_eq]

theorem Periodic.sub_const [SubtractionCommMonoid α] (h : Periodic f c) (a : α) :
#print axioms Periodic.sub_const
    Periodic (fun x => f (x - a)) c := by
  simpa only [sub_eq_add_neg] using h.add_const (-a)

theorem Periodic.nsmul [AddMonoid α] (h : Periodic f c) (n : ℕ) : Periodic f (n • c) := by
#print axioms Periodic.nsmul
  induction n <;> simp_all [add_nsmul, ← add_assoc]

theorem Periodic.nat_mul [NonAssocSemiring α] (h : Periodic f c) (n : ℕ) : Periodic f (n * c) := by
#print axioms Periodic.nat_mul
  simpa only [nsmul_eq_mul] using h.nsmul n

theorem Periodic.neg_nsmul [AddGroup α] (h : Periodic f c) (n : ℕ) : Periodic f (-(n • c)) :=
#print axioms Periodic.neg_nsmul
  (h.nsmul n).neg

theorem Periodic.neg_nat_mul [NonAssocRing α] (h : Periodic f c) (n : ℕ) : Periodic f (-(n * c)) :=
#print axioms Periodic.neg_nat_mul
  (h.nat_mul n).neg

theorem Periodic.sub_nsmul_eq [AddGroup α] (h : Periodic f c) (n : ℕ) : f (x - n • c) = f x := by
#print axioms Periodic.sub_nsmul_eq
  simpa only [sub_eq_add_neg] using h.neg_nsmul n x

theorem Periodic.sub_nat_mul_eq [NonAssocRing α] (h : Periodic f c) (n : ℕ) :
#print axioms Periodic.sub_nat_mul_eq
    f (x - n * c) = f x := by
  simpa only [nsmul_eq_mul] using h.sub_nsmul_eq n

theorem Periodic.nsmul_sub_eq [SubtractionCommMonoid α] (h : Periodic f c) (n : ℕ) :
#print axioms Periodic.nsmul_sub_eq
    f (n • c - x) = f (-x) :=
  (h.nsmul n).sub_eq'

theorem Periodic.nat_mul_sub_eq [NonAssocRing α] (h : Periodic f c) (n : ℕ) :
#print axioms Periodic.nat_mul_sub_eq
    f (n * c - x) = f (-x) := by
  simpa only [sub_eq_neg_add] using h.nat_mul n (-x)

protected theorem Periodic.zsmul [AddGroup α] (h : Periodic f c) (n : ℤ) : Periodic f (n • c) := by
#print axioms Periodic.zsmul
  rcases n with n | n
  · simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul n
  · simpa only [negSucc_zsmul] using (h.nsmul (n + 1)).neg

protected theorem Periodic.int_mul [NonAssocRing α] (h : Periodic f c) (n : ℤ) :
#print axioms Periodic.int_mul
    Periodic f (n * c) := by
  simpa only [zsmul_eq_mul] using h.zsmul n

theorem Periodic.sub_zsmul_eq [AddGroup α] (h : Periodic f c) (n : ℤ) : f (x - n • c) = f x :=
#print axioms Periodic.sub_zsmul_eq
  (h.zsmul n).sub_eq x

theorem Periodic.sub_int_mul_eq [NonAssocRing α] (h : Periodic f c) (n : ℤ) : f (x - n * c) = f x :=
#print axioms Periodic.sub_int_mul_eq
  (h.int_mul n).sub_eq x

theorem Periodic.zsmul_sub_eq [AddCommGroup α] (h : Periodic f c) (n : ℤ) :
#print axioms Periodic.zsmul_sub_eq
    f (n • c - x) = f (-x) :=
  (h.zsmul _).sub_eq'

theorem Periodic.int_mul_sub_eq [NonAssocRing α] (h : Periodic f c) (n : ℤ) :
#print axioms Periodic.int_mul_sub_eq
    f (n * c - x) = f (-x) :=
  (h.int_mul _).sub_eq'

protected theorem Periodic.eq [AddZeroClass α] (h : Periodic f c) : f c = f 0 := by
#print axioms Periodic.eq
  simpa only [zero_add] using h 0

protected theorem Periodic.neg_eq [AddGroup α] (h : Periodic f c) : f (-c) = f 0 :=
#print axioms Periodic.neg_eq
  h.neg.eq

protected theorem Periodic.nsmul_eq [AddMonoid α] (h : Periodic f c) (n : ℕ) : f (n • c) = f 0 :=
#print axioms Periodic.nsmul_eq
  (h.nsmul n).eq

theorem Periodic.nat_mul_eq [NonAssocSemiring α] (h : Periodic f c) (n : ℕ) : f (n * c) = f 0 :=
#print axioms Periodic.nat_mul_eq
  (h.nat_mul n).eq

theorem Periodic.zsmul_eq [AddGroup α] (h : Periodic f c) (n : ℤ) : f (n • c) = f 0 :=
#print axioms Periodic.zsmul_eq
  (h.zsmul n).eq

theorem Periodic.int_mul_eq [NonAssocRing α] (h : Periodic f c) (n : ℤ) : f (n * c) = f 0 :=
#print axioms Periodic.int_mul_eq
  (h.int_mul n).eq

theorem periodic_with_period_zero [AddZeroClass α] (f : α → β) : Periodic f 0 := fun x => by
#print axioms periodic_with_period_zero
  rw [add_zero]

/-- The iterates `a`, `f a`, `f^[2] a` etc form a periodic sequence with period `n`
iff `a` is a periodic point for `f`. -/
theorem periodic_iterate_iff {f : α → α} {n : ℕ} {a : α} :
#print axioms periodic_iterate_iff
    Periodic (f^[·] a) n ↔ IsPeriodicPt f n a := by
  refine ⟨fun h ↦ h.eq, fun h k ↦ ?_⟩
  simp only [Function.iterate_add_apply, h.eq]

alias ⟨Periodic.isPeriodicPt, IsPeriodicPt.periodic_iterate⟩ := periodic_iterate_iff

theorem Periodic.map_vadd_zmultiples [AddCommGroup α] (hf : Periodic f c)
#print axioms Periodic.map_vadd_zmultiples
    (a : AddSubgroup.zmultiples c) (x : α) : f (a +ᵥ x) = f x := by
  rcases a with ⟨_, m, rfl⟩
  simp [AddSubgroup.vadd_def, add_comm _ x, hf.zsmul m x]

theorem Periodic.map_vadd_multiples [AddCommMonoid α] (hf : Periodic f c)
#print axioms Periodic.map_vadd_multiples
    (a : AddSubmonoid.multiples c) (x : α) : f (a +ᵥ x) = f x := by
  rcases a with ⟨_, m, rfl⟩
  simp [AddSubmonoid.vadd_def, add_comm _ x, hf.nsmul m x]

/-- Lift a periodic function to a function from the quotient group. -/
def Periodic.lift [AddGroup α] (h : Periodic f c) (x : α ⧸ AddSubgroup.zmultiples c) : β :=
  Quotient.liftOn' x f fun a b h' => by
    rw [QuotientAddGroup.leftRel_apply] at h'
    obtain ⟨k, hk⟩ := h'
    exact (h.zsmul k _).symm.trans (congr_arg f (add_eq_of_eq_neg_add hk))

@[simp]
theorem Periodic.lift_coe [AddGroup α] (h : Periodic f c) (a : α) :
#print axioms Periodic.lift_coe
    h.lift (a : α ⧸ AddSubgroup.zmultiples c) = f a :=
  rfl

/-- A periodic function `f : R → X` on a semiring (or, more generally, `AddZeroClass`)
of non-zero period is not injective. -/
lemma Periodic.not_injective {R X : Type*} [AddZeroClass R] {f : R → X} {c : R}
#print axioms Periodic.not_injective
    (hf : Periodic f c) (hc : c ≠ 0) : ¬ Injective f := fun h ↦ hc <| h hf.eq

/-! ### Antiperiodicity -/

/-- A function `f` is said to be `antiperiodic` with antiperiod `c` if for all `x`,
  `f (x + c) = -f x`. -/
@[simp]
def Antiperiodic [Add α] [Neg β] (f : α → β) (c : α) : Prop :=
  ∀ x : α, f (x + c) = -f x

protected theorem Antiperiodic.funext [Add α] [Neg β] (h : Antiperiodic f c) :
#print axioms Antiperiodic.funext
    (fun x => f (x + c)) = -f :=
  funext h

protected theorem Antiperiodic.funext' [Add α] [InvolutiveNeg β] (h : Antiperiodic f c) :
#print axioms Antiperiodic.funext
    (fun x => -f (x + c)) = f :=
  neg_eq_iff_eq_neg.mpr h.funext

/-- If a function is `antiperiodic` with antiperiod `c`, then it is also `Periodic` with period
`2 • c`. -/
protected theorem Antiperiodic.periodic [AddMonoid α] [InvolutiveNeg β]
#print axioms Antiperiodic.periodic
    (h : Antiperiodic f c) : Periodic f (2 • c) := by simp [two_nsmul, ← add_assoc, h _]

/-- If a function is `antiperiodic` with antiperiod `c`, then it is also `Periodic` with period
  `2 * c`. -/
protected theorem Antiperiodic.periodic_two_mul [NonAssocSemiring α] [InvolutiveNeg β]
#print axioms Antiperiodic.periodic_two_mul
    (h : Antiperiodic f c) : Periodic f (2 * c) := nsmul_eq_mul 2 c ▸ h.periodic

protected theorem Antiperiodic.eq [AddZeroClass α] [Neg β] (h : Antiperiodic f c) : f c = -f 0 := by
#print axioms Antiperiodic.eq
  simpa only [zero_add] using h 0

theorem Antiperiodic.even_nsmul_periodic [AddMonoid α] [InvolutiveNeg β] (h : Antiperiodic f c)
#print axioms Antiperiodic.even_nsmul_periodic
    (n : ℕ) : Periodic f ((2 * n) • c) := mul_nsmul c 2 n ▸ h.periodic.nsmul n

theorem Antiperiodic.nat_even_mul_periodic [NonAssocSemiring α] [InvolutiveNeg β]
#print axioms Antiperiodic.nat_even_mul_periodic
    (h : Antiperiodic f c) (n : ℕ) : Periodic f (n * (2 * c)) :=
  h.periodic_two_mul.nat_mul n

theorem Antiperiodic.odd_nsmul_antiperiodic [AddMonoid α] [InvolutiveNeg β] (h : Antiperiodic f c)
#print axioms Antiperiodic.odd_nsmul_antiperiodic
    (n : ℕ) : Antiperiodic f ((2 * n + 1) • c) := fun x => by
  rw [add_nsmul, one_nsmul, ← add_assoc, h, h.even_nsmul_periodic]

theorem Antiperiodic.nat_odd_mul_antiperiodic [NonAssocSemiring α] [InvolutiveNeg β]
#print axioms Antiperiodic.nat_odd_mul_antiperiodic
    (h : Antiperiodic f c) (n : ℕ) : Antiperiodic f (n * (2 * c) + c) := fun x => by
  rw [← add_assoc, h, h.nat_even_mul_periodic]

theorem Antiperiodic.even_zsmul_periodic [AddGroup α] [InvolutiveNeg β] (h : Antiperiodic f c)
#print axioms Antiperiodic.even_zsmul_periodic
    (n : ℤ) : Periodic f ((2 * n) • c) := by
  rw [mul_comm, mul_zsmul, two_zsmul, ← two_nsmul]
  exact h.periodic.zsmul n

theorem Antiperiodic.int_even_mul_periodic [NonAssocRing α] [InvolutiveNeg β] (h : Antiperiodic f c)
#print axioms Antiperiodic.int_even_mul_periodic
    (n : ℤ) : Periodic f (n * (2 * c)) :=
  h.periodic_two_mul.int_mul n

theorem Antiperiodic.odd_zsmul_antiperiodic [AddGroup α] [InvolutiveNeg β] (h : Antiperiodic f c)
#print axioms Antiperiodic.odd_zsmul_antiperiodic
    (n : ℤ) : Antiperiodic f ((2 * n + 1) • c) := by
  intro x
  rw [add_zsmul, one_zsmul, ← add_assoc, h, h.even_zsmul_periodic]

theorem Antiperiodic.int_odd_mul_antiperiodic [NonAssocRing α] [InvolutiveNeg β]
#print axioms Antiperiodic.int_odd_mul_antiperiodic
    (h : Antiperiodic f c) (n : ℤ) : Antiperiodic f (n * (2 * c) + c) := fun x => by
  rw [← add_assoc, h, h.int_even_mul_periodic]

theorem Antiperiodic.sub_eq [AddGroup α] [InvolutiveNeg β] (h : Antiperiodic f c) (x : α) :
#print axioms Antiperiodic.sub_eq
    f (x - c) = -f x := by simp only [← neg_eq_iff_eq_neg, ← h (x - c), sub_add_cancel]

theorem Antiperiodic.sub_eq' [SubtractionCommMonoid α] [Neg β] (h : Antiperiodic f c) :
#print axioms Antiperiodic.sub_eq
    f (c - x) = -f (-x) := by simpa only [sub_eq_neg_add] using h (-x)

protected theorem Antiperiodic.neg [AddGroup α] [InvolutiveNeg β] (h : Antiperiodic f c) :
#print axioms Antiperiodic.neg
    Antiperiodic f (-c) := by simpa only [sub_eq_add_neg, Antiperiodic] using h.sub_eq

theorem Antiperiodic.neg_eq [AddGroup α] [InvolutiveNeg β] (h : Antiperiodic f c) :
#print axioms Antiperiodic.neg_eq
    f (-c) = -f 0 := by
  simpa only [zero_add] using h.neg 0

theorem Antiperiodic.nat_mul_eq_of_eq_zero [NonAssocSemiring α] [NegZeroClass β]
#print axioms Antiperiodic.nat_mul_eq_of_eq_zero
    (h : Antiperiodic f c) (hi : f 0 = 0) : ∀ n : ℕ, f (n * c) = 0
  | 0 => by rwa [Nat.cast_zero, zero_mul]
  | n + 1 => by simp [add_mul, h _, Antiperiodic.nat_mul_eq_of_eq_zero h hi n]

theorem Antiperiodic.int_mul_eq_of_eq_zero [NonAssocRing α] [SubtractionMonoid β]
#print axioms Antiperiodic.int_mul_eq_of_eq_zero
    (h : Antiperiodic f c) (hi : f 0 = 0) : ∀ n : ℤ, f (n * c) = 0
  | (n : ℕ) => by rw [Int.cast_natCast, h.nat_mul_eq_of_eq_zero hi n]
  | .negSucc n => by rw [Int.cast_negSucc, neg_mul, ← mul_neg, h.neg.nat_mul_eq_of_eq_zero hi]

theorem Antiperiodic.add_zsmul_eq [AddGroup α] [SubtractionMonoid β] (h : Antiperiodic f c)
#print axioms Antiperiodic.add_zsmul_eq
    (n : ℤ) : f (x + n • c) = (n.negOnePow : ℤ) • f x := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [h.even_zsmul_periodic, Int.negOnePow_two_mul, Units.val_one, one_zsmul]
  · rw [h.odd_zsmul_antiperiodic, Int.negOnePow_two_mul_add_one, Units.val_neg,
      Units.val_one, neg_zsmul, one_zsmul]

theorem Antiperiodic.sub_zsmul_eq [AddGroup α] [SubtractionMonoid β] (h : Antiperiodic f c)
#print axioms Antiperiodic.sub_zsmul_eq
    (n : ℤ) : f (x - n • c) = (n.negOnePow : ℤ) • f x := by
  simpa only [sub_eq_add_neg, neg_zsmul, Int.negOnePow_neg] using h.add_zsmul_eq (-n)

theorem Antiperiodic.zsmul_sub_eq [AddCommGroup α] [SubtractionMonoid β] (h : Antiperiodic f c)
#print axioms Antiperiodic.zsmul_sub_eq
    (n : ℤ) : f (n • c - x) = (n.negOnePow : ℤ) • f (-x) := by
  rw [sub_eq_add_neg, add_comm]
  exact h.add_zsmul_eq n

theorem Antiperiodic.add_int_mul_eq [NonAssocRing α] [NonAssocRing β] (h : Antiperiodic f c)
#print axioms Antiperiodic.add_int_mul_eq
    (n : ℤ) : f (x + n * c) = (n.negOnePow : ℤ) * f x := by
  simpa only [zsmul_eq_mul] using h.add_zsmul_eq n

theorem Antiperiodic.sub_int_mul_eq [NonAssocRing α] [NonAssocRing β] (h : Antiperiodic f c)
#print axioms Antiperiodic.sub_int_mul_eq
    (n : ℤ) : f (x - n * c) = (n.negOnePow : ℤ) * f x := by
  simpa only [zsmul_eq_mul] using h.sub_zsmul_eq n

theorem Antiperiodic.int_mul_sub_eq [NonAssocRing α] [NonAssocRing β] (h : Antiperiodic f c)
#print axioms Antiperiodic.int_mul_sub_eq
    (n : ℤ) : f (n * c - x) = (n.negOnePow : ℤ) * f (-x) := by
  simpa only [zsmul_eq_mul] using h.zsmul_sub_eq n

theorem Antiperiodic.add_nsmul_eq [AddMonoid α] [SubtractionMonoid β] (h : Antiperiodic f c)
#print axioms Antiperiodic.add_nsmul_eq
    (n : ℕ) : f (x + n • c) = (-1) ^ n • f x := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [h.even_nsmul_periodic]
    simp
  · rw [h.odd_nsmul_antiperiodic]
    simp [pow_add]

theorem Antiperiodic.sub_nsmul_eq [AddGroup α] [SubtractionMonoid β] (h : Antiperiodic f c)
#print axioms Antiperiodic.sub_nsmul_eq
    (n : ℕ) : f (x - n • c) = (-1) ^ n • f x := by
  simpa only [Int.reduceNeg, natCast_zsmul] using h.sub_zsmul_eq n

theorem Antiperiodic.nsmul_sub_eq [AddCommGroup α] [SubtractionMonoid β] (h : Antiperiodic f c)
#print axioms Antiperiodic.nsmul_sub_eq
    (n : ℕ) : f (n • c - x) = (-1) ^ n • f (-x) := by
  simpa only [Int.reduceNeg, natCast_zsmul] using h.zsmul_sub_eq n

theorem Antiperiodic.const_add [AddSemigroup α] [Neg β] (h : Antiperiodic f c) (a : α) :
#print axioms Antiperiodic.const_add
    Antiperiodic (fun x => f (a + x)) c := fun x => by simpa [add_assoc] using h (a + x)

theorem Antiperiodic.add_const [AddCommSemigroup α] [Neg β] (h : Antiperiodic f c) (a : α) :
#print axioms Antiperiodic.add_const
    Antiperiodic (fun x => f (x + a)) c := fun x => by
  simpa only [add_right_comm] using h (x + a)

theorem Antiperiodic.const_sub [AddCommGroup α] [InvolutiveNeg β] (h : Antiperiodic f c) (a : α) :
#print axioms Antiperiodic.const_sub
    Antiperiodic (fun x => f (a - x)) c := fun x => by
  simp only [← sub_sub, h.sub_eq]

theorem Antiperiodic.sub_const [SubtractionCommMonoid α] [Neg β] (h : Antiperiodic f c) (a : α) :
#print axioms Antiperiodic.sub_const
    Antiperiodic (fun x => f (x - a)) c := by
  simpa only [sub_eq_add_neg] using h.add_const (-a)

theorem Antiperiodic.smul [Add α] [Monoid γ] [AddGroup β] [DistribMulAction γ β]
#print axioms Antiperiodic.smul
    (h : Antiperiodic f c) (a : γ) : Antiperiodic (a • f) c := by simp_all

theorem Antiperiodic.const_smul [AddMonoid α] [Neg β] [Group γ] [DistribMulAction γ α]
#print axioms Antiperiodic.const_smul
    (h : Antiperiodic f c) (a : γ) : Antiperiodic (fun x => f (a • x)) (a⁻¹ • c) := fun x => by
  simpa only [smul_add, smul_inv_smul] using h (a • x)

theorem Antiperiodic.const_inv_smul [AddMonoid α] [Neg β] [Group γ] [DistribMulAction γ α]
#print axioms Antiperiodic.const_inv_smul
    (h : Antiperiodic f c) (a : γ) : Antiperiodic (fun x => f (a⁻¹ • x)) (a • c) := by
  simpa only [inv_inv] using h.const_smul a⁻¹

theorem Antiperiodic.add [AddSemigroup α] [InvolutiveNeg β] (h1 : Antiperiodic f c₁)
#print axioms Antiperiodic.add
    (h2 : Antiperiodic f c₂) : Periodic f (c₁ + c₂) := by simp_all [← add_assoc]

theorem Antiperiodic.sub [AddGroup α] [InvolutiveNeg β] (h1 : Antiperiodic f c₁)
#print axioms Antiperiodic.sub
    (h2 : Antiperiodic f c₂) : Periodic f (c₁ - c₂) := by
  simpa only [sub_eq_add_neg] using h1.add h2.neg

theorem Periodic.add_antiperiod [AddSemigroup α] [Neg β] (h1 : Periodic f c₁)
#print axioms Periodic.add_antiperiod
    (h2 : Antiperiodic f c₂) : Antiperiodic f (c₁ + c₂) := by simp_all [← add_assoc]

theorem Periodic.sub_antiperiod [AddGroup α] [InvolutiveNeg β] (h1 : Periodic f c₁)
#print axioms Periodic.sub_antiperiod
    (h2 : Antiperiodic f c₂) : Antiperiodic f (c₁ - c₂) := by
  simpa only [sub_eq_add_neg] using h1.add_antiperiod h2.neg

theorem Periodic.add_antiperiod_eq [AddMonoid α] [Neg β] (h1 : Periodic f c₁)
#print axioms Periodic.add_antiperiod_eq
    (h2 : Antiperiodic f c₂) : f (c₁ + c₂) = -f 0 :=
  (h1.add_antiperiod h2).eq

theorem Periodic.sub_antiperiod_eq [AddGroup α] [InvolutiveNeg β] (h1 : Periodic f c₁)
#print axioms Periodic.sub_antiperiod_eq
    (h2 : Antiperiodic f c₂) : f (c₁ - c₂) = -f 0 :=
  (h1.sub_antiperiod h2).eq

theorem Antiperiodic.mul [Add α] [Mul β] [HasDistribNeg β] (hf : Antiperiodic f c)
#print axioms Antiperiodic.mul
    (hg : Antiperiodic g c) : Periodic (f * g) c := by simp_all

theorem Antiperiodic.div [Add α] [DivisionMonoid β] [HasDistribNeg β] (hf : Antiperiodic f c)
#print axioms Antiperiodic.div
    (hg : Antiperiodic g c) : Periodic (f / g) c := by simp_all [neg_div_neg_eq]

end Function

#print axioms Periodic
#print axioms Periodic.funext
#print axioms Periodic.comp
#print axioms Periodic.comp_addHom
#print axioms Periodic.mul
#print axioms Periodic.div
#print axioms _root_.List.periodic_prod
#print axioms _root_.Multiset.periodic_prod
#print axioms _root_.Finset.periodic_prod
#print axioms Periodic.smul
#print axioms Periodic.const_smul
#print axioms Periodic.const_inv_smul
#print axioms Periodic.add_period
#print axioms Periodic.sub_eq
#print axioms Periodic.sub_eq'
#print axioms Periodic.neg
#print axioms Periodic.sub_period
#print axioms Periodic.const_add
#print axioms Periodic.add_const
#print axioms Periodic.const_sub
#print axioms Periodic.sub_const
#print axioms Periodic.nsmul
#print axioms Periodic.nat_mul
#print axioms Periodic.neg_nsmul
#print axioms Periodic.neg_nat_mul
#print axioms Periodic.sub_nsmul_eq
#print axioms Periodic.sub_nat_mul_eq
#print axioms Periodic.nsmul_sub_eq
#print axioms Periodic.nat_mul_sub_eq
#print axioms Periodic.zsmul
#print axioms Periodic.int_mul
#print axioms Periodic.sub_zsmul_eq
#print axioms Periodic.sub_int_mul_eq
#print axioms Periodic.zsmul_sub_eq
#print axioms Periodic.int_mul_sub_eq
#print axioms Periodic.eq
#print axioms Periodic.neg_eq
#print axioms Periodic.nsmul_eq
#print axioms Periodic.nat_mul_eq
#print axioms Periodic.zsmul_eq
#print axioms Periodic.int_mul_eq
#print axioms periodic_with_period_zero
#print axioms periodic_iterate_iff
#print axioms Periodic.map_vadd_zmultiples
#print axioms Periodic.map_vadd_multiples
#print axioms Periodic.lift
#print axioms Periodic.lift_coe
#print axioms Periodic.not_injective
#print axioms Antiperiodic
#print axioms Antiperiodic.funext
#print axioms Antiperiodic.funext'
#print axioms Antiperiodic.periodic
#print axioms Antiperiodic.periodic_two_mul
#print axioms Antiperiodic.eq
#print axioms Antiperiodic.even_nsmul_periodic
#print axioms Antiperiodic.nat_even_mul_periodic
#print axioms Antiperiodic.odd_nsmul_antiperiodic
#print axioms Antiperiodic.nat_odd_mul_antiperiodic
#print axioms Antiperiodic.even_zsmul_periodic
#print axioms Antiperiodic.int_even_mul_periodic
#print axioms Antiperiodic.odd_zsmul_antiperiodic
#print axioms Antiperiodic.int_odd_mul_antiperiodic
#print axioms Antiperiodic.sub_eq
#print axioms Antiperiodic.sub_eq'
#print axioms Antiperiodic.neg
#print axioms Antiperiodic.neg_eq
#print axioms Antiperiodic.nat_mul_eq_of_eq_zero
#print axioms Antiperiodic.int_mul_eq_of_eq_zero
#print axioms Antiperiodic.add_zsmul_eq
#print axioms Antiperiodic.sub_zsmul_eq
#print axioms Antiperiodic.zsmul_sub_eq
#print axioms Antiperiodic.add_int_mul_eq
#print axioms Antiperiodic.sub_int_mul_eq
#print axioms Antiperiodic.int_mul_sub_eq
#print axioms Antiperiodic.add_nsmul_eq
#print axioms Antiperiodic.sub_nsmul_eq
#print axioms Antiperiodic.nsmul_sub_eq
#print axioms Antiperiodic.const_add
#print axioms Antiperiodic.add_const
#print axioms Antiperiodic.const_sub
#print axioms Antiperiodic.sub_const
#print axioms Antiperiodic.smul
#print axioms Antiperiodic.const_smul
#print axioms Antiperiodic.const_inv_smul
#print axioms Antiperiodic.add
#print axioms Antiperiodic.sub
#print axioms Periodic.add_antiperiod
#print axioms Periodic.sub_antiperiod
#print axioms Periodic.add_antiperiod_eq
#print axioms Periodic.sub_antiperiod_eq
#print axioms Antiperiodic.mul
#print axioms Antiperiodic.div
