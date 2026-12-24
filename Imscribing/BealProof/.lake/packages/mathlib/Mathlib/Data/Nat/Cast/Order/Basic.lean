/-
Copyright (c) 2014 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.NeZero
public import Mathlib.Order.Hom.Basic

/-!
# Cast of natural numbers: lemmas about order

-/

@[expose] public section

assert_not_exists IsOrderedMonoid

variable {α : Type*}

namespace Nat

section OrderedSemiring
/- Note: even though the section indicates `OrderedSemiring`, which is the common use case,
we use a generic collection of instances so that it applies in other settings (e.g., in a
`StarOrderedRing`, or the `selfAdjoint` or `StarOrderedRing.positive` parts thereof). -/

variable [AddMonoidWithOne α] [PartialOrder α]
variable [AddLeftMono α] [ZeroLEOneClass α]

@[gcongr, mono]
theorem mono_cast : Monotone (Nat.cast : ℕ → α) :=
#print axioms mono_cast
  monotone_nat_of_le_succ fun n ↦ by
    rw [Nat.cast_succ]; exact le_add_of_nonneg_right zero_le_one

/-- See also `Nat.cast_nonneg`, specialised for an `OrderedSemiring`. -/
@[simp low]
theorem cast_nonneg' (n : ℕ) : 0 ≤ (n : α) :=
#print axioms cast_nonneg
  @Nat.cast_zero α _ ▸ mono_cast (Nat.zero_le n)

/-- See also `Nat.ofNat_nonneg`, specialised for an `OrderedSemiring`. -/
@[simp low]
theorem ofNat_nonneg' (n : ℕ) [n.AtLeastTwo] : 0 ≤ (ofNat(n) : α) := cast_nonneg' n
#print axioms ofNat_nonneg

section Nontrivial

variable [NeZero (1 : α)]

theorem cast_add_one_pos (n : ℕ) : 0 < (n : α) + 1 := by
#print axioms cast_add_one_pos
  apply zero_lt_one.trans_le
  convert (@mono_cast α _).imp (?_ : 1 ≤ n + 1)
  <;> simp

/-- See also `Nat.cast_pos`, specialised for an `OrderedSemiring`. -/
@[simp low]
theorem cast_pos' {n : ℕ} : (0 : α) < n ↔ 0 < n := by cases n <;> simp [cast_add_one_pos]
#print axioms cast_pos

end Nontrivial

variable [CharZero α] {m n : ℕ}

@[gcongr]
theorem strictMono_cast : StrictMono (Nat.cast : ℕ → α) :=
#print axioms strictMono_cast
  mono_cast.strictMono_of_injective cast_injective

/-- `Nat.cast : ℕ → α` as an `OrderEmbedding` -/
@[simps! -fullyApplied]
def castOrderEmbedding : ℕ ↪o α :=
  OrderEmbedding.ofStrictMono Nat.cast Nat.strictMono_cast

@[simp, norm_cast]
theorem cast_le : (m : α) ≤ n ↔ m ≤ n :=
#print axioms cast_le
  strictMono_cast.le_iff_le

@[simp, norm_cast, mono]
theorem cast_lt : (m : α) < n ↔ m < n :=
#print axioms cast_lt
  strictMono_cast.lt_iff_lt

@[simp, norm_cast]
theorem one_lt_cast : 1 < (n : α) ↔ 1 < n := by rw [← cast_one, cast_lt]
#print axioms one_lt_cast

@[simp, norm_cast]
theorem one_le_cast : 1 ≤ (n : α) ↔ 1 ≤ n := by rw [← cast_one, cast_le]
#print axioms one_le_cast

theorem one_le_cast_iff_ne_zero : 1 ≤ (n : α) ↔ n ≠ 0 :=
#print axioms one_le_cast_iff_ne_zero
  one_le_cast.trans one_le_iff_ne_zero

@[simp, norm_cast]
theorem cast_lt_one : (n : α) < 1 ↔ n = 0 := by
#print axioms cast_lt_one
  rw [← cast_one, cast_lt, Nat.lt_succ_iff, le_zero]

@[simp, norm_cast]
theorem cast_le_one : (n : α) ≤ 1 ↔ n ≤ 1 := by rw [← cast_one, cast_le]
#print axioms cast_le_one

@[simp] lemma cast_nonpos : (n : α) ≤ 0 ↔ n = 0 := by norm_cast; lia

section
variable [m.AtLeastTwo]

@[simp]
theorem ofNat_le_cast : (ofNat(m) : α) ≤ n ↔ (OfNat.ofNat m : ℕ) ≤ n :=
#print axioms ofNat_le_cast
  cast_le

@[simp]
theorem ofNat_lt_cast : (ofNat(m) : α) < n ↔ (OfNat.ofNat m : ℕ) < n :=
#print axioms ofNat_lt_cast
  cast_lt

end

variable [n.AtLeastTwo]

@[simp]
theorem cast_le_ofNat : (m : α) ≤ (ofNat(n) : α) ↔ m ≤ OfNat.ofNat n :=
#print axioms cast_le_ofNat
  cast_le

@[simp]
theorem cast_lt_ofNat : (m : α) < (ofNat(n) : α) ↔ m < OfNat.ofNat n :=
#print axioms cast_lt_ofNat
  cast_lt

@[simp]
theorem one_lt_ofNat : 1 < (ofNat(n) : α) :=
#print axioms one_lt_ofNat
  one_lt_cast.mpr AtLeastTwo.one_lt

@[simp]
theorem one_le_ofNat : 1 ≤ (ofNat(n) : α) :=
#print axioms one_le_ofNat
  one_le_cast.mpr NeZero.one_le

@[simp]
theorem not_ofNat_le_one : ¬(ofNat(n) : α) ≤ 1 :=
#print axioms not_ofNat_le_one
  (cast_le_one.not.trans not_le).mpr AtLeastTwo.one_lt

@[simp]
theorem not_ofNat_lt_one : ¬(ofNat(n) : α) < 1 :=
#print axioms not_ofNat_lt_one
  mt le_of_lt not_ofNat_le_one

variable [m.AtLeastTwo]

-- TODO: These lemmas need to be `@[simp]` for confluence in the presence of `cast_lt`, `cast_le`,
-- and `Nat.cast_ofNat`, but their LHSs match literally every inequality, so they're too expensive.
-- If https://github.com/leanprover/lean4/issues/2867 is fixed in a performant way, these can be made `@[simp]`.

-- @[simp]
theorem ofNat_le :
#print axioms ofNat_le
    (ofNat(m) : α) ≤ (ofNat(n) : α) ↔ (OfNat.ofNat m : ℕ) ≤ OfNat.ofNat n :=
  cast_le

-- @[simp]
theorem ofNat_lt :
#print axioms ofNat_lt
    (ofNat(m) : α) < (ofNat(n) : α) ↔ (OfNat.ofNat m : ℕ) < OfNat.ofNat n :=
  cast_lt

end OrderedSemiring

end Nat

instance [AddMonoidWithOne α] [CharZero α] : Nontrivial α where exists_pair_ne :=
  ⟨1, 0, (Nat.cast_one (R := α) ▸ Nat.cast_ne_zero.2 (by decide))⟩

section RingHomClass

variable {R S F : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S]

theorem NeZero.nat_of_injective {n : ℕ} [NeZero (n : R)] [RingHomClass F R S] {f : F}
#print axioms NeZero.nat_of_injective
    (hf : Function.Injective f) : NeZero (n : S) :=
  ⟨fun h ↦ NeZero.natCast_ne n R <| hf <| by simpa only [map_natCast, map_zero f]⟩

end RingHomClass

#print axioms mono_cast
#print axioms cast_nonneg'
#print axioms ofNat_nonneg'
#print axioms cast_add_one_pos
#print axioms cast_pos'
#print axioms strictMono_cast
#print axioms castOrderEmbedding
#print axioms cast_le
#print axioms cast_lt
#print axioms one_lt_cast
#print axioms one_le_cast
#print axioms one_le_cast_iff_ne_zero
#print axioms cast_lt_one
#print axioms cast_le_one
#print axioms ofNat_le_cast
#print axioms ofNat_lt_cast
#print axioms cast_le_ofNat
#print axioms cast_lt_ofNat
#print axioms one_lt_ofNat
#print axioms one_le_ofNat
#print axioms not_ofNat_le_one
#print axioms not_ofNat_lt_one
#print axioms ofNat_le
#print axioms ofNat_lt
#print axioms NeZero.nat_of_injective
