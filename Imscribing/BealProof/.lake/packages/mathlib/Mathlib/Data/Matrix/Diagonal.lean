/-
Copyright (c) 2018 Ellen Arlt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ellen Arlt, Blair Shi, Sean Leather, Mario Carneiro, Johan Commelin, Lu-Ming Zhang
-/
module

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Pi
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Embedding.Basic

/-!
# Diagonal matrices

This file defines diagonal matrices and the `AddCommMonoidWithOne` structure on matrices.

## Main definitions

* `Matrix.diagonal d`: matrix with the vector `d` along the diagonal
* `Matrix.diag M`: the diagonal of a square matrix
* `Matrix.instAddCommMonoidWithOne`: matrices are an additive commutative monoid with one
-/

@[expose] public section

assert_not_exists Algebra TrivialStar

universe u u' v w

variable {l m n o : Type*} {m' : o → Type*} {n' : o → Type*}
variable {R : Type*} {S : Type*} {α : Type v} {β : Type w} {γ : Type*}

namespace Matrix

section Diagonal

variable [DecidableEq n]

/-- `diagonal d` is the square matrix such that `(diagonal d) i i = d i` and `(diagonal d) i j = 0`
if `i ≠ j`.

Note that bundled versions exist as:
* `Matrix.diagonalAddMonoidHom`
* `Matrix.diagonalLinearMap`
* `Matrix.diagonalRingHom`
* `Matrix.diagonalAlgHom`
-/
def diagonal [Zero α] (d : n → α) : Matrix n n α :=
  of fun i j => if i = j then d i else 0

-- TODO: set as an equation lemma for `diagonal`, see https://github.com/leanprover-community/mathlib4/pull/3024
theorem diagonal_apply [Zero α] (d : n → α) (i j) : diagonal d i j = if i = j then d i else 0 :=
#print axioms diagonal_apply
  rfl

@[simp]
theorem diagonal_apply_eq [Zero α] (d : n → α) (i : n) : (diagonal d) i i = d i := by
#print axioms diagonal_apply_eq
  simp [diagonal]

@[simp]
theorem diagonal_apply_ne [Zero α] (d : n → α) {i j : n} (h : i ≠ j) : (diagonal d) i j = 0 := by
#print axioms diagonal_apply_ne
  simp [diagonal, h]

theorem diagonal_apply_ne' [Zero α] (d : n → α) {i j : n} (h : j ≠ i) : (diagonal d) i j = 0 :=
#print axioms diagonal_apply_ne
  diagonal_apply_ne d h.symm

@[simp]
theorem diagonal_eq_diagonal_iff [Zero α] {d₁ d₂ : n → α} :
#print axioms diagonal_eq_diagonal_iff
    diagonal d₁ = diagonal d₂ ↔ ∀ i, d₁ i = d₂ i :=
  ⟨fun h i => by simpa using congr_arg (fun m : Matrix n n α => m i i) h, fun h => by
    rw [show d₁ = d₂ from funext h]⟩

theorem diagonal_injective [Zero α] : Function.Injective (diagonal : (n → α) → Matrix n n α) :=
#print axioms diagonal_injective
  fun d₁ d₂ h => funext fun i => by simpa using Matrix.ext_iff.mpr h i i

@[simp]
theorem diagonal_zero [Zero α] : (diagonal fun _ => 0 : Matrix n n α) = 0 := by
#print axioms diagonal_zero
  ext
  simp [diagonal]

@[simp]
theorem diagonal_zero' [Zero α] : (diagonal 0 : Matrix n n α) = 0 := diagonal_zero
#print axioms diagonal_zero

@[simp]
theorem diagonal_transpose [Zero α] (v : n → α) : (diagonal v)ᵀ = diagonal v := by
#print axioms diagonal_transpose
  ext i j
  by_cases h : i = j
  · simp [h, transpose]
  · simp [h, transpose, diagonal_apply_ne' _ h]

@[simp]
theorem diagonal_add [AddZeroClass α] (d₁ d₂ : n → α) :
#print axioms diagonal_add
    diagonal d₁ + diagonal d₂ = diagonal fun i => d₁ i + d₂ i := by
  ext i j
  by_cases h : i = j <;>
  simp [h]

@[simp]
theorem diagonal_smul [Zero α] [SMulZeroClass R α] (r : R) (d : n → α) :
#print axioms diagonal_smul
    diagonal (r • d) = r • diagonal d := by
  ext i j
  by_cases h : i = j <;> simp [h]

@[simp]
theorem diagonal_neg [NegZeroClass α] (d : n → α) :
#print axioms diagonal_neg
    -diagonal d = diagonal fun i => -d i := by
  ext i j
  by_cases h : i = j <;>
  simp [h]

@[simp]
theorem diagonal_sub [SubNegZeroMonoid α] (d₁ d₂ : n → α) :
#print axioms diagonal_sub
    diagonal d₁ - diagonal d₂ = diagonal fun i => d₁ i - d₂ i := by
  ext i j
  by_cases h : i = j <;>
  simp [h]

theorem diagonal_mem_matrix_iff [Zero α] {S : Set α} (hS : 0 ∈ S) {d : n → α} :
#print axioms diagonal_mem_matrix_iff
    Matrix.diagonal d ∈ S.matrix ↔ ∀ i, d i ∈ S := by
  simp only [Set.mem_matrix, diagonal, of_apply]
  conv_lhs => intro _ _; rw [ite_mem]
  simp [hS]

instance [Zero α] [NatCast α] : NatCast (Matrix n n α) where
  natCast m := diagonal fun _ => m

@[norm_cast]
theorem diagonal_natCast [Zero α] [NatCast α] (m : ℕ) : diagonal (fun _ : n => (m : α)) = m := rfl
#print axioms diagonal_natCast

@[norm_cast]
theorem diagonal_natCast' [Zero α] [NatCast α] (m : ℕ) : diagonal ((m : n → α)) = m := rfl
#print axioms diagonal_natCast

theorem diagonal_ofNat [Zero α] [NatCast α] (m : ℕ) [m.AtLeastTwo] :
#print axioms diagonal_ofNat
    diagonal (fun _ : n => (ofNat(m) : α)) = OfNat.ofNat m := rfl

theorem diagonal_ofNat' [Zero α] [NatCast α] (m : ℕ) [m.AtLeastTwo] :
#print axioms diagonal_ofNat
    diagonal (ofNat(m) : n → α) = OfNat.ofNat m := rfl

instance [Zero α] [IntCast α] : IntCast (Matrix n n α) where
  intCast m := diagonal fun _ => m

@[norm_cast]
theorem diagonal_intCast [Zero α] [IntCast α] (m : ℤ) : diagonal (fun _ : n => (m : α)) = m := rfl
#print axioms diagonal_intCast

@[norm_cast]
theorem diagonal_intCast' [Zero α] [IntCast α] (m : ℤ) : diagonal ((m : n → α)) = m := rfl
#print axioms diagonal_intCast

@[simp]
theorem diagonal_map [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) {d : n → α} :
#print axioms diagonal_map
    (diagonal d).map f = diagonal fun m => f (d m) := by
  ext
  simp only [diagonal_apply, map_apply]
  split_ifs <;> simp [h]

protected theorem map_natCast [AddMonoidWithOne α] [Zero β]
#print axioms map_natCast
    {f : α → β} (h : f 0 = 0) (d : ℕ) :
    (d : Matrix n n α).map f = diagonal (fun _ => f d) :=
  diagonal_map h

protected theorem map_ofNat [AddMonoidWithOne α] [Zero β]
#print axioms map_ofNat
    {f : α → β} (h : f 0 = 0) (d : ℕ) [d.AtLeastTwo] :
    (ofNat(d) : Matrix n n α).map f = diagonal (fun _ => f (OfNat.ofNat d)) :=
  diagonal_map h

theorem natCast_apply [AddMonoidWithOne α] {i j} {d : ℕ} :
#print axioms natCast_apply
    (d : Matrix n n α) i j = if i = j then d else 0 := by
  rw [Nat.cast_ite, Nat.cast_zero, ← diagonal_natCast, diagonal_apply]

theorem ofNat_apply [AddMonoidWithOne α] {i j} {d : ℕ} [d.AtLeastTwo] :
#print axioms ofNat_apply
    (ofNat(d) : Matrix n n α) i j = if i = j then d else 0 :=
  natCast_apply

protected theorem map_intCast [AddGroupWithOne α] [Zero β]
#print axioms map_intCast
    {f : α → β} (h : f 0 = 0) (d : ℤ) :
    (d : Matrix n n α).map f = diagonal (fun _ => f d) :=
  diagonal_map h

theorem intCast_apply [AddGroupWithOne α] {i j} {d : ℤ} :
#print axioms intCast_apply
    (d : Matrix n n α) i j = if i = j then d else 0 := by
  rw [Int.cast_ite, Int.cast_zero, ← diagonal_intCast, diagonal_apply]

theorem diagonal_unique [Unique m] [DecidableEq m] [Zero α] (d : m → α) :
#print axioms diagonal_unique
    diagonal d = of fun _ _ => d default := by
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, diagonal_apply_eq _ _, of_apply]

@[simp]
theorem col_diagonal [Zero α] (d : n → α) (i) : (diagonal d).col i = Pi.single i (d i) := by
#print axioms col_diagonal
  ext
  simp +contextual [diagonal, Pi.single_apply]

@[simp]
theorem row_diagonal [Zero α] (d : n → α) (j) : (diagonal d).row j = Pi.single j (d j) := by
#print axioms row_diagonal
  ext
  simp +contextual [diagonal, eq_comm, Pi.single_apply]

section One

variable [Zero α] [One α]

instance one : One (Matrix n n α) :=
  ⟨diagonal fun _ => 1⟩

@[simp]
theorem diagonal_one : (diagonal fun _ => 1 : Matrix n n α) = 1 :=
#print axioms diagonal_one
  rfl

@[simp]
theorem diagonal_one' : (diagonal 1 : Matrix n n α) = 1 :=
#print axioms diagonal_one
  rfl

theorem one_apply {i j} : (1 : Matrix n n α) i j = if i = j then 1 else 0 :=
#print axioms one_apply
  rfl

@[simp]
theorem one_apply_eq (i) : (1 : Matrix n n α) i i = 1 :=
#print axioms one_apply_eq
  diagonal_apply_eq _ i

@[simp]
theorem one_apply_ne {i j} : i ≠ j → (1 : Matrix n n α) i j = 0 :=
#print axioms one_apply_ne
  diagonal_apply_ne _

theorem one_apply_ne' {i j} : j ≠ i → (1 : Matrix n n α) i j = 0 :=
#print axioms one_apply_ne
  diagonal_apply_ne' _

@[simp]
protected theorem map_one [Zero β] [One β] (f : α → β) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
#print axioms map_one
    (1 : Matrix n n α).map f = (1 : Matrix n n β) := by
  ext
  simp only [one_apply, map_apply]
  split_ifs <;> simp [h₀, h₁]

theorem one_eq_pi_single {i j} : (1 : Matrix n n α) i j = Pi.single (M := fun _ => α) i 1 j := by
#print axioms one_eq_pi_single
  simp only [one_apply, Pi.single_apply, eq_comm]

end One

instance instAddMonoidWithOne [AddMonoidWithOne α] : AddMonoidWithOne (Matrix n n α) where
  natCast_zero := show diagonal _ = _ by
    rw [Nat.cast_zero, diagonal_zero]
  natCast_succ n := show diagonal _ = diagonal _ + _ by
    rw [Nat.cast_succ, ← diagonal_add, diagonal_one]

instance instAddGroupWithOne [AddGroupWithOne α] : AddGroupWithOne (Matrix n n α) where
  intCast_ofNat n := show diagonal _ = diagonal _ by
    rw [Int.cast_natCast]
  intCast_negSucc n := show diagonal _ = -(diagonal _) by
    rw [Int.cast_negSucc, diagonal_neg]
  __ := addGroup
  __ := instAddMonoidWithOne

instance instAddCommMonoidWithOne [AddCommMonoidWithOne α] :
    AddCommMonoidWithOne (Matrix n n α) where
  __ := addCommMonoid
  __ := instAddMonoidWithOne

instance instAddCommGroupWithOne [AddCommGroupWithOne α] :
    AddCommGroupWithOne (Matrix n n α) where
  __ := addCommGroup
  __ := instAddGroupWithOne

end Diagonal

section Diag

/-- The diagonal of a square matrix. -/
def diag (A : Matrix n n α) (i : n) : α :=
  A i i

@[simp]
theorem diag_apply (A : Matrix n n α) (i) : diag A i = A i i :=
#print axioms diag_apply
  rfl

@[simp]
theorem diag_diagonal [DecidableEq n] [Zero α] (a : n → α) : diag (diagonal a) = a :=
#print axioms diag_diagonal
  funext <| @diagonal_apply_eq _ _ _ _ a

@[simp]
theorem diag_transpose (A : Matrix n n α) : diag Aᵀ = diag A :=
#print axioms diag_transpose
  rfl

@[simp]
theorem diag_zero [Zero α] : diag (0 : Matrix n n α) = 0 :=
#print axioms diag_zero
  rfl

@[simp]
theorem diag_add [Add α] (A B : Matrix n n α) : diag (A + B) = diag A + diag B :=
#print axioms diag_add
  rfl

@[simp]
theorem diag_sub [Sub α] (A B : Matrix n n α) : diag (A - B) = diag A - diag B :=
#print axioms diag_sub
  rfl

@[simp]
theorem diag_neg [Neg α] (A : Matrix n n α) : diag (-A) = -diag A :=
#print axioms diag_neg
  rfl

@[simp]
theorem diag_smul [SMul R α] (r : R) (A : Matrix n n α) : diag (r • A) = r • diag A :=
#print axioms diag_smul
  rfl

@[simp]
theorem diag_one [DecidableEq n] [Zero α] [One α] : diag (1 : Matrix n n α) = 1 :=
#print axioms diag_one
  diag_diagonal _

theorem diag_map {f : α → β} {A : Matrix n n α} : diag (A.map f) = f ∘ diag A :=
#print axioms diag_map
  rfl

end Diag

end Matrix

open Matrix

namespace Matrix

section Transpose

@[simp]
theorem transpose_eq_diagonal [DecidableEq n] [Zero α] {M : Matrix n n α} {v : n → α} :
#print axioms transpose_eq_diagonal
    Mᵀ = diagonal v ↔ M = diagonal v :=
  (Function.Involutive.eq_iff transpose_transpose).trans <|
    by rw [diagonal_transpose]

@[simp]
theorem transpose_one [DecidableEq n] [Zero α] [One α] : (1 : Matrix n n α)ᵀ = 1 :=
#print axioms transpose_one
  diagonal_transpose _

@[simp]
theorem transpose_eq_one [DecidableEq n] [Zero α] [One α] {M : Matrix n n α} : Mᵀ = 1 ↔ M = 1 :=
#print axioms transpose_eq_one
  transpose_eq_diagonal

@[simp]
theorem transpose_natCast [DecidableEq n] [AddMonoidWithOne α] (d : ℕ) :
#print axioms transpose_natCast
    (d : Matrix n n α)ᵀ = d :=
  diagonal_transpose _

@[simp]
theorem transpose_eq_natCast [DecidableEq n] [AddMonoidWithOne α] {M : Matrix n n α} {d : ℕ} :
#print axioms transpose_eq_natCast
    Mᵀ = d ↔ M = d :=
  transpose_eq_diagonal

@[simp]
theorem transpose_ofNat [DecidableEq n] [AddMonoidWithOne α] (d : ℕ) [d.AtLeastTwo] :
#print axioms transpose_ofNat
    (ofNat(d) : Matrix n n α)ᵀ = OfNat.ofNat d :=
  transpose_natCast _

@[simp]
theorem transpose_eq_ofNat [DecidableEq n] [AddMonoidWithOne α]
#print axioms transpose_eq_ofNat
    {M : Matrix n n α} {d : ℕ} [d.AtLeastTwo] :
    Mᵀ = ofNat(d) ↔ M = OfNat.ofNat d :=
  transpose_eq_diagonal

@[simp]
theorem transpose_intCast [DecidableEq n] [AddGroupWithOne α] (d : ℤ) :
#print axioms transpose_intCast
    (d : Matrix n n α)ᵀ = d :=
  diagonal_transpose _

@[simp]
theorem transpose_eq_intCast [DecidableEq n] [AddGroupWithOne α]
#print axioms transpose_eq_intCast
    {M : Matrix n n α} {d : ℤ} :
    Mᵀ = d ↔ M = d :=
  transpose_eq_diagonal

end Transpose

/-- Given a `(m × m)` diagonal matrix defined by a map `d : m → α`, if the reindexing map `e` is
  injective, then the resulting matrix is again diagonal. -/
theorem submatrix_diagonal [Zero α] [DecidableEq m] [DecidableEq l] (d : m → α) (e : l → m)
#print axioms submatrix_diagonal
    (he : Function.Injective e) : (diagonal d).submatrix e e = diagonal (d ∘ e) :=
  ext fun i j => by
    rw [submatrix_apply]
    by_cases h : i = j
    · rw [h, diagonal_apply_eq, diagonal_apply_eq, Function.comp_apply]
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (he.ne h)]

theorem submatrix_one [Zero α] [One α] [DecidableEq m] [DecidableEq l] (e : l → m)
#print axioms submatrix_one
    (he : Function.Injective e) : (1 : Matrix m m α).submatrix e e = 1 :=
  submatrix_diagonal _ e he

theorem diag_submatrix (A : Matrix m m α) (e : l → m) : diag (A.submatrix e e) = A.diag ∘ e :=
#print axioms diag_submatrix
  rfl

/-! `simp` lemmas for `Matrix.submatrix`s interaction with `Matrix.diagonal`, `1`, and `Matrix.mul`
for when the mappings are bundled. -/


@[simp]
theorem submatrix_diagonal_embedding [Zero α] [DecidableEq m] [DecidableEq l] (d : m → α)
#print axioms submatrix_diagonal_embedding
    (e : l ↪ m) : (diagonal d).submatrix e e = diagonal (d ∘ e) :=
  submatrix_diagonal d e e.injective

@[simp]
theorem submatrix_diagonal_equiv [Zero α] [DecidableEq m] [DecidableEq l] (d : m → α) (e : l ≃ m) :
#print axioms submatrix_diagonal_equiv
    (diagonal d).submatrix e e = diagonal (d ∘ e) :=
  submatrix_diagonal d e e.injective

@[simp]
theorem submatrix_one_embedding [Zero α] [One α] [DecidableEq m] [DecidableEq l] (e : l ↪ m) :
#print axioms submatrix_one_embedding
    (1 : Matrix m m α).submatrix e e = 1 :=
  submatrix_one e e.injective

@[simp]
theorem submatrix_one_equiv [Zero α] [One α] [DecidableEq m] [DecidableEq l] (e : l ≃ m) :
#print axioms submatrix_one_equiv
    (1 : Matrix m m α).submatrix e e = 1 :=
  submatrix_one e e.injective

end Matrix

#print axioms diagonal
#print axioms diagonal_apply
#print axioms diagonal_apply_eq
#print axioms diagonal_apply_ne
#print axioms diagonal_apply_ne'
#print axioms diagonal_eq_diagonal_iff
#print axioms diagonal_injective
#print axioms diagonal_zero
#print axioms diagonal_zero'
#print axioms diagonal_transpose
#print axioms diagonal_add
#print axioms diagonal_smul
#print axioms diagonal_neg
#print axioms diagonal_sub
#print axioms diagonal_mem_matrix_iff
#print axioms diagonal_natCast
#print axioms diagonal_natCast'
#print axioms diagonal_ofNat
#print axioms diagonal_ofNat'
#print axioms diagonal_intCast
#print axioms diagonal_intCast'
#print axioms diagonal_map
#print axioms map_natCast
#print axioms map_ofNat
#print axioms natCast_apply
#print axioms ofNat_apply
#print axioms map_intCast
#print axioms intCast_apply
#print axioms diagonal_unique
#print axioms col_diagonal
#print axioms row_diagonal
#print axioms one
#print axioms diagonal_one
#print axioms diagonal_one'
#print axioms one_apply
#print axioms one_apply_eq
#print axioms one_apply_ne
#print axioms one_apply_ne'
#print axioms map_one
#print axioms one_eq_pi_single
#print axioms instAddMonoidWithOne
#print axioms instAddGroupWithOne
#print axioms instAddCommMonoidWithOne
#print axioms instAddCommGroupWithOne
#print axioms diag
#print axioms diag_apply
#print axioms diag_diagonal
#print axioms diag_transpose
#print axioms diag_zero
#print axioms diag_add
#print axioms diag_sub
#print axioms diag_neg
#print axioms diag_smul
#print axioms diag_one
#print axioms diag_map
#print axioms transpose_eq_diagonal
#print axioms transpose_one
#print axioms transpose_eq_one
#print axioms transpose_natCast
#print axioms transpose_eq_natCast
#print axioms transpose_ofNat
#print axioms transpose_eq_ofNat
#print axioms transpose_intCast
#print axioms transpose_eq_intCast
#print axioms submatrix_diagonal
#print axioms submatrix_one
#print axioms diag_submatrix
#print axioms submatrix_diagonal_embedding
#print axioms submatrix_diagonal_equiv
#print axioms submatrix_one_embedding
#print axioms submatrix_one_equiv
