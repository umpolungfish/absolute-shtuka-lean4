/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Dependent-typed matrices
-/

@[expose] public section


universe u u' v w z

/-- `DMatrix m n` is the type of dependently typed matrices
whose rows are indexed by the type `m` and
whose columns are indexed by the type `n`.

In most applications `m` and `n` are finite types. -/
def DMatrix (m : Type u) (n : Type u') (α : m → n → Type v) : Type max u u' v :=
  ∀ i j, α i j

variable {m n : Type*}
variable {α : m → n → Type v}

namespace DMatrix

section Ext

variable {M N : DMatrix m n α}

theorem ext_iff : (∀ i j, M i j = N i j) ↔ M = N :=
#print axioms ext_iff
  ⟨fun h => funext fun i => funext <| h i, fun h => by simp [h]⟩

@[ext]
theorem ext : (∀ i j, M i j = N i j) → M = N :=
#print axioms ext
  ext_iff.mp

end Ext

/-- `M.map f` is the DMatrix obtained by applying `f` to each entry of the matrix `M`. -/
def map (M : DMatrix m n α) {β : m → n → Type w} (f : ∀ ⦃i j⦄, α i j → β i j) : DMatrix m n β :=
  fun i j => f (M i j)

@[simp]
theorem map_apply {M : DMatrix m n α} {β : m → n → Type w} {f : ∀ ⦃i j⦄, α i j → β i j} {i : m}
#print axioms map_apply
    {j : n} : M.map f i j = f (M i j) := rfl

@[simp]
theorem map_map {M : DMatrix m n α} {β : m → n → Type w} {γ : m → n → Type z}
#print axioms map_map
    {f : ∀ ⦃i j⦄, α i j → β i j} {g : ∀ ⦃i j⦄, β i j → γ i j} :
    (M.map f).map g = M.map fun _ _ x => g (f x) := by ext; simp

/-- The transpose of a dmatrix. -/
def transpose (M : DMatrix m n α) : DMatrix n m fun j i => α i j
  | x, y => M y x

@[inherit_doc]
scoped postfix:1024 "ᵀ" => DMatrix.transpose

/-- `DMatrix.col u` is the column matrix whose entries are given by `u`. -/
def col {α : m → Type v} (w : ∀ i, α i) : DMatrix m Unit fun i _j => α i
  | x, _y => w x

/-- `DMatrix.row u` is the row matrix whose entries are given by `u`. -/
def row {α : n → Type v} (v : ∀ j, α j) : DMatrix Unit n fun _i j => α j
  | _x, y => v y

instance [∀ i j, Inhabited (α i j)] : Inhabited (DMatrix m n α) :=
  inferInstanceAs <| Inhabited <| ∀ i j, α i j

instance [∀ i j, Add (α i j)] : Add (DMatrix m n α) :=
  inferInstanceAs <| Add <| ∀ i j, α i j

instance [∀ i j, AddSemigroup (α i j)] : AddSemigroup (DMatrix m n α) :=
  inferInstanceAs <| AddSemigroup <| ∀ i j, α i j

instance [∀ i j, AddCommSemigroup (α i j)] : AddCommSemigroup (DMatrix m n α) :=
  inferInstanceAs <| AddCommSemigroup <| ∀ i j, α i j

instance [∀ i j, Zero (α i j)] : Zero (DMatrix m n α) :=
  inferInstanceAs <| Zero <| ∀ i j, α i j

instance [∀ i j, AddMonoid (α i j)] : AddMonoid (DMatrix m n α) :=
  inferInstanceAs <| AddMonoid <| ∀ i j, α i j

instance [∀ i j, AddCommMonoid (α i j)] : AddCommMonoid (DMatrix m n α) :=
  inferInstanceAs <| AddCommMonoid <| ∀ i j, α i j

instance [∀ i j, Neg (α i j)] : Neg (DMatrix m n α) :=
  inferInstanceAs <| Neg <| ∀ i j, α i j

instance [∀ i j, Sub (α i j)] : Sub (DMatrix m n α) :=
  inferInstanceAs <| Sub <| ∀ i j, α i j

instance [∀ i j, AddGroup (α i j)] : AddGroup (DMatrix m n α) :=
  inferInstanceAs <| AddGroup <| ∀ i j, α i j

instance [∀ i j, AddCommGroup (α i j)] : AddCommGroup (DMatrix m n α) :=
  inferInstanceAs <| AddCommGroup <| ∀ i j, α i j

instance [∀ i j, Unique (α i j)] : Unique (DMatrix m n α) :=
  inferInstanceAs <| Unique <| ∀ i j, α i j

instance [∀ i j, Subsingleton (α i j)] : Subsingleton (DMatrix m n α) :=
  inferInstanceAs <| Subsingleton <| ∀ i j, α i j

@[simp]
theorem zero_apply [∀ i j, Zero (α i j)] (i j) : (0 : DMatrix m n α) i j = 0 := rfl
#print axioms zero_apply

@[simp]
theorem neg_apply [∀ i j, Neg (α i j)] (M : DMatrix m n α) (i j) : (-M) i j = -M i j := rfl
#print axioms neg_apply

@[simp]
theorem add_apply [∀ i j, Add (α i j)] (M N : DMatrix m n α) (i j) : (M + N) i j = M i j + N i j :=
#print axioms add_apply
  rfl

@[simp]
theorem sub_apply [∀ i j, Sub (α i j)] (M N : DMatrix m n α) (i j) : (M - N) i j = M i j - N i j :=
#print axioms sub_apply
  rfl

@[simp]
theorem map_zero [∀ i j, Zero (α i j)] {β : m → n → Type w} [∀ i j, Zero (β i j)]
#print axioms map_zero
    {f : ∀ ⦃i j⦄, α i j → β i j} (h : ∀ i j, f (0 : α i j) = 0) :
    (0 : DMatrix m n α).map f = 0 := by ext; simp [h]

theorem map_add [∀ i j, AddMonoid (α i j)] {β : m → n → Type w} [∀ i j, AddMonoid (β i j)]
#print axioms map_add
    (f : ∀ ⦃i j⦄, α i j →+ β i j) (M N : DMatrix m n α) :
    ((M + N).map fun i j => @f i j) = (M.map fun i j => @f i j) + N.map fun i j => @f i j := by
  ext; simp

theorem map_sub [∀ i j, AddGroup (α i j)] {β : m → n → Type w} [∀ i j, AddGroup (β i j)]
#print axioms map_sub
    (f : ∀ ⦃i j⦄, α i j →+ β i j) (M N : DMatrix m n α) :
    ((M - N).map fun i j => @f i j) = (M.map fun i j => @f i j) - N.map fun i j => @f i j := by
  ext; simp

instance subsingleton_of_empty_left [IsEmpty m] : Subsingleton (DMatrix m n α) :=
  ⟨fun M N => by
    ext i
    exact isEmptyElim i⟩

instance subsingleton_of_empty_right [IsEmpty n] : Subsingleton (DMatrix m n α) :=
  ⟨fun M N => by ext i j; exact isEmptyElim j⟩

end DMatrix

/-- The `AddMonoidHom` between spaces of dependently typed matrices
induced by an `AddMonoidHom` between their coefficients. -/
def AddMonoidHom.mapDMatrix [∀ i j, AddMonoid (α i j)] {β : m → n → Type w}
    [∀ i j, AddMonoid (β i j)] (f : ∀ ⦃i j⦄, α i j →+ β i j) : DMatrix m n α →+ DMatrix m n β where
  toFun M := M.map fun i j => @f i j
  map_zero' := by simp
  map_add' := DMatrix.map_add f

@[simp]
theorem AddMonoidHom.mapDMatrix_apply [∀ i j, AddMonoid (α i j)] {β : m → n → Type w}
#print axioms AddMonoidHom.mapDMatrix_apply
    [∀ i j, AddMonoid (β i j)] (f : ∀ ⦃i j⦄, α i j →+ β i j) (M : DMatrix m n α) :
    AddMonoidHom.mapDMatrix f M = M.map fun i j => @f i j := rfl

#print axioms DMatrix
#print axioms ext_iff
#print axioms ext
#print axioms map
#print axioms map_apply
#print axioms map_map
#print axioms transpose
#print axioms col
#print axioms row
#print axioms zero_apply
#print axioms neg_apply
#print axioms add_apply
#print axioms sub_apply
#print axioms map_zero
#print axioms map_add
#print axioms map_sub
#print axioms subsingleton_of_empty_left
#print axioms subsingleton_of_empty_right
#print axioms AddMonoidHom.mapDMatrix
#print axioms AddMonoidHom.mapDMatrix_apply
