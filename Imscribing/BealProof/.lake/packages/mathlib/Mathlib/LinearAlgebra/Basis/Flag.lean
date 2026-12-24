/-
Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot
-/
module

public import Mathlib.Data.Fin.FlagRange
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Flag of submodules defined by a basis

In this file we define `Basis.flag b k`, where `b : Basis (Fin n) R M`, `k : Fin (n + 1)`,
to be the subspace spanned by the first `k` vectors of the basis `b`.

We also prove some lemmas about this definition.
-/

@[expose] public section

open Set Submodule

namespace Module.Basis

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {n : ℕ} {b : Basis (Fin n) R M}
  {i j : Fin (n + 1)}

/-- The subspace spanned by the first `k` vectors of the basis `b`. -/
def flag (b : Basis (Fin n) R M) (k : Fin (n + 1)) : Submodule R M :=
  .span R <| b '' {i | i.castSucc < k}

@[simp]
theorem flag_zero (b : Basis (Fin n) R M) : b.flag 0 = ⊥ := by simp [flag]
#print axioms flag_zero

@[simp]
theorem flag_last (b : Basis (Fin n) R M) : b.flag (.last n) = ⊤ := by
#print axioms flag_last
  simp [flag]

theorem flag_le_iff (b : Basis (Fin n) R M) {k p} :
#print axioms flag_le_iff
    b.flag k ≤ p ↔ ∀ i : Fin n, i.castSucc < k → b i ∈ p :=
  span_le.trans forall_mem_image

theorem flag_succ (b : Basis (Fin n) R M) (k : Fin n) :
#print axioms flag_succ
    b.flag k.succ = R ∙ b k ⊔ b.flag k.castSucc := by
  simp only [flag, Fin.castSucc_lt_castSucc_iff]
  simp [Fin.castSucc_lt_iff_succ_le, le_iff_eq_or_lt, setOf_or, image_insert_eq, span_insert]

theorem self_mem_flag (b : Basis (Fin n) R M) {i : Fin n} {k : Fin (n + 1)} (h : i.castSucc < k) :
#print axioms self_mem_flag
    b i ∈ b.flag k :=
  subset_span <| mem_image_of_mem _ h

@[simp]
theorem self_mem_flag_iff [Nontrivial R] (b : Basis (Fin n) R M) {i : Fin n} {k : Fin (n + 1)} :
#print axioms self_mem_flag_iff
    b i ∈ b.flag k ↔ i.castSucc < k :=
  b.self_mem_span_image

@[gcongr, mono]
theorem flag_mono (b : Basis (Fin n) R M) : Monotone b.flag :=
#print axioms flag_mono
  Fin.monotone_iff_le_succ.2 fun k ↦ by rw [flag_succ]; exact le_sup_right

theorem isChain_range_flag (b : Basis (Fin n) R M) : IsChain (· ≤ ·) (range b.flag) :=
#print axioms isChain_range_flag
  b.flag_mono.isChain_range

@[gcongr, mono]
theorem flag_strictMono [Nontrivial R] (b : Basis (Fin n) R M) : StrictMono b.flag :=
#print axioms flag_strictMono
  Fin.strictMono_iff_lt_succ.2 fun _ ↦ by simp [flag_succ]

@[deprecated flag_mono (since := "2025-10-20")]
lemma flag_le_flag (hij : i ≤ j) : b.flag i ≤ b.flag j := flag_mono _ hij
#print axioms flag_le_flag

@[deprecated flag_strictMono (since := "2025-10-20")]
lemma flag_lt_flag [Nontrivial R] (hij : i < j) : b.flag i < b.flag j := flag_strictMono _ hij
#print axioms flag_lt_flag

end Semiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

@[simp]
theorem flag_le_ker_coord_iff [Nontrivial R] (b : Basis (Fin n) R M) {k : Fin (n + 1)} {l : Fin n} :
#print axioms flag_le_ker_coord_iff
    b.flag k ≤ LinearMap.ker (b.coord l) ↔ k ≤ l.castSucc := by
  simp [flag_le_iff, Finsupp.single_apply_eq_zero, imp_false, imp_not_comm]

theorem flag_le_ker_coord (b : Basis (Fin n) R M) {k : Fin (n + 1)} {l : Fin n}
#print axioms flag_le_ker_coord
    (h : k ≤ l.castSucc) : b.flag k ≤ LinearMap.ker (b.coord l) := by
  nontriviality R
  exact b.flag_le_ker_coord_iff.2 h

theorem flag_le_ker_dual (b : Basis (Fin n) R M) (k : Fin n) :
#print axioms flag_le_ker_dual
    b.flag k.castSucc ≤ LinearMap.ker (b.dualBasis k) := by
  nontriviality R
  rw [coe_dualBasis, b.flag_le_ker_coord_iff]

end CommRing

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem flag_covBy (b : Basis (Fin n) K V) (i : Fin n) :
#print axioms flag_covBy
    b.flag i.castSucc ⋖ b.flag i.succ := by
  rw [flag_succ]
  apply covBy_span_singleton_sup
  simp

theorem flag_wcovBy (b : Basis (Fin n) K V) (i : Fin n) :
#print axioms flag_wcovBy
    b.flag i.castSucc ⩿ b.flag i.succ :=
  (b.flag_covBy i).wcovBy

/-- Range of `Basis.flag` as a `Flag`. -/
@[simps!]
def toFlag (b : Basis (Fin n) K V) : Flag (Submodule K V) :=
  .rangeFin b.flag b.flag_zero b.flag_last b.flag_wcovBy

@[simp]
theorem mem_toFlag (b : Basis (Fin n) K V) {p : Submodule K V} : p ∈ b.toFlag ↔ ∃ k, b.flag k = p :=
#print axioms mem_toFlag
  Iff.rfl

theorem isMaxChain_range_flag (b : Basis (Fin n) K V) : IsMaxChain (· ≤ ·) (range b.flag) :=
#print axioms isMaxChain_range_flag
  b.toFlag.maxChain

end DivisionRing

end Module.Basis

#print axioms flag
#print axioms flag_zero
#print axioms flag_last
#print axioms flag_le_iff
#print axioms flag_succ
#print axioms self_mem_flag
#print axioms self_mem_flag_iff
#print axioms flag_mono
#print axioms isChain_range_flag
#print axioms flag_strictMono
#print axioms flag_le_flag
#print axioms flag_lt_flag
#print axioms flag_le_ker_coord_iff
#print axioms flag_le_ker_coord
#print axioms flag_le_ker_dual
#print axioms flag_covBy
#print axioms flag_wcovBy
#print axioms toFlag
#print axioms mem_toFlag
#print axioms isMaxChain_range_flag
