/-
BSD_W11a1_SymSplit.lean

The integer splitting of the Manin-symbol module for `Gamma_0(11)`: the
relation submodule `ManinRel` is a direct summand of `Sym` with complement
spanned by the three dual-basis elements `db0`, `db1`, `db2`, paired against
the functionals `(lamW2, lamW1, lamCusp)`.  Concretely:

* the functionals are primitive: the Smith form of the 3x12 evaluation
  matrix is the identity, and `db0`, `db1`, `db2` realize the integer dual
  basis (`lamW2 db0 = 1`, `lamW1 db1 = 1`, `lamCusp db2 = 1`, cross terms
  zero);
* the quotient `Sym / ManinRel` is free of rank 3: the Smith form of the
  12x24 relation matrix has nine 1s and three 0s, no torsion;
* every element `v` splits as `v = r + (lamW2 v • db0 + lamW1 v • db1 +
  lamCusp v • db2)` with `r ∈ ManinRel`, and the dual coefficients of any
  relation are forced to vanish, so the classes of `db0`, `db1`, `db2` are
  a basis of the quotient.

Every decomposition is witnessed by explicit integer combinations of the 24
relation generators, discharged by `decide` over the 12 coset points.

Provenance: constituent decomposition of the imscription
`manin-symbol_boundary_complex` (homological_algebra register), atoms
`ZWIND` (winding functionals) and `PM_Z2` (parity pairing), at the further
decomposition level "integer dual basis and Hermite normal form witnesses".
-/
import Imscribing.Millennium.BSD_W11a1_ManinSymbols

namespace Imscribing.Millennium.TrilatticeBSD

/-! ## The dual basis -/

/-- First winding dual basis element: `lamW2 db0 = 1`, the other two
functionals vanish on it. -/
def db0 : Sym := fun y => if y = P11.aff 2 then (-3 : ℤ) else -4

/-- Second winding dual basis element: `lamW1 db1 = 1`. -/
def db1 : Sym := fun y => if y = P11.aff 2 then (-3 : ℤ) else if y = P11.aff 3 then (-5 : ℤ) else -4

/-- Cusp dual basis element: `lamCusp db2 = 1`. -/
def db2 : Sym := fun y => if y = P11.aff 0 then (-5 : ℤ) else -4

/-- The dual submodule spanned by the three basis elements. -/
def DSpan : Submodule ℤ Sym := Submodule.span ℤ {db0, db1, db2}

theorem lamW2_db0 : lamW2 db0 = 1 := by decide
theorem lamW1_db0 : lamW1 db0 = 0 := by decide
theorem lamCusp_db0 : lamCusp db0 = 0 := by decide
theorem lamW2_db1 : lamW2 db1 = 0 := by decide
theorem lamW1_db1 : lamW1 db1 = 1 := by decide
theorem lamCusp_db1 : lamCusp db1 = 0 := by decide
theorem lamW2_db2 : lamW2 db2 = 0 := by decide
theorem lamW1_db2 : lamW1 db2 = 0 := by decide
theorem lamCusp_db2 : lamCusp db2 = 1 := by decide

theorem mem_DSpan (a b c : ℤ) : a • db0 + b • db1 + c • db2 ∈ DSpan := by
  have h0 : db0 ∈ DSpan := Submodule.subset_span (Set.mem_insert db0 {db1, db2})
  have h1 : db1 ∈ DSpan := by
    refine Submodule.subset_span ?_
    exact Set.mem_insert_of_mem db0 (Set.mem_insert db1 {db2})
  have h2 : db2 ∈ DSpan := by
    refine Submodule.subset_span ?_
    exact Set.mem_insert_of_mem db0 (Set.mem_insert_of_mem db1 (Set.mem_singleton db2))
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ a h0) (Submodule.smul_mem _ b h1))
    (Submodule.smul_mem _ c h2)

/-! ## The standard basis -/

/-- The standard basis element at `x`: the symbol `[x]` itself. -/
def sstd (x : P11) : Sym := fun y => if y = x then 1 else 0

/-! ## Functional values on the standard basis -/
theorem lamW2_sstd0 : lamW2 (sstd (P11.aff 0)) = 0 := by decide
theorem lamW1_sstd0 : lamW1 (sstd (P11.aff 0)) = 0 := by decide
theorem lamCusp_sstd0 : lamCusp (sstd (P11.aff 0)) = -1 := by decide
theorem lamW2_sstd1 : lamW2 (sstd (P11.aff 1)) = 0 := by decide
theorem lamW1_sstd1 : lamW1 (sstd (P11.aff 1)) = 0 := by decide
theorem lamCusp_sstd1 : lamCusp (sstd (P11.aff 1)) = 0 := by decide
theorem lamW2_sstd2 : lamW2 (sstd (P11.aff 2)) = 1 := by decide
theorem lamW1_sstd2 : lamW1 (sstd (P11.aff 2)) = 0 := by decide
theorem lamCusp_sstd2 : lamCusp (sstd (P11.aff 2)) = 0 := by decide
theorem lamW2_sstd3 : lamW2 (sstd (P11.aff 3)) = 1 := by decide
theorem lamW1_sstd3 : lamW1 (sstd (P11.aff 3)) = -1 := by decide
theorem lamCusp_sstd3 : lamCusp (sstd (P11.aff 3)) = 0 := by decide
theorem lamW2_sstd4 : lamW2 (sstd (P11.aff 4)) = 0 := by decide
theorem lamW1_sstd4 : lamW1 (sstd (P11.aff 4)) = -1 := by decide
theorem lamCusp_sstd4 : lamCusp (sstd (P11.aff 4)) = 0 := by decide
theorem lamW2_sstd5 : lamW2 (sstd (P11.aff 5)) = -1 := by decide
theorem lamW1_sstd5 : lamW1 (sstd (P11.aff 5)) = 0 := by decide
theorem lamCusp_sstd5 : lamCusp (sstd (P11.aff 5)) = 0 := by decide
theorem lamW2_sstd6 : lamW2 (sstd (P11.aff 6)) = -1 := by decide
theorem lamW1_sstd6 : lamW1 (sstd (P11.aff 6)) = 0 := by decide
theorem lamCusp_sstd6 : lamCusp (sstd (P11.aff 6)) = 0 := by decide
theorem lamW2_sstd7 : lamW2 (sstd (P11.aff 7)) = -1 := by decide
theorem lamW1_sstd7 : lamW1 (sstd (P11.aff 7)) = 1 := by decide
theorem lamCusp_sstd7 : lamCusp (sstd (P11.aff 7)) = 0 := by decide
theorem lamW2_sstd8 : lamW2 (sstd (P11.aff 8)) = 0 := by decide
theorem lamW1_sstd8 : lamW1 (sstd (P11.aff 8)) = 1 := by decide
theorem lamCusp_sstd8 : lamCusp (sstd (P11.aff 8)) = 0 := by decide
theorem lamW2_sstd9 : lamW2 (sstd (P11.aff 9)) = 1 := by decide
theorem lamW1_sstd9 : lamW1 (sstd (P11.aff 9)) = 0 := by decide
theorem lamCusp_sstd9 : lamCusp (sstd (P11.aff 9)) = 0 := by decide
theorem lamW2_sstd10 : lamW2 (sstd (P11.aff 10)) = 0 := by decide
theorem lamW1_sstd10 : lamW1 (sstd (P11.aff 10)) = 0 := by decide
theorem lamCusp_sstd10 : lamCusp (sstd (P11.aff 10)) = 0 := by decide
theorem lamW2_sstd11 : lamW2 (sstd P11.inf) = 0 := by decide
theorem lamW1_sstd11 : lamW1 (sstd P11.inf) = 0 := by decide
theorem lamCusp_sstd11 : lamCusp (sstd P11.inf) = 1 := by decide

/-! ## The standard basis expansion -/

/-- Every element of `Sym` is the standard-basis combination of its own
values. -/
theorem eval_eq (v : Sym) : v = ∑ p ∈ Finset.univ, (v p : ℤ) • sstd p := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, sstd, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq Finset.univ w (fun p => (v p : ℤ))]
  simp

/-! ## The 12 witness decompositions -/

/-- Pointwise witness for the decomposition of `sstd (P11.aff 0)`. -/
theorem pt_sstd0 : ∀ w : P11, sstd (P11.aff 0) w - ((0 : ℤ) * db0 w + (0 : ℤ) * db1 w + (-1 : ℤ) * db2 w) = (-4 : ℤ) * sRel (P11.aff 0) w + (-4 : ℤ) * sRel (P11.aff 1) w + (-4 : ℤ) * sRel (P11.aff 2) w + (-4 : ℤ) * sRel (P11.aff 3) w + (-4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (-4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 0)`. -/
theorem split_sstd0 : sstd (P11.aff 0) = ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (-1 : ℤ) • db2) + ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-4 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd0 w]

/-- The relation component of `sstd (P11.aff 0)` lies in `ManinRel`. -/
theorem mem_split0 : sstd (P11.aff 0) - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (-1 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 0) - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (-1 : ℤ) • db2) = ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-4 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd0 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 1)`. -/
theorem pt_sstd1 : ∀ w : P11, sstd (P11.aff 1) w - ((0 : ℤ) * db0 w + (0 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (0 : ℤ) * sRel (P11.aff 0) w + (0 : ℤ) * sRel (P11.aff 1) w + (0 : ℤ) * sRel (P11.aff 2) w + (0 : ℤ) * sRel (P11.aff 3) w + (0 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (0 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (1 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 1)`. -/
theorem split_sstd1 : sstd (P11.aff 1) = ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (0 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (0 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (1 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd1 w]

/-- The relation component of `sstd (P11.aff 1)` lies in `ManinRel`. -/
theorem mem_split1 : sstd (P11.aff 1) - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 1) - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (0 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (0 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (1 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd1 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 2)`. -/
theorem pt_sstd2 : ∀ w : P11, sstd (P11.aff 2) w - ((1 : ℤ) * db0 w + (0 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (4 : ℤ) * sRel (P11.aff 0) w + (4 : ℤ) * sRel (P11.aff 1) w + (4 : ℤ) * sRel (P11.aff 2) w + (4 : ℤ) * sRel (P11.aff 3) w + (4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 2)`. -/
theorem split_sstd2 : sstd (P11.aff 2) = ((1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((4 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd2 w]

/-- The relation component of `sstd (P11.aff 2)` lies in `ManinRel`. -/
theorem mem_split2 : sstd (P11.aff 2) - ((1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 2) - ((1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((4 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd2 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 3)`. -/
theorem pt_sstd3 : ∀ w : P11, sstd (P11.aff 3) w - ((1 : ℤ) * db0 w + (-1 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (0 : ℤ) := by decide

/-- The full decomposition of `sstd (P11.aff 3)`. -/
theorem split_sstd3 : sstd (P11.aff 3) = ((1 : ℤ) • db0 + (-1 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (0 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (0 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd3 w]

/-- The relation component of `sstd (P11.aff 3)` lies in `ManinRel`. -/
theorem mem_split3 : sstd (P11.aff 3) - ((1 : ℤ) • db0 + (-1 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 3) - ((1 : ℤ) • db0 + (-1 : ℤ) • db1 + (0 : ℤ) • db2) = (0 : Sym) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith [pt_sstd3 w]
  rw [h]
  exact Submodule.zero_mem ManinRel

/-- Pointwise witness for the decomposition of `sstd (P11.aff 4)`. -/
theorem pt_sstd4 : ∀ w : P11, sstd (P11.aff 4) w - ((0 : ℤ) * db0 w + (-1 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (-4 : ℤ) * sRel (P11.aff 0) w + (-4 : ℤ) * sRel (P11.aff 1) w + (-4 : ℤ) * sRel (P11.aff 2) w + (-4 : ℤ) * sRel (P11.aff 3) w + (-3 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (-4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (-1 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 4)`. -/
theorem split_sstd4 : sstd (P11.aff 4) = ((0 : ℤ) • db0 + (-1 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-4 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-3 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (-1 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd4 w]

/-- The relation component of `sstd (P11.aff 4)` lies in `ManinRel`. -/
theorem mem_split4 : sstd (P11.aff 4) - ((0 : ℤ) • db0 + (-1 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 4) - ((0 : ℤ) • db0 + (-1 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-4 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-3 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (-1 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd4 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (-3 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (-1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 5)`. -/
theorem pt_sstd5 : ∀ w : P11, sstd (P11.aff 5) w - ((-1 : ℤ) * db0 w + (0 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (-4 : ℤ) * sRel (P11.aff 0) w + (-4 : ℤ) * sRel (P11.aff 1) w + (-3 : ℤ) * sRel (P11.aff 2) w + (-4 : ℤ) * sRel (P11.aff 3) w + (-4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (-4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 5)`. -/
theorem split_sstd5 : sstd (P11.aff 5) = ((-1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-3 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd5 w]

/-- The relation component of `sstd (P11.aff 5)` lies in `ManinRel`. -/
theorem mem_split5 : sstd (P11.aff 5) - ((-1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 5) - ((-1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-3 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd5 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (-3 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 6)`. -/
theorem pt_sstd6 : ∀ w : P11, sstd (P11.aff 6) w - ((-1 : ℤ) * db0 w + (0 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (-4 : ℤ) * sRel (P11.aff 0) w + (-4 : ℤ) * sRel (P11.aff 1) w + (-4 : ℤ) * sRel (P11.aff 2) w + (-4 : ℤ) * sRel (P11.aff 3) w + (-4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (-4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (1 : ℤ) * dRel (P11.aff 0) w + (1 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 6)`. -/
theorem split_sstd6 : sstd (P11.aff 6) = ((-1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-4 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (1 : ℤ) • dRel (P11.aff 0)) + (1 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd6 w]

/-- The relation component of `sstd (P11.aff 6)` lies in `ManinRel`. -/
theorem mem_split6 : sstd (P11.aff 6) - ((-1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 6) - ((-1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((-4 : ℤ) • sRel (P11.aff 0) + (-4 : ℤ) • sRel (P11.aff 1)) + (-4 : ℤ) • sRel (P11.aff 2)) + (-4 : ℤ) • sRel (P11.aff 3)) + (-4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (-4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (1 : ℤ) • dRel (P11.aff 0)) + (1 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd6 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (-4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 7)`. -/
theorem pt_sstd7 : ∀ w : P11, sstd (P11.aff 7) w - ((-1 : ℤ) * db0 w + (1 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (0 : ℤ) * sRel (P11.aff 0) w + (0 : ℤ) * sRel (P11.aff 1) w + (0 : ℤ) * sRel (P11.aff 2) w + (1 : ℤ) * sRel (P11.aff 3) w + (0 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (0 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 7)`. -/
theorem split_sstd7 : sstd (P11.aff 7) = ((-1 : ℤ) • db0 + (1 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (0 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (1 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd7 w]

/-- The relation component of `sstd (P11.aff 7)` lies in `ManinRel`. -/
theorem mem_split7 : sstd (P11.aff 7) - ((-1 : ℤ) • db0 + (1 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 7) - ((-1 : ℤ) • db0 + (1 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (0 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (1 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd7 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (1 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 8)`. -/
theorem pt_sstd8 : ∀ w : P11, sstd (P11.aff 8) w - ((0 : ℤ) * db0 w + (1 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (4 : ℤ) * sRel (P11.aff 0) w + (4 : ℤ) * sRel (P11.aff 1) w + (4 : ℤ) * sRel (P11.aff 2) w + (4 : ℤ) * sRel (P11.aff 3) w + (4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (1 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 8)`. -/
theorem split_sstd8 : sstd (P11.aff 8) = ((0 : ℤ) • db0 + (1 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((4 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (1 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd8 w]

/-- The relation component of `sstd (P11.aff 8)` lies in `ManinRel`. -/
theorem mem_split8 : sstd (P11.aff 8) - ((0 : ℤ) • db0 + (1 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 8) - ((0 : ℤ) • db0 + (1 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((4 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (1 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd8 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 9)`. -/
theorem pt_sstd9 : ∀ w : P11, sstd (P11.aff 9) w - ((1 : ℤ) * db0 w + (0 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (4 : ℤ) * sRel (P11.aff 0) w + (4 : ℤ) * sRel (P11.aff 1) w + (4 : ℤ) * sRel (P11.aff 2) w + (4 : ℤ) * sRel (P11.aff 3) w + (4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (5 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (-1 : ℤ) * dRel (P11.aff 0) w + (-1 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 9)`. -/
theorem split_sstd9 : sstd (P11.aff 9) = ((1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((4 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (5 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (-1 : ℤ) • dRel (P11.aff 0)) + (-1 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd9 w]

/-- The relation component of `sstd (P11.aff 9)` lies in `ManinRel`. -/
theorem mem_split9 : sstd (P11.aff 9) - ((1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 9) - ((1 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((4 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (5 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (-1 : ℤ) • dRel (P11.aff 0)) + (-1 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd9 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (5 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (-1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (-1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd (P11.aff 10)`. -/
theorem pt_sstd10 : ∀ w : P11, sstd (P11.aff 10) w - ((0 : ℤ) * db0 w + (0 : ℤ) * db1 w + (0 : ℤ) * db2 w) = (0 : ℤ) * sRel (P11.aff 0) w + (1 : ℤ) * sRel (P11.aff 1) w + (0 : ℤ) * sRel (P11.aff 2) w + (0 : ℤ) * sRel (P11.aff 3) w + (0 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (0 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (-1 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd (P11.aff 10)`. -/
theorem split_sstd10 : sstd (P11.aff 10) = ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) + ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (1 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (0 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (-1 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd10 w]

/-- The relation component of `sstd (P11.aff 10)` lies in `ManinRel`. -/
theorem mem_split10 : sstd (P11.aff 10) - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd (P11.aff 10) - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (0 : ℤ) • db2) = ((((((((((((((((((((((((0 : ℤ) • sRel (P11.aff 0) + (1 : ℤ) • sRel (P11.aff 1)) + (0 : ℤ) • sRel (P11.aff 2)) + (0 : ℤ) • sRel (P11.aff 3)) + (0 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (0 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (-1 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd10 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (1 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (-1 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))

/-- Pointwise witness for the decomposition of `sstd P11.inf`. -/
theorem pt_sstd11 : ∀ w : P11, sstd P11.inf w - ((0 : ℤ) * db0 w + (0 : ℤ) * db1 w + (1 : ℤ) * db2 w) = (5 : ℤ) * sRel (P11.aff 0) w + (4 : ℤ) * sRel (P11.aff 1) w + (4 : ℤ) * sRel (P11.aff 2) w + (4 : ℤ) * sRel (P11.aff 3) w + (4 : ℤ) * sRel (P11.aff 4) w + (0 : ℤ) * sRel (P11.aff 5) w + (4 : ℤ) * sRel (P11.aff 6) w + (0 : ℤ) * sRel (P11.aff 7) w + (0 : ℤ) * sRel (P11.aff 8) w + (0 : ℤ) * sRel (P11.aff 9) w + (0 : ℤ) * sRel (P11.aff 10) w + (0 : ℤ) * sRel P11.inf w + (0 : ℤ) * dRel (P11.aff 0) w + (0 : ℤ) * dRel (P11.aff 1) w + (0 : ℤ) * dRel (P11.aff 2) w + (0 : ℤ) * dRel (P11.aff 3) w + (0 : ℤ) * dRel (P11.aff 4) w + (0 : ℤ) * dRel (P11.aff 5) w + (0 : ℤ) * dRel (P11.aff 6) w + (0 : ℤ) * dRel (P11.aff 7) w + (0 : ℤ) * dRel (P11.aff 8) w + (0 : ℤ) * dRel (P11.aff 9) w + (0 : ℤ) * dRel (P11.aff 10) w + (0 : ℤ) * dRel P11.inf w := by decide

/-- The full decomposition of `sstd P11.inf`. -/
theorem split_sstd11 : sstd P11.inf = ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (1 : ℤ) • db2) + ((((((((((((((((((((((((5 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
  funext w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [pt_sstd11 w]

/-- The relation component of `sstd P11.inf` lies in `ManinRel`. -/
theorem mem_split11 : sstd P11.inf - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (1 : ℤ) • db2) ∈ ManinRel := by
  have h : sstd P11.inf - ((0 : ℤ) • db0 + (0 : ℤ) • db1 + (1 : ℤ) • db2) = ((((((((((((((((((((((((5 : ℤ) • sRel (P11.aff 0) + (4 : ℤ) • sRel (P11.aff 1)) + (4 : ℤ) • sRel (P11.aff 2)) + (4 : ℤ) • sRel (P11.aff 3)) + (4 : ℤ) • sRel (P11.aff 4)) + (0 : ℤ) • sRel (P11.aff 5)) + (4 : ℤ) • sRel (P11.aff 6)) + (0 : ℤ) • sRel (P11.aff 7)) + (0 : ℤ) • sRel (P11.aff 8)) + (0 : ℤ) • sRel (P11.aff 9)) + (0 : ℤ) • sRel (P11.aff 10)) + (0 : ℤ) • sRel P11.inf) + (0 : ℤ) • dRel (P11.aff 0)) + (0 : ℤ) • dRel (P11.aff 1)) + (0 : ℤ) • dRel (P11.aff 2)) + (0 : ℤ) • dRel (P11.aff 3)) + (0 : ℤ) • dRel (P11.aff 4)) + (0 : ℤ) • dRel (P11.aff 5)) + (0 : ℤ) • dRel (P11.aff 6)) + (0 : ℤ) • dRel (P11.aff 7)) + (0 : ℤ) • dRel (P11.aff 8)) + (0 : ℤ) • dRel (P11.aff 9)) + (0 : ℤ) • dRel (P11.aff 10)) + (0 : ℤ) • dRel P11.inf) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [pt_sstd11 w]
  rw [h]
  exact (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.add_mem ManinRel (Submodule.smul_mem ManinRel (5 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 0), rfl⟩))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (4 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inl ⟨P11.inf, rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 0), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 1), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 2), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 3), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 4), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 5), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 6), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 7), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 8), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 9), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨(P11.aff 10), rfl⟩)))) (Submodule.smul_mem ManinRel (0 : ℤ) (Submodule.subset_span (Or.inr ⟨P11.inf, rfl⟩))))


/-! ## The relation components -/

/-- The relation component of the standard basis element at `p`: the
difference between `[p]` and its dual-basis part. -/
def relOf (p : P11) : Sym :=
  sstd p - (lamW2 (sstd p) • db0 + lamW1 (sstd p) • db1 + lamCusp (sstd p) • db2)

theorem relOf_mem0 : relOf (P11.aff 0) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd0, lamW1_sstd0, lamCusp_sstd0]
  exact mem_split0

theorem relOf_mem1 : relOf (P11.aff 1) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd1, lamW1_sstd1, lamCusp_sstd1]
  exact mem_split1

theorem relOf_mem2 : relOf (P11.aff 2) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd2, lamW1_sstd2, lamCusp_sstd2]
  exact mem_split2

theorem relOf_mem3 : relOf (P11.aff 3) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd3, lamW1_sstd3, lamCusp_sstd3]
  exact mem_split3

theorem relOf_mem4 : relOf (P11.aff 4) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd4, lamW1_sstd4, lamCusp_sstd4]
  exact mem_split4

theorem relOf_mem5 : relOf (P11.aff 5) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd5, lamW1_sstd5, lamCusp_sstd5]
  exact mem_split5

theorem relOf_mem6 : relOf (P11.aff 6) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd6, lamW1_sstd6, lamCusp_sstd6]
  exact mem_split6

theorem relOf_mem7 : relOf (P11.aff 7) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd7, lamW1_sstd7, lamCusp_sstd7]
  exact mem_split7

theorem relOf_mem8 : relOf (P11.aff 8) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd8, lamW1_sstd8, lamCusp_sstd8]
  exact mem_split8

theorem relOf_mem9 : relOf (P11.aff 9) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd9, lamW1_sstd9, lamCusp_sstd9]
  exact mem_split9

theorem relOf_mem10 : relOf (P11.aff 10) ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd10, lamW1_sstd10, lamCusp_sstd10]
  exact mem_split10

theorem relOf_mem11 : relOf P11.inf ∈ ManinRel := by
  unfold relOf
  rw [lamW2_sstd11, lamW1_sstd11, lamCusp_sstd11]
  exact mem_split11


/-- Enumeration of the 12 cosets by `Fin 12`. -/
def enumF (t : Fin 12) : P11 := if t.val < 11 then P11.aff (t.val : ZMod 11) else P11.inf

/-- `enumF` is surjective, decided over the finite types. -/
theorem enumF_surj : ∀ x : P11, ∃ t : Fin 12, enumF t = x := by decide

/-- The relation component lies in `ManinRel` for every coset. -/
theorem relOf_mem (p : P11) : relOf p ∈ ManinRel := by
  obtain ⟨t, rfl⟩ := enumF_surj p
  match t with
  | ⟨0, _⟩ => exact relOf_mem0
  | ⟨1, _⟩ => exact relOf_mem1
  | ⟨2, _⟩ => exact relOf_mem2
  | ⟨3, _⟩ => exact relOf_mem3
  | ⟨4, _⟩ => exact relOf_mem4
  | ⟨5, _⟩ => exact relOf_mem5
  | ⟨6, _⟩ => exact relOf_mem6
  | ⟨7, _⟩ => exact relOf_mem7
  | ⟨8, _⟩ => exact relOf_mem8
  | ⟨9, _⟩ => exact relOf_mem9
  | ⟨10, _⟩ => exact relOf_mem10
  | ⟨11, _⟩ => exact relOf_mem11
  | ⟨n + 12, h⟩ => exact absurd h (by omega)

/-! ## The splitting theorem -/

/-- Every element of `Sym` splits into a relation part and its dual-basis
coordinates. -/
theorem exists_split (v : Sym) :
    ∃ r : Sym, r ∈ ManinRel ∧
      v = r + (lamW2 v • db0 + lamW1 v • db1 + lamCusp v • db2) := by
  have hv : v = ∑ p ∈ Finset.univ, (v p : ℤ) • sstd p := eval_eq v
  have hW2 : lamW2 v = ∑ p ∈ Finset.univ, (v p : ℤ) * lamW2 (sstd p) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]
  have hW1 : lamW1 v = ∑ p ∈ Finset.univ, (v p : ℤ) * lamW1 (sstd p) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]
  have hC : lamCusp v = ∑ p ∈ Finset.univ, (v p : ℤ) * lamCusp (sstd p) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]
  refine ⟨∑ p ∈ Finset.univ, (v p : ℤ) • relOf p,
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ (v p) (relOf_mem p), ?_⟩
  conv_lhs => rw [hv]
  have hstep : ∀ p : P11, (v p : ℤ) • sstd p =
      (v p : ℤ) • relOf p + ((v p : ℤ) • (lamW2 (sstd p) • db0) +
        ((v p : ℤ) • (lamW1 (sstd p) • db1) +
          (v p : ℤ) • (lamCusp (sstd p) • db2))) := by
    intro p
    show (v p : ℤ) • sstd p =
      (v p : ℤ) • (sstd p - (lamW2 (sstd p) • db0 + lamW1 (sstd p) • db1 +
        lamCusp (sstd p) • db2)) +
      ((v p : ℤ) • (lamW2 (sstd p) • db0) +
        ((v p : ℤ) • (lamW1 (sstd p) • db1) +
          (v p : ℤ) • (lamCusp (sstd p) • db2)))
    rw [smul_sub, smul_add, smul_add]
    abel
  rw [Finset.sum_congr rfl fun p _ => hstep p, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hd0 : ∑ p ∈ Finset.univ, (v p : ℤ) • (lamW2 (sstd p) • db0)
      = (∑ p ∈ Finset.univ, (v p : ℤ) * lamW2 (sstd p)) • db0 := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => smul_smul (v p) (lamW2 (sstd p)) db0
  have hd1 : ∑ p ∈ Finset.univ, (v p : ℤ) • (lamW1 (sstd p) • db1)
      = (∑ p ∈ Finset.univ, (v p : ℤ) * lamW1 (sstd p)) • db1 := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => smul_smul (v p) (lamW1 (sstd p)) db1
  have hd2 : ∑ p ∈ Finset.univ, (v p : ℤ) • (lamCusp (sstd p) • db2)
      = (∑ p ∈ Finset.univ, (v p : ℤ) * lamCusp (sstd p)) • db2 := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => smul_smul (v p) (lamCusp (sstd p)) db2
  rw [hd0, hd1, hd2, hW2, hW1, hC]
  abel

/-- Uniqueness: a relation with prescribed dual coefficients has them all
forced to zero. -/
theorem dual_unique {r : Sym} (hr : r ∈ ManinRel) (a b c : ℤ)
    (h : r = a • db0 + b • db1 + c • db2) : r = 0 := by
  have hw2 : lamW2 r = a := by
    rw [h]
    simp only [map_add, map_smul, smul_eq_mul, lamW2_db0, lamW2_db1, lamW2_db2]
    ring
  have hw1 : lamW1 r = b := by
    rw [h]
    simp only [map_add, map_smul, smul_eq_mul, lamW1_db0, lamW1_db1, lamW1_db2]
    ring
  have hc : lamCusp r = c := by
    rw [h]
    simp only [map_add, map_smul, smul_eq_mul, lamCusp_db0, lamCusp_db1, lamCusp_db2]
    ring
  rw [lamW2_eq_zero_of_mem hr] at hw2
  rw [lamW1_eq_zero_of_mem hr] at hw1
  rw [lamCusp_eq_zero_of_mem hr] at hc
  rw [← hw2, ← hw1, ← hc] at h
  simpa using h

end Imscribing.Millennium.TrilatticeBSD
