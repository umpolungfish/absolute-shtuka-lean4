/-
Copyright (c) 2019 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Kenny Lau
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.Basic

/-!
# Formal power series (in one variable)

This file defines (univariate) formal power series
and develops the basic properties of these objects.

A formal power series is to a polynomial like an infinite sum is to a finite sum.

Formal power series in one variable are defined from multivariate
power series as `PowerSeries R := MvPowerSeries Unit R`.

The file sets up the (semi)ring structure on univariate power series.

We provide the natural inclusion from polynomials to formal power series.

Additional results can be found in:
* `Mathlib/RingTheory/PowerSeries/Trunc.lean`, truncation of power series;
* `Mathlib/RingTheory/PowerSeries/Inverse.lean`, about inverses of power series,
  and the fact that power series over a local ring form a local ring;
* `Mathlib/RingTheory/PowerSeries/Order.lean`, the order of a power series at 0,
  and application to the fact that power series over an integral domain form an integral domain.

## Implementation notes

Because of its definition,
  `PowerSeries R := MvPowerSeries Unit R`.
a lot of proofs and properties from the multivariate case
can be ported to the single variable case.
However, it means that formal power series are indexed by `Unit →₀ ℕ`,
which is of course canonically isomorphic to `ℕ`.
We then build some glue to treat formal power series as if they were indexed by `ℕ`.
Occasionally this leads to proofs that are uglier than expected.

-/

@[expose] public section

noncomputable section

open Finset (antidiagonal mem_antidiagonal)

/-- Formal power series over a coefficient type `R` -/
abbrev PowerSeries (R : Type*) :=
  MvPowerSeries Unit R

namespace PowerSeries

open Finsupp (single)

variable {R : Type*}

section

/--
`R⟦X⟧` is notation for `PowerSeries R`,
the semiring of formal power series in one variable over a semiring `R`.
-/
scoped notation:9000 R "⟦X⟧" => PowerSeries R

instance [Inhabited R] : Inhabited R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [Zero R] : Zero R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [AddMonoid R] : AddMonoid R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [AddGroup R] : AddGroup R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [AddCommMonoid R] : AddCommMonoid R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [AddCommGroup R] : AddCommGroup R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [Semiring R] : Semiring R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [CommSemiring R] : CommSemiring R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [Ring R] : Ring R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [CommRing R] : CommRing R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance [Nontrivial R] : Nontrivial R⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance {A} [Semiring R] [AddCommMonoid A] [Module R A] : Module R A⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

instance {A S} [Semiring R] [Semiring S] [AddCommMonoid A] [Module R A] [Module S A] [SMul R S]
    [IsScalarTower R S A] : IsScalarTower R S A⟦X⟧ :=
  Pi.isScalarTower

instance {A} [Semiring A] [CommSemiring R] [Algebra R A] : Algebra R A⟦X⟧ := by
  dsimp only [PowerSeries]
  infer_instance

end

section Semiring

variable [Semiring R]

/-- The `n`th coefficient of a formal power series. -/
def coeff (n : ℕ) : R⟦X⟧ →ₗ[R] R :=
  MvPowerSeries.coeff (single () n)

/-- The `n`th monomial with coefficient `a` as formal power series. -/
def monomial (n : ℕ) : R →ₗ[R] R⟦X⟧ :=
  MvPowerSeries.monomial (single () n)

theorem coeff_def {s : Unit →₀ ℕ} {n : ℕ} (h : s () = n) :
#print axioms coeff_def
    coeff (R := R) n = MvPowerSeries.coeff s := by
  rw [coeff, ← h, ← Finsupp.unique_single s]

/-- Two formal power series are equal if all their coefficients are equal. -/
@[ext]
theorem ext {φ ψ : R⟦X⟧} (h : ∀ n, coeff n φ = coeff n ψ) : φ = ψ :=
#print axioms ext
  MvPowerSeries.ext fun n => by
    rw [← coeff_def]
    · apply h
    rfl

@[simp]
theorem forall_coeff_eq_zero (φ : R⟦X⟧) : (∀ n, coeff n φ = 0) ↔ φ = 0 :=
#print axioms forall_coeff_eq_zero
  ⟨fun h => ext h, fun h => by simp [h]⟩

/-- Two formal power series are equal if all their coefficients are equal. -/
add_decl_doc PowerSeries.ext_iff

instance [Subsingleton R] : Subsingleton R⟦X⟧ := by
  simp only [subsingleton_iff, PowerSeries.ext_iff]
  subsingleton

/-- Constructor for formal power series. -/
def mk {R} (f : ℕ → R) : R⟦X⟧ := fun s => f (s ())

@[simp]
theorem coeff_mk (n : ℕ) (f : ℕ → R) : coeff n (mk f) = f n :=
#print axioms coeff_mk
  congr_arg f Finsupp.single_eq_same

theorem coeff_monomial (m n : ℕ) (a : R) : coeff m (monomial n a) = if m = n then a else 0 :=
#print axioms coeff_monomial
  calc
    coeff m (monomial n a) = _ := MvPowerSeries.coeff_monomial _ _ _
    _ = if m = n then a else 0 := by simp only [Finsupp.unique_single_eq_iff]

theorem monomial_eq_mk (n : ℕ) (a : R) : monomial n a = mk fun m => if m = n then a else 0 :=
#print axioms monomial_eq_mk
  ext fun m => by rw [coeff_monomial, coeff_mk]

@[simp]
theorem coeff_monomial_same (n : ℕ) (a : R) : coeff n (monomial n a) = a :=
#print axioms coeff_monomial_same
  MvPowerSeries.coeff_monomial_same _ _

@[simp]
theorem coeff_comp_monomial (n : ℕ) : (coeff (R := R) n).comp (monomial n) = LinearMap.id :=
#print axioms coeff_comp_monomial
  LinearMap.ext <| coeff_monomial_same n

theorem monomial_mul_monomial (m n : ℕ) (a b : R) :
#print axioms monomial_mul_monomial
    monomial m a * monomial n b = monomial (m + n) (a * b) := by
  simpa [monomial] using
    MvPowerSeries.monomial_mul_monomial (Finsupp.single () m) (Finsupp.single () n) a b

/-- The constant coefficient of a formal power series. -/
def constantCoeff : R⟦X⟧ →+* R :=
  MvPowerSeries.constantCoeff

/-- The constant formal power series. -/
def C : R →+* R⟦X⟧ :=
  MvPowerSeries.C

@[simp] lemma algebraMap_eq {R : Type*} [CommSemiring R] : algebraMap R R⟦X⟧ = C := rfl

/-- The variable of the formal power series ring. -/
def X : R⟦X⟧ :=
  MvPowerSeries.X ()

theorem commute_X (φ : R⟦X⟧) : Commute φ X :=
#print axioms commute_X
  MvPowerSeries.commute_X _ _

theorem X_mul {φ : R⟦X⟧} : X * φ = φ * X :=
#print axioms X_mul
  MvPowerSeries.X_mul

theorem commute_X_pow (φ : R⟦X⟧) (n : ℕ) : Commute φ (X ^ n) :=
#print axioms commute_X_pow
  MvPowerSeries.commute_X_pow _ _ _

theorem X_pow_mul {φ : R⟦X⟧} {n : ℕ} : X ^ n * φ = φ * X ^ n :=
#print axioms X_pow_mul
  MvPowerSeries.X_pow_mul

@[simp]
theorem coeff_zero_eq_constantCoeff : ⇑(coeff (R := R) 0) = constantCoeff := by
#print axioms coeff_zero_eq_constantCoeff
  rw [coeff, Finsupp.single_zero]
  rfl

theorem coeff_zero_eq_constantCoeff_apply (φ : R⟦X⟧) : coeff 0 φ = constantCoeff φ := by
#print axioms coeff_zero_eq_constantCoeff_apply
  rw [coeff_zero_eq_constantCoeff]

@[simp]
theorem monomial_zero_eq_C : ⇑(monomial (R := R) 0) = C := by
#print axioms monomial_zero_eq_C
  -- This used to be `rw`, but we need `rw; rfl` after https://github.com/leanprover/lean4/pull/2644
  rw [monomial, Finsupp.single_zero, MvPowerSeries.monomial_zero_eq_C]
  rfl

theorem monomial_zero_eq_C_apply (a : R) : monomial 0 a = C a := by simp
#print axioms monomial_zero_eq_C_apply

theorem coeff_C (n : ℕ) (a : R) : coeff n (C a : R⟦X⟧) = if n = 0 then a else 0 := by
#print axioms coeff_C
  rw [← monomial_zero_eq_C_apply, coeff_monomial]

@[simp]
theorem coeff_zero_C (a : R) : coeff 0 (C a) = a := by
#print axioms coeff_zero_C
  rw [coeff_C, if_pos rfl]

theorem coeff_ne_zero_C {a : R} {n : ℕ} (h : n ≠ 0) : coeff n (C a) = 0 := by
#print axioms coeff_ne_zero_C
  rw [coeff_C, if_neg h]

@[simp]
theorem coeff_succ_C {a : R} {n : ℕ} : coeff (n + 1) (C a) = 0 :=
#print axioms coeff_succ_C
  coeff_ne_zero_C n.succ_ne_zero

theorem C_injective : Function.Injective (C (R := R)) := by
#print axioms C_injective
  intro a b H
  simp_rw [PowerSeries.ext_iff] at H
  simpa only [coeff_zero_C] using H 0

protected theorem subsingleton_iff : Subsingleton R⟦X⟧ ↔ Subsingleton R := by
#print axioms subsingleton_iff
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  rw [subsingleton_iff] at h ⊢
  exact fun a b ↦ C_injective (h (C a) (C b))

theorem X_eq : (X : R⟦X⟧) = monomial 1 1 :=
#print axioms X_eq
  rfl

theorem coeff_X (n : ℕ) : coeff n (X : R⟦X⟧) = if n = 1 then 1 else 0 := by
#print axioms coeff_X
  rw [X_eq, coeff_monomial]

@[simp]
theorem coeff_zero_X : coeff 0 (X : R⟦X⟧) = 0 := by
#print axioms coeff_zero_X
  rw [coeff, Finsupp.single_zero, X, MvPowerSeries.coeff_zero_X]

@[simp]
theorem coeff_one_X : coeff 1 (X : R⟦X⟧) = 1 := by rw [coeff_X, if_pos rfl]
#print axioms coeff_one_X

@[simp]
theorem X_ne_zero [Nontrivial R] : (X : R⟦X⟧) ≠ 0 := fun H => by
#print axioms X_ne_zero
  simpa only [coeff_one_X, one_ne_zero, map_zero] using congr_arg (coeff 1) H

theorem X_pow_eq (n : ℕ) : (X : R⟦X⟧) ^ n = monomial n 1 :=
#print axioms X_pow_eq
  MvPowerSeries.X_pow_eq _ n

theorem coeff_X_pow (m n : ℕ) : coeff m ((X : R⟦X⟧) ^ n) = if m = n then 1 else 0 := by
#print axioms coeff_X_pow
  rw [X_pow_eq, coeff_monomial]

@[simp]
theorem coeff_X_pow_self (n : ℕ) : coeff n ((X : R⟦X⟧) ^ n) = 1 := by
#print axioms coeff_X_pow_self
  rw [coeff_X_pow, if_pos rfl]

@[simp]
theorem coeff_one (n : ℕ) : coeff n (1 : R⟦X⟧) = if n = 0 then 1 else 0 :=
#print axioms coeff_one
  coeff_C n 1

theorem coeff_zero_one : coeff 0 (1 : R⟦X⟧) = 1 :=
#print axioms coeff_zero_one
  coeff_zero_C 1

theorem coeff_mul (n : ℕ) (φ ψ : R⟦X⟧) :
#print axioms coeff_mul
    coeff n (φ * ψ) = ∑ p ∈ antidiagonal n, coeff p.1 φ * coeff p.2 ψ := by
  -- `rw` can't see that `PowerSeries = MvPowerSeries Unit`, so use `.trans`
  refine (MvPowerSeries.coeff_mul _ φ ψ).trans ?_
  rw [Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

@[simp]
theorem coeff_mul_C (n : ℕ) (φ : R⟦X⟧) (a : R) : coeff n (φ * C a) = coeff n φ * a :=
#print axioms coeff_mul_C
  MvPowerSeries.coeff_mul_C _ φ a

@[simp]
theorem coeff_C_mul (n : ℕ) (φ : R⟦X⟧) (a : R) : coeff n (C a * φ) = a * coeff n φ :=
#print axioms coeff_C_mul
  MvPowerSeries.coeff_C_mul _ φ a

@[simp]
theorem coeff_smul {S : Type*} [Semiring S] [Module R S] (n : ℕ) (φ : PowerSeries S) (a : R) :
#print axioms coeff_smul
    coeff n (a • φ) = a • coeff n φ :=
  rfl

@[simp]
theorem constantCoeff_smul {S : Type*} [Semiring S] [Module R S] (φ : PowerSeries S) (a : R) :
#print axioms constantCoeff_smul
    constantCoeff (a • φ) = a • constantCoeff φ :=
  rfl

theorem smul_eq_C_mul (f : R⟦X⟧) (a : R) : a • f = C a * f := by
#print axioms smul_eq_C_mul
  ext
  simp

@[simp]
theorem coeff_succ_mul_X (n : ℕ) (φ : R⟦X⟧) : coeff (n + 1) (φ * X) = coeff n φ := by
#print axioms coeff_succ_mul_X
  simp only [coeff, Finsupp.single_add]
  convert φ.coeff_add_mul_monomial (single () n) (single () 1) _
  rw [mul_one]

@[simp]
theorem coeff_succ_X_mul (n : ℕ) (φ : R⟦X⟧) : coeff (n + 1) (X * φ) = coeff n φ := by
#print axioms coeff_succ_X_mul
  simp only [coeff, Finsupp.single_add, add_comm n 1]
  convert φ.coeff_add_monomial_mul (single () 1) (single () n) _
  rw [one_mul]

theorem mul_X_cancel {φ ψ : R⟦X⟧} (h : φ * X = ψ * X) : φ = ψ := by
#print axioms mul_X_cancel
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + 1)

theorem mul_X_injective : Function.Injective (· * X : R⟦X⟧ → R⟦X⟧) :=
#print axioms mul_X_injective
  fun _ _ ↦ mul_X_cancel

theorem mul_X_inj {φ ψ : R⟦X⟧} : φ * X = ψ * X ↔ φ = ψ :=
#print axioms mul_X_inj
  mul_X_injective.eq_iff

theorem X_mul_cancel {φ ψ : R⟦X⟧} (h : X * φ = X * ψ) : φ = ψ := by
#print axioms X_mul_cancel
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + 1)

theorem X_mul_injective : Function.Injective (X * · : R⟦X⟧ → R⟦X⟧) :=
#print axioms X_mul_injective
  fun _ _ ↦ X_mul_cancel

theorem X_mul_inj {φ ψ : R⟦X⟧} : X * φ = X * ψ ↔ φ = ψ :=
#print axioms X_mul_inj
  X_mul_injective.eq_iff

@[simp]
theorem constantCoeff_C (a : R) : constantCoeff (C a) = a :=
#print axioms constantCoeff_C
  rfl

@[simp]
theorem constantCoeff_comp_C : constantCoeff.comp C = RingHom.id R :=
#print axioms constantCoeff_comp_C
  rfl

@[simp]
theorem constantCoeff_zero : constantCoeff (R := R) 0 = 0 :=
#print axioms constantCoeff_zero
  rfl

@[simp]
theorem constantCoeff_one : constantCoeff (R := R) 1 = 1 :=
#print axioms constantCoeff_one
  rfl

@[simp]
theorem constantCoeff_X : constantCoeff (R := R) X = 0 :=
#print axioms constantCoeff_X
  MvPowerSeries.coeff_zero_X _

@[simp]
theorem constantCoeff_mk {f : ℕ → R} : constantCoeff (mk f) = f 0 := rfl
#print axioms constantCoeff_mk

theorem coeff_zero_mul_X (φ : R⟦X⟧) : coeff 0 (φ * X) = 0 := by simp
#print axioms coeff_zero_mul_X

theorem coeff_zero_X_mul (φ : R⟦X⟧) : coeff 0 (X * φ) = 0 := by simp
#print axioms coeff_zero_X_mul

theorem constantCoeff_surj : Function.Surjective (constantCoeff (R := R)) :=
#print axioms constantCoeff_surj
  fun r => ⟨C r, constantCoeff_C r⟩

-- The following section duplicates the API of `Mathlib.Data.Polynomial.Coeff` and should attempt
-- to keep up to date with that
section

theorem coeff_C_mul_X_pow (x : R) (k n : ℕ) :
#print axioms coeff_C_mul_X_pow
    coeff n (C x * X ^ k : R⟦X⟧) = if n = k then x else 0 := by
  simp [X_pow_eq, coeff_monomial]

@[simp]
theorem coeff_mul_X_pow (p : R⟦X⟧) (n d : ℕ) :
#print axioms coeff_mul_X_pow
    coeff (d + n) (p * X ^ n) = coeff d p := by
  rw [coeff_mul, Finset.sum_eq_single (d, n), coeff_X_pow, if_pos rfl, mul_one]
  · rintro ⟨i, j⟩ h1 h2
    rw [coeff_X_pow, if_neg, mul_zero]
    rintro rfl
    apply h2
    rw [mem_antidiagonal, add_right_cancel_iff] at h1
    subst h1
    rfl
  · exact fun h1 => (h1 (mem_antidiagonal.2 rfl)).elim

@[simp]
theorem coeff_X_pow_mul (p : R⟦X⟧) (n d : ℕ) :
#print axioms coeff_X_pow_mul
    coeff (d + n) (X ^ n * p) = coeff d p := by
  rw [coeff_mul, Finset.sum_eq_single (n, d), coeff_X_pow, if_pos rfl, one_mul]
  · rintro ⟨i, j⟩ h1 h2
    rw [coeff_X_pow, if_neg, zero_mul]
    rintro rfl
    apply h2
    rw [mem_antidiagonal, add_comm, add_right_cancel_iff] at h1
    subst h1
    rfl
  · rw [add_comm]
    exact fun h1 => (h1 (mem_antidiagonal.2 rfl)).elim

theorem mul_X_pow_cancel {k : ℕ} {φ ψ : R⟦X⟧} (h : φ * X ^ k = ψ * X ^ k) :
#print axioms mul_X_pow_cancel
    φ = ψ := by
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + k)

theorem mul_X_pow_injective {k : ℕ} : Function.Injective (· * X ^ k : R⟦X⟧ → R⟦X⟧) :=
#print axioms mul_X_pow_injective
  fun _ _ ↦ mul_X_pow_cancel

theorem mul_X_pow_inj {k : ℕ} {φ ψ : R⟦X⟧} :
#print axioms mul_X_pow_inj
    φ * X ^ k = ψ * X ^ k ↔ φ = ψ :=
  mul_X_pow_injective.eq_iff

theorem X_pow_mul_cancel {k : ℕ} {φ ψ : R⟦X⟧} (h : X ^ k * φ = X ^ k * ψ) :
#print axioms X_pow_mul_cancel
    φ = ψ := by
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + k)

theorem X_pow_mul_injective {k : ℕ} : Function.Injective (X ^ k * · : R⟦X⟧ → R⟦X⟧) :=
#print axioms X_pow_mul_injective
  fun _ _ ↦ X_pow_mul_cancel

theorem X_pow_mul_inj {k : ℕ} {φ ψ : R⟦X⟧} :
#print axioms X_pow_mul_inj
    X ^ k * φ = X ^ k * ψ ↔ φ = ψ :=
  X_pow_mul_injective.eq_iff

theorem coeff_mul_X_pow' (p : R⟦X⟧) (n d : ℕ) :
#print axioms coeff_mul_X_pow
    coeff d (p * X ^ n) = ite (n ≤ d) (coeff (d - n) p) 0 := by
  split_ifs with h
  · rw [← tsub_add_cancel_of_le h, coeff_mul_X_pow, add_tsub_cancel_right]
  · refine (coeff_mul _ _ _).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [coeff_X_pow, if_neg, mul_zero]
    exact ((le_of_add_le_right (mem_antidiagonal.mp hx).le).trans_lt <| not_le.mp h).ne

theorem coeff_X_pow_mul' (p : R⟦X⟧) (n d : ℕ) :
#print axioms coeff_X_pow_mul
    coeff d (X ^ n * p) = ite (n ≤ d) (coeff (d - n) p) 0 := by
  split_ifs with h
  · rw [← tsub_add_cancel_of_le h, coeff_X_pow_mul]
    simp
  · refine (coeff_mul _ _ _).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [coeff_X_pow, if_neg, zero_mul]
    have := mem_antidiagonal.mp hx
    rw [add_comm] at this
    exact ((le_of_add_le_right this.le).trans_lt <| not_le.mp h).ne

end

/-- If a formal power series is invertible, then so is its constant coefficient. -/
theorem isUnit_constantCoeff (φ : R⟦X⟧) (h : IsUnit φ) : IsUnit (constantCoeff φ) :=
#print axioms isUnit_constantCoeff
  MvPowerSeries.isUnit_constantCoeff φ h

/-- Split off the constant coefficient. -/
theorem eq_shift_mul_X_add_const (φ : R⟦X⟧) :
#print axioms eq_shift_mul_X_add_const
    φ = (mk fun p => coeff (p + 1) φ) * X + C (constantCoeff φ) := by
  ext (_ | n)
  · simp only [coeff_zero_eq_constantCoeff, map_add, map_mul, constantCoeff_X,
      mul_zero, coeff_zero_C, zero_add]
  · simp only [coeff_succ_mul_X, coeff_mk, map_add, coeff_C, n.succ_ne_zero,
      if_false, add_zero]

/-- Split off the constant coefficient. -/
theorem eq_X_mul_shift_add_const (φ : R⟦X⟧) :
#print axioms eq_X_mul_shift_add_const
    φ = (X * mk fun p => coeff (p + 1) φ) + C (constantCoeff φ) := by
  ext (_ | n)
  · simp only [coeff_zero_eq_constantCoeff, map_add, map_mul, constantCoeff_X,
      zero_mul, coeff_zero_C, zero_add]
  · simp only [coeff_succ_X_mul, coeff_mk, map_add, coeff_C, n.succ_ne_zero,
      if_false, add_zero]

section Map

variable {S : Type*} {T : Type*} [Semiring S] [Semiring T]
variable (f : R →+* S) (g : S →+* T)

/-- The map between formal power series induced by a map on the coefficients. -/
def map : R⟦X⟧ →+* S⟦X⟧ :=
  MvPowerSeries.map f

@[simp]
theorem map_id : (map (RingHom.id R) : R⟦X⟧ → R⟦X⟧) = id :=
#print axioms map_id
  rfl

theorem map_comp : map (g.comp f) = (map g).comp (map f) :=
#print axioms map_comp
  rfl

@[simp]
theorem coeff_map (n : ℕ) (φ : R⟦X⟧) : coeff n (map f φ) = f (coeff n φ) :=
#print axioms coeff_map
  rfl

@[simp]
theorem map_C (r : R) : map f (C r) = C (f r) := by
#print axioms map_C
  ext
  simp [coeff_C, apply_ite f]

@[simp]
theorem map_X : map f X = X := by
#print axioms map_X
  ext
  simp [coeff_X, apply_ite f]

theorem map_surjective (f : S →+* T) (hf : Function.Surjective f) :
#print axioms map_surjective
    Function.Surjective (PowerSeries.map f) := by
  intro g
  use PowerSeries.mk fun k ↦ Function.surjInv hf (PowerSeries.coeff k g)
  ext k
  simp only [Function.surjInv, coeff_map, coeff_mk]
  exact Classical.choose_spec (hf (coeff k g))

theorem map_injective (f : S →+* T) (hf : Function.Injective ⇑f) :
#print axioms map_injective
    Function.Injective (PowerSeries.map f) := by
  intro u v huv
  ext k
  apply hf
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, huv]

end Map

@[simp]
theorem map_eq_zero {R S : Type*} [DivisionSemiring R] [Semiring S] [Nontrivial S] (φ : R⟦X⟧)
#print axioms map_eq_zero
    (f : R →+* S) : φ.map f = 0 ↔ φ = 0 :=
  MvPowerSeries.map_eq_zero _ _

theorem X_pow_dvd_iff {n : ℕ} {φ : R⟦X⟧} :
#print axioms X_pow_dvd_iff
    (X : R⟦X⟧) ^ n ∣ φ ↔ ∀ m, m < n → coeff m φ = 0 := by
  convert @MvPowerSeries.X_pow_dvd_iff Unit R _ () n φ
  constructor <;> intro h m hm
  · rw [Finsupp.unique_single m]
    convert h _ hm
  · apply h
    simpa only [Finsupp.single_eq_same] using hm

theorem X_dvd_iff {φ : R⟦X⟧} : (X : R⟦X⟧) ∣ φ ↔ constantCoeff φ = 0 := by
#print axioms X_dvd_iff
  rw [← pow_one (X : R⟦X⟧), X_pow_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
  constructor <;> intro h
  · exact h 0 zero_lt_one
  · intro m hm
    rwa [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hm)]

end Semiring

section toSubring

variable [Ring R] (p : PowerSeries R) (T : Subring R) (hp : ∀ n, p.coeff n ∈ T)

/-- Given a formal power series `p` and a subring `T` that contains the
 coefficients of `p`, return the corresponding formal power series
 whose coefficients are in `T`. -/
def toSubring : PowerSeries T := mk fun n => ⟨p.coeff n, hp n⟩

@[simp]
theorem coeff_toSubring {n : ℕ} : (p.toSubring T hp).coeff n = p.coeff n := by
#print axioms coeff_toSubring
  rw [toSubring, coeff_mk]

@[simp]
theorem constantCoeff_toSubring : (p.toSubring T hp).constantCoeff = p.constantCoeff :=
#print axioms constantCoeff_toSubring
  coeff_zero_eq_constantCoeff_apply p

@[simp]
theorem map_toSubring : (p.toSubring T hp).map T.subtype = p := ext fun n => by simp
#print axioms map_toSubring

end toSubring

section CommSemiring

variable [CommSemiring R]

open Finset Nat

/-- The ring homomorphism taking a power series `f(X)` to `f(aX)`. -/
noncomputable def rescale (a : R) : R⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun n => a ^ n * PowerSeries.coeff n f
  map_zero' := by
    ext
    simp only [map_zero, PowerSeries.coeff_mk, mul_zero]
  map_one' := by
    ext1
    simp only [mul_boole, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h
    · rw [h, pow_zero a]
    rfl
  map_add' := by
    intros
    ext
    dsimp only
    exact mul_add _ _ _
  map_mul' f g := by
    ext
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    apply sum_congr rfl
    simp only [coeff_mk, Prod.forall, mem_antidiagonal]
    intro b c H
    rw [← H, pow_add, mul_mul_mul_comm]

@[simp]
theorem coeff_rescale (f : R⟦X⟧) (a : R) (n : ℕ) :
#print axioms coeff_rescale
    coeff n (rescale a f) = a ^ n * coeff n f :=
  coeff_mk n (fun n ↦ a ^ n * coeff n f)

@[simp]
theorem rescale_zero : rescale 0 = (C (R := R)).comp constantCoeff := by
#print axioms rescale_zero
  ext x n
  simp only [Function.comp_apply, RingHom.coe_comp, rescale, RingHom.coe_mk,
    coeff_C]
  split_ifs with h <;> simp [h]

theorem rescale_zero_apply (f : R⟦X⟧) : rescale 0 f = C (constantCoeff f) := by simp
#print axioms rescale_zero_apply

@[simp]
theorem rescale_one : rescale 1 = RingHom.id R⟦X⟧ := by
#print axioms rescale_one
  ext
  simp [coeff_rescale]

theorem rescale_mk (f : ℕ → R) (a : R) : rescale a (mk f) = mk fun n : ℕ => a ^ n * f n := by
#print axioms rescale_mk
  ext
  rw [coeff_rescale, coeff_mk, coeff_mk]

theorem rescale_rescale (f : R⟦X⟧) (a b : R) :
#print axioms rescale_rescale
    rescale b (rescale a f) = rescale (a * b) f := by
  ext n
  simp_rw [coeff_rescale]
  rw [mul_pow, mul_comm _ (b ^ n), mul_assoc]

theorem rescale_mul (a b : R) : rescale (a * b) = (rescale b).comp (rescale a) := by
#print axioms rescale_mul
  ext
  simp [← rescale_rescale]

end CommSemiring

section CommSemiring

open Finset.HasAntidiagonal Finset

variable {R : Type*} [CommSemiring R] {ι : Type*}

/-- Coefficients of a product of power series -/
theorem coeff_prod [DecidableEq ι] (f : ι → PowerSeries R) (d : ℕ) (s : Finset ι) :
#print axioms coeff_prod
    coeff d (∏ j ∈ s, f j) = ∑ l ∈ finsuppAntidiag s d, ∏ i ∈ s, coeff (l i) (f i) := by
  simp only [coeff]
  rw [MvPowerSeries.coeff_prod, ← AddEquiv.finsuppUnique_symm d, ← mapRange_finsuppAntidiag_eq,
    sum_map, sum_congr rfl]
  intro x _
  apply prod_congr rfl
  intro i _
  congr 2
  simp only [AddEquiv.toEquiv_eq_coe, Finsupp.mapRange.addEquiv_toEquiv, AddEquiv.toEquiv_symm,
    Equiv.coe_toEmbedding, Finsupp.mapRange.equiv_apply, AddEquiv.coe_toEquiv_symm,
    Finsupp.mapRange_apply, AddEquiv.finsuppUnique_symm]

theorem prod_monomial (f : ι → ℕ) (g : ι → R) (s : Finset ι) :
#print axioms prod_monomial
    ∏ i ∈ s, monomial (f i) (g i) = monomial (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  simpa [monomial, Finsupp.single_finset_sum] using
    MvPowerSeries.prod_monomial (fun i ↦ Finsupp.single () (f i)) g s

theorem monomial_pow (m : ℕ) (a : R) (n : ℕ) : (monomial m a) ^ n = monomial (n * m) (a ^ n) := by
#print axioms monomial_pow
  simpa [monomial] using MvPowerSeries.monomial_pow (Finsupp.single () m) a n

/-- The `n`-th coefficient of the `k`-th power of a power series. -/
lemma coeff_pow (k n : ℕ) (φ : R⟦X⟧) :
#print axioms coeff_pow
    coeff n (φ ^ k) = ∑ l ∈ finsuppAntidiag (range k) n, ∏ i ∈ range k, coeff (l i) φ := by
  have h₁ (i : ℕ) : Function.const ℕ φ i = φ := rfl
  have h₂ (i : ℕ) : ∏ j ∈ range i, Function.const ℕ φ j = φ ^ i := by
    apply prod_range_induction (fun _ => φ) (fun i => φ ^ i) rfl i (fun _ => congrFun rfl)
  rw [← h₂, ← h₁ k]
  apply coeff_prod (f := Function.const ℕ φ) (d := n) (s := range k)

/-- First coefficient of the product of two power series. -/
lemma coeff_one_mul (φ ψ : R⟦X⟧) : coeff 1 (φ * ψ) =
#print axioms coeff_one_mul
    coeff 1 φ * constantCoeff ψ + coeff 1 ψ * constantCoeff φ := by
  have : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by exact rfl
  rw [coeff_mul, this, Finset.sum_insert, Finset.sum_singleton, coeff_zero_eq_constantCoeff,
    mul_comm, add_comm]
  simp

/-- First coefficient of the `n`-th power of a power series. -/
lemma coeff_one_pow (n : ℕ) (φ : R⟦X⟧) :
#print axioms coeff_one_pow
    coeff 1 (φ ^ n) = n * coeff 1 φ * (constantCoeff φ) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with (rfl | hn)
  · simp
  induction n with
  | zero => lia
  | succ n' ih =>
      have h₁ (m : ℕ) : φ ^ (m + 1) = φ ^ m * φ := by exact rfl
      have h₂ : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by exact rfl
      rw [h₁, coeff_mul, h₂, Finset.sum_insert, Finset.sum_singleton]
      · simp only [coeff_zero_eq_constantCoeff, map_pow, Nat.cast_add, Nat.cast_one,
          add_tsub_cancel_right]
        have h₀ : n' = 0 ∨ 1 ≤ n' := by lia
        rcases h₀ with h' | h'
        · by_contra h''
          rw [h'] at h''
          simp only [pow_zero, one_mul, coeff_one, one_ne_zero, ↓reduceIte, zero_mul, add_zero,
            mul_one] at h''
          norm_num at h''
        · rw [ih]
          · conv => lhs; arg 2; rw [mul_comm, ← mul_assoc]
            move_mul [← constantCoeff φ ^ (n' - 1)]
            conv => enter [1, 2, 1, 1, 2]; rw [← pow_one (a := constantCoeff φ)]
            rw [← pow_add (a := constantCoeff φ)]
            conv => enter [1, 2, 1, 1]; rw [Nat.sub_add_cancel h']
            ring
          exact h'
      · decide

end CommSemiring

section CommRing

variable {A : Type*} [CommRing A]

theorem not_isField : ¬IsField A⟦X⟧ := by
#print axioms not_isField
  by_cases hA : Subsingleton A
  · exact not_isField_of_subsingleton _
  · nontriviality A
    rw [Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top]
    use Ideal.span {X}
    constructor
    · rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
      exact X_ne_zero
    · rw [lt_top_iff_ne_top, Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton,
        X_dvd_iff, constantCoeff_one]
      exact one_ne_zero

@[simp]
theorem rescale_X (a : A) : rescale a X = C a * X := by
#print axioms rescale_X
  ext
  simp only [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h <;> simp [h]

theorem rescale_neg_one_X : rescale (-1 : A) X = -X := by
#print axioms rescale_neg_one_X
  rw [rescale_X, map_neg, map_one, neg_one_mul]

/-- The ring homomorphism taking a power series `f(X)` to `f(-X)`. -/
noncomputable def evalNegHom : A⟦X⟧ →+* A⟦X⟧ :=
  rescale (-1 : A)

@[simp]
theorem evalNegHom_X : evalNegHom (X : A⟦X⟧) = -X :=
#print axioms evalNegHom_X
  rescale_neg_one_X

end CommRing

section Algebra

variable {A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

theorem C_eq_algebraMap {r : R} : C r = (algebraMap R R⟦X⟧) r :=
#print axioms C_eq_algebraMap
  rfl

theorem algebraMap_apply {r : R} : algebraMap R A⟦X⟧ r = C (algebraMap R A r) :=
#print axioms algebraMap_apply
  MvPowerSeries.algebraMap_apply

instance [Nontrivial R] : Nontrivial (Subalgebra R R⟦X⟧) :=
  { inferInstanceAs <| Nontrivial <| Subalgebra R <| MvPowerSeries Unit R with }

/-- Change of coefficients in power series, as an `AlgHom` -/
def mapAlgHom (φ : A →ₐ[R] B) :
    PowerSeries A →ₐ[R] PowerSeries B :=
  MvPowerSeries.mapAlgHom φ

theorem mapAlgHom_apply (φ : A →ₐ[R] B) (f : A⟦X⟧) :
#print axioms mapAlgHom_apply
    mapAlgHom φ f = f.map φ :=
  MvPowerSeries.mapAlgHom_apply φ f

end Algebra

end PowerSeries

namespace Polynomial

open Finsupp Polynomial

section Semiring
variable {R : Type*} [Semiring R] (φ ψ : R[X])

/-- The natural inclusion from polynomials into formal power series. -/
@[coe]
def toPowerSeries : R[X] → PowerSeries R := fun φ =>
  PowerSeries.mk fun n => coeff φ n

/-- The natural inclusion from polynomials into formal power series. -/
instance coeToPowerSeries : Coe R[X] (PowerSeries R) :=
  ⟨toPowerSeries⟩

theorem coe_def : (φ : PowerSeries R) = PowerSeries.mk (coeff φ) :=
#print axioms coe_def
  rfl

@[simp, norm_cast]
theorem coeff_coe (n) : PowerSeries.coeff n φ = coeff φ n :=
#print axioms coeff_coe
  congr_arg (coeff φ) Finsupp.single_eq_same

@[simp, norm_cast]
theorem coe_monomial (n : ℕ) (a : R) :
#print axioms coe_monomial
    (monomial n a : PowerSeries R) = PowerSeries.monomial n a := by
  ext
  simp [coeff_coe, PowerSeries.coeff_monomial, Polynomial.coeff_monomial, eq_comm]

@[simp, norm_cast]
theorem coe_zero : ((0 : R[X]) : PowerSeries R) = 0 :=
#print axioms coe_zero
  rfl

@[simp, norm_cast]
theorem coe_one : ((1 : R[X]) : PowerSeries R) = 1 := by
#print axioms coe_one
  have := coe_monomial 0 (1 : R)
  rwa [PowerSeries.monomial_zero_eq_C_apply] at this

@[simp, norm_cast]
theorem coe_add : ((φ + ψ : R[X]) : PowerSeries R) = φ + ψ := by
#print axioms coe_add
  ext
  simp

@[simp, norm_cast]
theorem coe_mul : ((φ * ψ : R[X]) : PowerSeries R) = φ * ψ :=
#print axioms coe_mul
  PowerSeries.ext fun n => by simp only [coeff_coe, PowerSeries.coeff_mul, coeff_mul]

@[simp, norm_cast]
lemma coe_smul (φ : R[X]) (r : R) :
#print axioms coe_smul
    (r • φ : Polynomial R) = r • (φ : PowerSeries R) := rfl

@[simp, norm_cast]
theorem coe_C (a : R) : ((C a : R[X]) : PowerSeries R) = PowerSeries.C a := by
#print axioms coe_C
  have := coe_monomial 0 a
  rwa [PowerSeries.monomial_zero_eq_C_apply] at this

@[simp, norm_cast]
theorem coe_X : ((X : R[X]) : PowerSeries R) = PowerSeries.X :=
#print axioms coe_X
  coe_monomial _ _

@[simp]
lemma polynomial_map_coe {U V : Type*} [CommSemiring U] [CommSemiring V] {φ : U →+* V}
#print axioms polynomial_map_coe
    {f : Polynomial U} : Polynomial.map φ f = PowerSeries.map φ f := by
  ext
  simp

@[simp]
theorem constantCoeff_coe : PowerSeries.constantCoeff φ = φ.coeff 0 :=
#print axioms constantCoeff_coe
  rfl

variable (R)

theorem coe_injective : Function.Injective ((↑) : R[X] → PowerSeries R) := fun x y h => by
#print axioms coe_injective
  ext
  simp_rw [← coeff_coe, h]

variable {R φ ψ}

@[simp, norm_cast]
theorem coe_inj : (φ : PowerSeries R) = ψ ↔ φ = ψ :=
#print axioms coe_inj
  (coe_injective R).eq_iff

@[simp]
theorem coe_eq_zero_iff : (φ : PowerSeries R) = 0 ↔ φ = 0 := by rw [← coe_zero, coe_inj]
#print axioms coe_eq_zero_iff

@[simp]
theorem coe_eq_one_iff : (φ : PowerSeries R) = 1 ↔ φ = 1 := by rw [← coe_one, coe_inj]
#print axioms coe_eq_one_iff

/-- The coercion from polynomials to power series
as a ring homomorphism.
-/
def coeToPowerSeries.ringHom : R[X] →+* PowerSeries R where
  toFun := (↑)
  map_zero' := coe_zero
  map_one' := coe_one
  map_add' := coe_add
  map_mul' := coe_mul

@[simp]
theorem coeToPowerSeries.ringHom_apply : coeToPowerSeries.ringHom φ = φ :=
#print axioms coeToPowerSeries.ringHom_apply
  rfl

@[simp, norm_cast]
theorem coe_pow (n : ℕ) : ((φ ^ n : R[X]) : PowerSeries R) = (φ : PowerSeries R) ^ n :=
#print axioms coe_pow
  coeToPowerSeries.ringHom.map_pow _ _

theorem eval₂_C_X_eq_coe : φ.eval₂ PowerSeries.C PowerSeries.X = ↑φ := by
  nth_rw 2 [← eval₂_C_X (p := φ)]
  rw [← coeToPowerSeries.ringHom_apply, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intros
  rw [map_mul, map_pow, coeToPowerSeries.ringHom_apply,
    coeToPowerSeries.ringHom_apply, coe_C, coe_X]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] (φ ψ : R[X])

theorem _root_.MvPolynomial.toMvPowerSeries_pUnitAlgEquiv {f : MvPolynomial PUnit R} :
#print axioms _root_.MvPolynomial.toMvPowerSeries_pUnitAlgEquiv
    (f.toMvPowerSeries : PowerSeries R) = (f.pUnitAlgEquiv R).toPowerSeries := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    --Note: this `have` should be a generic `simp` lemma for a `Unique` type with `()` replaced
    --by any element.
    have : single () (d ()) = d := by ext; simp
    simp only [MvPolynomial.coe_monomial, MvPolynomial.pUnitAlgEquiv_monomial,
      Polynomial.coe_monomial, PowerSeries.monomial, this]
  | add f g hf hg => simp [hf, hg]

theorem pUnitAlgEquiv_symm_toPowerSeries {f : Polynomial R} :
#print axioms pUnitAlgEquiv_symm_toPowerSeries
    ((f.toPowerSeries) : MvPowerSeries PUnit R)
      = ((MvPolynomial.pUnitAlgEquiv R).symm f).toMvPowerSeries := by
  set g := (MvPolynomial.pUnitAlgEquiv R).symm f
  have : f = MvPolynomial.pUnitAlgEquiv R g := by simp only [g, AlgEquiv.apply_symm_apply]
  rw [this, MvPolynomial.toMvPowerSeries_pUnitAlgEquiv]

variable (A : Type*) [Semiring A] [Algebra R A]

/-- The coercion from polynomials to power series
as an algebra homomorphism.
-/
def coeToPowerSeries.algHom : R[X] →ₐ[R] PowerSeries A :=
  { (PowerSeries.map (algebraMap R A)).comp coeToPowerSeries.ringHom with
    commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }

@[simp]
theorem coeToPowerSeries.algHom_apply :
#print axioms coeToPowerSeries.algHom_apply
    coeToPowerSeries.algHom A φ = PowerSeries.map (algebraMap R A) ↑φ :=
  rfl

end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]

@[simp, norm_cast]
lemma coe_neg (p : R[X]) : ((-p : R[X]) : PowerSeries R) = -p :=
#print axioms coe_neg
  coeToPowerSeries.ringHom.map_neg p

@[simp, norm_cast]
lemma coe_sub (p q : R[X]) : ((p - q : R[X]) : PowerSeries R) = p - q :=
#print axioms coe_sub
  coeToPowerSeries.ringHom.map_sub p q

end CommRing

end Polynomial

namespace PowerSeries

section Algebra

open Polynomial

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (f : R⟦X⟧)

instance algebraPolynomial : Algebra R[X] A⟦X⟧ :=
  RingHom.toAlgebra (Polynomial.coeToPowerSeries.algHom A).toRingHom

instance algebraPowerSeries : Algebra R⟦X⟧ A⟦X⟧ :=
  (map (algebraMap R A)).toAlgebra

-- see Note [lower instance priority]
instance (priority := 100) algebraPolynomial' {A : Type*} [CommSemiring A] [Algebra R A[X]] :
    Algebra R A⟦X⟧ :=
  RingHom.toAlgebra <| Polynomial.coeToPowerSeries.ringHom.comp (algebraMap R A[X])

variable (A)

theorem algebraMap_apply' (p : R[X]) : algebraMap R[X] A⟦X⟧ p = map (algebraMap R A) p :=
#print axioms algebraMap_apply
  rfl

theorem algebraMap_apply'' :
#print axioms algebraMap_apply
    algebraMap R⟦X⟧ A⟦X⟧ f = map (algebraMap R A) f :=
  rfl

end Algebra

end PowerSeries

end

#print axioms coeff
#print axioms monomial
#print axioms coeff_def
#print axioms ext
#print axioms forall_coeff_eq_zero
#print axioms mk
#print axioms coeff_mk
#print axioms coeff_monomial
#print axioms monomial_eq_mk
#print axioms coeff_monomial_same
#print axioms coeff_comp_monomial
#print axioms monomial_mul_monomial
#print axioms constantCoeff
#print axioms C
#print axioms X
#print axioms commute_X
#print axioms X_mul
#print axioms commute_X_pow
#print axioms X_pow_mul
#print axioms coeff_zero_eq_constantCoeff
#print axioms coeff_zero_eq_constantCoeff_apply
#print axioms monomial_zero_eq_C
#print axioms monomial_zero_eq_C_apply
#print axioms coeff_C
#print axioms coeff_zero_C
#print axioms coeff_ne_zero_C
#print axioms coeff_succ_C
#print axioms C_injective
#print axioms subsingleton_iff
#print axioms X_eq
#print axioms coeff_X
#print axioms coeff_zero_X
#print axioms coeff_one_X
#print axioms X_ne_zero
#print axioms X_pow_eq
#print axioms coeff_X_pow
#print axioms coeff_X_pow_self
#print axioms coeff_one
#print axioms coeff_zero_one
#print axioms coeff_mul
#print axioms coeff_mul_C
#print axioms coeff_C_mul
#print axioms coeff_smul
#print axioms constantCoeff_smul
#print axioms smul_eq_C_mul
#print axioms coeff_succ_mul_X
#print axioms coeff_succ_X_mul
#print axioms mul_X_cancel
#print axioms mul_X_injective
#print axioms mul_X_inj
#print axioms X_mul_cancel
#print axioms X_mul_injective
#print axioms X_mul_inj
#print axioms constantCoeff_C
#print axioms constantCoeff_comp_C
#print axioms constantCoeff_zero
#print axioms constantCoeff_one
#print axioms constantCoeff_X
#print axioms constantCoeff_mk
#print axioms coeff_zero_mul_X
#print axioms coeff_zero_X_mul
#print axioms constantCoeff_surj
#print axioms coeff_C_mul_X_pow
#print axioms coeff_mul_X_pow
#print axioms coeff_X_pow_mul
#print axioms mul_X_pow_cancel
#print axioms mul_X_pow_injective
#print axioms mul_X_pow_inj
#print axioms X_pow_mul_cancel
#print axioms X_pow_mul_injective
#print axioms X_pow_mul_inj
#print axioms coeff_mul_X_pow'
#print axioms coeff_X_pow_mul'
#print axioms isUnit_constantCoeff
#print axioms eq_shift_mul_X_add_const
#print axioms eq_X_mul_shift_add_const
#print axioms map
#print axioms map_id
#print axioms map_comp
#print axioms coeff_map
#print axioms map_C
#print axioms map_X
#print axioms map_surjective
#print axioms map_injective
#print axioms map_eq_zero
#print axioms X_pow_dvd_iff
#print axioms X_dvd_iff
#print axioms toSubring
#print axioms coeff_toSubring
#print axioms constantCoeff_toSubring
#print axioms map_toSubring
#print axioms rescale
#print axioms coeff_rescale
#print axioms rescale_zero
#print axioms rescale_zero_apply
#print axioms rescale_one
#print axioms rescale_mk
#print axioms rescale_rescale
#print axioms rescale_mul
#print axioms coeff_prod
#print axioms prod_monomial
#print axioms monomial_pow
#print axioms coeff_pow
#print axioms coeff_one_mul
#print axioms coeff_one_pow
#print axioms not_isField
#print axioms rescale_X
#print axioms rescale_neg_one_X
#print axioms evalNegHom
#print axioms evalNegHom_X
#print axioms C_eq_algebraMap
#print axioms algebraMap_apply
#print axioms mapAlgHom
#print axioms mapAlgHom_apply
#print axioms toPowerSeries
#print axioms coeToPowerSeries
#print axioms coe_def
#print axioms coeff_coe
#print axioms coe_monomial
#print axioms coe_zero
#print axioms coe_one
#print axioms coe_add
#print axioms coe_mul
#print axioms coe_smul
#print axioms coe_C
#print axioms coe_X
#print axioms polynomial_map_coe
#print axioms constantCoeff_coe
#print axioms coe_injective
#print axioms coe_inj
#print axioms coe_eq_zero_iff
#print axioms coe_eq_one_iff
#print axioms coeToPowerSeries.ringHom
#print axioms coeToPowerSeries.ringHom_apply
#print axioms coe_pow
#print axioms eval
#print axioms _root_.MvPolynomial.toMvPowerSeries_pUnitAlgEquiv
#print axioms pUnitAlgEquiv_symm_toPowerSeries
#print axioms coeToPowerSeries.algHom
#print axioms coeToPowerSeries.algHom_apply
#print axioms coe_neg
#print axioms coe_sub
#print axioms algebraPolynomial
#print axioms algebraPowerSeries
#print axioms algebraMap_apply'
#print axioms algebraMap_apply''
