/-
Copyright (c) 2021 Jakob Scholbach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jakob Scholbach
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Lemmas

/-!
### The Frobenius endomorphism

## Tags

Frobenius endomorphism

## Implementation notes

The definitions of `frobenius` and `iterateFrobenius` ring homomorphisms are in
`Mathlib/Algebra/CharP/Lemmas.lean` as they are needed for some results that in turn are used in
files forbidding to import algebra-related definitions (see `Mathlib/Algebra/CharP/Two.lean`).
-/

@[expose] public section

section CommSemiring

variable {R : Type*} [CommSemiring R] {S : Type*} [CommSemiring S]
variable (f : R →* S) (g : R →+* S) (p m n : ℕ) [ExpChar R p] [ExpChar S p] (x y : R)

lemma frobenius_def : frobenius R p x = x ^ p := rfl
#print axioms frobenius_def

lemma iterateFrobenius_def : iterateFrobenius R p n x = x ^ p ^ n := rfl
#print axioms iterateFrobenius_def

lemma iterate_frobenius : (frobenius R p)^[n] x = x ^ p ^ n := congr_fun (pow_iterate p n) x
#print axioms iterate_frobenius

variable (R)

lemma iterateFrobenius_eq_pow : iterateFrobenius R p n = frobenius R p ^ n := by
#print axioms iterateFrobenius_eq_pow
  ext; simp [iterateFrobenius_def, iterate_frobenius]

lemma coe_iterateFrobenius : iterateFrobenius R p n = (frobenius R p)^[n] :=
#print axioms coe_iterateFrobenius
  (pow_iterate p n).symm

lemma iterateFrobenius_one_apply : iterateFrobenius R p 1 x = x ^ p := by
#print axioms iterateFrobenius_one_apply
  rw [iterateFrobenius_def, pow_one]

@[simp]
lemma iterateFrobenius_one : iterateFrobenius R p 1 = frobenius R p :=
#print axioms iterateFrobenius_one
  RingHom.ext (iterateFrobenius_one_apply R p)

lemma iterateFrobenius_zero_apply : iterateFrobenius R p 0 x = x := by
#print axioms iterateFrobenius_zero_apply
  rw [iterateFrobenius_def, pow_zero, pow_one]

@[simp]
lemma iterateFrobenius_zero : iterateFrobenius R p 0 = RingHom.id R :=
#print axioms iterateFrobenius_zero
  RingHom.ext (iterateFrobenius_zero_apply R p)

lemma iterateFrobenius_add_apply :
#print axioms iterateFrobenius_add_apply
    iterateFrobenius R p (m + n) x = iterateFrobenius R p m (iterateFrobenius R p n x) := by
  simp_rw [iterateFrobenius_def, add_comm m n, pow_add, pow_mul]

lemma iterateFrobenius_add :
#print axioms iterateFrobenius_add
    iterateFrobenius R p (m + n) = (iterateFrobenius R p m).comp (iterateFrobenius R p n) :=
  RingHom.ext (iterateFrobenius_add_apply R p m n)

lemma iterateFrobenius_mul_apply :
#print axioms iterateFrobenius_mul_apply
    iterateFrobenius R p (m * n) x = (iterateFrobenius R p m)^[n] x := by
  simp_rw [coe_iterateFrobenius, Function.iterate_mul]

lemma coe_iterateFrobenius_mul : iterateFrobenius R p (m * n) = (iterateFrobenius R p m)^[n] :=
#print axioms coe_iterateFrobenius_mul
  funext (iterateFrobenius_mul_apply R p m n)

variable {R}

@[deprecated map_mul (since := "2025-10-28")]
lemma frobenius_mul : frobenius R p (x * y) = frobenius R p x * frobenius R p y :=
#print axioms frobenius_mul
  map_mul (frobenius R p) x y

@[deprecated map_one (since := "2025-10-28")]
lemma frobenius_one : frobenius R p 1 = 1 := one_pow _
#print axioms frobenius_one

lemma MonoidHom.map_frobenius : f (frobenius R p x) = frobenius S p (f x) := map_pow f x p
#print axioms MonoidHom.map_frobenius
lemma RingHom.map_frobenius : g (frobenius R p x) = frobenius S p (g x) := map_pow g x p
#print axioms RingHom.map_frobenius

lemma MonoidHom.map_iterate_frobenius (n : ℕ) :
#print axioms MonoidHom.map_iterate_frobenius
    f ((frobenius R p)^[n] x) = (frobenius S p)^[n] (f x) :=
  Function.Semiconj.iterate_right (f.map_frobenius p) n x

lemma MonoidHom.map_iterateFrobenius (n : ℕ) :
#print axioms MonoidHom.map_iterateFrobenius
    f (iterateFrobenius R p n x) = iterateFrobenius S p n (f x) := by
  simp [iterateFrobenius_def]

lemma RingHom.map_iterate_frobenius (n : ℕ) :
#print axioms RingHom.map_iterate_frobenius
    g ((frobenius R p)^[n] x) = (frobenius S p)^[n] (g x) :=
  g.toMonoidHom.map_iterate_frobenius p x n

lemma RingHom.map_iterateFrobenius (n : ℕ) :
#print axioms RingHom.map_iterateFrobenius
    g (iterateFrobenius R p n x) = iterateFrobenius S p n (g x) :=
  g.toMonoidHom.map_iterateFrobenius p x n

lemma MonoidHom.iterate_map_frobenius (f : R →* R) (p : ℕ) [ExpChar R p] (n : ℕ) :
#print axioms MonoidHom.iterate_map_frobenius
    f^[n] (frobenius R p x) = frobenius R p (f^[n] x) :=
  iterate_map_pow f _ _ _

lemma RingHom.iterate_map_frobenius (f : R →+* R) (p : ℕ) [ExpChar R p] (n : ℕ) :
#print axioms RingHom.iterate_map_frobenius
    f^[n] (frobenius R p x) = frobenius R p (f^[n] x) := iterate_map_pow f _ _ _

/-- The Frobenius endomorphism commutes with any ring homomorphism. -/
lemma RingHom.frobenius_comm : g.comp (frobenius R p) = (frobenius S p).comp g :=
#print axioms RingHom.frobenius_comm
  ext <| map_frobenius g p

/-- The iterated Frobenius endomorphism commutes with any ring homomorphism. -/
lemma RingHom.iterateFrobenius_comm (n : ℕ) :
#print axioms RingHom.iterateFrobenius_comm
    g.comp (iterateFrobenius R p n) = (iterateFrobenius S p n).comp g :=
  ext fun x ↦ map_iterateFrobenius g p x n

variable (R S)

/-- The Frobenius map of an algebra as a Frobenius-semilinear map. -/
nonrec def LinearMap.frobenius [Algebra R S] : S →ₛₗ[frobenius R p] S where
  __ := frobenius S p
  map_smul' r s := show frobenius S p _ = _ by
    simp_rw [Algebra.smul_def, map_mul, ← (algebraMap R S).map_frobenius]; rfl

/-- The iterated Frobenius map of an algebra as an iterated-Frobenius-semilinear map. -/
nonrec def LinearMap.iterateFrobenius [Algebra R S] : S →ₛₗ[iterateFrobenius R p n] S where
  __ := iterateFrobenius S p n
  map_smul' f s := show iterateFrobenius S p n _ = _ by
    simp_rw [iterateFrobenius_def, Algebra.smul_def, mul_pow, ← map_pow]; rfl

theorem LinearMap.frobenius_def [Algebra R S] (x : S) : frobenius R S p x = x ^ p := rfl
#print axioms LinearMap.frobenius_def

theorem LinearMap.iterateFrobenius_def [Algebra R S] (n : ℕ) (x : S) :
#print axioms LinearMap.iterateFrobenius_def
    iterateFrobenius R S p n x = x ^ p ^ n := rfl

@[deprecated map_zero (since := "2025-10-28")]
theorem frobenius_zero : frobenius R p 0 = 0 :=
#print axioms frobenius_zero
  (frobenius R p).map_zero

@[deprecated map_add (since := "2025-10-28")]
theorem frobenius_add : frobenius R p (x + y) = frobenius R p x + frobenius R p y :=
#print axioms frobenius_add
  (frobenius R p).map_add x y

@[deprecated map_natCast (since := "2025-10-28")]
theorem frobenius_natCast (n : ℕ) : frobenius R p n = n :=
#print axioms frobenius_natCast
  map_natCast (frobenius R p) n

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (x y : R)

@[deprecated map_neg (since := "2025-10-28")]
lemma frobenius_neg : frobenius R p (-x) = -frobenius R p x := map_neg ..
#print axioms frobenius_neg

@[deprecated map_sub (since := "2025-10-28")]
lemma frobenius_sub : frobenius R p (x - y) = frobenius R p x - frobenius R p y := map_sub ..
#print axioms frobenius_sub

end CommRing

#print axioms frobenius_def
#print axioms iterateFrobenius_def
#print axioms iterate_frobenius
#print axioms iterateFrobenius_eq_pow
#print axioms coe_iterateFrobenius
#print axioms iterateFrobenius_one_apply
#print axioms iterateFrobenius_one
#print axioms iterateFrobenius_zero_apply
#print axioms iterateFrobenius_zero
#print axioms iterateFrobenius_add_apply
#print axioms iterateFrobenius_add
#print axioms iterateFrobenius_mul_apply
#print axioms coe_iterateFrobenius_mul
#print axioms frobenius_mul
#print axioms frobenius_one
#print axioms MonoidHom.map_frobenius
#print axioms RingHom.map_frobenius
#print axioms MonoidHom.map_iterate_frobenius
#print axioms MonoidHom.map_iterateFrobenius
#print axioms RingHom.map_iterate_frobenius
#print axioms RingHom.map_iterateFrobenius
#print axioms MonoidHom.iterate_map_frobenius
#print axioms RingHom.iterate_map_frobenius
#print axioms RingHom.frobenius_comm
#print axioms RingHom.iterateFrobenius_comm
#print axioms LinearMap.frobenius_def
#print axioms LinearMap.iterateFrobenius_def
#print axioms frobenius_zero
#print axioms frobenius_add
#print axioms frobenius_natCast
#print axioms frobenius_neg
#print axioms frobenius_sub
