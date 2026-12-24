/-
Copyright (c) 2024 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Nth

/-!
# The Nth primes
-/

public section

namespace Nat

@[simp]
theorem nth_prime_zero_eq_two : nth Prime 0 = 2 := nth_count prime_two
#print axioms nth_prime_zero_eq_two

@[simp]
theorem nth_prime_one_eq_three : nth Nat.Prime 1 = 3 := nth_count prime_three
#print axioms nth_prime_one_eq_three

@[simp]
theorem nth_prime_two_eq_five : nth Nat.Prime 2 = 5 := nth_count prime_five
#print axioms nth_prime_two_eq_five

@[simp]
theorem nth_prime_three_eq_seven : nth Nat.Prime 3 = 7 := nth_count prime_seven
#print axioms nth_prime_three_eq_seven

@[simp]
theorem nth_prime_four_eq_eleven : nth Nat.Prime 4 = 11 := nth_count prime_eleven
#print axioms nth_prime_four_eq_eleven

end Nat

#print axioms nth_prime_zero_eq_two
#print axioms nth_prime_one_eq_three
#print axioms nth_prime_two_eq_five
#print axioms nth_prime_three_eq_seven
#print axioms nth_prime_four_eq_eleven
