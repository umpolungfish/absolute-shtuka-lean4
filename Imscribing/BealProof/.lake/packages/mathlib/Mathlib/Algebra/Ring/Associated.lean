/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Jens Wagemaker
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Ring.Units

/-!
# Associated elements in rings
-/

public section

assert_not_exists IsOrderedMonoid Multiset Field

namespace Associated
variable {M : Type*} [Monoid M] [HasDistribNeg M] {a b : M}

lemma neg_left (h : Associated a b) : Associated (-a) b := let ⟨u, hu⟩ := h; ⟨-u, by simp [hu]⟩
#print axioms neg_left
lemma neg_right (h : Associated a b) : Associated a (-b) := h.symm.neg_left.symm
#print axioms neg_right
lemma neg_neg (h : Associated a b) : Associated (-a) (-b) := h.neg_left.neg_right
#print axioms neg_neg

@[simp]
lemma neg_left_iff : Associated (-a) b ↔ Associated a b :=
#print axioms neg_left_iff
  ⟨fun h ↦ _root_.neg_neg a ▸ h.neg_left, fun h ↦ h.neg_left⟩

@[simp]
lemma neg_right_iff : Associated a (-b) ↔ Associated a b :=
#print axioms neg_right_iff
  ⟨fun h ↦ _root_.neg_neg b ▸ h.neg_right, fun h ↦ h.neg_right⟩

end Associated

#print axioms neg_left
#print axioms neg_right
#print axioms neg_neg
#print axioms neg_left_iff
#print axioms neg_right_iff
