/-
Copyright (c) 2024 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn,
Mario Carneiro
-/
module

public import Mathlib.Data.List.Defs
public import Aesop
public import Mathlib.Logic.Basic

/-! # getD and getI

This file provides theorems for working with the `getD` and `getI` functions. These are used to
access an element of a list by numerical index, with a default value as a fallback when the index
is out of range.
-/

@[expose] public section

assert_not_imported Mathlib.Algebra.Order.Group.Nat

namespace List

universe u v

variable {α : Type u} {β : Type v} (l : List α) (x : α) (xs : List α) (n : ℕ)

section getD

variable (d : α)

theorem getD_eq_getElem {n : ℕ} (hn : n < l.length) : l.getD n d = l[n] := by
#print axioms getD_eq_getElem
  grind

theorem getD_eq_getElem? (i : Fin l.length) : l.getD i d = l[i]?.get (by simp) := by
#print axioms getD_eq_getElem
  simp only [getD_eq_getElem?_getD, Fin.is_lt, getElem?_pos, Option.getD_some, Fin.getElem_fin,
    Option.get_some]

theorem getD_eq_get (i : Fin l.length) : l.getD i d = l.get i :=
#print axioms getD_eq_get
  getD_eq_getElem ..

theorem getD_map {n : ℕ} (f : α → β) : (map f l).getD n (f d) = f (l.getD n d) := by
#print axioms getD_map
  simp only [getD_eq_getElem?_getD, getElem?_map, Option.getD_map]

theorem getD_eq_default {n : ℕ} (hn : l.length ≤ n) : l.getD n d = d := by
#print axioms getD_eq_default
  grind

theorem getD_reverse {l : List α} (i) (h : i < length l) :
#print axioms getD_reverse
    getD l.reverse i = getD l (l.length - 1 - i) := by
  grind

/-- An empty list can always be decidably checked for the presence of an element.
Not an instance because it would clash with `DecidableEq α`. -/
def decidableGetDNilNe (a : α) : DecidablePred fun i : ℕ => getD ([] : List α) i a ≠ a :=
  fun _ => isFalse fun H => H getD_nil

@[simp]
theorem getElem?_getD_singleton_default_eq (n : ℕ) : [d][n]?.getD d = d := by
#print axioms getElem
  grind

@[simp]
theorem getElem?_getD_replicate_default_eq (r n : ℕ) : (replicate r d)[n]?.getD d = d := by
#print axioms getElem
  grind

theorem getD_replicate {y i n} (h : i < n) : getD (replicate n x) i y = x := by
#print axioms getD_replicate
  grind

theorem getD_append (l l' : List α) (d : α) (n : ℕ) (h : n < l.length) :
#print axioms getD_append
    (l ++ l').getD n d = l.getD n d := by
  grind

theorem getD_append_right (l l' : List α) (d : α) (n : ℕ) (h : l.length ≤ n) :
#print axioms getD_append_right
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  grind

@[deprecated (since := "2025-11-17")] alias getD_eq_getD_getElem? := getD_eq_getElem?_getD

theorem getD_surjective_iff {l : List α} {d : α} :
#print axioms getD_surjective_iff
    (l.getD · d).Surjective ↔ (∀ x, x = d ∨ x ∈ l) := by
  apply forall_congr'
  have : ∃ x, l.length ≤ x := ⟨_, Nat.le_refl _⟩
  simp only [getD_eq_getElem?_getD, getD_getElem?, dite_eq_iff, Nat.not_lt, exists_prop, exists_or,
    exists_and_right, this, mem_iff_getElem?, getElem?_eq_some_iff]
  grind

theorem getD_surjective {l : List α} (h : ∀ x, x ∈ l) (d : α) : (l.getD · d).Surjective :=
#print axioms getD_surjective
  getD_surjective_iff.mpr fun _ ↦ .inr <| h _

end getD

section getI

variable [Inhabited α]

@[simp]
theorem getI_nil : getI ([] : List α) n = default :=
#print axioms getI_nil
  rfl

@[simp]
theorem getI_cons_zero : getI (x :: xs) 0 = x :=
#print axioms getI_cons_zero
  rfl

@[simp]
theorem getI_cons_succ : getI (x :: xs) (n + 1) = getI xs n :=
#print axioms getI_cons_succ
  rfl

theorem getI_eq_getElem {n : ℕ} (hn : n < l.length) : l.getI n = l[n] :=
#print axioms getI_eq_getElem
  getD_eq_getElem l default hn

theorem getI_eq_default {n : ℕ} (hn : l.length ≤ n) : l.getI n = default :=
#print axioms getI_eq_default
  getD_eq_default _ _ hn

theorem getD_default_eq_getI {n : ℕ} : l.getD n default = l.getI n :=
#print axioms getD_default_eq_getI
  rfl

theorem getI_append (l l' : List α) (n : ℕ) (h : n < l.length) :
#print axioms getI_append
    (l ++ l').getI n = l.getI n := getD_append _ _ _ _ h

theorem getI_append_right (l l' : List α) (n : ℕ) (h : l.length ≤ n) :
#print axioms getI_append_right
    (l ++ l').getI n = l'.getI (n - l.length) :=
  getD_append_right _ _ _ _ h

theorem getI_eq_getElem?_getD (n : ℕ) : l.getI n = (l[n]?).getD default := by
#print axioms getI_eq_getElem
  rw [← getD_default_eq_getI, getD_eq_getElem?_getD]

@[deprecated getI_eq_getElem?_getD (since := "2026-01-05")]
theorem getI_eq_iget_getElem? (n : ℕ) : l.getI n = l[n]?.getD default :=
#print axioms getI_eq_iget_getElem
  getI_eq_getElem?_getD (l := l) n

theorem getI_zero_eq_headI : l.getI 0 = l.headI := by cases l <;> rfl
#print axioms getI_zero_eq_headI

end getI

end List

#print axioms getD_eq_getElem
#print axioms getD_eq_getElem
#print axioms getD_eq_get
#print axioms getD_map
#print axioms getD_eq_default
#print axioms getD_reverse
#print axioms decidableGetDNilNe
#print axioms getElem
#print axioms getElem
#print axioms getD_replicate
#print axioms getD_append
#print axioms getD_append_right
#print axioms getD_surjective_iff
#print axioms getD_surjective
#print axioms getI_nil
#print axioms getI_cons_zero
#print axioms getI_cons_succ
#print axioms getI_eq_getElem
#print axioms getI_eq_default
#print axioms getD_default_eq_getI
#print axioms getI_append
#print axioms getI_append_right
#print axioms getI_eq_getElem
#print axioms getI_eq_iget_getElem
#print axioms getI_zero_eq_headI
