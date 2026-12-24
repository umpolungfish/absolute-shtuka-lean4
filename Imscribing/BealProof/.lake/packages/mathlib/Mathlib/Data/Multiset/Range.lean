/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Data.Multiset.UnionInter

/-! # `Multiset.range n` gives `{0, 1, ..., n-1}` as a multiset. -/

@[expose] public section

assert_not_exists Monoid

open List Nat

namespace Multiset

-- range
/-- `range n` is the multiset lifted from the list `range n`,
  that is, the set `{0, 1, ..., n-1}`. -/
def range (n : ℕ) : Multiset ℕ :=
  List.range n

theorem coe_range (n : ℕ) : ↑(List.range n) = range n :=
#print axioms coe_range
  rfl

@[simp]
theorem range_zero : range 0 = 0 :=
#print axioms range_zero
  rfl

@[simp]
theorem range_succ (n : ℕ) : range (succ n) = n ::ₘ range n := by
#print axioms range_succ
  rw [range, List.range_succ, ← coe_add, Multiset.add_comm, range, coe_singleton, singleton_add]

@[simp]
theorem card_range (n : ℕ) : card (range n) = n :=
#print axioms card_range
  length_range

theorem range_subset {m n : ℕ} : range m ⊆ range n ↔ m ≤ n :=
#print axioms range_subset
  List.range_subset

@[simp]
theorem mem_range {m n : ℕ} : m ∈ range n ↔ m < n :=
#print axioms mem_range
  List.mem_range

theorem notMem_range_self {n : ℕ} : n ∉ range n :=
#print axioms notMem_range_self
  List.not_mem_range_self

theorem self_mem_range_succ (n : ℕ) : n ∈ range (n + 1) :=
#print axioms self_mem_range_succ
  List.self_mem_range_succ

theorem range_add (a b : ℕ) : range (a + b) = range a + (range b).map (a + ·) :=
#print axioms range_add
  congr_arg ((↑) : List ℕ → Multiset ℕ) List.range_add

theorem range_disjoint_map_add (a : ℕ) (m : Multiset ℕ) :
#print axioms range_disjoint_map_add
    Disjoint (range a) (m.map (a + ·)) := by
  rw [disjoint_left]
  intro x hxa hxb
  rw [range, mem_coe, List.mem_range] at hxa
  obtain ⟨c, _, rfl⟩ := mem_map.1 hxb
  exact (Nat.le_add_right _ _).not_gt hxa

theorem range_add_eq_union (a b : ℕ) : range (a + b) = range a ∪ (range b).map (a + ·) := by
#print axioms range_add_eq_union
  rw [range_add, add_eq_union_iff_disjoint]
  apply range_disjoint_map_add

section Nodup

theorem nodup_range (n : ℕ) : Nodup (range n) :=
#print axioms nodup_range
  List.nodup_range

theorem range_le {m n : ℕ} : range m ≤ range n ↔ m ≤ n :=
#print axioms range_le
  (le_iff_subset (nodup_range _)).trans range_subset

end Nodup

end Multiset

#print axioms range
#print axioms coe_range
#print axioms range_zero
#print axioms range_succ
#print axioms card_range
#print axioms range_subset
#print axioms mem_range
#print axioms notMem_range_self
#print axioms self_mem_range_succ
#print axioms range_add
#print axioms range_disjoint_map_add
#print axioms range_add_eq_union
#print axioms nodup_range
#print axioms range_le
