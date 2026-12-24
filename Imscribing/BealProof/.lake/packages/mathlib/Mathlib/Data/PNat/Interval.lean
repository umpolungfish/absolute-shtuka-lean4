/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.PNat.Defs

/-!
# Finite intervals of positive naturals

This file proves that `ℕ+` is a `LocallyFiniteOrder` and calculates the cardinality of its
intervals as finsets and fintypes.
-/

@[expose] public section


open Finset Function PNat

namespace PNat

variable (a b : ℕ+)

instance instLocallyFiniteOrder : LocallyFiniteOrder ℕ+ := Subtype.instLocallyFiniteOrder _

theorem Icc_eq_finset_subtype : Icc a b = (Icc (a : ℕ) b).subtype fun n : ℕ => 0 < n :=
#print axioms Icc_eq_finset_subtype
  rfl

theorem Ico_eq_finset_subtype : Ico a b = (Ico (a : ℕ) b).subtype fun n : ℕ => 0 < n :=
#print axioms Ico_eq_finset_subtype
  rfl

theorem Ioc_eq_finset_subtype : Ioc a b = (Ioc (a : ℕ) b).subtype fun n : ℕ => 0 < n :=
#print axioms Ioc_eq_finset_subtype
  rfl

theorem Ioo_eq_finset_subtype : Ioo a b = (Ioo (a : ℕ) b).subtype fun n : ℕ => 0 < n :=
#print axioms Ioo_eq_finset_subtype
  rfl

theorem uIcc_eq_finset_subtype : uIcc a b = (uIcc (a : ℕ) b).subtype fun n : ℕ => 0 < n := rfl
#print axioms uIcc_eq_finset_subtype

theorem map_subtype_embedding_Icc : (Icc a b).map (Embedding.subtype _) = Icc ↑a ↑b :=
#print axioms map_subtype_embedding_Icc
  Finset.map_subtype_embedding_Icc _ _ _ fun _c _ _x hx _ hc _ => hc.trans_le hx

theorem map_subtype_embedding_Ico : (Ico a b).map (Embedding.subtype _) = Ico ↑a ↑b :=
#print axioms map_subtype_embedding_Ico
  Finset.map_subtype_embedding_Ico _ _ _ fun _c _ _x hx _ hc _ => hc.trans_le hx

theorem map_subtype_embedding_Ioc : (Ioc a b).map (Embedding.subtype _) = Ioc ↑a ↑b :=
#print axioms map_subtype_embedding_Ioc
  Finset.map_subtype_embedding_Ioc _ _ _ fun _c _ _x hx _ hc _ => hc.trans_le hx

theorem map_subtype_embedding_Ioo : (Ioo a b).map (Embedding.subtype _) = Ioo ↑a ↑b :=
#print axioms map_subtype_embedding_Ioo
  Finset.map_subtype_embedding_Ioo _ _ _ fun _c _ _x hx _ hc _ => hc.trans_le hx

theorem map_subtype_embedding_uIcc : (uIcc a b).map (Embedding.subtype _) = uIcc ↑a ↑b :=
#print axioms map_subtype_embedding_uIcc
  map_subtype_embedding_Icc _ _

@[simp]
theorem card_Icc : #(Icc a b) = b + 1 - a := by
#print axioms card_Icc
  rw [← Nat.card_Icc, ← map_subtype_embedding_Icc, card_map]

@[simp]
theorem card_Ico : #(Ico a b) = b - a := by
#print axioms card_Ico
  rw [← Nat.card_Ico, ← map_subtype_embedding_Ico, card_map]

@[simp]
theorem card_Ioc : #(Ioc a b) = b - a := by
#print axioms card_Ioc
  rw [← Nat.card_Ioc, ← map_subtype_embedding_Ioc, card_map]

@[simp]
theorem card_Ioo : #(Ioo a b) = b - a - 1 := by
#print axioms card_Ioo
  rw [← Nat.card_Ioo, ← map_subtype_embedding_Ioo, card_map]

@[simp]
theorem card_uIcc : #(uIcc a b) = (b - a : ℤ).natAbs + 1 := by
#print axioms card_uIcc
  rw [← Nat.card_uIcc, ← map_subtype_embedding_uIcc, card_map]

theorem card_fintype_Icc : Fintype.card (Set.Icc a b) = b + 1 - a := by
#print axioms card_fintype_Icc
  rw [← card_Icc, Fintype.card_ofFinset]

theorem card_fintype_Ico : Fintype.card (Set.Ico a b) = b - a := by
#print axioms card_fintype_Ico
  rw [← card_Ico, Fintype.card_ofFinset]

theorem card_fintype_Ioc : Fintype.card (Set.Ioc a b) = b - a := by
#print axioms card_fintype_Ioc
  rw [← card_Ioc, Fintype.card_ofFinset]

theorem card_fintype_Ioo : Fintype.card (Set.Ioo a b) = b - a - 1 := by
#print axioms card_fintype_Ioo
  rw [← card_Ioo, Fintype.card_ofFinset]

theorem card_fintype_uIcc : Fintype.card (Set.uIcc a b) = (b - a : ℤ).natAbs + 1 := by
#print axioms card_fintype_uIcc
  rw [← card_uIcc, Fintype.card_ofFinset]

end PNat

#print axioms instLocallyFiniteOrder
#print axioms Icc_eq_finset_subtype
#print axioms Ico_eq_finset_subtype
#print axioms Ioc_eq_finset_subtype
#print axioms Ioo_eq_finset_subtype
#print axioms uIcc_eq_finset_subtype
#print axioms map_subtype_embedding_Icc
#print axioms map_subtype_embedding_Ico
#print axioms map_subtype_embedding_Ioc
#print axioms map_subtype_embedding_Ioo
#print axioms map_subtype_embedding_uIcc
#print axioms card_Icc
#print axioms card_Ico
#print axioms card_Ioc
#print axioms card_Ioo
#print axioms card_uIcc
#print axioms card_fintype_Icc
#print axioms card_fintype_Ico
#print axioms card_fintype_Ioc
#print axioms card_fintype_Ioo
#print axioms card_fintype_uIcc
