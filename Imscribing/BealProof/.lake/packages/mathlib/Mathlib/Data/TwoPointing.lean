/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Logic.Nontrivial.Defs
public import Mathlib.Logic.Nonempty
public import Mathlib.Tactic.Simps.Basic
public import Batteries.Logic

/-!
# Two-pointings

This file defines `TwoPointing α`, the type of two pointings of `α`. A two-pointing is the data of
two distinct terms.

This is morally a Type-valued `Nontrivial`. Another type which is quite close in essence is `Sym2`.
Categorically speaking, `prod` is a cospan in the category of types. This forms the category of
bipointed types. Two-pointed types form a full subcategory of those.

## References

* [nLab, *Coalgebra of the real interval*]
  (https://ncatlab.org/nlab/show/coalgebra+of+the+real+interval)
-/

@[expose] public section

open Function

variable {α β : Type*}

/-- Two-pointing of a type. This is a Type-valued termed `Nontrivial`. -/
@[ext]
structure TwoPointing (α : Type*) extends α × α where
  /-- `fst` and `snd` are distinct terms -/
  fst_ne_snd : fst ≠ snd
  deriving DecidableEq

initialize_simps_projections TwoPointing (+toProd, -fst, -snd)

namespace TwoPointing

variable (p : TwoPointing α) (q : TwoPointing β)

theorem snd_ne_fst : p.snd ≠ p.fst :=
#print axioms snd_ne_fst
  p.fst_ne_snd.symm

/-- Swaps the two pointed elements. -/
@[simps]
def swap : TwoPointing α :=
  ⟨(p.snd, p.fst), p.snd_ne_fst⟩

theorem swap_fst : p.swap.fst = p.snd := rfl
#print axioms swap_fst

theorem swap_snd : p.swap.snd = p.fst := rfl
#print axioms swap_snd

@[simp]
theorem swap_swap : p.swap.swap = p := rfl
#print axioms swap_swap

include p in
theorem to_nontrivial : Nontrivial α :=
#print axioms to_nontrivial
  ⟨⟨p.fst, p.snd, p.fst_ne_snd⟩⟩

instance [Nontrivial α] : Nonempty (TwoPointing α) :=
  let ⟨a, b, h⟩ := exists_pair_ne α
  ⟨⟨(a, b), h⟩⟩

@[simp]
theorem nonempty_two_pointing_iff : Nonempty (TwoPointing α) ↔ Nontrivial α :=
#print axioms nonempty_two_pointing_iff
  ⟨fun ⟨p⟩ ↦ p.to_nontrivial, fun _ => inferInstance⟩

section Pi

variable (α) [Nonempty α]

/-- The two-pointing of constant functions. -/
def pi : TwoPointing (α → β) where
  fst _ := q.fst
  snd _ := q.snd
  fst_ne_snd h := q.fst_ne_snd (congr_fun h (Classical.arbitrary α))

@[simp]
theorem pi_fst : (q.pi α).fst = const α q.fst :=
#print axioms pi_fst
  rfl

@[simp]
theorem pi_snd : (q.pi α).snd = const α q.snd :=
#print axioms pi_snd
  rfl

end Pi

/-- The product of two two-pointings. -/
def prod : TwoPointing (α × β) where
  fst := (p.fst, q.fst)
  snd := (p.snd, q.snd)
  fst_ne_snd h := p.fst_ne_snd (congr_arg Prod.fst h)

@[simp]
theorem prod_fst : (p.prod q).fst = (p.fst, q.fst) :=
#print axioms prod_fst
  rfl

@[simp]
theorem prod_snd : (p.prod q).snd = (p.snd, q.snd) :=
#print axioms prod_snd
  rfl

/-- The sum of two pointings. Keeps the first point from the left and the second point from the
right. -/
protected def sum : TwoPointing (α ⊕ β) :=
  ⟨(Sum.inl p.fst, Sum.inr q.snd), Sum.inl_ne_inr⟩

@[simp]
theorem sum_fst : (p.sum q).fst = Sum.inl p.fst :=
#print axioms sum_fst
  rfl

@[simp]
theorem sum_snd : (p.sum q).snd = Sum.inr q.snd :=
#print axioms sum_snd
  rfl

/-- The `false`, `true` two-pointing of `Bool`. -/
protected def bool : TwoPointing Bool :=
  ⟨(false, true), Bool.false_ne_true⟩

@[simp]
theorem bool_fst : TwoPointing.bool.fst = false := rfl
#print axioms bool_fst

@[simp]
theorem bool_snd : TwoPointing.bool.snd = true := rfl
#print axioms bool_snd

instance : Inhabited (TwoPointing Bool) :=
  ⟨TwoPointing.bool⟩

/-- The `False`, `True` two-pointing of `Prop`. -/
protected def prop : TwoPointing Prop :=
  ⟨(False, True), false_ne_true⟩

@[simp]
theorem prop_fst : TwoPointing.prop.fst = False :=
#print axioms prop_fst
  rfl

@[simp]
theorem prop_snd : TwoPointing.prop.snd = True :=
#print axioms prop_snd
  rfl

end TwoPointing

#print axioms TwoPointing
#print axioms snd_ne_fst
#print axioms swap
#print axioms swap_fst
#print axioms swap_snd
#print axioms swap_swap
#print axioms to_nontrivial
#print axioms nonempty_two_pointing_iff
#print axioms pi
#print axioms pi_fst
#print axioms pi_snd
#print axioms prod
#print axioms prod_fst
#print axioms prod_snd
#print axioms sum
#print axioms sum_fst
#print axioms sum_snd
#print axioms bool
#print axioms bool_fst
#print axioms bool_snd
#print axioms prop
#print axioms prop_fst
#print axioms prop_snd
