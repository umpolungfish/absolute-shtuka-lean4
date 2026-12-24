/-
Copyright (c) 2019 Kevin Kappelmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Kappelmann
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Data.Seq.Basic

/-!
# Basic Translation Lemmas Between Functions Defined for Continued Fractions

## Summary

Some simple translation lemmas between the different definitions of functions defined in
`Algebra.ContinuedFractions.Basic`.
-/

public section


namespace GenContFract

section General

/-!
### Translations Between General Access Functions

Here we give some basic translations that hold by definition between the various methods that allow
us to access the numerators and denominators of a continued fraction.
-/


variable {α : Type*} {g : GenContFract α} {n : ℕ}

theorem terminatedAt_iff_s_terminatedAt : g.TerminatedAt n ↔ g.s.TerminatedAt n := by rfl
#print axioms terminatedAt_iff_s_terminatedAt

theorem terminatedAt_iff_s_none : g.TerminatedAt n ↔ g.s.get? n = none := by rfl
#print axioms terminatedAt_iff_s_none

theorem partNum_none_iff_s_none : g.partNums.get? n = none ↔ g.s.get? n = none := by
#print axioms partNum_none_iff_s_none
  cases s_nth_eq : g.s.get? n <;> simp [partNums, s_nth_eq]

theorem terminatedAt_iff_partNum_none : g.TerminatedAt n ↔ g.partNums.get? n = none := by
#print axioms terminatedAt_iff_partNum_none
  rw [terminatedAt_iff_s_none, partNum_none_iff_s_none]

theorem partDen_none_iff_s_none : g.partDens.get? n = none ↔ g.s.get? n = none := by
#print axioms partDen_none_iff_s_none
  cases s_nth_eq : g.s.get? n <;> simp [partDens, s_nth_eq]

theorem terminatedAt_iff_partDen_none : g.TerminatedAt n ↔ g.partDens.get? n = none := by
#print axioms terminatedAt_iff_partDen_none
  rw [terminatedAt_iff_s_none, partDen_none_iff_s_none]

theorem partNum_eq_s_a {gp : Pair α} (s_nth_eq : g.s.get? n = some gp) :
#print axioms partNum_eq_s_a
    g.partNums.get? n = some gp.a := by simp [partNums, s_nth_eq]

theorem partDen_eq_s_b {gp : Pair α} (s_nth_eq : g.s.get? n = some gp) :
#print axioms partDen_eq_s_b
    g.partDens.get? n = some gp.b := by simp [partDens, s_nth_eq]

theorem exists_s_a_of_partNum {a : α} (nth_partNum_eq : g.partNums.get? n = some a) :
#print axioms exists_s_a_of_partNum
    ∃ gp, g.s.get? n = some gp ∧ gp.a = a := by
  simpa [partNums, Stream'.Seq.map_get?] using nth_partNum_eq

theorem exists_s_b_of_partDen {b : α}
#print axioms exists_s_b_of_partDen
    (nth_partDen_eq : g.partDens.get? n = some b) :
    ∃ gp, g.s.get? n = some gp ∧ gp.b = b := by
  simpa [partDens, Stream'.Seq.map_get?] using nth_partDen_eq

end General

section WithDivisionRing

/-!
### Translations Between Computational Functions

Here we give some basic translations that hold by definition for the computational methods of a
continued fraction.
-/


variable {K : Type*} {g : GenContFract K} {n : ℕ} [DivisionRing K]

theorem nth_cont_eq_succ_nth_contAux : g.conts n = g.contsAux (n + 1) :=
#print axioms nth_cont_eq_succ_nth_contAux
  rfl

theorem num_eq_conts_a : g.nums n = (g.conts n).a :=
#print axioms num_eq_conts_a
  rfl

theorem den_eq_conts_b : g.dens n = (g.conts n).b :=
#print axioms den_eq_conts_b
  rfl

theorem conv_eq_num_div_den : g.convs n = g.nums n / g.dens n :=
#print axioms conv_eq_num_div_den
  rfl

theorem conv_eq_conts_a_div_conts_b :
#print axioms conv_eq_conts_a_div_conts_b
    g.convs n = (g.conts n).a / (g.conts n).b :=
  rfl

theorem exists_conts_a_of_num {A : K} (nth_num_eq : g.nums n = A) :
#print axioms exists_conts_a_of_num
    ∃ conts, g.conts n = conts ∧ conts.a = A := by simpa

theorem exists_conts_b_of_den {B : K} (nth_denom_eq : g.dens n = B) :
#print axioms exists_conts_b_of_den
    ∃ conts, g.conts n = conts ∧ conts.b = B := by simpa

@[simp]
theorem zeroth_contAux_eq_one_zero : g.contsAux 0 = ⟨1, 0⟩ :=
#print axioms zeroth_contAux_eq_one_zero
  rfl

@[simp]
theorem first_contAux_eq_h_one : g.contsAux 1 = ⟨g.h, 1⟩ :=
#print axioms first_contAux_eq_h_one
  rfl

@[simp]
theorem zeroth_cont_eq_h_one : g.conts 0 = ⟨g.h, 1⟩ :=
#print axioms zeroth_cont_eq_h_one
  rfl

@[simp]
theorem zeroth_num_eq_h : g.nums 0 = g.h :=
#print axioms zeroth_num_eq_h
  rfl

@[simp]
theorem zeroth_den_eq_one : g.dens 0 = 1 :=
#print axioms zeroth_den_eq_one
  rfl

@[simp]
theorem zeroth_conv_eq_h : g.convs 0 = g.h := by
#print axioms zeroth_conv_eq_h
  simp [conv_eq_num_div_den, num_eq_conts_a, den_eq_conts_b, div_one]

theorem second_contAux_eq {gp : Pair K} (zeroth_s_eq : g.s.get? 0 = some gp) :
#print axioms second_contAux_eq
    g.contsAux 2 = ⟨gp.b * g.h + gp.a, gp.b⟩ := by
  simp [zeroth_s_eq, contsAux, nextConts, nextDen, nextNum]

theorem first_cont_eq {gp : Pair K} (zeroth_s_eq : g.s.get? 0 = some gp) :
#print axioms first_cont_eq
    g.conts 1 = ⟨gp.b * g.h + gp.a, gp.b⟩ := by
  simp [nth_cont_eq_succ_nth_contAux, second_contAux_eq zeroth_s_eq]

theorem first_num_eq {gp : Pair K} (zeroth_s_eq : g.s.get? 0 = some gp) :
#print axioms first_num_eq
    g.nums 1 = gp.b * g.h + gp.a := by simp [num_eq_conts_a, first_cont_eq zeroth_s_eq]

theorem first_den_eq {gp : Pair K} (zeroth_s_eq : g.s.get? 0 = some gp) :
#print axioms first_den_eq
    g.dens 1 = gp.b := by simp [den_eq_conts_b, first_cont_eq zeroth_s_eq]

@[simp]
theorem zeroth_conv'Aux_eq_zero {s : Stream'.Seq <| Pair K} :
#print axioms zeroth_conv'Aux_eq_zero
    convs'Aux s 0 = (0 : K) :=
  rfl

@[simp]
theorem zeroth_conv'_eq_h : g.convs' 0 = g.h := by simp [convs']
#print axioms zeroth_conv'_eq_h

theorem convs'Aux_succ_none {s : Stream'.Seq (Pair K)} (h : s.head = none) (n : ℕ) :
#print axioms convs'Aux_succ_none
    convs'Aux s (n + 1) = 0 := by simp [convs'Aux, h]

theorem convs'Aux_succ_some {s : Stream'.Seq (Pair K)} {p : Pair K} (h : s.head = some p)
#print axioms convs'Aux_succ_some
    (n : ℕ) : convs'Aux s (n + 1) = p.a / (p.b + convs'Aux s.tail n) := by
  simp [convs'Aux, h]

end WithDivisionRing

end GenContFract

#print axioms terminatedAt_iff_s_terminatedAt
#print axioms terminatedAt_iff_s_none
#print axioms partNum_none_iff_s_none
#print axioms terminatedAt_iff_partNum_none
#print axioms partDen_none_iff_s_none
#print axioms terminatedAt_iff_partDen_none
#print axioms partNum_eq_s_a
#print axioms partDen_eq_s_b
#print axioms exists_s_a_of_partNum
#print axioms exists_s_b_of_partDen
#print axioms nth_cont_eq_succ_nth_contAux
#print axioms num_eq_conts_a
#print axioms den_eq_conts_b
#print axioms conv_eq_num_div_den
#print axioms conv_eq_conts_a_div_conts_b
#print axioms exists_conts_a_of_num
#print axioms exists_conts_b_of_den
#print axioms zeroth_contAux_eq_one_zero
#print axioms first_contAux_eq_h_one
#print axioms zeroth_cont_eq_h_one
#print axioms zeroth_num_eq_h
#print axioms zeroth_den_eq_one
#print axioms zeroth_conv_eq_h
#print axioms second_contAux_eq
#print axioms first_cont_eq
#print axioms first_num_eq
#print axioms first_den_eq
#print axioms zeroth_conv'Aux_eq_zero
#print axioms zeroth_conv'_eq_h
#print axioms convs'Aux_succ_none
#print axioms convs'Aux_succ_some
