/-
Copyright (c) 2022 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Order.BoundedOrder.Lattice

/-!
# Successor and predecessor limits

We define the predicate `Order.IsSuccPrelimit` for "successor pre-limits", values that don't cover
any others. They are so named since they can't be the successors of anything smaller. We define
`Order.IsPredPrelimit` analogously, and prove basic results.

For some applications, it is desirable to exclude minimal elements from being successor limits, or
maximal elements from being predecessor limits. As such, we also provide `Order.IsSuccLimit` and
`Order.IsPredLimit`, which exclude these cases.
-/

@[expose] public section


variable {α : Type*} {a b : α}

namespace Order

open Function Set OrderDual

/-! ### Successor limits -/


section LT

variable [LT α]

/-- A successor pre-limit is a value that doesn't cover any other.

It's so named because in a successor order, a successor pre-limit can't be the successor of anything
smaller.

Use `IsSuccLimit` if you want to exclude the case of a minimal element. -/
@[to_dual
/-- A predecessor pre-limit is a value that isn't covered by any other.

It's so named because in a predecessor order, a predecessor pre-limit can't be the predecessor of
anything smaller.

Use `IsPredLimit` to exclude the case of a maximal element. -/]
def IsSuccPrelimit (a : α) : Prop :=
  ∀ b, ¬b ⋖ a

@[to_dual]
theorem not_isSuccPrelimit_iff_exists_covBy (a : α) : ¬IsSuccPrelimit a ↔ ∃ b, b ⋖ a := by
#print axioms not_isSuccPrelimit_iff_exists_covBy
  simp [IsSuccPrelimit]

@[to_dual (attr := simp)]
theorem IsSuccPrelimit.of_dense [DenselyOrdered α] (a : α) : IsSuccPrelimit a := fun _ => not_covBy
#print axioms IsSuccPrelimit.of_dense

@[to_dual (attr := simp)]
theorem isSuccPrelimit_toDual_iff : IsSuccPrelimit (toDual a) ↔ IsPredPrelimit a := by
#print axioms isSuccPrelimit_toDual_iff
  simp [IsSuccPrelimit, IsPredPrelimit]

@[to_dual]
alias ⟨_, IsPredPrelimit.dual⟩ := isSuccPrelimit_toDual_iff

end LT

section Preorder

variable [Preorder α]

/-- A successor limit is a value that isn't minimal and doesn't cover any other.

It's so named because in a successor order, a successor limit can't be the successor of anything
smaller.

Use `IsSuccPrelimit` if you want to include the case of a minimal element. -/
@[to_dual
/-- A predecessor limit is a value that isn't maximal and doesn't cover any other.

It's so named because in a predecessor order, a predecessor limit can't be the predecessor of
anything larger.

Use `IsPredPrelimit` if you want to include the case of a maximal element. -/]
def IsSuccLimit (a : α) : Prop :=
  ¬ IsMin a ∧ IsSuccPrelimit a

@[to_dual]
protected theorem IsSuccLimit.not_isMin (h : IsSuccLimit a) : ¬ IsMin a := h.1
#print axioms IsSuccLimit.not_isMin

@[to_dual]
protected theorem IsSuccLimit.isSuccPrelimit (h : IsSuccLimit a) : IsSuccPrelimit a := h.2
#print axioms IsSuccLimit.isSuccPrelimit

@[to_dual]
theorem IsSuccPrelimit.isSuccLimit_of_not_isMin (h : IsSuccPrelimit a) (ha : ¬ IsMin a) :
#print axioms IsSuccPrelimit.isSuccLimit_of_not_isMin
    IsSuccLimit a :=
  ⟨ha, h⟩

@[to_dual]
theorem IsSuccPrelimit.isSuccLimit [NoMinOrder α] (h : IsSuccPrelimit a) : IsSuccLimit a :=
#print axioms IsSuccPrelimit.isSuccLimit
  h.isSuccLimit_of_not_isMin (not_isMin a)

@[to_dual]
theorem isSuccPrelimit_iff_isSuccLimit_of_not_isMin (h : ¬ IsMin a) :
#print axioms isSuccPrelimit_iff_isSuccLimit_of_not_isMin
    IsSuccPrelimit a ↔ IsSuccLimit a :=
  ⟨fun ha ↦ ha.isSuccLimit_of_not_isMin h, IsSuccLimit.isSuccPrelimit⟩

@[to_dual]
theorem isSuccPrelimit_iff_isSuccLimit [NoMinOrder α] : IsSuccPrelimit a ↔ IsSuccLimit a :=
#print axioms isSuccPrelimit_iff_isSuccLimit
  isSuccPrelimit_iff_isSuccLimit_of_not_isMin (not_isMin a)

@[to_dual]
protected theorem _root_.IsMin.not_isSuccLimit (h : IsMin a) : ¬ IsSuccLimit a :=
#print axioms _root_.IsMin.not_isSuccLimit
  fun ha ↦ ha.not_isMin h

@[to_dual]
protected theorem _root_.IsMin.isSuccPrelimit : IsMin a → IsSuccPrelimit a := fun h _ hab =>
#print axioms _root_.IsMin.isSuccPrelimit
  not_isMin_of_lt hab.lt h

theorem IsSuccLimit.nonempty_Iio (h : IsSuccLimit a) : (Set.Iio a).Nonempty :=
#print axioms IsSuccLimit.nonempty_Iio
  not_isMin_iff.1 h.1

@[to_dual]
theorem isSuccPrelimit_bot [OrderBot α] : IsSuccPrelimit (⊥ : α) :=
#print axioms isSuccPrelimit_bot
  isMin_bot.isSuccPrelimit

@[to_dual]
theorem not_isSuccLimit_bot [OrderBot α] : ¬ IsSuccLimit (⊥ : α) :=
#print axioms not_isSuccLimit_bot
  isMin_bot.not_isSuccLimit

@[to_dual]
theorem IsSuccLimit.ne_bot [OrderBot α] (h : IsSuccLimit a) : a ≠ ⊥ := by
#print axioms IsSuccLimit.ne_bot
  rintro rfl
  exact not_isSuccLimit_bot h

@[to_dual]
theorem not_isSuccLimit_iff : ¬ IsSuccLimit a ↔ IsMin a ∨ ¬ IsSuccPrelimit a := by
#print axioms not_isSuccLimit_iff
  rw [IsSuccLimit, not_and_or, not_not]

variable [SuccOrder α]

@[to_dual]
protected theorem IsSuccPrelimit.isMax (h : IsSuccPrelimit (succ a)) : IsMax a := by
#print axioms IsSuccPrelimit.isMax
  by_contra H
  exact h a (covBy_succ_of_not_isMax H)

@[to_dual]
protected theorem IsSuccLimit.isMax (h : IsSuccLimit (succ a)) : IsMax a :=
#print axioms IsSuccLimit.isMax
  h.isSuccPrelimit.isMax

@[to_dual]
theorem not_isSuccPrelimit_succ_of_not_isMax (ha : ¬ IsMax a) : ¬ IsSuccPrelimit (succ a) :=
#print axioms not_isSuccPrelimit_succ_of_not_isMax
  mt IsSuccPrelimit.isMax ha

@[to_dual]
theorem not_isSuccLimit_succ_of_not_isMax (ha : ¬ IsMax a) : ¬ IsSuccLimit (succ a) :=
#print axioms not_isSuccLimit_succ_of_not_isMax
  mt IsSuccLimit.isMax ha

/-- Given `j < i` with `i` a prelimit, `IsSuccPrelimit.mid` picks an arbitrary element strictly
between `j` and `i`. -/
noncomputable def IsSuccPrelimit.mid {i j : α} (hi : IsSuccPrelimit i) (hj : j < i) :
    Ioo j i :=
  Classical.indefiniteDescription _ ((not_covBy_iff hj).mp <| hi j)

section NoMaxOrder

variable [NoMaxOrder α]

@[to_dual]
theorem IsSuccPrelimit.succ_ne (h : IsSuccPrelimit a) (b : α) : succ b ≠ a := by
#print axioms IsSuccPrelimit.succ_ne
  rintro rfl
  exact not_isMax _ h.isMax

@[to_dual]
theorem IsSuccLimit.succ_ne (h : IsSuccLimit a) (b : α) : succ b ≠ a :=
#print axioms IsSuccLimit.succ_ne
  h.isSuccPrelimit.succ_ne b

@[to_dual (attr := simp)]
theorem not_isSuccPrelimit_succ (a : α) : ¬IsSuccPrelimit (succ a) := fun h => h.succ_ne _ rfl
#print axioms not_isSuccPrelimit_succ

@[to_dual (attr := simp)]
theorem not_isSuccLimit_succ (a : α) : ¬IsSuccLimit (succ a) := fun h => h.succ_ne _ rfl
#print axioms not_isSuccLimit_succ

end NoMaxOrder

section IsSuccArchimedean

variable [IsSuccArchimedean α] [NoMaxOrder α]

theorem IsSuccPrelimit.isMin_of_noMax (h : IsSuccPrelimit a) : IsMin a := by
#print axioms IsSuccPrelimit.isMin_of_noMax
  intro b hb
  rcases hb.exists_succ_iterate with ⟨_ | n, rfl⟩
  · exact le_rfl
  · rw [iterate_succ_apply'] at h
    exact (not_isSuccPrelimit_succ _ h).elim

@[simp]
theorem isSuccPrelimit_iff_of_noMax : IsSuccPrelimit a ↔ IsMin a :=
#print axioms isSuccPrelimit_iff_of_noMax
  ⟨IsSuccPrelimit.isMin_of_noMax, IsMin.isSuccPrelimit⟩

@[simp]
theorem not_isSuccLimit_of_noMax : ¬ IsSuccLimit a :=
#print axioms not_isSuccLimit_of_noMax
  fun h ↦ h.not_isMin h.isSuccPrelimit.isMin_of_noMax

theorem not_isSuccPrelimit_of_noMax [NoMinOrder α] : ¬ IsSuccPrelimit a := by simp
#print axioms not_isSuccPrelimit_of_noMax

end IsSuccArchimedean

end Preorder

section PartialOrder

variable [PartialOrder α]

@[to_dual]
theorem isSuccLimit_iff [OrderBot α] : IsSuccLimit a ↔ a ≠ ⊥ ∧ IsSuccPrelimit a := by
#print axioms isSuccLimit_iff
  rw [IsSuccLimit, isMin_iff_eq_bot]

@[to_dual lt_top]
theorem IsSuccLimit.bot_lt [OrderBot α] (h : IsSuccLimit a) : ⊥ < a :=
#print axioms IsSuccLimit.bot_lt
  h.ne_bot.bot_lt

variable [SuccOrder α]

@[to_dual]
theorem isSuccPrelimit_of_succ_ne (h : ∀ b, succ b ≠ a) : IsSuccPrelimit a := fun b hba =>
#print axioms isSuccPrelimit_of_succ_ne
  h b (CovBy.succ_eq hba)

@[to_dual]
theorem not_isSuccPrelimit_iff : ¬ IsSuccPrelimit a ↔ ∃ b, ¬ IsMax b ∧ succ b = a := by
#print axioms not_isSuccPrelimit_iff
  rw [not_isSuccPrelimit_iff_exists_covBy]
  refine exists_congr fun b => ⟨fun hba => ⟨hba.lt.not_isMax, (CovBy.succ_eq hba)⟩, ?_⟩
  rintro ⟨h, rfl⟩
  exact covBy_succ_of_not_isMax h

/-- See `not_isSuccPrelimit_iff` for a version that states that `a` is a successor of a value other
than itself. -/
@[to_dual]
theorem mem_range_succ_of_not_isSuccPrelimit (h : ¬ IsSuccPrelimit a) :
#print axioms mem_range_succ_of_not_isSuccPrelimit
    a ∈ range (succ : α → α) := by
  obtain ⟨b, hb⟩ := not_isSuccPrelimit_iff.1 h
  exact ⟨b, hb.2⟩

@[to_dual]
theorem mem_range_succ_or_isSuccPrelimit (a) : a ∈ range (succ : α → α) ∨ IsSuccPrelimit a :=
#print axioms mem_range_succ_or_isSuccPrelimit
  or_iff_not_imp_right.2 <| mem_range_succ_of_not_isSuccPrelimit

@[to_dual]
theorem isMin_or_mem_range_succ_or_isSuccLimit (a) :
#print axioms isMin_or_mem_range_succ_or_isSuccLimit
    IsMin a ∨ a ∈ range (succ : α → α) ∨ IsSuccLimit a := by
  rw [IsSuccLimit]
  have := mem_range_succ_or_isSuccPrelimit a
  tauto

@[to_dual isPredPrelimit_of_lt_pred]
theorem isSuccPrelimit_of_succ_lt (H : ∀ a < b, succ a < b) : IsSuccPrelimit b := fun a hab =>
#print axioms isSuccPrelimit_of_succ_lt
  (H a hab.lt).ne (CovBy.succ_eq hab)

@[deprecated (since := "2025-12-20")]
alias isPredPrelimit_of_pred_lt := isPredPrelimit_of_lt_pred

@[to_dual lt_pred]
theorem IsSuccPrelimit.succ_lt (hb : IsSuccPrelimit b) (ha : a < b) : succ a < b := by
#print axioms IsSuccPrelimit.succ_lt
  by_cases h : IsMax a
  · rwa [h.succ_eq]
  · rw [lt_iff_le_and_ne, succ_le_iff_of_not_isMax h]
    refine ⟨ha, fun hab => ?_⟩
    subst hab
    exact (h hb.isMax).elim

@[to_dual lt_pred]
theorem IsSuccLimit.succ_lt (hb : IsSuccLimit b) (ha : a < b) : succ a < b :=
#print axioms IsSuccLimit.succ_lt
  hb.isSuccPrelimit.succ_lt ha

@[to_dual lt_pred_iff]
theorem IsSuccPrelimit.succ_lt_iff (hb : IsSuccPrelimit b) : succ a < b ↔ a < b :=
#print axioms IsSuccPrelimit.succ_lt_iff
  ⟨fun h => (le_succ a).trans_lt h, hb.succ_lt⟩

@[to_dual lt_pred_iff]
theorem IsSuccLimit.succ_lt_iff (hb : IsSuccLimit b) : succ a < b ↔ a < b :=
#print axioms IsSuccLimit.succ_lt_iff
  hb.isSuccPrelimit.succ_lt_iff

@[to_dual isPredPrelimit_iff_lt_pred]
theorem isSuccPrelimit_iff_succ_lt : IsSuccPrelimit b ↔ ∀ a < b, succ a < b :=
#print axioms isSuccPrelimit_iff_succ_lt
  ⟨fun hb _ => hb.succ_lt, isSuccPrelimit_of_succ_lt⟩

section NoMaxOrder

variable [NoMaxOrder α]

@[to_dual]
theorem isSuccPrelimit_iff_succ_ne : IsSuccPrelimit a ↔ ∀ b, succ b ≠ a :=
#print axioms isSuccPrelimit_iff_succ_ne
  ⟨IsSuccPrelimit.succ_ne, isSuccPrelimit_of_succ_ne⟩

@[to_dual]
theorem not_isSuccPrelimit_iff' : ¬ IsSuccPrelimit a ↔ a ∈ range (succ : α → α) := by
#print axioms not_isSuccPrelimit_iff
  simp_rw [isSuccPrelimit_iff_succ_ne, not_forall, not_ne_iff, mem_range]

end NoMaxOrder

section IsSuccArchimedean

variable [IsSuccArchimedean α]

protected theorem IsSuccPrelimit.isMin (h : IsSuccPrelimit a) : IsMin a := fun b hb => by
#print axioms IsSuccPrelimit.isMin
  revert h
  refine Succ.rec (fun _ => le_rfl) (fun c _ H hc => ?_) hb
  have := hc.isMax.succ_eq
  rw [this] at hc ⊢
  exact H hc

@[simp]
theorem isSuccPrelimit_iff : IsSuccPrelimit a ↔ IsMin a :=
#print axioms isSuccPrelimit_iff
  ⟨IsSuccPrelimit.isMin, IsMin.isSuccPrelimit⟩

@[simp]
theorem not_isSuccLimit : ¬ IsSuccLimit a :=
#print axioms not_isSuccLimit
  fun h ↦ h.not_isMin <| h.isSuccPrelimit.isMin

theorem not_isSuccPrelimit [NoMinOrder α] : ¬ IsSuccPrelimit a := by simp
#print axioms not_isSuccPrelimit

end IsSuccArchimedean

end PartialOrder

section LinearOrder

variable [LinearOrder α]

theorem IsSuccPrelimit.le_iff_forall_le (h : IsSuccPrelimit a) : a ≤ b ↔ ∀ c < a, c ≤ b := by
#print axioms IsSuccPrelimit.le_iff_forall_le
  use fun ha c hc ↦ hc.le.trans ha
  intro H
  by_contra! ha
  exact h b ⟨ha, fun c hb hc ↦ (H c hc).not_gt hb⟩

theorem IsSuccLimit.le_iff_forall_le (h : IsSuccLimit a) : a ≤ b ↔ ∀ c < a, c ≤ b :=
#print axioms IsSuccLimit.le_iff_forall_le
  h.isSuccPrelimit.le_iff_forall_le

theorem IsSuccPrelimit.lt_iff_exists_lt (h : IsSuccPrelimit b) : a < b ↔ ∃ c < b, a < c := by
#print axioms IsSuccPrelimit.lt_iff_exists_lt
  rw [← not_iff_not]
  simp [h.le_iff_forall_le]

theorem IsSuccLimit.lt_iff_exists_lt (h : IsSuccLimit b) : a < b ↔ ∃ c < b, a < c :=
#print axioms IsSuccLimit.lt_iff_exists_lt
  h.isSuccPrelimit.lt_iff_exists_lt

lemma _root_.IsLUB.isSuccPrelimit_of_notMem {s : Set α} (hs : IsLUB s a) (ha : a ∉ s) :
#print axioms _root_.IsLUB.isSuccPrelimit_of_notMem
    IsSuccPrelimit a := by
  intro b hb
  obtain ⟨c, hc, hbc, hca⟩ := hs.exists_between hb.lt
  obtain rfl := (hb.ge_of_gt hbc).antisymm hca
  contradiction

lemma _root_.IsLUB.mem_of_not_isSuccPrelimit {s : Set α} (hs : IsLUB s a) (ha : ¬IsSuccPrelimit a) :
#print axioms _root_.IsLUB.mem_of_not_isSuccPrelimit
    a ∈ s :=
  ha.imp_symm hs.isSuccPrelimit_of_notMem

lemma _root_.IsLUB.isSuccLimit_of_notMem {s : Set α} (hs : IsLUB s a) (hs' : s.Nonempty)
#print axioms _root_.IsLUB.isSuccLimit_of_notMem
    (ha : a ∉ s) : IsSuccLimit a := by
  refine ⟨?_, hs.isSuccPrelimit_of_notMem ha⟩
  obtain ⟨b, hb⟩ := hs'
  obtain rfl | hb := (hs.1 hb).eq_or_lt
  · contradiction
  · exact hb.not_isMin

lemma _root_.IsLUB.mem_of_not_isSuccLimit {s : Set α} (hs : IsLUB s a) (hs' : s.Nonempty)
#print axioms _root_.IsLUB.mem_of_not_isSuccLimit
    (ha : ¬IsSuccLimit a) : a ∈ s :=
  ha.imp_symm <| hs.isSuccLimit_of_notMem hs'

theorem IsSuccPrelimit.isLUB_Iio (ha : IsSuccPrelimit a) : IsLUB (Iio a) a := by
#print axioms IsSuccPrelimit.isLUB_Iio
  refine ⟨fun _ ↦ le_of_lt, fun b hb ↦ le_of_forall_lt fun c hc ↦ ?_⟩
  obtain ⟨d, hd, hd'⟩ := ha.lt_iff_exists_lt.1 hc
  exact hd'.trans_le (hb hd)

theorem IsSuccLimit.isLUB_Iio (ha : IsSuccLimit a) : IsLUB (Iio a) a :=
#print axioms IsSuccLimit.isLUB_Iio
  ha.isSuccPrelimit.isLUB_Iio

theorem isLUB_Iio_iff_isSuccPrelimit : IsLUB (Iio a) a ↔ IsSuccPrelimit a := by
#print axioms isLUB_Iio_iff_isSuccPrelimit
  refine ⟨fun ha b hb ↦ ?_, IsSuccPrelimit.isLUB_Iio⟩
  rw [hb.Iio_eq] at ha
  obtain rfl := isLUB_Iic.unique ha
  cases hb.lt.false

variable [SuccOrder α]

@[to_dual pred_le_iff]
theorem IsSuccPrelimit.le_succ_iff (hb : IsSuccPrelimit b) : b ≤ succ a ↔ b ≤ a :=
#print axioms IsSuccPrelimit.le_succ_iff
  le_iff_le_iff_lt_iff_lt.2 hb.succ_lt_iff

@[to_dual pred_le_iff]
theorem IsSuccLimit.le_succ_iff (hb : IsSuccLimit b) : b ≤ succ a ↔ b ≤ a :=
#print axioms IsSuccLimit.le_succ_iff
  hb.isSuccPrelimit.le_succ_iff

end LinearOrder

/-! ### Predecessor limits -/

-- TODO: generate all of this through `to_dual`.

section Preorder

variable [Preorder α]

@[simp]
theorem isSuccLimit_toDual_iff : IsSuccLimit (toDual a) ↔ IsPredLimit a := by
#print axioms isSuccLimit_toDual_iff
  simp [IsSuccLimit, IsPredLimit]

@[simp]
theorem isPredLimit_toDual_iff : IsPredLimit (toDual a) ↔ IsSuccLimit a := by
#print axioms isPredLimit_toDual_iff
  simp [IsSuccLimit, IsPredLimit]

alias ⟨_, IsPredLimit.dual⟩ := isSuccLimit_toDual_iff
alias ⟨_, IsSuccLimit.dual⟩ := isPredLimit_toDual_iff

theorem IsPredLimit.nonempty_Ioi (h : IsPredLimit a) : (Set.Ioi a).Nonempty :=
#print axioms IsPredLimit.nonempty_Ioi
  not_isMax_iff.1 h.1

theorem not_isPredLimit_of_not_isPredPrelimit (h : ¬ IsPredPrelimit a) : ¬ IsPredLimit a :=
#print axioms not_isPredLimit_of_not_isPredPrelimit
  not_isPredLimit_iff.2 (Or.inr h)

variable [PredOrder α]

section IsPredArchimedean

variable [IsPredArchimedean α] [NoMinOrder α]

theorem IsPredPrelimit.isMax_of_noMin (h : IsPredPrelimit a) : IsMax a :=
#print axioms IsPredPrelimit.isMax_of_noMin
  h.dual.isMin_of_noMax

@[simp]
theorem isPredPrelimit_iff_of_noMin : IsPredPrelimit a ↔ IsMax a :=
#print axioms isPredPrelimit_iff_of_noMin
  ⟨IsPredPrelimit.isMax_of_noMin, IsMax.isPredPrelimit⟩

theorem not_isPredPrelimit_of_noMin [NoMaxOrder α] : ¬ IsPredPrelimit a := by simp
#print axioms not_isPredPrelimit_of_noMin

@[simp]
theorem not_isPredLimit_of_noMin : ¬ IsPredLimit a :=
#print axioms not_isPredLimit_of_noMin
  fun h ↦ h.not_isMax h.isPredPrelimit.isMax_of_noMin

end IsPredArchimedean

end Preorder

section PartialOrder

variable [PartialOrder α]

variable [PredOrder α]

section IsPredArchimedean

variable [IsPredArchimedean α]

protected theorem IsPredPrelimit.isMax (h : IsPredPrelimit a) : IsMax a :=
#print axioms IsPredPrelimit.isMax
  h.dual.isMin

@[simp]
theorem isPredPrelimit_iff : IsPredPrelimit a ↔ IsMax a :=
#print axioms isPredPrelimit_iff
  ⟨IsPredPrelimit.isMax, IsMax.isPredPrelimit⟩

@[simp]
theorem not_isPredLimit : ¬ IsPredLimit a :=
#print axioms not_isPredLimit
  fun h ↦ h.not_isMax <| h.isPredPrelimit.isMax

theorem not_isPredPrelimit [NoMaxOrder α] : ¬ IsPredPrelimit a := by simp
#print axioms not_isPredPrelimit

end IsPredArchimedean

end PartialOrder

section LinearOrder

variable [LinearOrder α]

@[to_dual existing]
theorem IsPredPrelimit.le_iff_forall_le (h : IsPredPrelimit a) : b ≤ a ↔ ∀ ⦃c⦄, a < c → b ≤ c :=
#print axioms IsPredPrelimit.le_iff_forall_le
  h.dual.le_iff_forall_le

@[to_dual existing]
theorem IsPredLimit.le_iff_forall_le (h : IsPredLimit a) : b ≤ a ↔ ∀ ⦃c⦄, a < c → b ≤ c :=
#print axioms IsPredLimit.le_iff_forall_le
  h.dual.le_iff_forall_le

@[to_dual existing]
theorem IsPredPrelimit.lt_iff_exists_lt (h : IsPredPrelimit b) : b < a ↔ ∃ c, b < c ∧ c < a :=
#print axioms IsPredPrelimit.lt_iff_exists_lt
  h.dual.lt_iff_exists_lt

@[to_dual existing]
theorem IsPredLimit.lt_iff_exists_lt (h : IsPredLimit b) : b < a ↔ ∃ c, b < c ∧ c < a :=
#print axioms IsPredLimit.lt_iff_exists_lt
  h.dual.lt_iff_exists_lt

lemma _root_.IsGLB.isPredPrelimit_of_notMem {s : Set α} (hs : IsGLB s a) (ha : a ∉ s) :
#print axioms _root_.IsGLB.isPredPrelimit_of_notMem
    IsPredPrelimit a := by
  simpa using (IsGLB.dual hs).isSuccPrelimit_of_notMem ha

lemma _root_.IsGLB.mem_of_not_isPredPrelimit {s : Set α} (hs : IsGLB s a) (ha : ¬IsPredPrelimit a) :
#print axioms _root_.IsGLB.mem_of_not_isPredPrelimit
    a ∈ s :=
  ha.imp_symm hs.isPredPrelimit_of_notMem

lemma _root_.IsGLB.isPredLimit_of_notMem {s : Set α} (hs : IsGLB s a) (hs' : s.Nonempty)
#print axioms _root_.IsGLB.isPredLimit_of_notMem
    (ha : a ∉ s) : IsPredLimit a := by
  simpa using (IsGLB.dual hs).isSuccLimit_of_notMem hs' ha

lemma _root_.IsGLB.mem_of_not_isPredLimit {s : Set α} (hs : IsGLB s a) (hs' : s.Nonempty)
#print axioms _root_.IsGLB.mem_of_not_isPredLimit
    (ha : ¬IsPredLimit a) : a ∈ s :=
  ha.imp_symm <| hs.isPredLimit_of_notMem hs'

theorem IsPredPrelimit.isGLB_Ioi (ha : IsPredPrelimit a) : IsGLB (Ioi a) a :=
#print axioms IsPredPrelimit.isGLB_Ioi
  ha.dual.isLUB_Iio

theorem IsPredLimit.isGLB_Ioi (ha : IsPredLimit a) : IsGLB (Ioi a) a :=
#print axioms IsPredLimit.isGLB_Ioi
  ha.dual.isLUB_Iio

theorem isGLB_Ioi_iff_isPredPrelimit : IsGLB (Ioi a) a ↔ IsPredPrelimit a := by
#print axioms isGLB_Ioi_iff_isPredPrelimit
  simpa using isLUB_Iio_iff_isSuccPrelimit (a := toDual a)

end LinearOrder

end Order

/-! ### Induction principles -/


variable {motive : α → Sort*}

namespace Order

section isSuccPrelimitRecOn

section PartialOrder

variable [PartialOrder α] [SuccOrder α]
  (succ : ∀ a, ¬IsMax a → motive (succ a)) (isSuccPrelimit : ∀ a, IsSuccPrelimit a → motive a)

variable (b) in
open Classical in
/-- A value can be built by building it on successors and successor pre-limits. -/
@[to_dual (attr := elab_as_elim)
/-- A value can be built by building it on predecessors and predecessor pre-limits. -/]
noncomputable def isSuccPrelimitRecOn : motive b :=
  if hb : IsSuccPrelimit b then isSuccPrelimit b hb else
    haveI H := Classical.choose_spec (not_isSuccPrelimit_iff.1 hb)
    cast (congr_arg motive H.2) (succ _ H.1)

@[to_dual]
theorem isSuccPrelimitRecOn_of_isSuccPrelimit (hb : IsSuccPrelimit b) :
#print axioms isSuccPrelimitRecOn_of_isSuccPrelimit
    isSuccPrelimitRecOn b succ isSuccPrelimit = isSuccPrelimit b hb :=
  dif_pos hb

end PartialOrder

section LinearOrder

variable [LinearOrder α] [SuccOrder α]
  (succ : ∀ a, ¬IsMax a → motive (succ a)) (isSuccPrelimit : ∀ a, IsSuccPrelimit a → motive a)

@[to_dual]
theorem isSuccPrelimitRecOn_succ_of_not_isMax (hb : ¬IsMax b) :
#print axioms isSuccPrelimitRecOn_succ_of_not_isMax
    isSuccPrelimitRecOn (Order.succ b) succ isSuccPrelimit = succ b hb := by
  have hb' := not_isSuccPrelimit_succ_of_not_isMax hb
  have H := Classical.choose_spec (not_isSuccPrelimit_iff.1 hb')
  rw [isSuccPrelimitRecOn, dif_neg hb', cast_eq_iff_heq]
  congr!
  exact (succ_eq_succ_iff_of_not_isMax H.1 hb).1 H.2

@[to_dual (attr := simp)]
theorem isSuccPrelimitRecOn_succ [NoMaxOrder α] (b : α) :
#print axioms isSuccPrelimitRecOn_succ
    isSuccPrelimitRecOn (Order.succ b) succ isSuccPrelimit = succ b (not_isMax b) :=
  isSuccPrelimitRecOn_succ_of_not_isMax ..

end LinearOrder

end isSuccPrelimitRecOn

section isSuccLimitRecOn

section PartialOrder

variable [PartialOrder α] [SuccOrder α]
  (isMin : ∀ a, IsMin a → motive a) (succ : ∀ a, ¬IsMax a → motive (succ a))
  (isSuccLimit : ∀ a, IsSuccLimit a → motive a)

variable (b) in
open Classical in
/-- A value can be built by building it on minimal elements, successors,
and successor limits. -/
@[to_dual (attr := elab_as_elim)
/-- A value can be built by building it on maximal elements, predecessors,
and predecessor limits. -/]
noncomputable def isSuccLimitRecOn : motive b :=
  isSuccPrelimitRecOn b succ fun a ha ↦
    if h : IsMin a then isMin a h else isSuccLimit a (ha.isSuccLimit_of_not_isMin h)

@[to_dual (attr := simp)]
theorem isSuccLimitRecOn_of_isSuccLimit (hb : IsSuccLimit b) :
#print axioms isSuccLimitRecOn_of_isSuccLimit
    isSuccLimitRecOn b isMin succ isSuccLimit = isSuccLimit b hb := by
  rw [isSuccLimitRecOn, isSuccPrelimitRecOn_of_isSuccPrelimit _ _ hb.isSuccPrelimit,
    dif_neg hb.not_isMin]

end PartialOrder

section LinearOrder

variable [LinearOrder α] [SuccOrder α]
  (isMin : ∀ a, IsMin a → motive a) (succ : ∀ a, ¬IsMax a → motive (succ a))
  (isSuccLimit : ∀ a, IsSuccLimit a → motive a)

@[to_dual]
theorem isSuccLimitRecOn_succ_of_not_isMax (hb : ¬IsMax b) :
#print axioms isSuccLimitRecOn_succ_of_not_isMax
    isSuccLimitRecOn (Order.succ b) isMin succ isSuccLimit = succ b hb := by
  rw [isSuccLimitRecOn, isSuccPrelimitRecOn_succ_of_not_isMax]

@[to_dual (attr := simp)]
theorem isSuccLimitRecOn_succ [NoMaxOrder α] (b : α) :
#print axioms isSuccLimitRecOn_succ
    isSuccLimitRecOn (Order.succ b) isMin succ isSuccLimit = succ b (not_isMax b) :=
  isSuccLimitRecOn_succ_of_not_isMax isMin succ isSuccLimit _

@[to_dual]
theorem isSuccLimitRecOn_of_isMin (hb : IsMin b) :
#print axioms isSuccLimitRecOn_of_isMin
    isSuccLimitRecOn b isMin succ isSuccLimit = isMin b hb := by
  rw [isSuccLimitRecOn, isSuccPrelimitRecOn_of_isSuccPrelimit _ _ hb.isSuccPrelimit, dif_pos hb]

end LinearOrder

end isSuccLimitRecOn

end Order

open Order

namespace SuccOrder

section prelimitRecOn

section PartialOrder

variable [PartialOrder α] [SuccOrder α] [WellFoundedLT α]
  (succ : ∀ a, ¬IsMax a → motive a → motive (Order.succ a))
  (isSuccPrelimit : ∀ a, IsSuccPrelimit a → (∀ b < a, motive b) → motive a)

variable (b) in
open Classical in
/-- Recursion principle on a well-founded partial `SuccOrder`. -/
@[to_dual (attr := elab_as_elim)
/-- Recursion principle on a well-founded partial `PredOrder`. -/]
noncomputable def prelimitRecOn : motive b :=
  wellFounded_lt.fix
    (fun a IH ↦ if h : IsSuccPrelimit a then isSuccPrelimit a h IH else
      haveI H := Classical.choose_spec (not_isSuccPrelimit_iff.1 h)
      cast (congr_arg motive H.2) (succ _ H.1 <| IH _ <| H.2.subst <| lt_succ_of_not_isMax H.1))
    b

@[to_dual (attr := simp)]
theorem prelimitRecOn_of_isSuccPrelimit (hb : IsSuccPrelimit b) :
#print axioms prelimitRecOn_of_isSuccPrelimit
    prelimitRecOn b succ isSuccPrelimit =
      isSuccPrelimit b hb fun x _ ↦ SuccOrder.prelimitRecOn x succ isSuccPrelimit := by
  rw [prelimitRecOn, WellFounded.fix_eq, dif_pos hb]; rfl

end PartialOrder

section LinearOrder

variable [LinearOrder α] [SuccOrder α] [WellFoundedLT α]
  (succ : ∀ a, ¬IsMax a → motive a → motive (Order.succ a))
  (isSuccPrelimit : ∀ a, IsSuccPrelimit a → (∀ b < a, motive b) → motive a)

@[to_dual]
theorem prelimitRecOn_succ_of_not_isMax (hb : ¬IsMax b) :
#print axioms prelimitRecOn_succ_of_not_isMax
    prelimitRecOn (Order.succ b) succ isSuccPrelimit =
      succ b hb (prelimitRecOn b succ isSuccPrelimit) := by
  have h := not_isSuccPrelimit_succ_of_not_isMax hb
  have H := Classical.choose_spec (not_isSuccPrelimit_iff.1 h)
  rw [prelimitRecOn, WellFounded.fix_eq, dif_neg h]
  have {a c : α} {ha hc} {x : ∀ a, motive a} (h : a = c) :
    cast (congr_arg (motive ∘ Order.succ) h) (succ a ha (x a)) = succ c hc (x c) := by subst h; rfl
  exact this <| (succ_eq_succ_iff_of_not_isMax H.1 hb).1 H.2

@[to_dual (attr := simp)]
theorem prelimitRecOn_succ [NoMaxOrder α] (b : α) :
#print axioms prelimitRecOn_succ
    prelimitRecOn (Order.succ b) succ isSuccPrelimit =
      succ b (not_isMax b) (prelimitRecOn b succ isSuccPrelimit) :=
  prelimitRecOn_succ_of_not_isMax _ _ _

end LinearOrder

end prelimitRecOn

section limitRecOn

section PartialOrder

variable [PartialOrder α] [SuccOrder α] [WellFoundedLT α] (isMin : ∀ a, IsMin a → motive a)
  (succ : ∀ a, ¬IsMax a → motive a → motive (Order.succ a))
  (isSuccLimit : ∀ a, IsSuccLimit a → (∀ b < a, motive b) → motive a)

variable (b) in
open Classical in
/-- Recursion principle on a well-founded partial `SuccOrder`, separating out the case of a
minimal element. -/
@[to_dual (attr := elab_as_elim)
/-- Recursion principle on a well-founded partial `PredOrder`, separating out the case of a
minimal element. -/]
noncomputable def limitRecOn : motive b :=
  prelimitRecOn b succ fun a ha IH ↦
    if h : IsMin a then isMin a h else isSuccLimit a (ha.isSuccLimit_of_not_isMin h) IH

@[to_dual (attr := simp)]
theorem limitRecOn_isMin (hb : IsMin b) : limitRecOn b isMin succ isSuccLimit = isMin b hb := by
#print axioms limitRecOn_isMin
  rw [limitRecOn, prelimitRecOn_of_isSuccPrelimit _ _ hb.isSuccPrelimit, dif_pos hb]

@[to_dual (attr := simp)]
theorem limitRecOn_of_isSuccLimit (hb : IsSuccLimit b) :
#print axioms limitRecOn_of_isSuccLimit
    limitRecOn b isMin succ isSuccLimit =
      isSuccLimit b hb fun x _ ↦ limitRecOn x isMin succ isSuccLimit := by
  rw [limitRecOn, prelimitRecOn_of_isSuccPrelimit _ _ hb.isSuccPrelimit, dif_neg hb.not_isMin]; rfl

end PartialOrder

section LinearOrder

variable [LinearOrder α] [SuccOrder α] [WellFoundedLT α] (isMin : ∀ a, IsMin a → motive a)
  (succ : ∀ a, ¬IsMax a → motive a → motive (Order.succ a))
  (isSuccLimit : ∀ a, IsSuccLimit a → (∀ b < a, motive b) → motive a)

@[to_dual]
theorem limitRecOn_succ_of_not_isMax (hb : ¬IsMax b) :
#print axioms limitRecOn_succ_of_not_isMax
    limitRecOn (Order.succ b) isMin succ isSuccLimit =
      succ b hb (limitRecOn b isMin succ isSuccLimit) := by
  rw [limitRecOn, prelimitRecOn_succ_of_not_isMax]; rfl

@[to_dual (attr := simp)]
theorem limitRecOn_succ [NoMaxOrder α] (b : α) :
#print axioms limitRecOn_succ
    limitRecOn (Order.succ b) isMin succ isSuccLimit =
      succ b (not_isMax b) (limitRecOn b isMin succ isSuccLimit) :=
  limitRecOn_succ_of_not_isMax isMin succ isSuccLimit _

end LinearOrder

end limitRecOn

end SuccOrder

#print axioms IsSuccPrelimit
#print axioms not_isSuccPrelimit_iff_exists_covBy
#print axioms IsSuccPrelimit.of_dense
#print axioms isSuccPrelimit_toDual_iff
#print axioms IsSuccLimit
#print axioms IsSuccLimit.not_isMin
#print axioms IsSuccLimit.isSuccPrelimit
#print axioms IsSuccPrelimit.isSuccLimit_of_not_isMin
#print axioms IsSuccPrelimit.isSuccLimit
#print axioms isSuccPrelimit_iff_isSuccLimit_of_not_isMin
#print axioms isSuccPrelimit_iff_isSuccLimit
#print axioms _root_.IsMin.not_isSuccLimit
#print axioms _root_.IsMin.isSuccPrelimit
#print axioms IsSuccLimit.nonempty_Iio
#print axioms isSuccPrelimit_bot
#print axioms not_isSuccLimit_bot
#print axioms IsSuccLimit.ne_bot
#print axioms not_isSuccLimit_iff
#print axioms IsSuccPrelimit.isMax
#print axioms IsSuccLimit.isMax
#print axioms not_isSuccPrelimit_succ_of_not_isMax
#print axioms not_isSuccLimit_succ_of_not_isMax
#print axioms IsSuccPrelimit.mid
#print axioms IsSuccPrelimit.succ_ne
#print axioms IsSuccLimit.succ_ne
#print axioms not_isSuccPrelimit_succ
#print axioms not_isSuccLimit_succ
#print axioms IsSuccPrelimit.isMin_of_noMax
#print axioms isSuccPrelimit_iff_of_noMax
#print axioms not_isSuccLimit_of_noMax
#print axioms not_isSuccPrelimit_of_noMax
#print axioms isSuccLimit_iff
#print axioms IsSuccLimit.bot_lt
#print axioms isSuccPrelimit_of_succ_ne
#print axioms not_isSuccPrelimit_iff
#print axioms mem_range_succ_of_not_isSuccPrelimit
#print axioms mem_range_succ_or_isSuccPrelimit
#print axioms isMin_or_mem_range_succ_or_isSuccLimit
#print axioms isSuccPrelimit_of_succ_lt
#print axioms IsSuccPrelimit.succ_lt
#print axioms IsSuccLimit.succ_lt
#print axioms IsSuccPrelimit.succ_lt_iff
#print axioms IsSuccLimit.succ_lt_iff
#print axioms isSuccPrelimit_iff_succ_lt
#print axioms isSuccPrelimit_iff_succ_ne
#print axioms not_isSuccPrelimit_iff'
#print axioms IsSuccPrelimit.isMin
#print axioms isSuccPrelimit_iff
#print axioms not_isSuccLimit
#print axioms not_isSuccPrelimit
#print axioms IsSuccPrelimit.le_iff_forall_le
#print axioms IsSuccLimit.le_iff_forall_le
#print axioms IsSuccPrelimit.lt_iff_exists_lt
#print axioms IsSuccLimit.lt_iff_exists_lt
#print axioms _root_.IsLUB.isSuccPrelimit_of_notMem
#print axioms _root_.IsLUB.mem_of_not_isSuccPrelimit
#print axioms _root_.IsLUB.isSuccLimit_of_notMem
#print axioms _root_.IsLUB.mem_of_not_isSuccLimit
#print axioms IsSuccPrelimit.isLUB_Iio
#print axioms IsSuccLimit.isLUB_Iio
#print axioms isLUB_Iio_iff_isSuccPrelimit
#print axioms IsSuccPrelimit.le_succ_iff
#print axioms IsSuccLimit.le_succ_iff
#print axioms isSuccLimit_toDual_iff
#print axioms isPredLimit_toDual_iff
#print axioms IsPredLimit.nonempty_Ioi
#print axioms not_isPredLimit_of_not_isPredPrelimit
#print axioms IsPredPrelimit.isMax_of_noMin
#print axioms isPredPrelimit_iff_of_noMin
#print axioms not_isPredPrelimit_of_noMin
#print axioms not_isPredLimit_of_noMin
#print axioms IsPredPrelimit.isMax
#print axioms isPredPrelimit_iff
#print axioms not_isPredLimit
#print axioms not_isPredPrelimit
#print axioms IsPredPrelimit.le_iff_forall_le
#print axioms IsPredLimit.le_iff_forall_le
#print axioms IsPredPrelimit.lt_iff_exists_lt
#print axioms IsPredLimit.lt_iff_exists_lt
#print axioms _root_.IsGLB.isPredPrelimit_of_notMem
#print axioms _root_.IsGLB.mem_of_not_isPredPrelimit
#print axioms _root_.IsGLB.isPredLimit_of_notMem
#print axioms _root_.IsGLB.mem_of_not_isPredLimit
#print axioms IsPredPrelimit.isGLB_Ioi
#print axioms IsPredLimit.isGLB_Ioi
#print axioms isGLB_Ioi_iff_isPredPrelimit
#print axioms isSuccPrelimitRecOn
#print axioms isSuccPrelimitRecOn_of_isSuccPrelimit
#print axioms isSuccPrelimitRecOn_succ_of_not_isMax
#print axioms isSuccPrelimitRecOn_succ
#print axioms isSuccLimitRecOn
#print axioms isSuccLimitRecOn_of_isSuccLimit
#print axioms isSuccLimitRecOn_succ_of_not_isMax
#print axioms isSuccLimitRecOn_succ
#print axioms isSuccLimitRecOn_of_isMin
#print axioms prelimitRecOn
#print axioms prelimitRecOn_of_isSuccPrelimit
#print axioms prelimitRecOn_succ_of_not_isMax
#print axioms prelimitRecOn_succ
#print axioms limitRecOn
#print axioms limitRecOn_isMin
#print axioms limitRecOn_of_isSuccLimit
#print axioms limitRecOn_succ_of_not_isMax
#print axioms limitRecOn_succ
