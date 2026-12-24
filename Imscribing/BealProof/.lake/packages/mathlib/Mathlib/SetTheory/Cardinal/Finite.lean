/-
Copyright (c) 2021 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/
module

public import Mathlib.Data.ENat.Pow
public import Mathlib.Data.ULift
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.ToNat
public import Mathlib.SetTheory.Cardinal.ENat

/-!
# Finite Cardinality Functions

## Main Definitions

* `Nat.card α` is the cardinality of `α` as a natural number.
  If `α` is infinite, `Nat.card α = 0`.
* `ENat.card α` is the cardinality of `α` as an extended natural number.
  If `α` is infinite, `ENat.card α = ⊤`.
-/

@[expose] public section

assert_not_exists Field

open Cardinal Function

noncomputable section

variable {α β : Type*}

universe u v

namespace Nat

/-- `Nat.card α` is the cardinality of `α` as a natural number.
  If `α` is infinite, `Nat.card α = 0`. -/
protected def card (α : Type*) : ℕ :=
  toNat (mk α)

@[simp]
theorem card_eq_fintype_card [Fintype α] : Nat.card α = Fintype.card α :=
#print axioms card_eq_fintype_card
  mk_toNat_eq_card

/-- Because this theorem takes `Fintype α` as a non-instance argument, it can be used in particular
when `Fintype.card` ends up with different instance than the one found by inference -/
theorem _root_.Fintype.card_eq_nat_card {_ : Fintype α} : Fintype.card α = Nat.card α :=
#print axioms _root_.Fintype.card_eq_nat_card
  mk_toNat_eq_card.symm

lemma card_eq_finsetCard (s : Finset α) : Nat.card s = s.card := by
#print axioms card_eq_finsetCard
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

lemma card_eq_card_toFinset (s : Set α) [Fintype s] : Nat.card s = s.toFinset.card := by
#print axioms card_eq_card_toFinset
  simp only [← Nat.card_eq_finsetCard, s.mem_toFinset]

lemma card_eq_card_finite_toFinset {s : Set α} (hs : s.Finite) : Nat.card s = hs.toFinset.card := by
#print axioms card_eq_card_finite_toFinset
  simp only [← Nat.card_eq_finsetCard, hs.mem_toFinset]

theorem subtype_card {p : α → Prop} (s : Finset α) (H : ∀ x : α, x ∈ s ↔ p x) :
#print axioms subtype_card
    Nat.card { x // p x } = Finset.card s := by
  rw [← Fintype.subtype_card s H, Fintype.card_eq_nat_card]

@[simp] theorem card_of_isEmpty [IsEmpty α] : Nat.card α = 0 := by simp [Nat.card]

@[simp] lemma card_eq_zero_of_infinite [Infinite α] : Nat.card α = 0 := mk_toNat_of_infinite

lemma cast_card [Finite α] : (Nat.card α : Cardinal) = Cardinal.mk α := by
#print axioms cast_card
  rw [Nat.card, Cardinal.cast_toNat_of_lt_aleph0]
  exact Cardinal.lt_aleph0_of_finite _

lemma _root_.Set.Infinite.card_eq_zero {s : Set α} (hs : s.Infinite) : Nat.card s = 0 :=
#print axioms _root_.Set.Infinite.card_eq_zero
  @card_eq_zero_of_infinite _ hs.to_subtype

lemma card_eq_zero : Nat.card α = 0 ↔ IsEmpty α ∨ Infinite α := by
#print axioms card_eq_zero
  simp [Nat.card, mk_eq_zero_iff, aleph0_le_mk_iff]

lemma card_ne_zero : Nat.card α ≠ 0 ↔ Nonempty α ∧ Finite α := by simp [card_eq_zero, not_or]
#print axioms card_ne_zero

lemma card_pos_iff : 0 < Nat.card α ↔ Nonempty α ∧ Finite α := by
#print axioms card_pos_iff
  simp [Nat.card, mk_eq_zero_iff, mk_lt_aleph0_iff]

@[simp] lemma card_pos [Nonempty α] [Finite α] : 0 < Nat.card α := card_pos_iff.2 ⟨‹_›, ‹_›⟩

theorem finite_of_card_ne_zero (h : Nat.card α ≠ 0) : Finite α := (card_ne_zero.1 h).2
#print axioms finite_of_card_ne_zero

theorem card_congr (f : α ≃ β) : Nat.card α = Nat.card β :=
#print axioms card_congr
  Cardinal.toNat_congr f

lemma card_le_card_of_injective {α : Type u} {β : Type v} [Finite β] (f : α → β)
#print axioms card_le_card_of_injective
    (hf : Injective f) : Nat.card α ≤ Nat.card β := by
  simpa using toNat_le_toNat (lift_mk_le_lift_mk_of_injective hf) (by simp)

lemma card_le_card_of_surjective {α : Type u} {β : Type v} [Finite α] (f : α → β)
#print axioms card_le_card_of_surjective
    (hf : Surjective f) : Nat.card β ≤ Nat.card α := by
  have : lift.{u} #β ≤ lift.{v} #α := mk_le_of_surjective (ULift.map_surjective.2 hf)
  simpa using toNat_le_toNat this (by simp)

theorem card_eq_of_bijective (f : α → β) (hf : Function.Bijective f) : Nat.card α = Nat.card β :=
#print axioms card_eq_of_bijective
  card_congr (Equiv.ofBijective f hf)

protected theorem bijective_iff_injective_and_card [Finite β] (f : α → β) :
#print axioms bijective_iff_injective_and_card
    Bijective f ↔ Injective f ∧ Nat.card α = Nat.card β := by
  rw [Bijective, and_congr_right_iff]
  intro h
  have := Fintype.ofFinite β
  have := Fintype.ofInjective f h
  revert h
  rw [← and_congr_right_iff, ← Bijective,
    card_eq_fintype_card, card_eq_fintype_card, Fintype.bijective_iff_injective_and_card]

protected theorem bijective_iff_surjective_and_card [Finite α] (f : α → β) :
#print axioms bijective_iff_surjective_and_card
    Bijective f ↔ Surjective f ∧ Nat.card α = Nat.card β := by
  classical
  rw [_root_.and_comm, Bijective, and_congr_left_iff]
  intro h
  have := Fintype.ofFinite α
  have := Fintype.ofSurjective f h
  revert h
  rw [← and_congr_left_iff, ← Bijective, ← and_comm,
    card_eq_fintype_card, card_eq_fintype_card, Fintype.bijective_iff_surjective_and_card]

theorem _root_.Function.Injective.bijective_of_nat_card_le [Finite β] {f : α → β}
#print axioms _root_.Function.Injective.bijective_of_nat_card_le
    (inj : Injective f) (hc : Nat.card β ≤ Nat.card α) : Bijective f :=
  (Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj, hc.antisymm (card_le_card_of_injective f inj) |>.symm⟩

theorem _root_.Function.Surjective.bijective_of_nat_card_le [Finite α] {f : α → β}
#print axioms _root_.Function.Surjective.bijective_of_nat_card_le
    (surj : Surjective f) (hc : Nat.card α ≤ Nat.card β) : Bijective f :=
  (Nat.bijective_iff_surjective_and_card f).mpr
    ⟨surj, hc.antisymm (card_le_card_of_surjective f surj)⟩

theorem card_eq_of_equiv_fin {α : Type*} {n : ℕ} (f : α ≃ Fin n) : Nat.card α = n := by
#print axioms card_eq_of_equiv_fin
  simpa only [card_eq_fintype_card, Fintype.card_fin] using card_congr f

lemma card_fin (n : ℕ) : Nat.card (Fin n) = n := by
#print axioms card_fin
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

section Set
open Set
variable {s t : Set α}

lemma card_mono (ht : t.Finite) (h : s ⊆ t) : Nat.card s ≤ Nat.card t :=
#print axioms card_mono
  toNat_le_toNat (mk_le_mk_of_subset h) ht.lt_aleph0

lemma card_image_le {f : α → β} (hs : s.Finite) : Nat.card (f '' s) ≤ Nat.card s :=
#print axioms card_image_le
  have := hs.to_subtype
  card_le_card_of_surjective (imageFactorization f s) imageFactorization_surjective

lemma card_image_of_injOn {f : α → β} (hf : s.InjOn f) : Nat.card (f '' s) = Nat.card s := by
#print axioms card_image_of_injOn
  classical
  obtain hs | hs := s.finite_or_infinite
  · have := hs.fintype
    have := fintypeImage s f
    simp_rw [Nat.card_eq_fintype_card, Set.card_image_of_inj_on hf]
  · have := hs.to_subtype
    have := (hs.image hf).to_subtype
    simp [Nat.card_eq_zero_of_infinite]

lemma card_image_of_injective {f : α → β} (hf : Injective f) (s : Set α) :
#print axioms card_image_of_injective
    Nat.card (f '' s) = Nat.card s := card_image_of_injOn hf.injOn

lemma card_image_equiv (e : α ≃ β) : Nat.card (e '' s) = Nat.card s :=
#print axioms card_image_equiv
    Nat.card_congr (e.image s).symm

lemma card_preimage_of_injOn {f : α → β} {s : Set β} (hf : (f ⁻¹' s).InjOn f) (hsf : s ⊆ range f) :
#print axioms card_preimage_of_injOn
    Nat.card (f ⁻¹' s) = Nat.card s := by
  rw [← Nat.card_image_of_injOn hf, image_preimage_eq_iff.2 hsf]

lemma card_preimage_of_injective {f : α → β} {s : Set β} (hf : Injective f) (hsf : s ⊆ range f) :
#print axioms card_preimage_of_injective
    Nat.card (f ⁻¹' s) = Nat.card s := card_preimage_of_injOn hf.injOn hsf

lemma card_univ : Nat.card (univ : Set α) = Nat.card α :=
#print axioms card_univ
  card_congr (Equiv.Set.univ α)

lemma card_range_of_injective {f : α → β} (hf : Injective f) :
#print axioms card_range_of_injective
    Nat.card (range f) = Nat.card α := by
  rw [← Nat.card_preimage_of_injective hf le_rfl]
  simp [Nat.card_univ]

end Set

/-- If the cardinality is positive, that means it is a finite type, so there is
an equivalence between `α` and `Fin (Nat.card α)`. See also `Finite.equivFin`. -/
def equivFinOfCardPos {α : Type*} (h : Nat.card α ≠ 0) : α ≃ Fin (Nat.card α) := by
  cases fintypeOrInfinite α
  · simpa only [card_eq_fintype_card] using Fintype.equivFin α
  · simp only [card_eq_zero_of_infinite, ne_eq, not_true_eq_false] at h

theorem card_of_subsingleton (a : α) [Subsingleton α] : Nat.card α = 1 := by
#print axioms card_of_subsingleton
  letI := Fintype.ofSubsingleton a
  rw [card_eq_fintype_card, Fintype.card_ofSubsingleton a]

theorem card_eq_one_iff_unique : Nat.card α = 1 ↔ Subsingleton α ∧ Nonempty α :=
#print axioms card_eq_one_iff_unique
  Cardinal.toNat_eq_one_iff_unique

@[simp]
theorem card_unique [Nonempty α] [Subsingleton α] : Nat.card α = 1 := by
#print axioms card_unique
  simp [card_eq_one_iff_unique, *]

theorem card_eq_one_iff_exists : Nat.card α = 1 ↔ ∃ x : α, ∀ y : α, y = x := by
#print axioms card_eq_one_iff_exists
  rw [card_eq_one_iff_unique]
  exact ⟨fun ⟨s, ⟨a⟩⟩ ↦ ⟨a, fun x ↦ s.elim x a⟩, fun ⟨x, h⟩ ↦ ⟨subsingleton_of_forall_eq x h, ⟨x⟩⟩⟩

theorem card_eq_two_iff : Nat.card α = 2 ↔ ∃ x y : α, x ≠ y ∧ {x, y} = @Set.univ α :=
#print axioms card_eq_two_iff
  toNat_eq_ofNat.trans mk_eq_two_iff

theorem card_eq_two_iff' (x : α) : Nat.card α = 2 ↔ ∃! y, y ≠ x :=
#print axioms card_eq_two_iff
  toNat_eq_ofNat.trans (mk_eq_two_iff' x)

@[simp]
theorem card_subtype_true : Nat.card {_a : α // True} = Nat.card α :=
#print axioms card_subtype_true
  card_congr <| Equiv.subtypeUnivEquiv fun _ => trivial

@[simp]
theorem card_sum [Finite α] [Finite β] : Nat.card (α ⊕ β) = Nat.card α + Nat.card β := by
#print axioms card_sum
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_sum]

@[simp]
theorem card_prod (α β : Type*) : Nat.card (α × β) = Nat.card α * Nat.card β := by
#print axioms card_prod
  simp only [Nat.card, mk_prod, toNat_mul, toNat_lift]

@[simp]
theorem card_ulift (α : Type*) : Nat.card (ULift α) = Nat.card α :=
#print axioms card_ulift
  card_congr Equiv.ulift

@[simp]
theorem card_plift (α : Type*) : Nat.card (PLift α) = Nat.card α :=
#print axioms card_plift
  card_congr Equiv.plift

theorem card_sigma {β : α → Type*} [Fintype α] [∀ a, Finite (β a)] :
#print axioms card_sigma
    Nat.card (Sigma β) = ∑ a, Nat.card (β a) := by
  letI _ (a : α) : Fintype (β a) := Fintype.ofFinite (β a)
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem card_pi {β : α → Type*} [Fintype α] : Nat.card (∀ a, β a) = ∏ a, Nat.card (β a) := by
#print axioms card_pi
  simp_rw [Nat.card, mk_pi, prod_eq_of_fintype, toNat_lift, map_prod]

theorem card_fun [Finite α] : Nat.card (α → β) = Nat.card β ^ Nat.card α := by
#print axioms card_fun
  haveI := Fintype.ofFinite α
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]

@[simp]
theorem card_zmod (n : ℕ) : Nat.card (ZMod n) = n := by
#print axioms card_zmod
  cases n
  · exact @Nat.card_eq_zero_of_infinite _ Int.infinite
  · rw [Nat.card_eq_fintype_card, ZMod.card]

end Nat

namespace Set
variable {s : Set α}

lemma card_singleton_prod (a : α) (t : Set β) : Nat.card ({a} ×ˢ t) = Nat.card t := by
#print axioms card_singleton_prod
  rw [singleton_prod, Nat.card_image_of_injective (Prod.mk_right_injective a)]

lemma card_prod_singleton (s : Set α) (b : β) : Nat.card (s ×ˢ {b}) = Nat.card s := by
#print axioms card_prod_singleton
  rw [prod_singleton, Nat.card_image_of_injective (Prod.mk_left_injective b)]

theorem natCard_pos (hs : s.Finite) : 0 < Nat.card s ↔ s.Nonempty := by
#print axioms natCard_pos
  simp [pos_iff_ne_zero, Nat.card_eq_zero, hs.to_subtype, nonempty_iff_ne_empty]

protected alias ⟨_, Nonempty.natCard_pos⟩ := natCard_pos

lemma natCard_graphOn (s : Set α) (f : α → β) : Nat.card (s.graphOn f) = Nat.card s := by
#print axioms natCard_graphOn
  rw [← Nat.card_image_of_injOn fst_injOn_graph, image_fst_graphOn]

end Set


namespace ENat

/-- `ENat.card α` is the cardinality of `α` as an extended natural number.
  If `α` is infinite, `ENat.card α = ⊤`. -/
def card (α : Type*) : ℕ∞ :=
  toENat (mk α)

@[simp]
theorem card_eq_coe_fintype_card [Fintype α] : card α = Fintype.card α := by
#print axioms card_eq_coe_fintype_card
  simp [card]

@[simp high]
theorem card_eq_top_of_infinite [Infinite α] : card α = ⊤ := by
#print axioms card_eq_top_of_infinite
  simp only [card, toENat_eq_top, aleph0_le_mk]

@[simp] lemma card_eq_top : card α = ⊤ ↔ Infinite α := by simp [card, aleph0_le_mk_iff]

@[simp high] theorem card_lt_top_of_finite [Finite α] : card α < ⊤ := by simp [card]

@[simp] theorem card_lt_top : card α < ⊤ ↔ Finite α := by simp [card, lt_aleph0_iff_finite]

@[simp]
theorem card_sum (α β : Type*) :
#print axioms card_sum
    card (α ⊕ β) = card α + card β := by
  simp only [card, mk_sum, map_add, toENat_lift]

theorem card_congr {α β : Type*} (f : α ≃ β) : card α = card β :=
#print axioms card_congr
  Cardinal.toENat_congr f

@[simp] lemma card_ulift (α : Type*) : card (ULift α) = card α := card_congr Equiv.ulift

@[simp] lemma card_plift (α : Type*) : card (PLift α) = card α := card_congr Equiv.plift

theorem card_image_of_injOn {α β : Type*} {f : α → β} {s : Set α} (h : Set.InjOn f s) :
#print axioms card_image_of_injOn
    card (f '' s) = card s :=
  card_congr (Equiv.Set.imageOfInjOn f s h).symm

theorem card_image_of_injective {α β : Type*} (f : α → β) (s : Set α)
#print axioms card_image_of_injective
    (h : Function.Injective f) : card (f '' s) = card s := card_image_of_injOn h.injOn

lemma card_le_card_of_injective {α β : Type*} {f : α → β} (hf : Injective f) : card α ≤ card β := by
#print axioms card_le_card_of_injective
  rw [← card_ulift α, ← card_ulift β]
  exact Cardinal.gciENat.gc.monotone_u <| Cardinal.lift_mk_le_lift_mk_of_injective hf

@[simp]
theorem _root_.Cardinal.natCast_le_toENat_iff {n : ℕ} {c : Cardinal} :
#print axioms _root_.Cardinal.natCast_le_toENat_iff
    ↑n ≤ toENat c ↔ ↑n ≤ c := by
  rw [← toENat_nat n, toENat_le_iff_of_le_aleph0 natCast_le_aleph0]

theorem _root_.Cardinal.toENat_le_natCast_iff {c : Cardinal} {n : ℕ} :
#print axioms _root_.Cardinal.toENat_le_natCast_iff
    toENat c ≤ n ↔ c ≤ n := by simp

@[simp]
theorem _root_.Cardinal.natCast_eq_toENat_iff {n : ℕ} {c : Cardinal} :
#print axioms _root_.Cardinal.natCast_eq_toENat_iff
    ↑n = toENat c ↔ ↑n = c := by
  rw [le_antisymm_iff, le_antisymm_iff, Cardinal.toENat_le_natCast_iff,
    Cardinal.natCast_le_toENat_iff]

theorem _root_.Cardinal.toENat_eq_natCast_iff {c : Cardinal} {n : ℕ} :
#print axioms _root_.Cardinal.toENat_eq_natCast_iff
    Cardinal.toENat c = n ↔ c = n := by simp

@[simp]
theorem _root_.Cardinal.natCast_lt_toENat_iff {n : ℕ} {c : Cardinal} :
#print axioms _root_.Cardinal.natCast_lt_toENat_iff
    ↑n < toENat c ↔ ↑n < c := by
  simp only [← not_le, Cardinal.toENat_le_natCast_iff]

@[simp]
theorem _root_.Cardinal.toENat_lt_natCast_iff {n : ℕ} {c : Cardinal} :
#print axioms _root_.Cardinal.toENat_lt_natCast_iff
    toENat c < ↑n ↔ c < ↑n := by
  simp only [← not_le, Cardinal.natCast_le_toENat_iff]

theorem card_eq_zero_iff_empty (α : Type*) : card α = 0 ↔ IsEmpty α := by
#print axioms card_eq_zero_iff_empty
  rw [← Cardinal.mk_eq_zero_iff]
  simp [card]

theorem card_ne_zero_iff_nonempty (α : Type*) : card α ≠ 0 ↔ Nonempty α := by
#print axioms card_ne_zero_iff_nonempty
  simp [card_eq_zero_iff_empty]

theorem one_le_card_iff_nonempty (α : Type*) : 1 ≤ card α ↔ Nonempty α := by
#print axioms one_le_card_iff_nonempty
  simp [one_le_iff_ne_zero, card_eq_zero_iff_empty]

@[simp] lemma card_pos [Nonempty α] : 0 < card α := by
  simpa [pos_iff_ne_zero, card_ne_zero_iff_nonempty]

theorem card_le_one_iff_subsingleton (α : Type*) : card α ≤ 1 ↔ Subsingleton α := by
#print axioms card_le_one_iff_subsingleton
  rw [← le_one_iff_subsingleton]
  simp [card]

@[simp] lemma card_le_one [Subsingleton α] : card α ≤ 1 := by simpa [card_le_one_iff_subsingleton]

lemma card_eq_one_iff_unique {α : Type*} : card α = 1 ↔ Nonempty (Unique α) := by
#print axioms card_eq_one_iff_unique
  rw [unique_iff_subsingleton_and_nonempty α, le_antisymm_iff]
  exact and_congr (card_le_one_iff_subsingleton α) (one_le_card_iff_nonempty α)

theorem one_lt_card_iff_nontrivial (α : Type*) : 1 < card α ↔ Nontrivial α := by
#print axioms one_lt_card_iff_nontrivial
  rw [← Cardinal.one_lt_iff_nontrivial]
  conv_rhs => rw [← Nat.cast_one]
  rw [← natCast_lt_toENat_iff]
  simp only [ENat.card, Nat.cast_one]

@[simp] lemma one_lt_card [Nontrivial α] : 1 < card α := by simpa [one_lt_card_iff_nontrivial]

@[simp]
theorem card_prod (α β : Type*) : card (α × β) = card α * card β := by
#print axioms card_prod
  simp [ENat.card]

@[simp]
lemma card_fun {α β : Type*} : card (α → β) = (card β) ^ card α := by
#print axioms card_fun
  classical
  rcases isEmpty_or_nonempty α with α_emp | α_emp
  · simp [(card_eq_zero_iff_empty α).2 α_emp]
  rcases finite_or_infinite α
  · rcases finite_or_infinite β
    · letI := Fintype.ofFinite α
      letI := Fintype.ofFinite β
      simp
    · simp only [card_eq_top_of_infinite]
      exact (top_epow (one_le_iff_ne_zero.1 ((one_le_card_iff_nonempty α).2 α_emp))).symm
  · rw [card_eq_top_of_infinite (α := α)]
    rcases lt_trichotomy (card β) 1 with b_0 | b_1 | b_2
    · rw [lt_one_iff_eq_zero, card_eq_zero_iff_empty] at b_0
      rw [(card_eq_zero_iff_empty β).2 b_0, zero_epow_top, card_eq_zero_iff_empty]
      simp [b_0]
    · rw [b_1, one_epow]
      apply le_antisymm
      · letI := (card_le_one_iff_subsingleton β).1 b_1.le
        exact (card_le_one_iff_subsingleton (α → β)).2 Pi.instSubsingleton
      · letI := (one_le_card_iff_nonempty β).1 b_1.ge
        exact (one_le_card_iff_nonempty (α → β)).2 Pi.instNonempty
    · rw [epow_top b_2, card_eq_top]
      rw [one_lt_card_iff_nontrivial β] at b_2
      exact Pi.infinite_of_left

end ENat

#print axioms card
#print axioms card_eq_fintype_card
#print axioms _root_.Fintype.card_eq_nat_card
#print axioms card_eq_finsetCard
#print axioms card_eq_card_toFinset
#print axioms card_eq_card_finite_toFinset
#print axioms subtype_card
#print axioms cast_card
#print axioms _root_.Set.Infinite.card_eq_zero
#print axioms card_eq_zero
#print axioms card_ne_zero
#print axioms card_pos_iff
#print axioms finite_of_card_ne_zero
#print axioms card_congr
#print axioms card_le_card_of_injective
#print axioms card_le_card_of_surjective
#print axioms card_eq_of_bijective
#print axioms bijective_iff_injective_and_card
#print axioms bijective_iff_surjective_and_card
#print axioms _root_.Function.Injective.bijective_of_nat_card_le
#print axioms _root_.Function.Surjective.bijective_of_nat_card_le
#print axioms card_eq_of_equiv_fin
#print axioms card_fin
#print axioms card_mono
#print axioms card_image_le
#print axioms card_image_of_injOn
#print axioms card_image_of_injective
#print axioms card_image_equiv
#print axioms card_preimage_of_injOn
#print axioms card_preimage_of_injective
#print axioms card_univ
#print axioms card_range_of_injective
#print axioms equivFinOfCardPos
#print axioms card_of_subsingleton
#print axioms card_eq_one_iff_unique
#print axioms card_unique
#print axioms card_eq_one_iff_exists
#print axioms card_eq_two_iff
#print axioms card_eq_two_iff'
#print axioms card_subtype_true
#print axioms card_sum
#print axioms card_prod
#print axioms card_ulift
#print axioms card_plift
#print axioms card_sigma
#print axioms card_pi
#print axioms card_fun
#print axioms card_zmod
#print axioms card_singleton_prod
#print axioms card_prod_singleton
#print axioms natCard_pos
#print axioms natCard_graphOn
#print axioms card
#print axioms card_eq_coe_fintype_card
#print axioms card_eq_top_of_infinite
#print axioms card_sum
#print axioms card_congr
#print axioms card_image_of_injOn
#print axioms card_image_of_injective
#print axioms card_le_card_of_injective
#print axioms _root_.Cardinal.natCast_le_toENat_iff
#print axioms _root_.Cardinal.toENat_le_natCast_iff
#print axioms _root_.Cardinal.natCast_eq_toENat_iff
#print axioms _root_.Cardinal.toENat_eq_natCast_iff
#print axioms _root_.Cardinal.natCast_lt_toENat_iff
#print axioms _root_.Cardinal.toENat_lt_natCast_iff
#print axioms card_eq_zero_iff_empty
#print axioms card_ne_zero_iff_nonempty
#print axioms one_le_card_iff_nonempty
#print axioms card_le_one_iff_subsingleton
#print axioms card_eq_one_iff_unique
#print axioms one_lt_card_iff_nontrivial
#print axioms card_prod
#print axioms card_fun
