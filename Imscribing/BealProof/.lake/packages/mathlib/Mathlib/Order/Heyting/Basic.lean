/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Order.PropInstances
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Heyting algebras

This file defines Heyting, co-Heyting and bi-Heyting algebras.

A Heyting algebra is a bounded distributive lattice with an implication operation `⇨` such that
`a ≤ b ⇨ c ↔ a ⊓ b ≤ c`. It also comes with a pseudo-complement `ᶜ`, such that `aᶜ = a ⇨ ⊥`.

Co-Heyting algebras are dual to Heyting algebras. They have a difference `\` and a negation `￢`
such that `a \ b ≤ c ↔ a ≤ b ⊔ c` and `￢a = ⊤ \ a`.

Bi-Heyting algebras are Heyting algebras that are also co-Heyting algebras.

From a logic standpoint, Heyting algebras precisely model intuitionistic logic, whereas Boolean
algebras model classical logic.

Heyting algebras are the order-theoretic equivalent of Cartesian closed categories.

## Main declarations

* `GeneralizedHeytingAlgebra`: Heyting algebra without a top element (nor negation).
* `GeneralizedCoheytingAlgebra`: Co-Heyting algebra without a bottom element (nor complement).
* `HeytingAlgebra`: Heyting algebra.
* `CoheytingAlgebra`: Co-Heyting algebra.
* `BiheytingAlgebra`: Bi-Heyting algebra.

## References

* [Francis Borceux, *Handbook of Categorical Algebra III*][borceux-vol3]

## Tags

Heyting, Brouwer, algebra, implication, negation, intuitionistic
-/

@[expose] public section

assert_not_exists RelIso

open Function OrderDual

universe u

variable {ι α β : Type*}

/-! ### Notation -/

section
variable (α β)

instance Prod.instHImp [HImp α] [HImp β] : HImp (α × β) :=
  ⟨fun a b => (a.1 ⇨ b.1, a.2 ⇨ b.2)⟩

instance Prod.instHNot [HNot α] [HNot β] : HNot (α × β) :=
  ⟨fun a => (￢a.1, ￢a.2)⟩

instance Prod.instSDiff [SDiff α] [SDiff β] : SDiff (α × β) :=
  ⟨fun a b => (a.1 \ b.1, a.2 \ b.2)⟩

instance Prod.instCompl [Compl α] [Compl β] : Compl (α × β) :=
  ⟨fun a => (a.1ᶜ, a.2ᶜ)⟩

end

@[simp]
theorem fst_himp [HImp α] [HImp β] (a b : α × β) : (a ⇨ b).1 = a.1 ⇨ b.1 :=
#print axioms fst_himp
  rfl

@[simp]
theorem snd_himp [HImp α] [HImp β] (a b : α × β) : (a ⇨ b).2 = a.2 ⇨ b.2 :=
#print axioms snd_himp
  rfl

@[simp]
theorem fst_hnot [HNot α] [HNot β] (a : α × β) : (￢a).1 = ￢a.1 :=
#print axioms fst_hnot
  rfl

@[simp]
theorem snd_hnot [HNot α] [HNot β] (a : α × β) : (￢a).2 = ￢a.2 :=
#print axioms snd_hnot
  rfl

@[simp]
theorem fst_sdiff [SDiff α] [SDiff β] (a b : α × β) : (a \ b).1 = a.1 \ b.1 :=
#print axioms fst_sdiff
  rfl

@[simp]
theorem snd_sdiff [SDiff α] [SDiff β] (a b : α × β) : (a \ b).2 = a.2 \ b.2 :=
#print axioms snd_sdiff
  rfl

@[simp]
theorem fst_compl [Compl α] [Compl β] (a : α × β) : aᶜ.1 = a.1ᶜ :=
#print axioms fst_compl
  rfl

@[simp]
theorem snd_compl [Compl α] [Compl β] (a : α × β) : aᶜ.2 = a.2ᶜ :=
#print axioms snd_compl
  rfl

namespace Pi

variable {π : ι → Type*}

instance [∀ i, HImp (π i)] : HImp (∀ i, π i) :=
  ⟨fun a b i => a i ⇨ b i⟩

instance [∀ i, HNot (π i)] : HNot (∀ i, π i) :=
  ⟨fun a i => ￢a i⟩

@[push ←]
theorem himp_def [∀ i, HImp (π i)] (a b : ∀ i, π i) : a ⇨ b = fun i => a i ⇨ b i :=
#print axioms himp_def
  rfl

@[push ←]
theorem hnot_def [∀ i, HNot (π i)] (a : ∀ i, π i) : ￢a = fun i => ￢a i :=
#print axioms hnot_def
  rfl

@[simp]
theorem himp_apply [∀ i, HImp (π i)] (a b : ∀ i, π i) (i : ι) : (a ⇨ b) i = a i ⇨ b i :=
#print axioms himp_apply
  rfl

@[simp]
theorem hnot_apply [∀ i, HNot (π i)] (a : ∀ i, π i) (i : ι) : (￢a) i = ￢a i :=
#print axioms hnot_apply
  rfl

end Pi

/-- A generalized Heyting algebra is a lattice with an additional binary operation `⇨` called
Heyting implication such that `(a ⇨ ·)` is right adjoint to `(a ⊓ ·)`.

This generalizes `HeytingAlgebra` by not requiring a bottom element. -/
class GeneralizedHeytingAlgebra (α : Type*) extends Lattice α, OrderTop α, HImp α where
  /-- `(a ⇨ ·)` is right adjoint to `(a ⊓ ·)` -/
  le_himp_iff (a b c : α) : a ≤ b ⇨ c ↔ a ⊓ b ≤ c

/-- A generalized co-Heyting algebra is a lattice with an additional binary
difference operation `\` such that `(· \ a)` is left adjoint to `(· ⊔ a)`.

This generalizes `CoheytingAlgebra` by not requiring a top element. -/
class GeneralizedCoheytingAlgebra (α : Type*) extends Lattice α, OrderBot α, SDiff α where
  /-- `(· \ a)` is left adjoint to `(· ⊔ a)` -/
  sdiff_le_iff (a b c : α) : a \ b ≤ c ↔ a ≤ b ⊔ c

/-- A Heyting algebra is a bounded lattice with an additional binary operation `⇨` called Heyting
implication such that `(a ⇨ ·)` is right adjoint to `(a ⊓ ·)`. -/
class HeytingAlgebra (α : Type*) extends GeneralizedHeytingAlgebra α, OrderBot α, Compl α where
  /-- `aᶜ` is defined as `a ⇨ ⊥` -/
  himp_bot (a : α) : a ⇨ ⊥ = aᶜ

/-- A co-Heyting algebra is a bounded lattice with an additional binary difference operation `\`
such that `(· \ a)` is left adjoint to `(· ⊔ a)`. -/
class CoheytingAlgebra (α : Type*) extends GeneralizedCoheytingAlgebra α, OrderTop α, HNot α where
  /-- `⊤ \ a` is `￢a` -/
  top_sdiff (a : α) : ⊤ \ a = ￢a

/-- A bi-Heyting algebra is a Heyting algebra that is also a co-Heyting algebra. -/
class BiheytingAlgebra (α : Type*) extends HeytingAlgebra α, SDiff α, HNot α where
  /-- `(· \ a)` is left adjoint to `(· ⊔ a)` -/
  sdiff_le_iff (a b c : α) : a \ b ≤ c ↔ a ≤ b ⊔ c
  /-- `⊤ \ a` is `￢a` -/
  top_sdiff (a : α) : ⊤ \ a = ￢a

-- See note [lower instance priority]
attribute [instance 100] GeneralizedHeytingAlgebra.toOrderTop
attribute [instance 100] GeneralizedCoheytingAlgebra.toOrderBot

-- See note [lower instance priority]
instance (priority := 100) HeytingAlgebra.toBoundedOrder [HeytingAlgebra α] : BoundedOrder α :=
  { bot_le := ‹HeytingAlgebra α›.bot_le }

-- See note [lower instance priority]
instance (priority := 100) CoheytingAlgebra.toBoundedOrder [CoheytingAlgebra α] : BoundedOrder α :=
  { ‹CoheytingAlgebra α› with }

-- See note [lower instance priority]
instance (priority := 100) BiheytingAlgebra.toCoheytingAlgebra [BiheytingAlgebra α] :
    CoheytingAlgebra α :=
  { ‹BiheytingAlgebra α› with }

-- See note [reducible non-instances]
/-- Construct a Heyting algebra from the lattice structure and Heyting implication alone. -/
abbrev HeytingAlgebra.ofHImp [DistribLattice α] [BoundedOrder α] (himp : α → α → α)
    (le_himp_iff : ∀ a b c, a ≤ himp b c ↔ a ⊓ b ≤ c) : HeytingAlgebra α :=
  { ‹DistribLattice α›, ‹BoundedOrder α› with
    himp,
    compl := fun a => himp a ⊥,
    le_himp_iff,
    himp_bot := fun _ => rfl }

-- See note [reducible non-instances]
/-- Construct a Heyting algebra from the lattice structure and complement operator alone. -/
abbrev HeytingAlgebra.ofCompl [DistribLattice α] [BoundedOrder α] (compl : α → α)
    (le_himp_iff : ∀ a b c, a ≤ compl b ⊔ c ↔ a ⊓ b ≤ c) : HeytingAlgebra α where
  himp := (compl · ⊔ ·)
  compl := compl
  le_himp_iff := le_himp_iff
  himp_bot _ := sup_bot_eq _

-- See note [reducible non-instances]
/-- Construct a co-Heyting algebra from the lattice structure and the difference alone. -/
abbrev CoheytingAlgebra.ofSDiff [DistribLattice α] [BoundedOrder α] (sdiff : α → α → α)
    (sdiff_le_iff : ∀ a b c, sdiff a b ≤ c ↔ a ≤ b ⊔ c) : CoheytingAlgebra α :=
  { ‹DistribLattice α›, ‹BoundedOrder α› with
    sdiff,
    hnot := fun a => sdiff ⊤ a,
    sdiff_le_iff,
    top_sdiff := fun _ => rfl }

-- See note [reducible non-instances]
/-- Construct a co-Heyting algebra from the difference and Heyting negation alone. -/
abbrev CoheytingAlgebra.ofHNot [DistribLattice α] [BoundedOrder α] (hnot : α → α)
    (sdiff_le_iff : ∀ a b c, a ⊓ hnot b ≤ c ↔ a ≤ b ⊔ c) : CoheytingAlgebra α where
  sdiff a b := a ⊓ hnot b
  hnot := hnot
  sdiff_le_iff := sdiff_le_iff
  top_sdiff _ := top_inf_eq _

/-! In this section, we'll give interpretations of these results in the Heyting algebra model of
intuitionistic logic,- where `≤` can be interpreted as "validates", `⇨` as "implies", `⊓` as "and",
`⊔` as "or", `⊥` as "false" and `⊤` as "true". Note that we confuse `→` and `⊢` because those are
the same in this logic.

See also `Prop.heytingAlgebra`. -/
section GeneralizedHeytingAlgebra

variable [GeneralizedHeytingAlgebra α] {a b c d : α}

/-- `p → q → r ↔ p ∧ q → r` -/
@[simp]
theorem le_himp_iff : a ≤ b ⇨ c ↔ a ⊓ b ≤ c :=
#print axioms le_himp_iff
  GeneralizedHeytingAlgebra.le_himp_iff _ _ _

/-- `p → q → r ↔ q ∧ p → r` -/
theorem le_himp_iff' : a ≤ b ⇨ c ↔ b ⊓ a ≤ c := by rw [le_himp_iff, inf_comm]
#print axioms le_himp_iff

/-- `p → q → r ↔ q → p → r` -/
theorem le_himp_comm : a ≤ b ⇨ c ↔ b ≤ a ⇨ c := by rw [le_himp_iff, le_himp_iff']
#print axioms le_himp_comm

/-- `p → q → p` -/
theorem le_himp : a ≤ b ⇨ a :=
#print axioms le_himp
  le_himp_iff.2 inf_le_left

/-- `p → p → q ↔ p → q` -/
theorem le_himp_iff_left : a ≤ a ⇨ b ↔ a ≤ b := by rw [le_himp_iff, inf_idem]
#print axioms le_himp_iff_left

/-- `p → p` -/
@[simp]
theorem himp_self : a ⇨ a = ⊤ :=
#print axioms himp_self
  top_le_iff.1 <| le_himp_iff.2 inf_le_right

/-- `(p → q) ∧ p → q` -/
theorem himp_inf_le : (a ⇨ b) ⊓ a ≤ b :=
#print axioms himp_inf_le
  le_himp_iff.1 le_rfl

/-- `p ∧ (p → q) → q` -/
theorem inf_himp_le : a ⊓ (a ⇨ b) ≤ b := by rw [inf_comm, ← le_himp_iff]
#print axioms inf_himp_le

/-- `p ∧ (p → q) ↔ p ∧ q` -/
@[simp]
theorem inf_himp (a b : α) : a ⊓ (a ⇨ b) = a ⊓ b :=
#print axioms inf_himp
  le_antisymm (le_inf inf_le_left <| by rw [inf_comm, ← le_himp_iff]) <| inf_le_inf_left _ le_himp

/-- `(p → q) ∧ p ↔ q ∧ p` -/
@[simp]
theorem himp_inf_self (a b : α) : (a ⇨ b) ⊓ a = b ⊓ a := by rw [inf_comm, inf_himp, inf_comm]
#print axioms himp_inf_self

/-- The **deduction theorem** in the Heyting algebra model of intuitionistic logic:
an implication holds iff the conclusion follows from the hypothesis. -/
@[simp]
theorem himp_eq_top_iff : a ⇨ b = ⊤ ↔ a ≤ b := by rw [← top_le_iff, le_himp_iff, top_inf_eq]
#print axioms himp_eq_top_iff

/-- `p → true`, `true → p ↔ p` -/
@[simp]
theorem himp_top : a ⇨ ⊤ = ⊤ :=
#print axioms himp_top
  himp_eq_top_iff.2 le_top

@[simp]
theorem top_himp : ⊤ ⇨ a = a :=
#print axioms top_himp
  eq_of_forall_le_iff fun b => by rw [le_himp_iff, inf_top_eq]

/-- `p → q → r ↔ p ∧ q → r` -/
theorem himp_himp (a b c : α) : a ⇨ b ⇨ c = a ⊓ b ⇨ c :=
#print axioms himp_himp
  eq_of_forall_le_iff fun d => by simp_rw [le_himp_iff, inf_assoc]

/-- `(q → r) → (p → q) → q → r` -/
theorem himp_le_himp_himp_himp : b ⇨ c ≤ (a ⇨ b) ⇨ a ⇨ c := by
#print axioms himp_le_himp_himp_himp
  rw [le_himp_iff, le_himp_iff, inf_assoc, himp_inf_self, ← inf_assoc, himp_inf_self, inf_assoc]
  exact inf_le_left

@[simp]
theorem himp_inf_himp_inf_le : (b ⇨ c) ⊓ (a ⇨ b) ⊓ a ≤ c := by
#print axioms himp_inf_himp_inf_le
  simpa using @himp_le_himp_himp_himp

/-- `p → q → r ↔ q → p → r` -/
theorem himp_left_comm (a b c : α) : a ⇨ b ⇨ c = b ⇨ a ⇨ c := by simp_rw [himp_himp, inf_comm]
#print axioms himp_left_comm

@[simp]
theorem himp_idem : b ⇨ b ⇨ a = b ⇨ a := by rw [himp_himp, inf_idem]
#print axioms himp_idem

theorem himp_inf_distrib (a b c : α) : a ⇨ b ⊓ c = (a ⇨ b) ⊓ (a ⇨ c) :=
#print axioms himp_inf_distrib
  eq_of_forall_le_iff fun d => by simp_rw [le_himp_iff, le_inf_iff, le_himp_iff]

theorem sup_himp_distrib (a b c : α) : a ⊔ b ⇨ c = (a ⇨ c) ⊓ (b ⇨ c) :=
#print axioms sup_himp_distrib
  eq_of_forall_le_iff fun d => by
    rw [le_inf_iff, le_himp_comm, sup_le_iff]
    simp_rw [le_himp_comm]

theorem himp_le_himp_left (h : a ≤ b) : c ⇨ a ≤ c ⇨ b :=
#print axioms himp_le_himp_left
  le_himp_iff.2 <| himp_inf_le.trans h

theorem himp_le_himp_right (h : a ≤ b) : b ⇨ c ≤ a ⇨ c :=
#print axioms himp_le_himp_right
  le_himp_iff.2 <| (inf_le_inf_left _ h).trans himp_inf_le

@[gcongr]
theorem himp_le_himp (hab : a ≤ b) (hcd : c ≤ d) : b ⇨ c ≤ a ⇨ d :=
#print axioms himp_le_himp
  (himp_le_himp_right hab).trans <| himp_le_himp_left hcd

@[simp]
theorem sup_himp_self_left (a b : α) : a ⊔ b ⇨ a = b ⇨ a := by
#print axioms sup_himp_self_left
  rw [sup_himp_distrib, himp_self, top_inf_eq]

@[simp]
theorem sup_himp_self_right (a b : α) : a ⊔ b ⇨ b = a ⇨ b := by
#print axioms sup_himp_self_right
  rw [sup_himp_distrib, himp_self, inf_top_eq]

theorem Codisjoint.himp_eq_right (h : Codisjoint a b) : b ⇨ a = a := by
#print axioms Codisjoint.himp_eq_right
  conv_rhs => rw [← @top_himp _ _ a]
  rw [← h.eq_top, sup_himp_self_left]

theorem Codisjoint.himp_eq_left (h : Codisjoint a b) : a ⇨ b = b :=
#print axioms Codisjoint.himp_eq_left
  h.symm.himp_eq_right

theorem Codisjoint.himp_inf_cancel_right (h : Codisjoint a b) : a ⇨ a ⊓ b = b := by
#print axioms Codisjoint.himp_inf_cancel_right
  rw [himp_inf_distrib, himp_self, top_inf_eq, h.himp_eq_left]

theorem Codisjoint.himp_inf_cancel_left (h : Codisjoint a b) : b ⇨ a ⊓ b = a := by
#print axioms Codisjoint.himp_inf_cancel_left
  rw [himp_inf_distrib, himp_self, inf_top_eq, h.himp_eq_right]

/-- See `himp_le` for a stronger version in Boolean algebras. -/
theorem Codisjoint.himp_le_of_right_le (hac : Codisjoint a c) (hba : b ≤ a) : c ⇨ b ≤ a :=
#print axioms Codisjoint.himp_le_of_right_le
  (himp_le_himp_left hba).trans_eq hac.himp_eq_right

theorem le_himp_himp : a ≤ (a ⇨ b) ⇨ b :=
#print axioms le_himp_himp
  le_himp_iff.2 inf_himp_le

@[simp] lemma himp_eq_himp_iff : b ⇨ a = a ⇨ b ↔ a = b := by simp [le_antisymm_iff]
lemma himp_ne_himp_iff : b ⇨ a ≠ a ⇨ b ↔ a ≠ b := himp_eq_himp_iff.not
#print axioms himp_ne_himp_iff

theorem himp_triangle (a b c : α) : (a ⇨ b) ⊓ (b ⇨ c) ≤ a ⇨ c := by
#print axioms himp_triangle
  rw [le_himp_iff, inf_right_comm, ← le_himp_iff]
  exact himp_inf_le.trans le_himp_himp

theorem himp_inf_himp_cancel (hba : b ≤ a) (hcb : c ≤ b) : (a ⇨ b) ⊓ (b ⇨ c) = a ⇨ c :=
#print axioms himp_inf_himp_cancel
  (himp_triangle _ _ _).antisymm <| le_inf (himp_le_himp_left hcb) (himp_le_himp_right hba)

theorem gc_inf_himp : GaloisConnection (a ⊓ ·) (a ⇨ ·) :=
#print axioms gc_inf_himp
  fun _ _ ↦ Iff.symm le_himp_iff'

-- See note [lower instance priority]
instance (priority := 100) GeneralizedHeytingAlgebra.toDistribLattice : DistribLattice α :=
  DistribLattice.ofInfSupLe fun a b c => by
    simp_rw [inf_comm a, ← le_himp_iff, sup_le_iff, le_himp_iff, ← sup_le_iff]; rfl

instance OrderDual.instGeneralizedCoheytingAlgebra : GeneralizedCoheytingAlgebra αᵒᵈ where
  sdiff a b := toDual (ofDual b ⇨ ofDual a)
  sdiff_le_iff a b c := by rw [sup_comm]; exact le_himp_iff

instance Prod.instGeneralizedHeytingAlgebra [GeneralizedHeytingAlgebra β] :
    GeneralizedHeytingAlgebra (α × β) where
  le_himp_iff _ _ _ := and_congr le_himp_iff le_himp_iff

instance Pi.instGeneralizedHeytingAlgebra {α : ι → Type*} [∀ i, GeneralizedHeytingAlgebra (α i)] :
    GeneralizedHeytingAlgebra (∀ i, α i) where
  le_himp_iff i := by simp [le_def]

end GeneralizedHeytingAlgebra

section GeneralizedCoheytingAlgebra

variable [GeneralizedCoheytingAlgebra α] {a b c d : α}

@[simp]
theorem sdiff_le_iff : a \ b ≤ c ↔ a ≤ b ⊔ c :=
#print axioms sdiff_le_iff
  GeneralizedCoheytingAlgebra.sdiff_le_iff _ _ _

theorem sdiff_le_iff' : a \ b ≤ c ↔ a ≤ c ⊔ b := by rw [sdiff_le_iff, sup_comm]
#print axioms sdiff_le_iff

theorem sdiff_le_comm : a \ b ≤ c ↔ a \ c ≤ b := by rw [sdiff_le_iff, sdiff_le_iff']
#print axioms sdiff_le_comm

theorem sdiff_le : a \ b ≤ a :=
#print axioms sdiff_le
  sdiff_le_iff.2 le_sup_right

theorem Disjoint.disjoint_sdiff_left (h : Disjoint a b) : Disjoint (a \ c) b :=
#print axioms Disjoint.disjoint_sdiff_left
  h.mono_left sdiff_le

theorem Disjoint.disjoint_sdiff_right (h : Disjoint a b) : Disjoint a (b \ c) :=
#print axioms Disjoint.disjoint_sdiff_right
  h.mono_right sdiff_le

theorem sdiff_le_iff_left : a \ b ≤ b ↔ a ≤ b := by rw [sdiff_le_iff, sup_idem]
#print axioms sdiff_le_iff_left

@[simp]
theorem sdiff_self : a \ a = ⊥ :=
#print axioms sdiff_self
  le_bot_iff.1 <| sdiff_le_iff.2 le_sup_left

theorem le_sup_sdiff : a ≤ b ⊔ a \ b :=
#print axioms le_sup_sdiff
  sdiff_le_iff.1 le_rfl

theorem le_sdiff_sup : a ≤ a \ b ⊔ b := by rw [sup_comm, ← sdiff_le_iff]
#print axioms le_sdiff_sup

theorem sup_sdiff_left : a ⊔ a \ b = a :=
#print axioms sup_sdiff_left
  sup_of_le_left sdiff_le

theorem sup_sdiff_right : a \ b ⊔ a = a :=
#print axioms sup_sdiff_right
  sup_of_le_right sdiff_le

theorem inf_sdiff_left : a \ b ⊓ a = a \ b :=
#print axioms inf_sdiff_left
  inf_of_le_left sdiff_le

theorem inf_sdiff_right : a ⊓ a \ b = a \ b :=
#print axioms inf_sdiff_right
  inf_of_le_right sdiff_le

@[simp]
theorem sup_sdiff_self (a b : α) : a ⊔ b \ a = a ⊔ b :=
#print axioms sup_sdiff_self
  le_antisymm (sup_le_sup_left sdiff_le _) (sup_le le_sup_left le_sup_sdiff)

@[simp]
theorem sdiff_sup_self (a b : α) : b \ a ⊔ a = b ⊔ a := by rw [sup_comm, sup_sdiff_self, sup_comm]
#print axioms sdiff_sup_self

alias sup_sdiff_self_left := sdiff_sup_self

alias sup_sdiff_self_right := sup_sdiff_self

theorem sup_sdiff_eq_sup (h : c ≤ a) : a ⊔ b \ c = a ⊔ b :=
#print axioms sup_sdiff_eq_sup
  sup_congr_left (sdiff_le.trans le_sup_right) <| le_sup_sdiff.trans <| sup_le_sup_right h _

-- cf. `Set.union_diff_cancel'`
theorem sup_sdiff_cancel' (hab : a ≤ b) (hbc : b ≤ c) : b ⊔ c \ a = c := by
#print axioms sup_sdiff_cancel
  rw [sup_sdiff_eq_sup hab, sup_of_le_right hbc]

theorem sup_sdiff_cancel_right (h : a ≤ b) : a ⊔ b \ a = b :=
#print axioms sup_sdiff_cancel_right
  sup_sdiff_cancel' le_rfl h

theorem sdiff_sup_cancel (h : b ≤ a) : a \ b ⊔ b = a := by rw [sup_comm, sup_sdiff_cancel_right h]
#print axioms sdiff_sup_cancel

theorem sup_le_of_le_sdiff_left (h : b ≤ c \ a) (hac : a ≤ c) : a ⊔ b ≤ c :=
#print axioms sup_le_of_le_sdiff_left
  sup_le hac <| h.trans sdiff_le

theorem sup_le_of_le_sdiff_right (h : a ≤ c \ b) (hbc : b ≤ c) : a ⊔ b ≤ c :=
#print axioms sup_le_of_le_sdiff_right
  sup_le (h.trans sdiff_le) hbc

@[simp]
theorem sdiff_eq_bot_iff : a \ b = ⊥ ↔ a ≤ b := by rw [← le_bot_iff, sdiff_le_iff, sup_bot_eq]
#print axioms sdiff_eq_bot_iff

@[simp]
theorem sdiff_bot : a \ ⊥ = a :=
#print axioms sdiff_bot
  eq_of_forall_ge_iff fun b => by rw [sdiff_le_iff, bot_sup_eq]

@[simp]
theorem bot_sdiff : ⊥ \ a = ⊥ :=
#print axioms bot_sdiff
  sdiff_eq_bot_iff.2 bot_le

theorem sdiff_sdiff_sdiff_le_sdiff : (a \ b) \ (a \ c) ≤ c \ b := by
#print axioms sdiff_sdiff_sdiff_le_sdiff
  rw [sdiff_le_iff, sdiff_le_iff, sup_left_comm, sup_sdiff_self, sup_left_comm, sdiff_sup_self,
    sup_left_comm]
  exact le_sup_left

@[simp]
theorem le_sup_sdiff_sup_sdiff : a ≤ b ⊔ (a \ c ⊔ c \ b) := by
#print axioms le_sup_sdiff_sup_sdiff
  simpa using @sdiff_sdiff_sdiff_le_sdiff

theorem sdiff_sdiff (a b c : α) : (a \ b) \ c = a \ (b ⊔ c) :=
#print axioms sdiff_sdiff
  eq_of_forall_ge_iff fun d => by simp_rw [sdiff_le_iff, sup_assoc]

theorem sdiff_sdiff_left : (a \ b) \ c = a \ (b ⊔ c) :=
#print axioms sdiff_sdiff_left
  sdiff_sdiff _ _ _

theorem sdiff_right_comm (a b c : α) : (a \ b) \ c = (a \ c) \ b := by
#print axioms sdiff_right_comm
  simp_rw [sdiff_sdiff, sup_comm]

theorem sdiff_sdiff_comm : (a \ b) \ c = (a \ c) \ b :=
#print axioms sdiff_sdiff_comm
  sdiff_right_comm _ _ _

@[simp]
theorem sdiff_idem : (a \ b) \ b = a \ b := by rw [sdiff_sdiff_left, sup_idem]
#print axioms sdiff_idem

@[simp]
theorem sdiff_sdiff_self : (a \ b) \ a = ⊥ := by rw [sdiff_sdiff_comm, sdiff_self, bot_sdiff]
#print axioms sdiff_sdiff_self

theorem sup_sdiff_distrib (a b c : α) : (a ⊔ b) \ c = a \ c ⊔ b \ c :=
#print axioms sup_sdiff_distrib
  eq_of_forall_ge_iff fun d => by simp_rw [sdiff_le_iff, sup_le_iff, sdiff_le_iff]

theorem sdiff_inf_distrib (a b c : α) : a \ (b ⊓ c) = a \ b ⊔ a \ c :=
#print axioms sdiff_inf_distrib
  eq_of_forall_ge_iff fun d => by
    rw [sup_le_iff, sdiff_le_comm, le_inf_iff]
    simp_rw [sdiff_le_comm]

theorem sup_sdiff : (a ⊔ b) \ c = a \ c ⊔ b \ c :=
#print axioms sup_sdiff
  sup_sdiff_distrib _ _ _

@[simp]
theorem sup_sdiff_right_self : (a ⊔ b) \ b = a \ b := by rw [sup_sdiff, sdiff_self, sup_bot_eq]
#print axioms sup_sdiff_right_self

@[simp]
theorem sup_sdiff_left_self : (a ⊔ b) \ a = b \ a := by rw [sup_comm, sup_sdiff_right_self]
#print axioms sup_sdiff_left_self

theorem sdiff_le_sdiff_right (h : a ≤ b) : a \ c ≤ b \ c :=
#print axioms sdiff_le_sdiff_right
  sdiff_le_iff.2 <| h.trans <| le_sup_sdiff

theorem sdiff_le_sdiff_left (h : a ≤ b) : c \ b ≤ c \ a :=
#print axioms sdiff_le_sdiff_left
  sdiff_le_iff.2 <| le_sup_sdiff.trans <| sup_le_sup_right h _

@[gcongr]
theorem sdiff_le_sdiff (hab : a ≤ b) (hcd : c ≤ d) : a \ d ≤ b \ c :=
#print axioms sdiff_le_sdiff
  (sdiff_le_sdiff_right hab).trans <| sdiff_le_sdiff_left hcd

-- cf. `IsCompl.inf_sup`
theorem sdiff_inf : a \ (b ⊓ c) = a \ b ⊔ a \ c :=
#print axioms sdiff_inf
  sdiff_inf_distrib _ _ _

@[simp]
theorem sdiff_inf_self_left (a b : α) : a \ (a ⊓ b) = a \ b := by
#print axioms sdiff_inf_self_left
  rw [sdiff_inf, sdiff_self, bot_sup_eq]

@[simp]
theorem sdiff_inf_self_right (a b : α) : b \ (a ⊓ b) = b \ a := by
#print axioms sdiff_inf_self_right
  rw [sdiff_inf, sdiff_self, sup_bot_eq]

theorem Disjoint.sdiff_eq_left (h : Disjoint a b) : a \ b = a := by
#print axioms Disjoint.sdiff_eq_left
  conv_rhs => rw [← @sdiff_bot _ _ a]
  rw [← h.eq_bot, sdiff_inf_self_left]

theorem Disjoint.sdiff_eq_right (h : Disjoint a b) : b \ a = b :=
#print axioms Disjoint.sdiff_eq_right
  h.symm.sdiff_eq_left

theorem Disjoint.sup_sdiff_cancel_left (h : Disjoint a b) : (a ⊔ b) \ a = b := by
#print axioms Disjoint.sup_sdiff_cancel_left
  rw [sup_sdiff, sdiff_self, bot_sup_eq, h.sdiff_eq_right]

theorem Disjoint.sup_sdiff_cancel_right (h : Disjoint a b) : (a ⊔ b) \ b = a := by
#print axioms Disjoint.sup_sdiff_cancel_right
  rw [sup_sdiff, sdiff_self, sup_bot_eq, h.sdiff_eq_left]

/-- See `le_sdiff` for a stronger version in generalised Boolean algebras. -/
theorem Disjoint.le_sdiff_of_le_left (hac : Disjoint a c) (hab : a ≤ b) : a ≤ b \ c :=
#print axioms Disjoint.le_sdiff_of_le_left
  hac.sdiff_eq_left.ge.trans <| sdiff_le_sdiff_right hab

theorem sdiff_sdiff_le : a \ (a \ b) ≤ b :=
#print axioms sdiff_sdiff_le
  sdiff_le_iff.2 le_sdiff_sup

@[simp] lemma sdiff_eq_sdiff_iff : a \ b = b \ a ↔ a = b := by simp [le_antisymm_iff]
lemma sdiff_ne_sdiff_iff : a \ b ≠ b \ a ↔ a ≠ b := sdiff_eq_sdiff_iff.not
#print axioms sdiff_ne_sdiff_iff

theorem sdiff_triangle (a b c : α) : a \ c ≤ a \ b ⊔ b \ c := by
#print axioms sdiff_triangle
  rw [sdiff_le_iff, sup_left_comm, ← sdiff_le_iff]
  exact sdiff_sdiff_le.trans le_sup_sdiff

theorem sdiff_sup_sdiff_cancel (hba : b ≤ a) (hcb : c ≤ b) : a \ b ⊔ b \ c = a \ c :=
#print axioms sdiff_sup_sdiff_cancel
  (sdiff_triangle _ _ _).antisymm' <| sup_le (sdiff_le_sdiff_left hcb) (sdiff_le_sdiff_right hba)

/-- a version of `sdiff_sup_sdiff_cancel` with more general hypotheses. -/
theorem sdiff_sup_sdiff_cancel' (hinf : a ⊓ c ≤ b) (hsup : b ≤ a ⊔ c) :
#print axioms sdiff_sup_sdiff_cancel
    a \ b ⊔ b \ c = a \ c := by
  refine (sdiff_triangle ..).antisymm' <| sup_le ?_ <| by simpa [sup_comm]
  rw [← sdiff_inf_self_left (b := c)]
  exact sdiff_le_sdiff_left hinf

theorem sdiff_le_sdiff_of_sup_le_sup_left (h : c ⊔ a ≤ c ⊔ b) : a \ c ≤ b \ c := by
#print axioms sdiff_le_sdiff_of_sup_le_sup_left
  rw [← sup_sdiff_left_self, ← @sup_sdiff_left_self _ _ _ b]
  exact sdiff_le_sdiff_right h

theorem sdiff_le_sdiff_of_sup_le_sup_right (h : a ⊔ c ≤ b ⊔ c) : a \ c ≤ b \ c := by
#print axioms sdiff_le_sdiff_of_sup_le_sup_right
  rw [← sup_sdiff_right_self, ← @sup_sdiff_right_self _ _ b]
  exact sdiff_le_sdiff_right h

@[simp]
theorem inf_sdiff_sup_left : a \ c ⊓ (a ⊔ b) = a \ c :=
#print axioms inf_sdiff_sup_left
  inf_of_le_left <| sdiff_le.trans le_sup_left

@[simp]
theorem inf_sdiff_sup_right : a \ c ⊓ (b ⊔ a) = a \ c :=
#print axioms inf_sdiff_sup_right
  inf_of_le_left <| sdiff_le.trans le_sup_right

theorem gc_sdiff_sup : GaloisConnection (· \ a) (a ⊔ ·) :=
#print axioms gc_sdiff_sup
  fun _ _ ↦ sdiff_le_iff

-- See note [lower instance priority]
instance (priority := 100) GeneralizedCoheytingAlgebra.toDistribLattice : DistribLattice α :=
  { ‹GeneralizedCoheytingAlgebra α› with
    le_sup_inf :=
      fun a b c => by simp_rw [← sdiff_le_iff, le_inf_iff, sdiff_le_iff, ← le_inf_iff]; rfl }

instance OrderDual.instGeneralizedHeytingAlgebra : GeneralizedHeytingAlgebra αᵒᵈ where
  himp := fun a b => toDual (ofDual b \ ofDual a)
  le_himp_iff := fun a b c => by rw [inf_comm]; exact sdiff_le_iff

instance Prod.instGeneralizedCoheytingAlgebra [GeneralizedCoheytingAlgebra β] :
    GeneralizedCoheytingAlgebra (α × β) where
  sdiff_le_iff _ _ _ := and_congr sdiff_le_iff sdiff_le_iff

instance Pi.instGeneralizedCoheytingAlgebra {α : ι → Type*}
    [∀ i, GeneralizedCoheytingAlgebra (α i)] : GeneralizedCoheytingAlgebra (∀ i, α i) where
  sdiff_le_iff i := by simp [le_def]

end GeneralizedCoheytingAlgebra

section HeytingAlgebra

variable [HeytingAlgebra α] {a b : α}

@[simp]
theorem himp_bot (a : α) : a ⇨ ⊥ = aᶜ :=
#print axioms himp_bot
  HeytingAlgebra.himp_bot _

@[simp]
theorem bot_himp (a : α) : ⊥ ⇨ a = ⊤ :=
#print axioms bot_himp
  himp_eq_top_iff.2 bot_le

theorem compl_sup_distrib (a b : α) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
#print axioms compl_sup_distrib
  simp_rw [← himp_bot, sup_himp_distrib]

@[simp]
theorem compl_sup : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ :=
#print axioms compl_sup
  compl_sup_distrib _ _

theorem compl_le_himp : aᶜ ≤ a ⇨ b :=
#print axioms compl_le_himp
  (himp_bot _).ge.trans <| himp_le_himp_left bot_le

theorem compl_sup_le_himp : aᶜ ⊔ b ≤ a ⇨ b :=
#print axioms compl_sup_le_himp
  sup_le compl_le_himp le_himp

theorem sup_compl_le_himp : b ⊔ aᶜ ≤ a ⇨ b :=
#print axioms sup_compl_le_himp
  sup_le le_himp compl_le_himp

-- `p → ¬ p ↔ ¬ p`
@[simp]
theorem himp_compl (a : α) : a ⇨ aᶜ = aᶜ := by rw [← himp_bot, himp_himp, inf_idem]
#print axioms himp_compl

-- `p → ¬ q ↔ q → ¬ p`
theorem himp_compl_comm (a b : α) : a ⇨ bᶜ = b ⇨ aᶜ := by simp_rw [← himp_bot, himp_left_comm]
#print axioms himp_compl_comm

theorem le_compl_iff_disjoint_right : a ≤ bᶜ ↔ Disjoint a b := by
#print axioms le_compl_iff_disjoint_right
  rw [← himp_bot, le_himp_iff, disjoint_iff_inf_le]

theorem le_compl_iff_disjoint_left : a ≤ bᶜ ↔ Disjoint b a :=
#print axioms le_compl_iff_disjoint_left
  le_compl_iff_disjoint_right.trans disjoint_comm

theorem le_compl_comm : a ≤ bᶜ ↔ b ≤ aᶜ := by
#print axioms le_compl_comm
  rw [le_compl_iff_disjoint_right, le_compl_iff_disjoint_left]

alias ⟨_, Disjoint.le_compl_right⟩ := le_compl_iff_disjoint_right

alias ⟨_, Disjoint.le_compl_left⟩ := le_compl_iff_disjoint_left

alias le_compl_iff_le_compl := le_compl_comm

alias ⟨le_compl_of_le_compl, _⟩ := le_compl_comm

theorem disjoint_compl_left : Disjoint aᶜ a :=
#print axioms disjoint_compl_left
  disjoint_iff_inf_le.mpr <| le_himp_iff.1 (himp_bot _).ge

theorem disjoint_compl_right : Disjoint a aᶜ :=
#print axioms disjoint_compl_right
  disjoint_compl_left.symm

theorem LE.le.disjoint_compl_left (h : b ≤ a) : Disjoint aᶜ b :=
#print axioms LE.le.disjoint_compl_left
  _root_.disjoint_compl_left.mono_right h

theorem LE.le.disjoint_compl_right (h : a ≤ b) : Disjoint a bᶜ :=
#print axioms LE.le.disjoint_compl_right
  _root_.disjoint_compl_right.mono_left h

theorem IsCompl.compl_eq (h : IsCompl a b) : aᶜ = b :=
#print axioms IsCompl.compl_eq
  h.1.le_compl_left.antisymm' <| Disjoint.le_of_codisjoint disjoint_compl_left h.2

theorem IsCompl.eq_compl (h : IsCompl a b) : a = bᶜ :=
#print axioms IsCompl.eq_compl
  h.1.le_compl_right.antisymm <| Disjoint.le_of_codisjoint disjoint_compl_left h.2.symm

theorem compl_unique (h₀ : a ⊓ b = ⊥) (h₁ : a ⊔ b = ⊤) : aᶜ = b :=
#print axioms compl_unique
  (IsCompl.of_eq h₀ h₁).compl_eq

@[simp]
theorem inf_compl_self (a : α) : a ⊓ aᶜ = ⊥ :=
#print axioms inf_compl_self
  disjoint_compl_right.eq_bot

@[simp]
theorem compl_inf_self (a : α) : aᶜ ⊓ a = ⊥ :=
#print axioms compl_inf_self
  disjoint_compl_left.eq_bot

theorem inf_compl_eq_bot : a ⊓ aᶜ = ⊥ :=
#print axioms inf_compl_eq_bot
  inf_compl_self _

theorem compl_inf_eq_bot : aᶜ ⊓ a = ⊥ :=
#print axioms compl_inf_eq_bot
  compl_inf_self _

@[simp]
theorem compl_top : (⊤ : α)ᶜ = ⊥ :=
#print axioms compl_top
  eq_of_forall_le_iff fun a => by rw [le_compl_iff_disjoint_right, disjoint_top, le_bot_iff]

@[simp]
theorem compl_bot : (⊥ : α)ᶜ = ⊤ := by rw [← himp_bot, himp_self]
#print axioms compl_bot

@[simp] theorem le_compl_self : a ≤ aᶜ ↔ a = ⊥ := by
  rw [le_compl_iff_disjoint_left, disjoint_self]

@[simp] theorem ne_compl_self [Nontrivial α] : a ≠ aᶜ := by
  intro h
  cases le_compl_self.1 (le_of_eq h)
  simp at h

@[simp] theorem compl_ne_self [Nontrivial α] : aᶜ ≠ a :=
  ne_comm.1 ne_compl_self

@[simp] theorem lt_compl_self [Nontrivial α] : a < aᶜ ↔ a = ⊥ := by
  rw [lt_iff_le_and_ne]; simp

theorem le_compl_compl : a ≤ aᶜᶜ :=
#print axioms le_compl_compl
  disjoint_compl_right.le_compl_right

theorem compl_anti : Antitone (compl : α → α) := fun _ _ h =>
#print axioms compl_anti
  le_compl_comm.1 <| h.trans le_compl_compl

@[gcongr]
theorem compl_le_compl (h : a ≤ b) : bᶜ ≤ aᶜ :=
#print axioms compl_le_compl
  compl_anti h

@[simp]
theorem compl_compl_compl (a : α) : aᶜᶜᶜ = aᶜ :=
#print axioms compl_compl_compl
  (compl_anti le_compl_compl).antisymm le_compl_compl

@[simp]
theorem disjoint_compl_compl_left_iff : Disjoint aᶜᶜ b ↔ Disjoint a b := by
#print axioms disjoint_compl_compl_left_iff
  simp_rw [← le_compl_iff_disjoint_left, compl_compl_compl]

@[simp]
theorem disjoint_compl_compl_right_iff : Disjoint a bᶜᶜ ↔ Disjoint a b := by
#print axioms disjoint_compl_compl_right_iff
  simp_rw [← le_compl_iff_disjoint_right, compl_compl_compl]

theorem compl_sup_compl_le : aᶜ ⊔ bᶜ ≤ (a ⊓ b)ᶜ :=
#print axioms compl_sup_compl_le
  sup_le (compl_anti inf_le_left) <| compl_anti inf_le_right

theorem compl_compl_inf_distrib (a b : α) : (a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ := by
#print axioms compl_compl_inf_distrib
  refine ((compl_anti compl_sup_compl_le).trans (compl_sup_distrib _ _).le).antisymm ?_
  rw [le_compl_iff_disjoint_right, disjoint_assoc, disjoint_compl_compl_left_iff,
    disjoint_left_comm, disjoint_compl_compl_left_iff, ← disjoint_assoc, inf_comm]
  exact disjoint_compl_right

theorem compl_compl_himp_distrib (a b : α) : (a ⇨ b)ᶜᶜ = aᶜᶜ ⇨ bᶜᶜ := by
#print axioms compl_compl_himp_distrib
  apply le_antisymm
  · rw [le_himp_iff, ← compl_compl_inf_distrib]
    exact compl_anti (compl_anti himp_inf_le)
  · refine le_compl_comm.1 ((compl_anti compl_sup_le_himp).trans ?_)
    rw [compl_sup_distrib, le_compl_iff_disjoint_right, disjoint_right_comm, ←
      le_compl_iff_disjoint_right]
    exact inf_himp_le

instance OrderDual.instCoheytingAlgebra : CoheytingAlgebra αᵒᵈ where
  hnot := toDual ∘ compl ∘ ofDual
  sdiff a b := toDual (ofDual b ⇨ ofDual a)
  sdiff_le_iff a b c := by rw [sup_comm]; exact le_himp_iff
  top_sdiff := @himp_bot α _

@[simp]
theorem ofDual_hnot (a : αᵒᵈ) : ofDual (￢a) = (ofDual a)ᶜ :=
#print axioms ofDual_hnot
  rfl

@[simp]
theorem toDual_compl (a : α) : toDual aᶜ = ￢toDual a :=
#print axioms toDual_compl
  rfl

instance Prod.instHeytingAlgebra [HeytingAlgebra β] : HeytingAlgebra (α × β) where
    himp_bot a := Prod.ext_iff.2 ⟨himp_bot a.1, himp_bot a.2⟩

instance Pi.instHeytingAlgebra {α : ι → Type*} [∀ i, HeytingAlgebra (α i)] :
    HeytingAlgebra (∀ i, α i) where
  himp_bot f := funext fun i ↦ himp_bot (f i)

end HeytingAlgebra

section CoheytingAlgebra

variable [CoheytingAlgebra α] {a b : α}

@[simp]
theorem top_sdiff' (a : α) : ⊤ \ a = ￢a :=
#print axioms top_sdiff
  CoheytingAlgebra.top_sdiff _

@[simp]
theorem sdiff_top (a : α) : a \ ⊤ = ⊥ :=
#print axioms sdiff_top
  sdiff_eq_bot_iff.2 le_top

theorem hnot_inf_distrib (a b : α) : ￢(a ⊓ b) = ￢a ⊔ ￢b := by
#print axioms hnot_inf_distrib
  simp_rw [← top_sdiff', sdiff_inf_distrib]

theorem sdiff_le_hnot : a \ b ≤ ￢b :=
#print axioms sdiff_le_hnot
  (sdiff_le_sdiff_right le_top).trans_eq <| top_sdiff' _

theorem sdiff_le_inf_hnot : a \ b ≤ a ⊓ ￢b :=
#print axioms sdiff_le_inf_hnot
  le_inf sdiff_le sdiff_le_hnot

-- See note [lower instance priority]
instance (priority := 100) CoheytingAlgebra.toDistribLattice : DistribLattice α :=
  { ‹CoheytingAlgebra α› with
    le_sup_inf :=
      fun a b c => by simp_rw [← sdiff_le_iff, le_inf_iff, sdiff_le_iff, ← le_inf_iff]; rfl }

@[simp]
theorem hnot_sdiff (a : α) : ￢a \ a = ￢a := by rw [← top_sdiff', sdiff_sdiff, sup_idem]
#print axioms hnot_sdiff

theorem hnot_sdiff_comm (a b : α) : ￢a \ b = ￢b \ a := by simp_rw [← top_sdiff', sdiff_right_comm]
#print axioms hnot_sdiff_comm

theorem hnot_le_iff_codisjoint_right : ￢a ≤ b ↔ Codisjoint a b := by
#print axioms hnot_le_iff_codisjoint_right
  rw [← top_sdiff', sdiff_le_iff, codisjoint_iff_le_sup]

theorem hnot_le_iff_codisjoint_left : ￢a ≤ b ↔ Codisjoint b a :=
#print axioms hnot_le_iff_codisjoint_left
  hnot_le_iff_codisjoint_right.trans codisjoint_comm

theorem hnot_le_comm : ￢a ≤ b ↔ ￢b ≤ a := by
#print axioms hnot_le_comm
  rw [hnot_le_iff_codisjoint_right, hnot_le_iff_codisjoint_left]

alias ⟨_, Codisjoint.hnot_le_right⟩ := hnot_le_iff_codisjoint_right

alias ⟨_, Codisjoint.hnot_le_left⟩ := hnot_le_iff_codisjoint_left

theorem codisjoint_hnot_right : Codisjoint a (￢a) :=
#print axioms codisjoint_hnot_right
  codisjoint_iff_le_sup.2 <| sdiff_le_iff.1 (top_sdiff' _).le

theorem codisjoint_hnot_left : Codisjoint (￢a) a :=
#print axioms codisjoint_hnot_left
  codisjoint_hnot_right.symm

theorem LE.le.codisjoint_hnot_left (h : a ≤ b) : Codisjoint (￢a) b :=
#print axioms LE.le.codisjoint_hnot_left
  _root_.codisjoint_hnot_left.mono_right h

theorem LE.le.codisjoint_hnot_right (h : b ≤ a) : Codisjoint a (￢b) :=
#print axioms LE.le.codisjoint_hnot_right
  _root_.codisjoint_hnot_right.mono_left h

theorem IsCompl.hnot_eq (h : IsCompl a b) : ￢a = b :=
#print axioms IsCompl.hnot_eq
  h.2.hnot_le_right.antisymm <| Disjoint.le_of_codisjoint h.1.symm codisjoint_hnot_right

theorem IsCompl.eq_hnot (h : IsCompl a b) : a = ￢b :=
#print axioms IsCompl.eq_hnot
  h.2.hnot_le_left.antisymm' <| Disjoint.le_of_codisjoint h.1 codisjoint_hnot_right

@[simp]
theorem sup_hnot_self (a : α) : a ⊔ ￢a = ⊤ :=
#print axioms sup_hnot_self
  Codisjoint.eq_top codisjoint_hnot_right

@[simp]
theorem hnot_sup_self (a : α) : ￢a ⊔ a = ⊤ :=
#print axioms hnot_sup_self
  Codisjoint.eq_top codisjoint_hnot_left

@[simp]
theorem hnot_bot : ￢(⊥ : α) = ⊤ :=
#print axioms hnot_bot
  eq_of_forall_ge_iff fun a => by rw [hnot_le_iff_codisjoint_left, codisjoint_bot, top_le_iff]

@[simp]
theorem hnot_top : ￢(⊤ : α) = ⊥ := by rw [← top_sdiff', sdiff_self]
#print axioms hnot_top

theorem hnot_hnot_le : ￢￢a ≤ a :=
#print axioms hnot_hnot_le
  codisjoint_hnot_right.hnot_le_left

theorem hnot_anti : Antitone (hnot : α → α) := fun _ _ h => hnot_le_comm.1 <| hnot_hnot_le.trans h
#print axioms hnot_anti

@[gcongr]
theorem hnot_le_hnot (h : a ≤ b) : ￢b ≤ ￢a :=
#print axioms hnot_le_hnot
  hnot_anti h

@[simp]
theorem hnot_hnot_hnot (a : α) : ￢￢￢a = ￢a :=
#print axioms hnot_hnot_hnot
  hnot_hnot_le.antisymm <| hnot_anti hnot_hnot_le

@[simp]
theorem codisjoint_hnot_hnot_left_iff : Codisjoint (￢￢a) b ↔ Codisjoint a b := by
#print axioms codisjoint_hnot_hnot_left_iff
  simp_rw [← hnot_le_iff_codisjoint_right, hnot_hnot_hnot]

@[simp]
theorem codisjoint_hnot_hnot_right_iff : Codisjoint a (￢￢b) ↔ Codisjoint a b := by
#print axioms codisjoint_hnot_hnot_right_iff
  simp_rw [← hnot_le_iff_codisjoint_left, hnot_hnot_hnot]

theorem le_hnot_inf_hnot : ￢(a ⊔ b) ≤ ￢a ⊓ ￢b :=
#print axioms le_hnot_inf_hnot
  le_inf (hnot_anti le_sup_left) <| hnot_anti le_sup_right

theorem hnot_hnot_sup_distrib (a b : α) : ￢￢(a ⊔ b) = ￢￢a ⊔ ￢￢b := by
#print axioms hnot_hnot_sup_distrib
  refine ((hnot_inf_distrib _ _).ge.trans <| hnot_anti le_hnot_inf_hnot).antisymm' ?_
  rw [hnot_le_iff_codisjoint_left, codisjoint_assoc, codisjoint_hnot_hnot_left_iff,
    codisjoint_left_comm, codisjoint_hnot_hnot_left_iff, ← codisjoint_assoc, sup_comm]
  exact codisjoint_hnot_right

theorem hnot_hnot_sdiff_distrib (a b : α) : ￢￢(a \ b) = ￢￢a \ ￢￢b := by
#print axioms hnot_hnot_sdiff_distrib
  apply le_antisymm
  · refine hnot_le_comm.1 ((hnot_anti sdiff_le_inf_hnot).trans' ?_)
    rw [hnot_inf_distrib, hnot_le_iff_codisjoint_right, codisjoint_left_comm, ←
      hnot_le_iff_codisjoint_right]
    exact le_sdiff_sup
  · rw [sdiff_le_iff, ← hnot_hnot_sup_distrib]
    exact hnot_anti (hnot_anti le_sup_sdiff)

instance OrderDual.instHeytingAlgebra : HeytingAlgebra αᵒᵈ where
  compl := toDual ∘ hnot ∘ ofDual
  himp a b := toDual (ofDual b \ ofDual a)
  le_himp_iff a b c := by rw [inf_comm]; exact sdiff_le_iff
  himp_bot := @top_sdiff' α _

@[simp]
theorem ofDual_compl (a : αᵒᵈ) : ofDual aᶜ = ￢ofDual a :=
#print axioms ofDual_compl
  rfl

@[simp]
theorem ofDual_himp (a b : αᵒᵈ) : ofDual (a ⇨ b) = ofDual b \ ofDual a :=
#print axioms ofDual_himp
  rfl

@[simp]
theorem toDual_hnot (a : α) : toDual (￢a) = (toDual a)ᶜ :=
#print axioms toDual_hnot
  rfl

@[simp]
theorem toDual_sdiff (a b : α) : toDual (a \ b) = toDual b ⇨ toDual a :=
#print axioms toDual_sdiff
  rfl

instance Prod.instCoheytingAlgebra [CoheytingAlgebra β] : CoheytingAlgebra (α × β) where
  sdiff_le_iff _ _ _ := and_congr sdiff_le_iff sdiff_le_iff
  top_sdiff a := Prod.ext_iff.2 ⟨top_sdiff' a.1, top_sdiff' a.2⟩

instance Pi.instCoheytingAlgebra {α : ι → Type*} [∀ i, CoheytingAlgebra (α i)] :
    CoheytingAlgebra (∀ i, α i) where
  top_sdiff f := funext fun i ↦ top_sdiff' (f i)

end CoheytingAlgebra

section BiheytingAlgebra

variable [BiheytingAlgebra α] {a : α}

theorem compl_le_hnot : aᶜ ≤ ￢a :=
#print axioms compl_le_hnot
  (disjoint_compl_left : Disjoint _ a).le_of_codisjoint codisjoint_hnot_right

end BiheytingAlgebra

/-- Propositions form a Heyting algebra with implication as Heyting implication and negation as
complement. -/
instance Prop.instHeytingAlgebra : HeytingAlgebra Prop :=
  { Prop.instDistribLattice, Prop.instBoundedOrder with
    himp := (· → ·),
    le_himp_iff := fun _ _ _ => and_imp.symm, himp_bot := fun _ => rfl }

@[simp]
theorem himp_iff_imp (p q : Prop) : p ⇨ q ↔ p → q :=
#print axioms himp_iff_imp
  Iff.rfl

@[simp]
theorem compl_iff_not (p : Prop) : pᶜ ↔ ¬p :=
#print axioms compl_iff_not
  Iff.rfl

variable (α) in
-- See note [reducible non-instances]
/-- A bounded linear order is a bi-Heyting algebra by setting
* `a ⇨ b = ⊤` if `a ≤ b` and `a ⇨ b = b` otherwise.
* `a \ b = ⊥` if `a ≤ b` and `a \ b = a` otherwise. -/
abbrev LinearOrder.toBiheytingAlgebra [LinearOrder α] [BoundedOrder α] : BiheytingAlgebra α :=
  { LinearOrder.toLattice, ‹BoundedOrder α› with
    himp := fun a b => if a ≤ b then ⊤ else b,
    compl := fun a => if a = ⊥ then ⊤ else ⊥,
    le_himp_iff := fun a b c => by
      split_ifs with h
      · exact iff_of_true le_top (inf_le_of_right_le h)
      · rw [inf_le_iff, or_iff_left h],
    himp_bot := fun _ => if_congr le_bot_iff rfl rfl, sdiff := fun a b => if a ≤ b then ⊥ else a,
    hnot := fun a => if a = ⊤ then ⊥ else ⊤,
    sdiff_le_iff := fun a b c => by
      split_ifs with h
      · exact iff_of_true bot_le (le_sup_of_le_left h)
      · rw [le_sup_iff, or_iff_right h],
    top_sdiff := fun _ => if_congr top_le_iff rfl rfl }

instance OrderDual.instBiheytingAlgebra [BiheytingAlgebra α] : BiheytingAlgebra αᵒᵈ where
  __ := instHeytingAlgebra
  __ := instCoheytingAlgebra

instance Prod.instBiheytingAlgebra [BiheytingAlgebra α] [BiheytingAlgebra β] :
    BiheytingAlgebra (α × β) where
  __ := instHeytingAlgebra
  __ := instCoheytingAlgebra

instance Pi.instBiheytingAlgebra {α : ι → Type*} [∀ i, BiheytingAlgebra (α i)] :
    BiheytingAlgebra (∀ i, α i) where
  __ := instHeytingAlgebra
  __ := instCoheytingAlgebra

section lift

-- See note [reducible non-instances]
/-- Pullback a `GeneralizedHeytingAlgebra` along an injection. -/
protected abbrev Function.Injective.generalizedHeytingAlgebra [Max α] [Min α]
    [LE α] [LT α] [Top α] [HImp α] [GeneralizedHeytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b) :
    GeneralizedHeytingAlgebra α where
  __ := hf.lattice f le lt map_sup map_inf
  le_top a := by
    rw [← le, map_top]
    exact le_top
  le_himp_iff a b c := by
    rw [← le, ← le, map_himp, map_inf, le_himp_iff]

-- See note [reducible non-instances]
/-- Pullback a `GeneralizedCoheytingAlgebra` along an injection. -/
protected abbrev Function.Injective.generalizedCoheytingAlgebra [Max α] [Min α]
    [LE α] [LT α] [Bot α] [SDiff α] [GeneralizedCoheytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_bot : f ⊥ = ⊥) (map_sdiff : ∀ a b, f (a \ b) = f a \ f b) :
    GeneralizedCoheytingAlgebra α where
  __ := hf.lattice f le lt map_sup map_inf
  bot_le a := by
    rw [← le, map_bot]
    exact bot_le
  sdiff_le_iff a b c := by
    rw [← le, ← le, map_sdiff, map_sup, sdiff_le_iff]

-- See note [reducible non-instances]
/-- Pullback a `HeytingAlgebra` along an injection. -/
protected abbrev Function.Injective.heytingAlgebra [Max α] [Min α] [LE α] [LT α] [Top α] [Bot α]
    [Compl α] [HImp α] [HeytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥) (map_compl : ∀ a, f aᶜ = (f a)ᶜ)
    (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b) : HeytingAlgebra α where
  __ := hf.generalizedHeytingAlgebra f le lt map_sup map_inf map_top map_himp
  bot_le a := by
    rw [← le, map_bot]
    exact bot_le
  himp_bot a := hf <| by rw [map_himp, map_compl, map_bot, himp_bot]

-- See note [reducible non-instances]
/-- Pullback a `CoheytingAlgebra` along an injection. -/
protected abbrev Function.Injective.coheytingAlgebra [Max α] [Min α] [LE α] [LT α] [Top α] [Bot α]
    [HNot α] [SDiff α] [CoheytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥) (map_hnot : ∀ a, f (￢a) = ￢f a)
    (map_sdiff : ∀ a b, f (a \ b) = f a \ f b) : CoheytingAlgebra α where
  __ := hf.generalizedCoheytingAlgebra f le lt map_sup map_inf map_bot map_sdiff
  le_top a := by
    rw [← le, map_top]
    exact le_top
  top_sdiff a := hf <| by rw [map_sdiff, map_hnot, map_top, top_sdiff']

-- See note [reducible non-instances]
/-- Pullback a `BiheytingAlgebra` along an injection. -/
protected abbrev Function.Injective.biheytingAlgebra [Max α] [Min α] [LE α] [LT α] [Top α] [Bot α]
    [Compl α] [HNot α] [HImp α] [SDiff α] [BiheytingAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥)
    (map_compl : ∀ a, f aᶜ = (f a)ᶜ) (map_hnot : ∀ a, f (￢a) = ￢f a)
    (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b) (map_sdiff : ∀ a b, f (a \ b) = f a \ f b) :
    BiheytingAlgebra α where
  __ := hf.heytingAlgebra f le lt map_sup map_inf map_top map_bot map_compl map_himp
  __ := hf.coheytingAlgebra f le lt map_sup map_inf map_top map_bot map_hnot map_sdiff

end lift

namespace PUnit

variable (a b : PUnit.{u + 1})

instance instBiheytingAlgebra : BiheytingAlgebra PUnit.{u + 1} :=
  { PUnit.instLinearOrder.{u} with
    top := unit,
    bot := unit,
    sup := fun _ _ => unit,
    inf := fun _ _ => unit,
    compl := fun _ => unit,
    sdiff := fun _ _ => unit,
    hnot := fun _ => unit,
    himp := fun _ _ => unit,
    le_top := fun _ => trivial,
    le_sup_left := fun _ _ => trivial,
    le_sup_right := fun _ _ => trivial,
    sup_le := fun _ _ _ _ _ => trivial,
    inf_le_left := fun _ _ => trivial,
    inf_le_right := fun _ _ => trivial,
    le_inf := fun _ _ _ _ _ => trivial,
    bot_le := fun _ => trivial,
    le_himp_iff := fun _ _ _ => Iff.rfl,
    himp_bot := fun _ => rfl,
    top_sdiff := fun _ => rfl,
    sdiff_le_iff := fun _ _ _ => Iff.rfl }

@[simp]
theorem top_eq : (⊤ : PUnit) = unit :=
#print axioms top_eq
  rfl

@[simp]
theorem bot_eq : (⊥ : PUnit) = unit :=
#print axioms bot_eq
  rfl

@[simp]
theorem sup_eq : a ⊔ b = unit :=
#print axioms sup_eq
  rfl

@[simp]
theorem inf_eq : a ⊓ b = unit :=
#print axioms inf_eq
  rfl

@[simp]
theorem compl_eq : aᶜ = unit :=
#print axioms compl_eq
  rfl

@[simp]
theorem sdiff_eq : a \ b = unit :=
#print axioms sdiff_eq
  rfl

@[simp]
theorem hnot_eq : ￢a = unit :=
#print axioms hnot_eq
  rfl

@[simp]
theorem himp_eq : a ⇨ b = unit :=
#print axioms himp_eq
  rfl

end PUnit

#print axioms Prod.instHImp
#print axioms Prod.instHNot
#print axioms Prod.instSDiff
#print axioms Prod.instCompl
#print axioms fst_himp
#print axioms snd_himp
#print axioms fst_hnot
#print axioms snd_hnot
#print axioms fst_sdiff
#print axioms snd_sdiff
#print axioms fst_compl
#print axioms snd_compl
#print axioms himp_def
#print axioms hnot_def
#print axioms himp_apply
#print axioms hnot_apply
#print axioms GeneralizedHeytingAlgebra
#print axioms GeneralizedCoheytingAlgebra
#print axioms HeytingAlgebra
#print axioms CoheytingAlgebra
#print axioms BiheytingAlgebra
#print axioms le_himp_iff
#print axioms le_himp_iff'
#print axioms le_himp_comm
#print axioms le_himp
#print axioms le_himp_iff_left
#print axioms himp_self
#print axioms himp_inf_le
#print axioms inf_himp_le
#print axioms inf_himp
#print axioms himp_inf_self
#print axioms himp_eq_top_iff
#print axioms himp_top
#print axioms top_himp
#print axioms himp_himp
#print axioms himp_le_himp_himp_himp
#print axioms himp_inf_himp_inf_le
#print axioms himp_left_comm
#print axioms himp_idem
#print axioms himp_inf_distrib
#print axioms sup_himp_distrib
#print axioms himp_le_himp_left
#print axioms himp_le_himp_right
#print axioms himp_le_himp
#print axioms sup_himp_self_left
#print axioms sup_himp_self_right
#print axioms Codisjoint.himp_eq_right
#print axioms Codisjoint.himp_eq_left
#print axioms Codisjoint.himp_inf_cancel_right
#print axioms Codisjoint.himp_inf_cancel_left
#print axioms Codisjoint.himp_le_of_right_le
#print axioms le_himp_himp
#print axioms himp_ne_himp_iff
#print axioms himp_triangle
#print axioms himp_inf_himp_cancel
#print axioms gc_inf_himp
#print axioms OrderDual.instGeneralizedCoheytingAlgebra
#print axioms Prod.instGeneralizedHeytingAlgebra
#print axioms Pi.instGeneralizedHeytingAlgebra
#print axioms sdiff_le_iff
#print axioms sdiff_le_iff'
#print axioms sdiff_le_comm
#print axioms sdiff_le
#print axioms Disjoint.disjoint_sdiff_left
#print axioms Disjoint.disjoint_sdiff_right
#print axioms sdiff_le_iff_left
#print axioms sdiff_self
#print axioms le_sup_sdiff
#print axioms le_sdiff_sup
#print axioms sup_sdiff_left
#print axioms sup_sdiff_right
#print axioms inf_sdiff_left
#print axioms inf_sdiff_right
#print axioms sup_sdiff_self
#print axioms sdiff_sup_self
#print axioms sup_sdiff_eq_sup
#print axioms sup_sdiff_cancel'
#print axioms sup_sdiff_cancel_right
#print axioms sdiff_sup_cancel
#print axioms sup_le_of_le_sdiff_left
#print axioms sup_le_of_le_sdiff_right
#print axioms sdiff_eq_bot_iff
#print axioms sdiff_bot
#print axioms bot_sdiff
#print axioms sdiff_sdiff_sdiff_le_sdiff
#print axioms le_sup_sdiff_sup_sdiff
#print axioms sdiff_sdiff
#print axioms sdiff_sdiff_left
#print axioms sdiff_right_comm
#print axioms sdiff_sdiff_comm
#print axioms sdiff_idem
#print axioms sdiff_sdiff_self
#print axioms sup_sdiff_distrib
#print axioms sdiff_inf_distrib
#print axioms sup_sdiff
#print axioms sup_sdiff_right_self
#print axioms sup_sdiff_left_self
#print axioms sdiff_le_sdiff_right
#print axioms sdiff_le_sdiff_left
#print axioms sdiff_le_sdiff
#print axioms sdiff_inf
#print axioms sdiff_inf_self_left
#print axioms sdiff_inf_self_right
#print axioms Disjoint.sdiff_eq_left
#print axioms Disjoint.sdiff_eq_right
#print axioms Disjoint.sup_sdiff_cancel_left
#print axioms Disjoint.sup_sdiff_cancel_right
#print axioms Disjoint.le_sdiff_of_le_left
#print axioms sdiff_sdiff_le
#print axioms sdiff_ne_sdiff_iff
#print axioms sdiff_triangle
#print axioms sdiff_sup_sdiff_cancel
#print axioms sdiff_sup_sdiff_cancel'
#print axioms sdiff_le_sdiff_of_sup_le_sup_left
#print axioms sdiff_le_sdiff_of_sup_le_sup_right
#print axioms inf_sdiff_sup_left
#print axioms inf_sdiff_sup_right
#print axioms gc_sdiff_sup
#print axioms OrderDual.instGeneralizedHeytingAlgebra
#print axioms Prod.instGeneralizedCoheytingAlgebra
#print axioms Pi.instGeneralizedCoheytingAlgebra
#print axioms himp_bot
#print axioms bot_himp
#print axioms compl_sup_distrib
#print axioms compl_sup
#print axioms compl_le_himp
#print axioms compl_sup_le_himp
#print axioms sup_compl_le_himp
#print axioms himp_compl
#print axioms himp_compl_comm
#print axioms le_compl_iff_disjoint_right
#print axioms le_compl_iff_disjoint_left
#print axioms le_compl_comm
#print axioms disjoint_compl_left
#print axioms disjoint_compl_right
#print axioms LE.le.disjoint_compl_left
#print axioms LE.le.disjoint_compl_right
#print axioms IsCompl.compl_eq
#print axioms IsCompl.eq_compl
#print axioms compl_unique
#print axioms inf_compl_self
#print axioms compl_inf_self
#print axioms inf_compl_eq_bot
#print axioms compl_inf_eq_bot
#print axioms compl_top
#print axioms compl_bot
#print axioms le_compl_compl
#print axioms compl_anti
#print axioms compl_le_compl
#print axioms compl_compl_compl
#print axioms disjoint_compl_compl_left_iff
#print axioms disjoint_compl_compl_right_iff
#print axioms compl_sup_compl_le
#print axioms compl_compl_inf_distrib
#print axioms compl_compl_himp_distrib
#print axioms OrderDual.instCoheytingAlgebra
#print axioms ofDual_hnot
#print axioms toDual_compl
#print axioms Prod.instHeytingAlgebra
#print axioms Pi.instHeytingAlgebra
#print axioms top_sdiff'
#print axioms sdiff_top
#print axioms hnot_inf_distrib
#print axioms sdiff_le_hnot
#print axioms sdiff_le_inf_hnot
#print axioms hnot_sdiff
#print axioms hnot_sdiff_comm
#print axioms hnot_le_iff_codisjoint_right
#print axioms hnot_le_iff_codisjoint_left
#print axioms hnot_le_comm
#print axioms codisjoint_hnot_right
#print axioms codisjoint_hnot_left
#print axioms LE.le.codisjoint_hnot_left
#print axioms LE.le.codisjoint_hnot_right
#print axioms IsCompl.hnot_eq
#print axioms IsCompl.eq_hnot
#print axioms sup_hnot_self
#print axioms hnot_sup_self
#print axioms hnot_bot
#print axioms hnot_top
#print axioms hnot_hnot_le
#print axioms hnot_anti
#print axioms hnot_le_hnot
#print axioms hnot_hnot_hnot
#print axioms codisjoint_hnot_hnot_left_iff
#print axioms codisjoint_hnot_hnot_right_iff
#print axioms le_hnot_inf_hnot
#print axioms hnot_hnot_sup_distrib
#print axioms hnot_hnot_sdiff_distrib
#print axioms OrderDual.instHeytingAlgebra
#print axioms ofDual_compl
#print axioms ofDual_himp
#print axioms toDual_hnot
#print axioms toDual_sdiff
#print axioms Prod.instCoheytingAlgebra
#print axioms Pi.instCoheytingAlgebra
#print axioms compl_le_hnot
#print axioms Prop.instHeytingAlgebra
#print axioms himp_iff_imp
#print axioms compl_iff_not
#print axioms OrderDual.instBiheytingAlgebra
#print axioms Prod.instBiheytingAlgebra
#print axioms Pi.instBiheytingAlgebra
#print axioms instBiheytingAlgebra
#print axioms top_eq
#print axioms bot_eq
#print axioms sup_eq
#print axioms inf_eq
#print axioms compl_eq
#print axioms sdiff_eq
#print axioms hnot_eq
#print axioms himp_eq
