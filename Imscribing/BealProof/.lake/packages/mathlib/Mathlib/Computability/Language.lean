/-
Copyright (c) 2020 Fox Thomson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fox Thomson, Martin Dvorak, Rudy Peterson
-/
module

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Set.Lattice
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Lattice.Image

/-!
# Languages

This file contains the definition and operations on formal languages over an alphabet.
Note that "strings" are implemented as lists over the alphabet.

Union and concatenation define a [Kleene algebra](https://en.wikipedia.org/wiki/Kleene_algebra)
over the languages.

In addition to that, we define a reversal of a language and prove that it behaves well
with respect to other language operations.

## Notation

* `l + m`: union of languages `l` and `m`
* `l - m`: difference of languages `l` and `m`
* `l * m`: language of strings `x ++ y` such that `x ∈ l` and `y ∈ m`
* `l ^ n`: language of strings consisting of `n` members of `l` concatenated together
* `1`: language consisting of only the empty string. This is because it is the unit of the `*`
  operator.
* `l∗`: Kleene star – language of strings consisting of arbitrarily many members of `l`
  concatenated together. Note that this notation uses the Unicode asterisk operator `∗`, as opposed
  to the more common ASCII asterisk `*`.
* `lᶜ`: complement, language of strings `x` such that `x ∉ l`
* `l ⊓ m`: intersection of languages `l` and `m`

## Main definitions

* `Language α`: a set of strings over the alphabet `α`
* `l.map f`: transform a language `l` over `α` into a language over `β`
  by translating through `f : α → β`

## Main theorems

* `Language.self_eq_mul_add_iff`: Arden's lemma – if a language `l` satisfies the equation
  `l = m * l + n`, and `m` doesn't contain the empty string,
  then `l` is the language `m∗ * n`

-/

@[expose] public section


open List Set Computability

universe v

variable {α β γ : Type*}

/-- A language is a set of strings over an alphabet. -/
def Language (α) :=
  Set (List α)

namespace Language

instance : Membership (List α) (Language α) := ⟨Set.Mem⟩
instance : Singleton (List α) (Language α) := ⟨Set.singleton⟩
instance : Insert (List α) (Language α) := ⟨Set.insert⟩
instance instCompleteAtomicBooleanAlgebra : CompleteAtomicBooleanAlgebra (Language α) :=
  Set.instCompleteAtomicBooleanAlgebra

variable {l m : Language α} {a b x : List α}

/-- Zero language has no elements. -/
instance : Zero (Language α) :=
  ⟨(∅ : Set _)⟩

/-- `1 : Language α` contains only one element `[]`. -/
instance : One (Language α) :=
  ⟨{[]}⟩

instance : Inhabited (Language α) := ⟨(∅ : Set _)⟩

/-- The sum of two languages is their union. -/
instance : Add (Language α) :=
  ⟨((· ∪ ·) : Set (List α) → Set (List α) → Set (List α))⟩

/-- The subtraction of two languages is their difference. -/
instance : Sub (Language α) where
  sub := SDiff.sdiff

/-- The product of two languages `l` and `m` is the language made of the strings `x ++ y` where
`x ∈ l` and `y ∈ m`. -/
instance : Mul (Language α) :=
  ⟨image2 (· ++ ·)⟩

theorem zero_def : (0 : Language α) = (∅ : Set _) :=
#print axioms zero_def
  rfl

theorem one_def : (1 : Language α) = ({[]} : Set (List α)) :=
#print axioms one_def
  rfl

theorem add_def (l m : Language α) : l + m = (l ∪ m : Set (List α)) :=
#print axioms add_def
  rfl

theorem sub_def (l m : Language α) : l - m = (l \ m : Set (List α)) :=
#print axioms sub_def
  rfl

theorem mul_def (l m : Language α) : l * m = image2 (· ++ ·) l m :=
#print axioms mul_def
  rfl

/-- The Kleene star of a language `L` is the set of all strings which can be written by
concatenating strings from `L`. -/
instance : KStar (Language α) := ⟨fun l ↦ {x | ∃ L : List (List α), x = L.flatten ∧ ∀ y ∈ L, y ∈ l}⟩

lemma kstar_def (l : Language α) : l∗ = {x | ∃ L : List (List α), x = L.flatten ∧ ∀ y ∈ L, y ∈ l} :=
#print axioms kstar_def
  rfl

@[ext]
theorem ext {l m : Language α} (h : ∀ (x : List α), x ∈ l ↔ x ∈ m) : l = m :=
#print axioms ext
  Set.ext h

@[simp]
theorem notMem_zero (x : List α) : x ∉ (0 : Language α) :=
#print axioms notMem_zero
  id

@[simp]
theorem mem_one (x : List α) : x ∈ (1 : Language α) ↔ x = [] := by rfl
#print axioms mem_one

theorem nil_mem_one : [] ∈ (1 : Language α) :=
#print axioms nil_mem_one
  Set.mem_singleton _

theorem mem_add (l m : Language α) (x : List α) : x ∈ l + m ↔ x ∈ l ∨ x ∈ m :=
#print axioms mem_add
  Iff.rfl

theorem mem_sub (l m : Language α) (x : List α) : x ∈ l - m ↔ x ∈ l ∧ x ∉ m :=
#print axioms mem_sub
  Iff.rfl

theorem mem_mul : x ∈ l * m ↔ ∃ a ∈ l, ∃ b ∈ m, a ++ b = x :=
#print axioms mem_mul
  mem_image2

theorem append_mem_mul : a ∈ l → b ∈ m → a ++ b ∈ l * m :=
#print axioms append_mem_mul
  mem_image2_of_mem

theorem mem_kstar : x ∈ l∗ ↔ ∃ L : List (List α), x = L.flatten ∧ ∀ y ∈ L, y ∈ l :=
#print axioms mem_kstar
  Iff.rfl

theorem join_mem_kstar {L : List (List α)} (h : ∀ y ∈ L, y ∈ l) : L.flatten ∈ l∗ :=
#print axioms join_mem_kstar
  ⟨L, rfl, h⟩

theorem nil_mem_kstar (l : Language α) : [] ∈ l∗ :=
#print axioms nil_mem_kstar
  ⟨[], rfl, fun _ h ↦ by contradiction⟩

instance : OrderedSub (Language α) where
  tsub_le_iff_right _ _ _ := sdiff_le_iff'

instance instSemiring : Semiring (Language α) where
  add_assoc := union_assoc
  zero_add := empty_union
  add_zero := union_empty
  add_comm := union_comm
  mul_assoc _ _ _ := image2_assoc append_assoc
  zero_mul _ := image2_empty_left
  mul_zero _ := image2_empty_right
  one_mul l := by simp [mul_def, one_def]
  mul_one l := by simp [mul_def, one_def]
  natCast n := if n = 0 then 0 else 1
  natCast_zero := rfl
  natCast_succ n := by cases n <;> simp [add_def, zero_def]
  left_distrib _ _ _ := image2_union_right
  right_distrib _ _ _ := image2_union_left
  nsmul := nsmulRec

@[simp]
theorem add_self (l : Language α) : l + l = l :=
#print axioms add_self
  sup_idem _

/-- Maps the alphabet of a language. -/
def map (f : α → β) : Language α →+* Language β where
  toFun := image (List.map f)
  map_zero' := image_empty _
  map_one' := image_singleton
  map_add' := image_union _
  map_mul' _ _ := image_image2_distrib <| fun _ _ => map_append

@[simp]
theorem map_id (l : Language α) : map id l = l := by simp [map]
#print axioms map_id

@[simp]
theorem map_map (g : β → γ) (f : α → β) (l : Language α) : map g (map f l) = map (g ∘ f) l := by
#print axioms map_map
  simp [map, image_image]

lemma mem_kstar_iff_exists_nonempty {x : List α} :
#print axioms mem_kstar_iff_exists_nonempty
    x ∈ l∗ ↔ ∃ S : List (List α), x = S.flatten ∧ ∀ y ∈ S, y ∈ l ∧ y ≠ [] := by
  constructor
  · rintro ⟨S, rfl, h⟩
    refine ⟨S.filter fun l ↦ !List.isEmpty l,
      by simp [List.flatten_filter_not_isEmpty], fun y hy ↦ ?_⟩
    simp only [mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, isEmpty_eq_false_iff, ne_eq] at hy
    exact ⟨h y hy.1, hy.2⟩
  · rintro ⟨S, hx, h⟩
    exact ⟨S, hx, fun y hy ↦ (h y hy).1⟩

theorem kstar_def_nonempty (l : Language α) :
#print axioms kstar_def_nonempty
    l∗ = { x | ∃ S : List (List α), x = S.flatten ∧ ∀ y ∈ S, y ∈ l ∧ y ≠ [] } := by
  ext x; apply mem_kstar_iff_exists_nonempty

theorem le_iff (l m : Language α) : l ≤ m ↔ l + m = m :=
#print axioms le_iff
  sup_eq_right.symm

instance : MulLeftMono (Language α) where
  elim _ _ _ := image2_subset_left

instance : MulRightMono (Language α) where
  elim _ _ _ := image2_subset_right

@[deprecated mul_le_mul' (since := "2025-10-26")]
theorem le_mul_congr {l₁ l₂ m₁ m₂ : Language α} : l₁ ≤ m₁ → l₂ ≤ m₂ → l₁ * l₂ ≤ m₁ * m₂ :=
#print axioms le_mul_congr
  mul_le_mul'

theorem mem_iSup {ι : Sort v} {l : ι → Language α} {x : List α} : (x ∈ ⨆ i, l i) ↔ ∃ i, x ∈ l i :=
#print axioms mem_iSup
  mem_iUnion

theorem iSup_mul {ι : Sort v} (l : ι → Language α) (m : Language α) :
#print axioms iSup_mul
    (⨆ i, l i) * m = ⨆ i, l i * m :=
  image2_iUnion_left _ _ _

theorem mul_iSup {ι : Sort v} (l : ι → Language α) (m : Language α) :
#print axioms mul_iSup
    (m * ⨆ i, l i) = ⨆ i, m * l i :=
  image2_iUnion_right _ _ _

theorem iSup_add {ι : Sort v} [Nonempty ι] (l : ι → Language α) (m : Language α) :
#print axioms iSup_add
    (⨆ i, l i) + m = ⨆ i, l i + m :=
  iSup_sup

theorem add_iSup {ι : Sort v} [Nonempty ι] (l : ι → Language α) (m : Language α) :
#print axioms add_iSup
    (m + ⨆ i, l i) = ⨆ i, m + l i :=
  sup_iSup

theorem iSup_sub {ι : Sort v} (l : ι → Language α) (m : Language α) :
#print axioms iSup_sub
    (⨆ i, l i) - m = ⨆ i, l i - m :=
  iUnion_diff _ _

theorem sub_iSup {ι : Sort v} [Nonempty ι] (l : ι → Language α) (m : Language α) :
#print axioms sub_iSup
    (m - ⨆ i, l i) = ⨅ i, m - l i :=
  diff_iUnion _ _

theorem mem_pow {l : Language α} {x : List α} {n : ℕ} :
#print axioms mem_pow
    x ∈ l ^ n ↔ ∃ S : List (List α), x = S.flatten ∧ S.length = n ∧ ∀ y ∈ S, y ∈ l := by
  induction n generalizing x with
  | zero => simp
  | succ n ihn =>
    simp only [pow_succ', mem_mul, ihn]
    constructor
    · rintro ⟨a, ha, b, ⟨S, rfl, rfl, hS⟩, rfl⟩
      exact ⟨a :: S, rfl, rfl, forall_mem_cons.2 ⟨ha, hS⟩⟩
    · rintro ⟨_ | ⟨a, S⟩, rfl, hn, hS⟩ <;> cases hn
      rw [forall_mem_cons] at hS
      exact ⟨a, hS.1, _, ⟨S, rfl, rfl, hS.2⟩, rfl⟩

theorem kstar_eq_iSup_pow (l : Language α) : l∗ = ⨆ i : ℕ, l ^ i := by
#print axioms kstar_eq_iSup_pow
  ext x
  simp only [mem_kstar, mem_iSup, mem_pow]
  grind

@[simp]
theorem map_kstar (f : α → β) (l : Language α) : map f l∗ = (map f l)∗ := by
#print axioms map_kstar
  rw [kstar_eq_iSup_pow, kstar_eq_iSup_pow]
  simp_rw [← map_pow]
  exact image_iUnion

theorem mul_self_kstar_comm (l : Language α) : l∗ * l = l * l∗ := by
#print axioms mul_self_kstar_comm
  simp only [kstar_eq_iSup_pow, mul_iSup, iSup_mul, ← pow_succ, ← pow_succ']

@[simp]
theorem one_add_self_mul_kstar_eq_kstar (l : Language α) : 1 + l * l∗ = l∗ := by
#print axioms one_add_self_mul_kstar_eq_kstar
  simp only [kstar_eq_iSup_pow, mul_iSup, ← pow_succ', ← pow_zero l]
  exact sup_iSup_nat_succ _

@[simp]
theorem one_add_kstar_mul_self_eq_kstar (l : Language α) : 1 + l∗ * l = l∗ := by
#print axioms one_add_kstar_mul_self_eq_kstar
  rw [mul_self_kstar_comm, one_add_self_mul_kstar_eq_kstar]

instance : KleeneAlgebra (Language α) where
  __ : OrderBot (Language α) := inferInstance
  one_le_kstar a _ hl := ⟨[], hl, by simp⟩
  mul_kstar_le_kstar a := (one_add_self_mul_kstar_eq_kstar a).le.trans' le_sup_right
  kstar_mul_le_kstar a := (one_add_kstar_mul_self_eq_kstar a).le.trans' le_sup_right
  kstar_mul_le_self l m h := by
    rw [kstar_eq_iSup_pow, iSup_mul]
    refine iSup_le fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n ih => grw [pow_succ, mul_assoc, h, ih]
  mul_kstar_le_self l m h := by
    rw [kstar_eq_iSup_pow, mul_iSup]
    refine iSup_le fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n ih => grw [pow_succ, ← mul_assoc m (l ^ n) l, ih, h]

@[deprecated add_le_add (since := "2025-10-26")]
theorem le_add_congr {l₁ l₂ m₁ m₂ : Language α} : l₁ ≤ m₁ → l₂ ≤ m₂ → l₁ + l₂ ≤ m₁ + m₂ :=
#print axioms le_add_congr
  add_le_add

/-- **Arden's lemma** -/
theorem self_eq_mul_add_iff {l m n : Language α} (hm : [] ∉ m) : l = m * l + n ↔ l = m∗ * n where
#print axioms self_eq_mul_add_iff
  mp h := by
    apply le_antisymm
    · intro x hx
      induction hlen : x.length using Nat.strong_induction_on generalizing x with | _ _ ih
      subst hlen
      rw [h] at hx
      obtain hx | hx := hx
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
        rw [length_append] at ih
        have hal : 0 < a.length := length_pos_iff.mpr <| ne_of_mem_of_not_mem ha hm
        specialize ih b.length (Nat.lt_add_left_iff_pos.mpr hal) hb rfl
        rw [← one_add_self_mul_kstar_eq_kstar, one_add_mul, mul_assoc]
        right
        exact ⟨_, ha, _, ih, rfl⟩
      · exact ⟨[], nil_mem_kstar _, _, ⟨hx, nil_append _⟩⟩
    · rw [kstar_eq_iSup_pow, iSup_mul, iSup_le_iff]
      intro i
      induction i with rw [h]
      | zero =>
        rw [pow_zero, one_mul, add_comm]
        exact le_self_add
      | succ _ ih =>
        grw [add_comm, pow_add, pow_one, mul_assoc, ih]
        exact le_self_add
  mpr h := by rw [h, add_comm, ← mul_assoc, ← one_add_mul, one_add_self_mul_kstar_eq_kstar]

/-- Language `l.reverse` is defined as the set of words from `l` backwards. -/
def reverse (l : Language α) : Language α := { w : List α | w.reverse ∈ l }

@[simp]
lemma mem_reverse : a ∈ l.reverse ↔ a.reverse ∈ l := Iff.rfl
#print axioms mem_reverse

lemma reverse_mem_reverse : a.reverse ∈ l.reverse ↔ a ∈ l := by
#print axioms reverse_mem_reverse
  rw [mem_reverse, List.reverse_reverse]

lemma reverse_eq_image (l : Language α) : l.reverse = List.reverse '' l :=
#print axioms reverse_eq_image
  ((List.reverse_involutive.toPerm _).image_eq_preimage_symm _).symm

@[simp]
lemma reverse_zero : (0 : Language α).reverse = 0 := rfl
#print axioms reverse_zero

@[simp]
lemma reverse_one : (1 : Language α).reverse = 1 := by
#print axioms reverse_one
  simp [reverse, ← one_def]

lemma reverse_involutive : Function.Involutive (reverse : Language α → _) :=
#print axioms reverse_involutive
  List.reverse_involutive.preimage

lemma reverse_bijective : Function.Bijective (reverse : Language α → _) :=
#print axioms reverse_bijective
  reverse_involutive.bijective

lemma reverse_injective : Function.Injective (reverse : Language α → _) :=
#print axioms reverse_injective
  reverse_involutive.injective

lemma reverse_surjective : Function.Surjective (reverse : Language α → _) :=
#print axioms reverse_surjective
  reverse_involutive.surjective

@[simp]
lemma reverse_reverse (l : Language α) : l.reverse.reverse = l := reverse_involutive l
#print axioms reverse_reverse

@[simp]
lemma reverse_add (l m : Language α) : (l + m).reverse = l.reverse + m.reverse := rfl
#print axioms reverse_add

@[simp]
lemma reverse_mul (l m : Language α) : (l * m).reverse = m.reverse * l.reverse := by
#print axioms reverse_mul
  simp only [mul_def, reverse_eq_image, image2_image_left, image2_image_right, image_image2,
    List.reverse_append]
  apply image2_swap

@[simp]
lemma reverse_iSup {ι : Sort*} (l : ι → Language α) : (⨆ i, l i).reverse = ⨆ i, (l i).reverse :=
#print axioms reverse_iSup
  preimage_iUnion

@[simp]
lemma reverse_iInf {ι : Sort*} (l : ι → Language α) : (⨅ i, l i).reverse = ⨅ i, (l i).reverse :=
#print axioms reverse_iInf
  preimage_iInter

variable (α) in
/-- `Language.reverse` as a ring isomorphism to the opposite ring. -/
@[simps]
def reverseIso : Language α ≃+* (Language α)ᵐᵒᵖ where
  toFun l := .op l.reverse
  invFun l' := l'.unop.reverse
  left_inv := reverse_reverse
  right_inv l' := MulOpposite.unop_injective <| reverse_reverse l'.unop
  map_mul' l₁ l₂ := MulOpposite.unop_injective <| reverse_mul l₁ l₂
  map_add' l₁ l₂ := MulOpposite.unop_injective <| reverse_add l₁ l₂

@[simp]
lemma reverse_pow (l : Language α) (n : ℕ) : (l ^ n).reverse = l.reverse ^ n :=
#print axioms reverse_pow
  MulOpposite.op_injective (map_pow (reverseIso α) l n)

@[simp]
lemma reverse_kstar (l : Language α) : l∗.reverse = l.reverse∗ := by
#print axioms reverse_kstar
  simp only [kstar_eq_iSup_pow, reverse_iSup, reverse_pow]

@[simp]
lemma mem_inf {x : List α} {l m : Language α} : x ∈ l ⊓ m ↔ x ∈ l ∧ x ∈ m := by
#print axioms mem_inf
  apply Set.mem_inter_iff

lemma compl_compl (l : Language α) : lᶜᶜ = l := by
#print axioms compl_compl
  simp [compl]

end Language

/-- Symbols for use by all kinds of grammars. -/
inductive Symbol (T N : Type*)
  /-- Terminal symbols (of the same type as the language) -/
  | terminal (t : T) : Symbol T N
  /-- Nonterminal symbols (must not be present when the word being generated is finalized) -/
  | nonterminal (n : N) : Symbol T N
deriving
  DecidableEq, Repr, Fintype

attribute [nolint docBlame] Symbol.proxyType Symbol.proxyTypeEquiv

#print axioms Language
#print axioms instCompleteAtomicBooleanAlgebra
#print axioms zero_def
#print axioms one_def
#print axioms add_def
#print axioms sub_def
#print axioms mul_def
#print axioms kstar_def
#print axioms ext
#print axioms notMem_zero
#print axioms mem_one
#print axioms nil_mem_one
#print axioms mem_add
#print axioms mem_sub
#print axioms mem_mul
#print axioms append_mem_mul
#print axioms mem_kstar
#print axioms join_mem_kstar
#print axioms nil_mem_kstar
#print axioms instSemiring
#print axioms add_self
#print axioms map
#print axioms map_id
#print axioms map_map
#print axioms mem_kstar_iff_exists_nonempty
#print axioms kstar_def_nonempty
#print axioms le_iff
#print axioms le_mul_congr
#print axioms mem_iSup
#print axioms iSup_mul
#print axioms mul_iSup
#print axioms iSup_add
#print axioms add_iSup
#print axioms iSup_sub
#print axioms sub_iSup
#print axioms mem_pow
#print axioms kstar_eq_iSup_pow
#print axioms map_kstar
#print axioms mul_self_kstar_comm
#print axioms one_add_self_mul_kstar_eq_kstar
#print axioms one_add_kstar_mul_self_eq_kstar
#print axioms le_add_congr
#print axioms self_eq_mul_add_iff
#print axioms reverse
#print axioms mem_reverse
#print axioms reverse_mem_reverse
#print axioms reverse_eq_image
#print axioms reverse_zero
#print axioms reverse_one
#print axioms reverse_involutive
#print axioms reverse_bijective
#print axioms reverse_injective
#print axioms reverse_surjective
#print axioms reverse_reverse
#print axioms reverse_add
#print axioms reverse_mul
#print axioms reverse_iSup
#print axioms reverse_iInf
#print axioms reverseIso
#print axioms reverse_pow
#print axioms reverse_kstar
#print axioms mem_inf
#print axioms compl_compl
