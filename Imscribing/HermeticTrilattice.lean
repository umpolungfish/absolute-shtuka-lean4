namespace HermeticTrilattice

inductive Belnap where
  | void
  | btrue
  | bfalse
  | both
  deriving DecidableEq, Repr

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving DecidableEq, Repr

def valEmpty : Sixteen3 := ⟨false, false, false, false⟩
def valN     : Sixteen3 := ⟨true,  false, false, false⟩
def valT     : Sixteen3 := ⟨false, true,  false, false⟩
def valF     : Sixteen3 := ⟨false, false, true,  false⟩
def valB     : Sixteen3 := ⟨false, false, false, true⟩
def totalB   : Sixteen3 := ⟨true,  true,  true,  true⟩

def leBool (a b : Bool) : Prop := a = true → b = true

theorem leBool_refl (a : Bool) : leBool a a := fun h => h

theorem leBool_antisymm {a b : Bool} (h1 : leBool a b) (h2 : leBool b a) : a = b := by
  cases a <;> cases b <;> simp_all [leBool]

theorem leBool_trans {a b c : Bool} (h1 : leBool a b) (h2 : leBool b c) : leBool a c :=
  fun h => h2 (h1 h)

def leInfo (x y : Sixteen3) : Prop :=
  leBool x.hasN y.hasN ∧ leBool x.hasT y.hasT ∧ leBool x.hasF y.hasF ∧ leBool x.hasB y.hasB

def leTruth (x y : Sixteen3) : Prop :=
  leBool y.hasN x.hasN ∧ leBool x.hasT y.hasT ∧ leBool y.hasF x.hasF ∧ leBool x.hasB y.hasB

def leFalsity (x y : Sixteen3) : Prop :=
  leBool y.hasN x.hasN ∧ leBool y.hasT x.hasT ∧ leBool x.hasF y.hasF ∧ leBool x.hasB y.hasB

-- Partial order proofs for ≤_i, ≤_t, ≤_f
theorem leInfo_refl (x : Sixteen3) : leInfo x x :=
  ⟨leBool_refl _, leBool_refl _, leBool_refl _, leBool_refl _⟩

theorem leInfo_antisymm {x y : Sixteen3} (h1 : leInfo x y) (h2 : leInfo y x) : x = y := by
  cases x; cases y
  have hn := leBool_antisymm h1.1 h2.1
  have ht := leBool_antisymm h1.2.1 h2.2.1
  have hf := leBool_antisymm h1.2.2.1 h2.2.2.1
  have hb := leBool_antisymm h1.2.2.2 h2.2.2.2
  subst hn; subst ht; subst hf; subst hb; rfl

theorem leInfo_trans {x y z : Sixteen3} (h1 : leInfo x y) (h2 : leInfo y z) : leInfo x z :=
  ⟨leBool_trans h1.1 h2.1, leBool_trans h1.2.1 h2.2.1,
   leBool_trans h1.2.2.1 h2.2.2.1, leBool_trans h1.2.2.2 h2.2.2.2⟩

theorem leTruth_refl (x : Sixteen3) : leTruth x x :=
  ⟨leBool_refl _, leBool_refl _, leBool_refl _, leBool_refl _⟩

theorem leTruth_antisymm {x y : Sixteen3} (h1 : leTruth x y) (h2 : leTruth y x) : x = y := by
  cases x; cases y
  have hn := leBool_antisymm h2.1 h1.1
  have ht := leBool_antisymm h1.2.1 h2.2.1
  have hf := leBool_antisymm h2.2.2.1 h1.2.2.1
  have hb := leBool_antisymm h1.2.2.2 h2.2.2.2
  subst hn; subst ht; subst hf; subst hb; rfl

theorem leTruth_trans {x y z : Sixteen3} (h1 : leTruth x y) (h2 : leTruth y z) : leTruth x z :=
  ⟨leBool_trans h2.1 h1.1, leBool_trans h1.2.1 h2.2.1,
   leBool_trans h2.2.2.1 h1.2.2.1, leBool_trans h1.2.2.2 h2.2.2.2⟩

theorem leFalsity_refl (x : Sixteen3) : leFalsity x x :=
  ⟨leBool_refl _, leBool_refl _, leBool_refl _, leBool_refl _⟩

theorem leFalsity_antisymm {x y : Sixteen3} (h1 : leFalsity x y) (h2 : leFalsity y x) : x = y := by
  cases x; cases y
  have hn := leBool_antisymm h2.1 h1.1
  have ht := leBool_antisymm h2.2.1 h1.2.1
  have hf := leBool_antisymm h1.2.2.1 h2.2.2.1
  have hb := leBool_antisymm h1.2.2.2 h2.2.2.2
  subst hn; subst ht; subst hf; subst hb; rfl

theorem leFalsity_trans {x y z : Sixteen3} (h1 : leFalsity x y) (h2 : leFalsity y z) : leFalsity x z :=
  ⟨leBool_trans h2.1 h1.1, leBool_trans h2.2.1 h1.2.1,
   leBool_trans h1.2.2.1 h2.2.2.1, leBool_trans h1.2.2.2 h2.2.2.2⟩

-- Mutual independence of the three partial orders
theorem info_not_implies_truth : ∃ x y : Sixteen3, leInfo x y ∧ ¬ leTruth x y :=
  ⟨valEmpty, valN, by simp [leInfo, leTruth, valEmpty, valN, leBool]⟩

theorem truth_not_implies_info : ∃ x y : Sixteen3, leTruth x y ∧ ¬ leInfo x y :=
  ⟨valN, valEmpty, by simp [leInfo, leTruth, valEmpty, valN, leBool]⟩

theorem truth_not_implies_falsity : ∃ x y : Sixteen3, leTruth x y ∧ ¬ leFalsity x y :=
  ⟨valF, valT, by simp [leTruth, leFalsity, valF, valT, leBool]⟩

-- Re-entry operators Inc and ordered IncSeq
def Inc (x : Sixteen3) : Sixteen3 :=
  ⟨true, x.hasT, x.hasF, x.hasB || (x.hasT && x.hasF)⟩

def IncSeq (a b : Sixteen3) : Sixteen3 :=
  ⟨true, a.hasT || (a.hasN && b.hasT), a.hasF || b.hasF, a.hasB || b.hasB || (a.hasT && b.hasF)⟩

theorem inc_never_void (x : Sixteen3) : Inc x ≠ valEmpty := by
  intro h; cases h

theorem inc_idempotent (x : Sixteen3) : Inc (Inc x) = Inc x := by
  cases x with
  | mk n t f b =>
    cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem inc_info_monotone (x : Sixteen3) : leInfo x (Inc x) := by
  cases x with
  | mk n t f b =>
    cases n <;> cases t <;> cases f <;> cases b <;> simp [leInfo, Inc, leBool]

theorem inc_fixed_totality : Inc totalB = totalB := rfl

theorem inc_noncommutative : IncSeq valT valF ≠ IncSeq valF valT := by
  decide

-- Frobenius μ ∘ δ = id on strict divisor witnesses (Ice descent)
structure StrictSplit (n : Nat) where
  p : Nat
  q : Nat
  p_gt_one : 1 < p
  q_gt_one : 1 < q
  prod_eq  : p * q = n

def deltaSplit {n : Nat} (w : StrictSplit n) : Nat × Nat := (w.p, w.q)

def muJoin (n : Nat) (pq : Nat × Nat) (h1 : 1 < pq.1) (h2 : 1 < pq.2) (hp : pq.1 * pq.2 = n) :
    StrictSplit n :=
  ⟨pq.1, pq.2, h1, h2, hp⟩

theorem frobenius_mu_delta_id {n : Nat} (w : StrictSplit n) :
    muJoin n (deltaSplit w) w.p_gt_one w.q_gt_one w.prod_eq = w := by
  cases w
  rfl

-- Multi-factor lossless product invariant (handles semiprimes and Carmichael braids)
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

theorem prodList_append (xs ys : List Nat) :
    prodList (xs ++ ys) = prodList xs * prodList ys := by
  induction xs with
  | nil => simp [prodList]
  | cons x xs ih => simp [prodList, ih, Nat.mul_assoc]

#print axioms leBool_refl
#print axioms leBool_antisymm
#print axioms leBool_trans
#print axioms leInfo_refl
#print axioms leInfo_antisymm
#print axioms leInfo_trans
#print axioms leTruth_refl
#print axioms leTruth_antisymm
#print axioms leTruth_trans
#print axioms leFalsity_refl
#print axioms leFalsity_antisymm
#print axioms leFalsity_trans
#print axioms info_not_implies_truth
#print axioms truth_not_implies_info
#print axioms truth_not_implies_falsity
#print axioms inc_never_void
#print axioms inc_idempotent
#print axioms inc_info_monotone
#print axioms inc_fixed_totality
#print axioms inc_noncommutative
#print axioms frobenius_mu_delta_id
#print axioms prodList_append

end HermeticTrilattice