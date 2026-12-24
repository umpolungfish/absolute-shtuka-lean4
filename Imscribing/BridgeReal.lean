/-
  Imscribing/BridgeReal.lean
  Constructive zero-import, zero-axiom bridge certificates.

  The certificates are proved in an arbitrary ordered domain whose laws are
  fields of the structure below. No Mathlib type is named, no classical choice
  is invoked, and every positivity claim is an explicit ordered-ring argument.
-/

@[expose] public section

namespace Imscribing.BridgeReal

structure ODomain where
  α : Type
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  ofNat : Nat → α
  le : α → α → Prop
  lt : α → α → Prop
  decEq : DecidableEq α
  decLe : DecidableRel le
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : α, mul a b = mul b a
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a
  zero_mul : ∀ a : α, mul zero a = zero
  mul_zero : ∀ a : α, mul a zero = zero
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  add_left_neg : ∀ a : α, add (neg a) a = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ a : α, neg (neg a) = a
  neg_mul : ∀ a b : α, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b : α, mul a (neg b) = neg (mul a b)
  ofNat_zero : ofNat 0 = zero
  ofNat_one : ofNat 1 = one
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = add (ofNat n) one
  ofNat_pos : ∀ n : Nat, lt zero (ofNat (n + 1))
  le_refl : ∀ a : α, le a a
  le_trans : ∀ a b c : α, le a b → le b c → le a c
  le_of_lt : ∀ a b : α, lt a b → le a b
  lt_of_lt_of_le : ∀ a b c : α, lt a b → le b c → lt a c
  lt_irrefl : ∀ a : α, ¬ lt a a
  add_nonneg : ∀ a b : α, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b : α, le zero a → le zero b → le zero (mul a b)
  add_pos_of_nonneg_of_pos : ∀ a b : α, le zero a → lt zero b → lt zero (add a b)
  mul_pos : ∀ a b : α, lt zero a → lt zero b → lt zero (mul a b)
  sq_nonneg : ∀ a : α, le zero (mul a a)
  mul_eq_zero : ∀ a b : α, mul a b = zero → a = zero ∨ b = zero

def num (D : ODomain) (n : Nat) : D.α := D.ofNat n

def sq (D : ODomain) (x : D.α) : D.α := D.mul x x

def pow4 (D : ODomain) (x : D.α) : D.α := sq D (sq D x)

def pow6 (D : ODomain) (x : D.α) : D.α := D.mul (pow4 D x) (sq D x)

def pow8 (D : ODomain) (x : D.α) : D.α := sq D (pow4 D x)

theorem num_nonneg (D : ODomain) (n : Nat) : D.le D.zero (num D n) := by
  change D.le D.zero (D.ofNat n)
  cases n with
  | zero => rw [D.ofNat_zero]; exact D.le_refl _
  | succ k => exact D.le_of_lt D.zero (D.ofNat (k + 1)) (D.ofNat_pos k)

theorem num_pos (D : ODomain) (n : Nat) : D.lt D.zero (num D (n + 1)) := by
  change D.lt D.zero (D.ofNat (n + 1))
  exact D.ofNat_pos n

theorem nonneg_mul_num (D : ODomain) (n : Nat) {x : D.α} (hx : D.le D.zero x) :
    D.le D.zero (D.mul (num D n) x) := by
  change D.le D.zero (D.mul (D.ofNat n) x)
  cases n with
  | zero => rw [D.ofNat_zero, D.zero_mul]; exact D.le_refl _
  | succ k =>
    exact D.mul_nonneg (D.ofNat (k + 1)) x
      (D.le_of_lt D.zero (D.ofNat (k + 1)) (D.ofNat_pos k)) hx

theorem pos_add_num (D : ODomain) {x : D.α} (hx : D.le D.zero x) (n : Nat) :
    D.lt D.zero (D.add x (num D (n + 1))) := by
  change D.lt D.zero (D.add x (D.ofNat (n + 1)))
  exact D.add_pos_of_nonneg_of_pos x (D.ofNat (n + 1)) hx (D.ofNat_pos n)

def minor1 (D : ODomain) (η : D.α) : D.α :=
  D.add (D.mul (num D 3) (sq D η)) (num D 78)

theorem minor1_pos (D : ODomain) (η : D.α) : D.lt D.zero (minor1 D η) := by
  unfold minor1
  exact pos_add_num D (nonneg_mul_num D 3 (D.sq_nonneg η)) 77

def minor2 (D : ODomain) (η : D.α) : D.α :=
  D.add (D.add (D.mul (num D 24) (pow4 D η)) (D.mul (num D 784) (sq D η))) (num D 3820)

theorem minor2_pos (D : ODomain) (η : D.α) : D.lt D.zero (minor2 D η) := by
  unfold minor2
  apply pos_add_num D _ 3819
  exact D.add_nonneg _ _ (nonneg_mul_num D 24 (D.sq_nonneg (sq D η)))
    (nonneg_mul_num D 784 (D.sq_nonneg η))

def detG (D : ODomain) (η : D.α) : D.α :=
  D.add (D.add (D.add (D.mul (num D 240) (pow6 D η))
    (D.mul (num D 9256) (pow4 D η))) (D.mul (num D 85672) (sq D η))) (num D 263256)

theorem detG_pos (D : ODomain) (η : D.α) : D.lt D.zero (detG D η) := by
  unfold detG
  apply pos_add_num D _ 263255
  exact D.add_nonneg _ _
    (D.add_nonneg _ _
      (nonneg_mul_num D 240 (D.mul_nonneg _ _ (D.sq_nonneg (sq D η)) (D.sq_nonneg η)))
      (nonneg_mul_num D 9256 (D.sq_nonneg (sq D η))))
    (nonneg_mul_num D 85672 (D.sq_nonneg η))

/-- The discriminant modulus in completed-square form. -/
def dmod (D : ODomain) (η : D.α) : D.α :=
  D.add
    (D.add
      (D.mul (num D 11459) (D.add (D.mul (num D 729) (pow8 D η))
        (D.mul (num D 7486) (pow6 D η))))
      (sq D (D.add (D.mul (num D 11459) (sq D η)) (D.neg (num D 2437)))))
    (num D 750916522)

theorem dmod_pos (D : ODomain) (η : D.α) : D.lt D.zero (dmod D η) := by
  unfold dmod
  apply pos_add_num D _ 750916521
  exact D.add_nonneg _ _
    (nonneg_mul_num D 11459
      (D.add_nonneg _ _ (nonneg_mul_num D 729 (D.sq_nonneg (pow4 D η)))
        (nonneg_mul_num D 7486
          (D.mul_nonneg _ _ (D.sq_nonneg (sq D η)) (D.sq_nonneg η)))))
    (D.sq_nonneg _)

/-- The real and imaginary parts of the quartic discriminant. -/
def discRe (D : ODomain) (η : D.α) : D.α :=
  D.add (num D 257)
    (D.neg (D.add (D.mul (num D 135) (sq D η)) (D.mul (num D 27) (pow4 D η))))

def discIm (D : ODomain) (η : D.α) : D.α :=
  D.neg (D.mul η (D.add (num D 254) (D.mul (num D 14) (sq D η))))

theorem disc_not_both_zero (D : ODomain) (η : D.α) :
    discRe D η ≠ D.zero ∨ discIm D η ≠ D.zero := by
  haveI : Decidable (η = D.zero) := D.decEq η D.zero
  by_cases hη : η = D.zero
  · left
    unfold discRe sq pow4
    rw [hη]
    simp [sq, pow4, D.mul_zero, D.add_zero, D.neg_zero]
    -- 257 ≠ 0 in the domain
    change D.ofNat 257 ≠ D.zero
    intro h
    have hp := D.ofNat_pos 256
    rw [h] at hp
    exact D.lt_irrefl D.zero hp
  · right
    unfold discIm
    intro him
    have hmul : D.mul η (D.add (num D 254) (D.mul (num D 14) (sq D η))) = D.zero := by
      have hn := congrArg D.neg him
      rw [D.neg_neg, D.neg_zero] at hn
      exact hn
    rcases D.mul_eq_zero _ _ hmul with hzero | hpos
    · exact hη hzero
    · have hs : D.le D.zero (D.mul (num D 14) (sq D η)) :=
        nonneg_mul_num D 14 (D.sq_nonneg η)
      have hpos' : D.lt D.zero (D.add (num D 254) (D.mul (num D 14) (sq D η))) := by
        rw [D.add_comm]
        exact pos_add_num D hs 253
      have hne : D.add (num D 254) (D.mul (num D 14) (sq D η)) ≠ D.zero := by
        intro hz
        rw [hz] at hpos'
        exact D.lt_irrefl D.zero hpos'
      exact hne hpos

theorem offdiag_nonzero (D : ODomain) (η : D.α) :
    D.lt D.zero (D.add (sq D η) (num D 196)) ∧
    D.lt D.zero (D.add (D.mul (num D 144) (sq D η)) (num D 196)) ∧
    D.lt D.zero (D.add (D.mul (num D 9) (sq D η)) (num D 64)) := by
  constructor
  · exact pos_add_num D (D.sq_nonneg η) 195
  constructor
  · exact pos_add_num D (nonneg_mul_num D 144 (D.sq_nonneg η)) 195
  · exact pos_add_num D (nonneg_mul_num D 9 (D.sq_nonneg η)) 63

/-- The imaginary-part numerator at the weak-CP point, in remainder form. -/
def pmodCP (D : ODomain) (η : D.α) : D.α :=
  D.add
    (D.mul (D.add (D.mul (num D 9) (sq D η)) (D.neg (num D 511)))
      (D.add (D.mul (num D 729) (pow4 D η))
        (D.add (D.mul (num D 8883) (sq D η)) (num D 350479))))
    (num D 177590500)

theorem pmodCP_ne_zero (D : ODomain) (η : D.α) (h : D.mul (num D 9) (sq D η) = num D 511) :
    pmodCP D η ≠ D.zero := by
  unfold pmodCP
  rw [h]
  have hcancel : D.add (num D 511) (D.neg (num D 511)) = D.zero := by
    rw [D.add_comm, D.add_left_neg]
  rw [hcancel, D.zero_mul, D.zero_add]
  change D.ofNat 177590500 ≠ D.zero
  intro hz
  have hp := D.ofNat_pos 177590499
  rw [hz] at hp
  exact D.lt_irrefl D.zero hp

#print axioms num_nonneg
#print axioms num_pos
#print axioms nonneg_mul_num
#print axioms pos_add_num
#print axioms minor1_pos
#print axioms minor2_pos
#print axioms detG_pos
#print axioms dmod_pos
#print axioms disc_not_both_zero
#print axioms offdiag_nonzero
#print axioms pmodCP_ne_zero

end Imscribing.BridgeReal
