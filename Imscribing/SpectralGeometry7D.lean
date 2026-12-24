import Imscribing.BridgeUniversal

namespace Imscribing.SpectralGeometry7D

open Imscribing.BridgeUniversal

/-!
  # SpectralGeometry7D.lean
  Constructive zero-axiom formalization of Section 8 (full stated strength):
  - §8.1 Arbitrary-dimension complex Krein realization and spectral weld
  - §8.2 Spin-3 representation, W₆ metric, R₃ reversal, N₇ ladder, resolvent telescope,
         Lorentzian trace response, and 13-block / 7-chain ad_{J_+} Jordan certification
  - §8.3 Arbitrary-dimension discrete-to-continuum Feshbach projection algebra
  - §8.4 Dimension-7 49-element Weyl-Heisenberg operator frame, reconstruction, and SIC dual frame
-/

/-! ## 1. Core Int, Nat, CInt, and arbitrary-dimension sum algebra -/

@[inline] def bcond {α : Type} : Bool → α → α → α
  | true,  x, _ => x
  | false, _, y => y

theorem my_int_add_neg_self (a : Int) : a + -a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      change Int.subNatNat (k + 1) (k + 1) = 0
      unfold Int.subNatNat
      have hsub : (k + 1) - (k + 1) = 0 := by
        induction k with
        | zero => rfl
        | succ m ih => rw [nat_succ_sub_succ, ih]
      rw [hsub]; rfl
  | negSucc k =>
    change Int.subNatNat (k + 1) (k + 1) = 0
    unfold Int.subNatNat
    have hsub : (k + 1) - (k + 1) = 0 := by
      induction k with
      | zero => rfl
      | succ m ih => rw [nat_succ_sub_succ, ih]
    rw [hsub]; rfl

theorem my_int_sub_zero (a : Int) : a - 0 = a := my_int_add_zero a

private theorem my_int_mul_sub (s a b : Int) : s * (a - b) = s * a - s * b := by
  rw [my_int_sub_eq_add_neg a b, my_int_sub_eq_add_neg (s * a) (s * b),
      my_int_mul_add s a (-b), my_int_mul_neg s b]

private theorem my_int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [my_int_sub_eq_add_neg a b, my_int_add_mul, my_int_neg_mul]
  rw [my_int_sub_eq_add_neg (a * c) (b * c)]

private theorem my_int_add_sub_add (p q r s : Int) : (p + q) - (r + s) = (p - r) + (q - s) := by
  rw [my_int_sub_eq_add_neg (p + q) (r + s), my_int_sub_eq_add_neg p r, my_int_sub_eq_add_neg q s,
      my_int_neg_add r s, my_int_swap4 p q (-r) (-s)]

theorem my_int_sq_pos_of_ne_zero {a : Int} (h : a ≠ 0) :
    ∃ n : Nat, a * a = Int.ofNat (n + 1) := by
  cases a with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (h rfl)
    | succ m => exact ⟨(m + 1) * m + m, rfl⟩
  | negSucc m => exact ⟨(m + 1) * m + m, rfl⟩

private theorem my_not_succ_le_zero {k : Nat} (h : Nat.succ k ≤ 0) : False := by
  cases h

private theorem my_lt_or_eq_of_le : ∀ {a b : Nat}, a ≤ b → a < b ∨ a = b
  | a, _, Nat.le.refl => Or.inr rfl
  | a, _ + 1, Nat.le.step h =>
    match my_lt_or_eq_of_le h with
    | Or.inl hlt => Or.inl (Nat.le.step hlt)
    | Or.inr rfl => Or.inl Nat.le.refl

private theorem my_lt_succ_cases {k n : Nat} (h : k < n + 1) : k < n ∨ k = n :=
  my_lt_or_eq_of_le (Nat.le_of_succ_le_succ h)

private theorem my_ne_of_lt : ∀ {a b : Nat}, a < b → a = b → False
  | _, 0, h, _ => my_not_succ_le_zero h
  | 0, _ + 1, _, heq => Nat.noConfusion heq
  | a + 1, b + 1, h, heq =>
    my_ne_of_lt (Nat.le_of_succ_le_succ h) (Nat.noConfusion heq (fun h' => h'))

private theorem lt06 : 0 < 6 := Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))))
private theorem lt16 : 1 < 6 := Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))
private theorem lt26 : 2 < 6 := Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
private theorem lt36 : 3 < 6 := Nat.le.step (Nat.le.step Nat.le.refl)
private theorem lt46 : 4 < 6 := Nat.le.step Nat.le.refl
private theorem lt56 : 5 < 6 := Nat.le.refl

private theorem lt07 : 0 < 7 := Nat.le.step lt06
private theorem lt17 : 1 < 7 := Nat.le.step lt16
private theorem lt27 : 2 < 7 := Nat.le.step lt26
private theorem lt37 : 3 < 7 := Nat.le.step lt36
private theorem lt47 : 4 < 7 := Nat.le.step lt46
private theorem lt57 : 5 < 7 := Nat.le.step lt56
private theorem lt67 : 6 < 7 := Nat.le.refl

private def myAnd (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false

private theorem false_ne_true_elim {P : Prop} (h : false = true) : P :=
  Bool.noConfusion h

private theorem and_true_left {a b : Bool} (h : myAnd a b = true) : a = true :=
  @Bool.casesOn (fun x => myAnd x b = true → x = true) a
    (fun hfalse => False.elim (false_ne_true_elim hfalse))
    (fun _ => rfl)
    h

private theorem and_true_right {a b : Bool} (h : myAnd a b = true) : b = true :=
  @Bool.casesOn (fun x => myAnd x b = true → b = true) a
    (fun hfalse => False.elim (false_ne_true_elim hfalse))
    (@Bool.casesOn (fun y => myAnd true y = true → y = true) b
      (fun hfalse => False.elim (false_ne_true_elim hfalse))
      (fun _ => rfl))
    h

private def myBoolEqv : Bool → Bool → Bool :=
  fun x y => cond x (cond y true false) (cond y false true)

private theorem myBoolEqv_sound : ∀ {x y : Bool}, myBoolEqv x y = true → x = y
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

private theorem check7_elim (p : Nat → Prop)
    (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) :
    ∀ k, k < 7 → p k := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ k1 => cases k1 with
    | zero => exact h1
    | succ k2 => cases k2 with
      | zero => exact h2
      | succ k3 => cases k3 with
        | zero => exact h3
        | succ k4 => cases k4 with
          | zero => exact h4
          | succ k5 => cases k5 with
            | zero => exact h5
            | succ k6 => cases k6 with
              | zero => exact h6
              | succ _ =>
                exact False.elim (my_not_succ_le_zero
                  (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                      (Nat.le_of_succ_le_succ hk))))))))

private def checkNatLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => myAnd (checkNatLt n p) (p n)

private theorem checkNatLt_sound (n : Nat) (p : Nat → Bool) :
    checkNatLt n p = true → ∀ k, k < n → p k = true :=
  @Nat.rec (fun m => checkNatLt m p = true → ∀ k, k < m → p k = true)
    (fun _ _ hk => False.elim (my_not_succ_le_zero hk))
    (fun m ih h k hk =>
      Or.elim (my_lt_succ_cases hk)
        (fun hlt => ih (and_true_left h) k hlt)
        (fun heq => @Eq.ndrec Nat m (fun x => p x = true) (and_true_right h) k heq.symm))
    n

private theorem my_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => my_beq_refl n

private theorem my_beq_sound : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (my_beq_sound a b h)

private noncomputable def myIntEq : Int → Int → Bool :=
  fun a b =>
    @Int.rec (fun a => Int → Bool)
      (fun n m' => @Int.rec (fun _ => Bool) (fun m => Nat.beq n m) (fun _ => false) m')
      (fun n m' => @Int.rec (fun _ => Bool) (fun _ => false) (fun m => Nat.beq n m) m') a b

private theorem myIntEq_sound : ∀ (a b : Int), myIntEq a b = true → a = b
  | .ofNat a, .ofNat b, h => congrArg Int.ofNat (my_beq_sound a b h)
  | .ofNat _, .negSucc _, h => Bool.noConfusion h
  | .negSucc _, .ofNat _, h => Bool.noConfusion h
  | .negSucc a, .negSucc b, h => congrArg Int.negSucc (my_beq_sound a b h)

private theorem prod_mk_eq {α β : Type} {a1 a2 : α} {b1 b2 : β}
    (ha : a1 = a2) (hb : b1 = b2) : (a1, b1) = (a2, b2) :=
  @Eq.ndrec α a1 (fun x => (a1, b1) = (x, b2))
    (@Eq.ndrec β b1 (fun y => (a1, b1) = (a1, y)) rfl b2 hb)
    a2 ha

private noncomputable def myCIntEq (x y : CInt) : Bool :=
  myAnd (myIntEq x.1 y.1) (myIntEq x.2 y.2)

private theorem myCIntEq_sound (x y : CInt) (h : myCIntEq x y = true) : x = y :=
  prod_mk_eq (myIntEq_sound x.1 y.1 (and_true_left h)) (myIntEq_sound x.2 y.2 (and_true_right h))

private noncomputable def check77 (A B : Nat → Nat → CInt) : Bool :=
  checkNatLt 7 (fun i => checkNatLt 7 (fun j => myCIntEq (A i j) (B i j)))

private theorem row7 {α : Type} (f g : Nat → α)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) :
    ∀ j, j < 7 → f j = g j :=
  check7_elim (fun j => f j = g j) h0 h1 h2 h3 h4 h5 h6

abbrev Mat7 := Nat → Nat → CInt

private theorem check77_sound (A B : Mat7) (h : check77 A B = true) :
    ∀ i j, i < 7 → j < 7 → A i j = B i j :=
  fun i j hi hj => myCIntEq_sound (A i j) (B i j)
    (checkNatLt_sound 7 _ (checkNatLt_sound 7 _ h i hi) j hj)

private theorem check77_rfl {α : Type} (A B : Nat → Nat → α)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3) (h04 : A 0 4 = B 0 4) (h05 : A 0 5 = B 0 5) (h06 : A 0 6 = B 0 6)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3) (h14 : A 1 4 = B 1 4) (h15 : A 1 5 = B 1 5) (h16 : A 1 6 = B 1 6)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3) (h24 : A 2 4 = B 2 4) (h25 : A 2 5 = B 2 5) (h26 : A 2 6 = B 2 6)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) (h34 : A 3 4 = B 3 4) (h35 : A 3 5 = B 3 5) (h36 : A 3 6 = B 3 6)
    (h40 : A 4 0 = B 4 0) (h41 : A 4 1 = B 4 1) (h42 : A 4 2 = B 4 2) (h43 : A 4 3 = B 4 3) (h44 : A 4 4 = B 4 4) (h45 : A 4 5 = B 4 5) (h46 : A 4 6 = B 4 6)
    (h50 : A 5 0 = B 5 0) (h51 : A 5 1 = B 5 1) (h52 : A 5 2 = B 5 2) (h53 : A 5 3 = B 5 3) (h54 : A 5 4 = B 5 4) (h55 : A 5 5 = B 5 5) (h56 : A 5 6 = B 5 6)
    (h60 : A 6 0 = B 6 0) (h61 : A 6 1 = B 6 1) (h62 : A 6 2 = B 6 2) (h63 : A 6 3 = B 6 3) (h64 : A 6 4 = B 6 4) (h65 : A 6 5 = B 6 5) (h66 : A 6 6 = B 6 6) :
    ∀ i j, i < 7 → j < 7 → A i j = B i j :=
  fun i j hi hj =>
    check7_elim (fun r => ∀ c, c < 7 → A r c = B r c)
      (row7 (A 0) (B 0) h00 h01 h02 h03 h04 h05 h06)
      (row7 (A 1) (B 1) h10 h11 h12 h13 h14 h15 h16)
      (row7 (A 2) (B 2) h20 h21 h22 h23 h24 h25 h26)
      (row7 (A 3) (B 3) h30 h31 h32 h33 h34 h35 h36)
      (row7 (A 4) (B 4) h40 h41 h42 h43 h44 h45 h46)
      (row7 (A 5) (B 5) h50 h51 h52 h53 h54 h55 h56)
      (row7 (A 6) (B 6) h60 h61 h62 h63 h64 h65 h66)
      i hi j hj

/-! ## 1b. Complex-Integer Scale, Power, and Matrix/Sum Algebra -/

private theorem my_pred_le_pred {n m : Nat} (h : Nat.succ n ≤ Nat.succ m) : n ≤ m :=
  Nat.le_of_succ_le_succ h

private theorem my_nat_mul_zero : ∀ n : Nat, n * 0 = 0
  | 0 => rfl
  | n + 1 => my_nat_mul_zero n

private theorem my_int_mul_zero (a : Int) : a * 0 = 0 := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (my_nat_mul_zero n)
  | negSucc n =>
    change Int.negOfNat ((n + 1) * 0) = 0
    rw [my_nat_mul_zero]; rfl

private theorem my_int_zero_mul (a : Int) : 0 * a = 0 := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_mul n)
  | negSucc n =>
    change Int.negOfNat (0 * (n + 1)) = 0
    rw [Nat.zero_mul]; rfl

private theorem my_nat_mul_one : ∀ n : Nat, n * 1 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (my_nat_mul_one n)

private theorem my_int_mul_one (a : Int) : a * 1 = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (my_nat_mul_one n)
  | negSucc n =>
    change Int.negOfNat ((n + 1) * 1) = Int.negSucc n
    rw [my_nat_mul_one]; rfl

private theorem my_nat_one_mul : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (my_nat_one_mul n)

private theorem my_int_one_mul (a : Int) : 1 * a = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (my_nat_one_mul n)
  | negSucc n =>
    change Int.negOfNat (1 * (n + 1)) = Int.negSucc n
    rw [my_nat_one_mul]; rfl

private theorem my_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (my_nat_zero_add n)

private theorem my_int_zero_add (a : Int) : 0 + a = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (my_nat_zero_add n)
  | negSucc _ => rfl

private theorem my_int_neg_neg (a : Int) : - -a = a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

private theorem my_int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  rw [my_int_mul_comm (-a) b, my_int_mul_neg, my_int_mul_comm b a]

def cIntScale (s : Int) (x : CInt) : CInt := (s * x.1, s * x.2)

def cIntPow (x : CInt) : Nat → CInt
  | 0 => (1, 0)
  | n + 1 => cIntMul (cIntPow x n) x

private theorem cInt_zero_add (a : CInt) : cIntAdd (0, 0) a = a := by
  cases a with | mk a1 a2 =>
  change (0 + a1, 0 + a2) = (a1, a2)
  rw [my_int_zero_add, my_int_zero_add]

private theorem cInt_add_comm (a b : CInt) : cIntAdd a b = cIntAdd b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 + b1, a2 + b2) = (b1 + a1, b2 + a2)
  rw [my_int_add_comm a1 b1, my_int_add_comm a2 b2]

private theorem cInt_add_neg_self (a : CInt) : cIntAdd a (cIntNeg a) = (0, 0) := by
  cases a with | mk a1 a2 =>
  change (a1 + -a1, a2 + -a2) = (0, 0)
  exact prod_mk_eq (my_int_add_neg_self a1) (my_int_add_neg_self a2)

private theorem cInt_neg_add (a b : CInt) :
    cIntNeg (cIntAdd a b) = cIntAdd (cIntNeg a) (cIntNeg b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (-(a1 + b1), -(a2 + b2)) = (-a1 + -b1, -a2 + -b2)
  rw [my_int_neg_add, my_int_neg_add]

private theorem cInt_neg_neg (a : CInt) : cIntNeg (cIntNeg a) = a := by
  cases a with | mk a1 a2 =>
  change (- -a1, - -a2) = (a1, a2)
  rw [my_int_neg_neg, my_int_neg_neg]

private theorem cInt_sub_eq (a b : CInt) : cIntSub a b = cIntAdd a (cIntNeg b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 - b1, a2 - b2) = (a1 + -b1, a2 + -b2)
  rw [my_int_sub_eq_add_neg a1 b1, my_int_sub_eq_add_neg a2 b2]

private theorem cInt_sub_add_cancel (a b : CInt) : cIntSub (cIntAdd a b) b = a := by
  rw [cInt_sub_eq, cInt_add_assoc, cInt_add_neg_self, cInt_add_zero]

private theorem cInt_neg_sub (a b : CInt) : cIntNeg (cIntSub a b) = cIntSub b a := by
  rw [cInt_sub_eq a b, cInt_neg_add, cInt_neg_neg, cInt_add_comm, ← cInt_sub_eq]

private theorem cInt_swap4 (a b c d : CInt) :
    cIntAdd (cIntAdd a b) (cIntAdd c d) = cIntAdd (cIntAdd a c) (cIntAdd b d) := by
  rw [cInt_add_assoc a b (cIntAdd c d), ← cInt_add_assoc b c d, cInt_add_comm b c,
      cInt_add_assoc c b d, ← cInt_add_assoc a c (cIntAdd b d)]

private theorem cInt_eq_neg_zero (z : CInt) (h : z = cIntNeg z) : z = (0, 0) := by
  cases z with | mk a b =>
  have ha : a = 0 := by
    have h1 : a = -a := congrArg Prod.fst h
    cases a with
    | ofNat n => cases n with | zero => rfl | succ _ => cases h1
    | negSucc _ => cases h1
  have hb : b = 0 := by
    have h2 : b = -b := congrArg Prod.snd h
    cases b with
    | ofNat n => cases n with | zero => rfl | succ _ => cases h2
    | negSucc _ => cases h2
  exact prod_mk_eq ha hb

private theorem cInt_mul_zero_left (a : CInt) : cIntMul (0, 0) a = (0, 0) := by
  cases a with | mk a1 a2 =>
  change (0 * a1 - 0 * a2, 0 * a2 + 0 * a1) = (0, 0)
  rw [my_int_zero_mul, my_int_zero_mul, my_int_sub_zero, my_int_add_zero]

private theorem cInt_mul_zero_right (a : CInt) : cIntMul a (0, 0) = (0, 0) := by
  cases a with | mk a1 a2 =>
  change (a1 * 0 - a2 * 0, a1 * 0 + a2 * 0) = (0, 0)
  rw [my_int_mul_zero, my_int_mul_zero, my_int_sub_zero, my_int_add_zero]

private theorem cInt_mul_one_left (a : CInt) : cIntMul (1, 0) a = a := by
  cases a with | mk a1 a2 =>
  change (1 * a1 - 0 * a2, 1 * a2 + 0 * a1) = (a1, a2)
  rw [my_int_one_mul, my_int_one_mul, my_int_zero_mul, my_int_zero_mul,
      my_int_sub_zero, my_int_add_zero]

private theorem cInt_mul_one_right (a : CInt) : cIntMul a (1, 0) = a := by
  cases a with | mk a1 a2 =>
  change (a1 * 1 - a2 * 0, a1 * 0 + a2 * 1) = (a1, a2)
  rw [my_int_mul_one, my_int_mul_one, my_int_mul_zero, my_int_mul_zero,
      my_int_sub_zero, my_int_zero_add]

private theorem cInt_mul_comm (a b : CInt) : cIntMul a b = cIntMul b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 * b1 - a2 * b2, a1 * b2 + a2 * b1) = (b1 * a1 - b2 * a2, b1 * a2 + b2 * a1)
  rw [my_int_mul_comm a1 b1, my_int_mul_comm a2 b2, my_int_mul_comm a1 b2, my_int_mul_comm a2 b1, my_int_add_comm (b2 * a1) (b1 * a2)]

private theorem cInt_mul_add (a b c : CInt) :
    cIntMul a (cIntAdd b c) = cIntAdd (cIntMul a b) (cIntMul a c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change (a1 * (b1 + c1) - a2 * (b2 + c2), a1 * (b2 + c2) + a2 * (b1 + c1)) =
         ((a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2), (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1))
  refine prod_mk_eq ?_ ?_
  · rw [my_int_mul_add, my_int_mul_add, my_int_add_sub_add]
  · rw [my_int_mul_add, my_int_mul_add,
        my_int_add_assoc, ← my_int_add_assoc (a1 * c2), my_int_add_comm (a1 * c2) (a2 * b1),
        my_int_add_assoc (a2 * b1), ← my_int_add_assoc (a1 * b2)]

private theorem cInt_add_mul (a b c : CInt) :
    cIntMul (cIntAdd a b) c = cIntAdd (cIntMul a c) (cIntMul b c) := by
  rw [cInt_mul_comm (cIntAdd a b) c, cInt_mul_add c a b,
      cInt_mul_comm c a, cInt_mul_comm c b]

private theorem cInt_mul_neg_left (a b : CInt) :
    cIntMul (cIntNeg a) b = cIntNeg (cIntMul a b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change ((-a1) * b1 - (-a2) * b2, (-a1) * b2 + (-a2) * b1) =
         (-(a1 * b1 - a2 * b2), -(a1 * b2 + a2 * b1))
  refine prod_mk_eq ?_ ?_
  · rw [my_int_neg_mul, my_int_neg_mul, my_int_sub_eq_add_neg, my_int_sub_eq_add_neg,
        my_int_neg_add, my_int_neg_neg]
  · rw [my_int_neg_mul, my_int_neg_mul, my_int_neg_add]

private theorem cInt_mul_neg_right (a b : CInt) :
    cIntMul a (cIntNeg b) = cIntNeg (cIntMul a b) := by
  rw [cInt_mul_comm a (cIntNeg b), cInt_mul_neg_left b a, cInt_mul_comm b a]

private theorem cInt_mul_sub (a b c : CInt) :
    cIntMul a (cIntSub b c) = cIntSub (cIntMul a b) (cIntMul a c) := by
  rw [cInt_sub_eq b c, cInt_mul_add a b (cIntNeg c),
      cInt_mul_neg_right a c, ← cInt_sub_eq]

private theorem cInt_sub_mul (a b c : CInt) :
    cIntMul (cIntSub a b) c = cIntSub (cIntMul a c) (cIntMul b c) := by
  rw [cInt_sub_eq a b, cInt_add_mul a (cIntNeg b) c,
      cInt_mul_neg_left b c, ← cInt_sub_eq]

private theorem cInt_conj_mul (a b : CInt) :
    cIntConj (cIntMul a b) = cIntMul (cIntConj a) (cIntConj b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 * b1 - a2 * b2, -(a1 * b2 + a2 * b1)) =
         (a1 * b1 - (-a2) * (-b2), a1 * (-b2) + (-a2) * b1)
  refine prod_mk_eq ?_ ?_
  · rw [my_int_mul_neg, my_int_neg_mul, my_int_neg_neg]
  · rw [my_int_neg_add, my_int_mul_neg, my_int_neg_mul]

private theorem cInt_conj_add (a b : CInt) :
    cIntConj (cIntAdd a b) = cIntAdd (cIntConj a) (cIntConj b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (a1 + b1, -(a2 + b2)) = (a1 + b1, -a2 + -b2)
  exact prod_mk_eq rfl (my_int_neg_add a2 b2)

private theorem cInt_mul_assoc (a b c : CInt) :
    cIntMul (cIntMul a b) c = cIntMul a (cIntMul b c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  change ((a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2,
          (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1) =
         (a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1),
          a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2))
  refine prod_mk_eq ?_ ?_
  · rw [my_int_sub_mul, my_int_add_mul, my_int_mul_sub, my_int_mul_add,
        my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc]
    repeat rw [my_int_sub_eq_add_neg]
    repeat rw [my_int_neg_add]
    rw [my_int_swap4 (a1 * (b1 * c1)) (-(a2 * (b2 * c1))) (-(a1 * (b2 * c2))) (-(a2 * (b1 * c2))),
        my_int_add_comm (-(a2 * (b2 * c1))) (-(a2 * (b1 * c2)))]
  · rw [my_int_sub_mul, my_int_add_mul, my_int_mul_add, my_int_mul_sub,
        my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc]
    repeat rw [my_int_sub_eq_add_neg]
    rw [my_int_swap4 (a1 * (b1 * c2)) (-(a2 * (b2 * c2))) (a1 * (b2 * c1)) (a2 * (b1 * c1)),
        my_int_add_comm (-(a2 * (b2 * c2))) (a2 * (b1 * c1))]

private theorem cIntConj_pow (a : CInt) : ∀ n : Nat,
    cIntConj (cIntPow a n) = cIntPow (cIntConj a) n
  | 0 => rfl
  | n + 1 => by
    change cIntConj (cIntMul (cIntPow a n) a) = cIntMul (cIntPow (cIntConj a) n) (cIntConj a)
    rw [cInt_conj_mul, cIntConj_pow a n]

private theorem cIntPow_mul (a b : CInt) : ∀ n : Nat,
    cIntPow (cIntMul a b) n = cIntMul (cIntPow a n) (cIntPow b n)
  | 0 => rfl
  | n + 1 => by
    change cIntMul (cIntPow (cIntMul a b) n) (cIntMul a b) =
      cIntMul (cIntMul (cIntPow a n) a) (cIntMul (cIntPow b n) b)
    rw [cIntPow_mul a b n, cInt_mul_assoc (cIntPow a n) (cIntPow b n) (cIntMul a b),
        ← cInt_mul_assoc (cIntPow b n) a b, cInt_mul_comm (cIntPow b n) a,
        cInt_mul_assoc a (cIntPow b n) b, ← cInt_mul_assoc (cIntPow a n) a _]

private theorem cIntMul_scalar (s : Int) (x : CInt) :
    cIntMul (s, 0) x = cIntScale s x := by
  cases x with | mk x1 x2 =>
  change (s * x1 - 0 * x2, s * x2 + 0 * x1) = (s * x1, s * x2)
  rw [my_int_zero_mul x2, my_int_zero_mul x1, my_int_sub_zero, my_int_add_zero]

private theorem cIntScale_zero_vec (s : Int) : cIntScale s (0, 0) = (0, 0) := by
  change (s * 0, s * 0) = (0, 0)
  rw [my_int_mul_zero s]

private theorem cIntScale_add (s : Int) (a b : CInt) :
    cIntScale s (cIntAdd a b) = cIntAdd (cIntScale s a) (cIntScale s b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (s * (a1 + b1), s * (a2 + b2)) = (s * a1 + s * b1, s * a2 + s * b2)
  rw [my_int_mul_add, my_int_mul_add]

private theorem cIntScale_sub (s : Int) (a b : CInt) :
    cIntScale s (cIntSub a b) = cIntSub (cIntScale s a) (cIntScale s b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change (s * (a1 - b1), s * (a2 - b2)) = (s * a1 - s * b1, s * a2 - s * b2)
  rw [my_int_mul_sub, my_int_mul_sub]

private theorem cIntScale_scale (s t : Int) (a : CInt) :
    cIntScale s (cIntScale t a) = cIntScale (s * t) a := by
  cases a with | mk a1 a2 =>
  change (s * (t * a1), s * (t * a2)) = ((s * t) * a1, (s * t) * a2)
  rw [my_int_mul_assoc, my_int_mul_assoc]

private theorem cIntScale_conj (s : Int) (a : CInt) :
    cIntConj (cIntScale s a) = cIntScale s (cIntConj a) := by
  cases a with | mk a1 a2 =>
  change (s * a1, -(s * a2)) = (s * a1, s * (-a2))
  rw [my_int_mul_neg]

private theorem cIntScale_mul_left (s : Int) (a b : CInt) :
    cIntMul (cIntScale s a) b = cIntScale s (cIntMul a b) := by
  rw [← cIntMul_scalar s a, cInt_mul_assoc, cIntMul_scalar]

private theorem cIntScale_mul_right (s : Int) (a b : CInt) :
    cIntMul a (cIntScale s b) = cIntScale s (cIntMul a b) := by
  rw [← cIntMul_scalar s b, ← cInt_mul_assoc, cInt_mul_comm a (s, 0),
      cInt_mul_assoc, cIntMul_scalar]

private theorem cInt_add_add_sub (a b : CInt) :
    cIntAdd (cIntAdd a b) (cIntSub a b) = cIntScale 2 a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  change ((a1 + b1) + (a1 + -b1), (a2 + b2) + (a2 + -b2)) = ((1 + 1) * a1, (1 + 1) * a2)
  exact prod_mk_eq
    (by rw [my_int_swap4 a1 b1 a1 (-b1), my_int_add_neg_self b1, my_int_add_zero,
            my_int_add_mul, my_int_one_mul])
    (by rw [my_int_swap4 a2 b2 a2 (-b2), my_int_add_neg_self b2, my_int_add_zero,
            my_int_add_mul, my_int_one_mul])

def sumN : Nat → (Nat → CInt) → CInt
  | 0, _ => (0, 0)
  | n + 1, f => cIntAdd (sumN n f) (f n)

private theorem sumN_zero (n : Nat) : sumN n (fun _ => (0, 0)) = (0, 0) := by
  induction n with
  | zero => rfl
  | succ k ih => change cIntAdd (sumN k _) (0, 0) = (0, 0); rw [ih, cInt_add_zero]

private theorem sumN_congr (n : Nat) (f g : Nat → CInt) (h : ∀ k, f k = g k) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih => change cIntAdd (sumN k f) (f k) = cIntAdd (sumN k g) (g k); rw [ih, h k]

private theorem sumN_congr_lt : ∀ (n : Nat) (f g : Nat → CInt),
    (∀ k, k < n → f k = g k) → sumN n f = sumN n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    change cIntAdd (sumN k f) (f k) = cIntAdd (sumN k g) (g k)
    rw [sumN_congr_lt k f g (fun m hm => h m (Nat.le.step hm)), h k Nat.le.refl]

private theorem sumN_add (n : Nat) (f g : Nat → CInt) :
    sumN n (fun k => cIntAdd (f k) (g k)) = cIntAdd (sumN n f) (sumN n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntAdd (sumN k _) (cIntAdd (f k) (g k)) =
      cIntAdd (cIntAdd (sumN k f) (f k)) (cIntAdd (sumN k g) (g k))
    rw [ih, cInt_swap4]

private theorem sumN_neg (n : Nat) (f : Nat → CInt) :
    sumN n (fun k => cIntNeg (f k)) = cIntNeg (sumN n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntNeg (f m))) (cIntNeg (f k)) =
      cIntNeg (cIntAdd (sumN k f) (f k))
    rw [ih, ← cInt_neg_add]

private theorem sumN_sub (n : Nat) (f g : Nat → CInt) :
    sumN n (fun k => cIntSub (f k) (g k)) = cIntSub (sumN n f) (sumN n g) := by
  rw [sumN_congr n _ _ (fun k => cInt_sub_eq (f k) (g k)),
      sumN_add, sumN_neg, ← cInt_sub_eq]

private theorem sumN_mul_left (n : Nat) (c : CInt) (f : Nat → CInt) :
    sumN n (fun k => cIntMul c (f k)) = cIntMul c (sumN n f) := by
  induction n with
  | zero => exact (cInt_mul_zero_right c).symm
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntMul c (f m))) (cIntMul c (f k)) =
      cIntMul c (cIntAdd (sumN k f) (f k))
    rw [ih, ← cInt_mul_add]

private theorem sumN_mul_right (n : Nat) (f : Nat → CInt) (c : CInt) :
    sumN n (fun k => cIntMul (f k) c) = cIntMul (sumN n f) c := by
  induction n with
  | zero => exact (cInt_mul_zero_left c).symm
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntMul (f m) c)) (cIntMul (f k) c) =
      cIntMul (cIntAdd (sumN k f) (f k)) c
    rw [ih, ← cInt_add_mul]

private theorem sumN_scale (n : Nat) (s : Int) (f : Nat → CInt) :
    sumN n (fun k => cIntScale s (f k)) = cIntScale s (sumN n f) := by
  induction n with
  | zero => exact (cIntScale_zero_vec s).symm
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntScale s (f m))) (cIntScale s (f k)) =
      cIntScale s (cIntAdd (sumN k f) (f k))
    rw [ih, ← cIntScale_add]

private theorem sumN_conj (n : Nat) (f : Nat → CInt) :
    cIntConj (sumN n f) = sumN n (fun k => cIntConj (f k)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntConj (cIntAdd (sumN k f) (f k)) = cIntAdd (sumN k (fun m => cIntConj (f m))) (cIntConj (f k))
    rw [cInt_conj_add, ih]

private theorem sumN_swap (n m : Nat) (F : Nat → Nat → CInt) :
    sumN n (fun i => sumN m (fun j => F i j)) =
      sumN m (fun j => sumN n (fun i => F i j)) := by
  induction n with
  | zero => exact (sumN_zero m).symm
  | succ k ih =>
    change cIntAdd (sumN k (fun i => sumN m (fun j => F i j))) (sumN m (fun j => F k j)) =
      sumN m (fun j => cIntAdd (sumN k (fun i => F i j)) (F k j))
    rw [ih, ← sumN_add]

private theorem sumN_single_nz : ∀ (n b : Nat) (hb : b < n) (g : Nat → CInt),
    (∀ a, a < n → a ≠ b → g a = (0, 0)) → sumN n g = g b
  | 0, _, hb, _, _ => False.elim (my_not_succ_le_zero hb)
  | k + 1, b, hb, g, hz => by
    cases my_lt_succ_cases hb with
    | inl hlt =>
      change cIntAdd (sumN k g) (g k) = g b
      have hk_ne : k ≠ b := fun heq => my_ne_of_lt hlt heq.symm
      rw [sumN_single_nz k b hlt g (fun a ha hne => hz a (Nat.le.step ha) hne),
          hz k Nat.le.refl hk_ne, cInt_add_zero]
    | inr heq =>
      have hzeros : sumN k g = (0, 0) := by
        rw [sumN_congr_lt k g (fun _ => (0, 0))
              (fun a ha => hz a (Nat.le.step ha) (fun h => my_ne_of_lt ha (Eq.trans h heq)))]
        exact sumN_zero k
      rw [heq]
      change cIntAdd (sumN k g) (g k) = g k
      rw [hzeros, cInt_zero_add]

private theorem sumN_delta_right (n : Nat) (f : Nat → CInt) (j : Nat) (hj : j < n) :
    sumN n (fun m => cIntMul (f m) (bcond (Nat.beq m j) (1, 0) (0, 0))) = f j := by
  have hnz : ∀ m, m < n → m ≠ j →
      cIntMul (f m) (bcond (Nat.beq m j) (1, 0) (0, 0)) = (0, 0) := by
    intro m _ hne
    cases hb : Nat.beq m j
    · exact cInt_mul_zero_right (f m)
    · exact False.elim (hne (my_beq_sound m j hb))
  rw [sumN_single_nz n j hj _ hnz, my_beq_refl j]
  exact cInt_mul_one_right (f j)

private theorem sumN_delta_left (n : Nat) (i : Nat) (hi : i < n) (f : Nat → CInt) :
    sumN n (fun m => cIntMul (bcond (Nat.beq i m) (1, 0) (0, 0)) (f m)) = f i := by
  have hnz : ∀ m, m < n → m ≠ i →
      cIntMul (bcond (Nat.beq i m) (1, 0) (0, 0)) (f m) = (0, 0) := by
    intro m _ hne
    cases hb : Nat.beq i m
    · exact cInt_mul_zero_left (f m)
    · exact False.elim (hne (my_beq_sound i m hb).symm)
  rw [sumN_single_nz n i hi _ hnz, my_beq_refl i]
  exact cInt_mul_one_left (f i)

private theorem nat_sub_self : ∀ m : Nat, m - m = 0 := Nat.sub_self

private theorem sumN_succ_shift (n : Nat) (f : Nat → CInt) :
    sumN (n + 1) f = cIntAdd (f 0) (sumN n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    change cIntAdd (0, 0) (f 0) = cIntAdd (f 0) (0, 0)
    rw [cInt_zero_add, cInt_add_zero]
  | succ k ih =>
    change cIntAdd (sumN (k + 1) f) (f (k + 1)) =
      cIntAdd (f 0) (cIntAdd (sumN k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, cInt_add_assoc]

private theorem my_nat_succ_sub : ∀ (m n : Nat), n ≤ m → m + 1 - n = m - n + 1 := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases h
    rfl
  | succ k ih =>
    intro n h
    cases n with
    | zero => rfl
    | succ j =>
      rw [nat_succ_sub_succ (k + 1) j, nat_succ_sub_succ k j]
      exact ih j (Nat.le_of_succ_le_succ h)

private theorem my_nat_add_sub_of_le : ∀ {m n : Nat}, n ≤ m → n + (m - n) = m
  | _, _, Nat.le.refl => by rw [Nat.sub_self]; rfl
  | m + 1, n, Nat.le.step h => by
      have ih : n + (m - n) = m := my_nat_add_sub_of_le h
      rw [my_nat_succ_sub m n h]
      show Nat.succ (n + (m - n)) = Nat.succ m
      rw [ih]

private theorem my_nat_add_sub_cancel_left : ∀ (n m : Nat), n + m - n = m := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [nat_zero_add]
    rfl
  | succ j ih =>
    intro m
    rw [nat_succ_add j m]
    show Nat.pred (Nat.succ (j + m) - j) = m
    rw [my_nat_succ_sub (j + m) j (Nat.le_add_right j m), ih m]
    rfl

private theorem my_nat_sub_sub_self : ∀ {m n : Nat}, n ≤ m → m - (m - n) = n
  | _, _, Nat.le.refl => by rw [Nat.sub_self]; rfl
  | m + 1, n, Nat.le.step h => by
      have ih : m - (m - n) = n := my_nat_sub_sub_self h
      rw [my_nat_succ_sub m n h]
      show Nat.pred ((m + 1) - (m - n)) = n
      rw [my_nat_succ_sub m (m - n) (Nat.sub_le m n)]
      show m - (m - n) = n
      exact ih

private theorem sg_nat_rev_step {m i : Nat} (hi : i < m) : (m + 1) - 1 - i = (m - 1 - i) + 1 := by
  cases m with
  | zero => exact False.elim (my_not_succ_le_zero hi)
  | succ k =>
    change (k + 1) - i = (k - i) + 1
    exact my_nat_succ_sub k i (Nat.le_of_succ_le_succ hi)

private theorem sumN_rev : ∀ (n : Nat) (f : Nat → CInt),
    sumN n (fun i => f (n - 1 - i)) = sumN n f
  | 0, _ => rfl
  | m + 1, f => by
    change cIntAdd (sumN m (fun i => f ((m + 1) - 1 - i))) (f ((m + 1) - 1 - m)) = sumN (m + 1) f
    have hlast : f ((m + 1) - 1 - m) = f 0 := by
      have h0 : (m + 1) - 1 - m = 0 := nat_sub_self m
      rw [h0]
    have hshift : sumN m (fun i => f ((m + 1) - 1 - i)) = sumN m (fun i => f ((m - 1 - i) + 1)) := by
      apply sumN_congr_lt
      intro i hi
      rw [sg_nat_rev_step hi]
    rw [hlast, hshift, sumN_rev m (fun j => f (j + 1)), cInt_add_comm, ← sumN_succ_shift]

def matId7 : Mat7 := fun i j => bcond (Nat.beq i j) (1, 0) (0, 0)

def matAdd7 (A B : Mat7) : Mat7 := fun i j => cIntAdd (A i j) (B i j)

def matSub7 (A B : Mat7) : Mat7 := fun i j => cIntSub (A i j) (B i j)

def matMulN (n : Nat) (A B : Nat → Nat → CInt) : Nat → Nat → CInt :=
  fun i j => sumN n (fun k => cIntMul (A i k) (B k j))

def matMul7 (A B : Mat7) : Mat7 := matMulN 7 A B

def matDagN (A : Nat → Nat → CInt) : Nat → Nat → CInt :=
  fun i j => cIntConj (A j i)

def matDag7 (A : Mat7) : Mat7 := matDagN A

def matPow7 (A : Mat7) : Nat → Mat7
  | 0 => matId7
  | k + 1 => matMul7 (matPow7 A k) A

def matTrace7 (A : Mat7) : CInt := sumN 7 (fun i => A i i)

private theorem matMulN_scale_left (n : Nat) (s : Int) (A B : Nat → Nat → CInt) (i j : Nat) :
    matMulN n (fun r c => cIntScale s (A r c)) B i j = cIntScale s (matMulN n A B i j) := by
  unfold matMulN
  rw [sumN_congr n _ _ (fun k => cIntScale_mul_left s (A i k) (B k j)), sumN_scale]

private theorem matMulN_scale_right (n : Nat) (s : Int) (A B : Nat → Nat → CInt) (i j : Nat) :
    matMulN n A (fun r c => cIntScale s (B r c)) i j = cIntScale s (matMulN n A B i j) := by
  unfold matMulN
  rw [sumN_congr n _ _ (fun k => cIntScale_mul_right s (A i k) (B k j)), sumN_scale]

private theorem matMulN_sub_left (n : Nat) (A B C : Nat → Nat → CInt) (i j : Nat) :
    matMulN n (fun r c => cIntSub (A r c) (B r c)) C i j =
    cIntSub (matMulN n A C i j) (matMulN n B C i j) := by
  unfold matMulN
  rw [sumN_congr n _ _ (fun k => cInt_sub_mul (A i k) (B i k) (C k j)), sumN_sub]

private theorem matMul7_congr_left (A A' B : Mat7)
    (h : ∀ i j, i < 7 → j < 7 → A i j = A' i j) (i j : Nat) (hi : i < 7) :
    matMul7 A B i j = matMul7 A' B i j := by
  unfold matMul7 matMulN
  apply sumN_congr_lt
  intro k hk
  rw [h i k hi hk]

private theorem matMul7_congr_right (A B B' : Mat7)
    (h : ∀ i j, i < 7 → j < 7 → B i j = B' i j) (i j : Nat) (hj : j < 7) :
    matMul7 A B i j = matMul7 A B' i j := by
  unfold matMul7 matMulN
  apply sumN_congr_lt
  intro k hk
  rw [h k j hk hj]

private theorem matMul7_assoc (A B C : Mat7) (i j : Nat) :
    matMul7 (matMul7 A B) C i j = matMul7 A (matMul7 B C) i j := by
  unfold matMul7 matMulN
  rw [sumN_congr 7 _ _ (fun k => (sumN_mul_right 7 (fun r => cIntMul (A i r) (B r k)) (C k j)).symm),
      sumN_swap 7 7]
  apply sumN_congr
  intro r
  rw [sumN_congr 7 _ _ (fun k => cInt_mul_assoc (A i r) (B r k) (C k j)), sumN_mul_left]

private theorem matMul7_id_left (A : Mat7) (i j : Nat) (hi : i < 7) :
    matMul7 matId7 A i j = A i j := by
  unfold matMul7 matMulN matId7
  exact sumN_delta_left 7 i hi (fun k => A k j)

private theorem matMul7_id_right (A : Mat7) (i j : Nat) (hj : j < 7) :
    matMul7 A matId7 i j = A i j := by
  unfold matMul7 matMulN matId7
  exact sumN_delta_right 7 (fun k => A i k) j hj

private theorem matMul7_mul_left (c : CInt) (A B : Mat7) (i j : Nat) :
    matMul7 (fun r s => cIntMul c (A r s)) B i j = cIntMul c (matMul7 A B i j) := by
  unfold matMul7 matMulN
  rw [sumN_congr 7 _ _ (fun k => cInt_mul_assoc c (A i k) (B k j)), sumN_mul_left]

private theorem matMul7_mul_right (c : CInt) (A B : Mat7) (i j : Nat) :
    matMul7 A (fun r s => cIntMul c (B r s)) i j = cIntMul c (matMul7 A B i j) := by
  unfold matMul7 matMulN
  have hterm : ∀ k, cIntMul (A i k) (cIntMul c (B k j)) = cIntMul c (cIntMul (A i k) (B k j)) := by
    intro k
    rw [← cInt_mul_assoc (A i k) c (B k j), cInt_mul_comm (A i k) c, cInt_mul_assoc]
  rw [sumN_congr 7 _ _ hterm, sumN_mul_left]

private theorem matMul7_scale_left (s : Int) (A B : Mat7) (i j : Nat) :
    matMul7 (fun r c => cIntScale s (A r c)) B i j = cIntScale s (matMul7 A B i j) :=
  matMulN_scale_left 7 s A B i j

private theorem matMul7_scale_right (s : Int) (A B : Mat7) (i j : Nat) :
    matMul7 A (fun r c => cIntScale s (B r c)) i j = cIntScale s (matMul7 A B i j) :=
  matMulN_scale_right 7 s A B i j

private theorem matMul7_sub_left (A B C : Mat7) (i j : Nat) :
    matMul7 (fun r s => cIntSub (A r s) (B r s)) C i j =
    cIntSub (matMul7 A C i j) (matMul7 B C i j) :=
  matMulN_sub_left 7 A B C i j

private theorem matMul7_sub_right (A B C : Mat7) (i j : Nat) :
    matMul7 A (fun r s => cIntSub (B r s) (C r s)) i j =
    cIntSub (matMul7 A B i j) (matMul7 A C i j) := by
  unfold matMul7 matMulN
  rw [sumN_congr 7 _ _ (fun k => cInt_mul_sub (A i k) (B k j) (C k j)), sumN_sub]

private theorem matMul7_sum_left (n : Nat) (F : Nat → Mat7) (B : Mat7) (i j : Nat) :
    matMul7 (fun r c => sumN n (fun k => F k r c)) B i j =
    sumN n (fun k => matMul7 (F k) B i j) := by
  unfold matMul7 matMulN
  rw [sumN_congr 7 _ _ (fun m => (sumN_mul_right n (fun k => F k i m) (B m j)).symm)]
  exact sumN_swap 7 n (fun m k => cIntMul (F k i m) (B m j))

private theorem matMul7_sum_right (n : Nat) (A : Mat7) (F : Nat → Mat7) (i j : Nat) :
    matMul7 A (fun r c => sumN n (fun k => F k r c)) i j =
    sumN n (fun k => matMul7 A (F k) i j) := by
  unfold matMul7 matMulN
  rw [sumN_congr 7 _ _ (fun m => (sumN_mul_left n (A i m) (fun k => F k m j)).symm)]
  exact sumN_swap 7 n (fun m k => cIntMul (A i m) (F k m j))

private theorem matMul7_pow_comm (A : Mat7) : ∀ (k i j : Nat), i < 7 → j < 7 →
    matMul7 A (matPow7 A k) i j = matPow7 A (k + 1) i j
  | 0, i, j, hi, hj => by
    change matMul7 A matId7 i j = matMul7 matId7 A i j
    rw [matMul7_id_right A i j hj, matMul7_id_left A i j hi]
  | k + 1, i, j, hi, hj => by
    change matMul7 A (matMul7 (matPow7 A k) A) i j = matMul7 (matPow7 A (k + 1)) A i j
    rw [← matMul7_assoc A (matPow7 A k) A i j]
    exact matMul7_congr_left (matMul7 A (matPow7 A k)) (matPow7 A (k + 1)) A
      (fun r c hr hc => matMul7_pow_comm A k r c hr hc) i j hi

private theorem matTrace7_congr (A B : Mat7) (h : ∀ i, i < 7 → A i i = B i i) :
    matTrace7 A = matTrace7 B :=
  sumN_congr_lt 7 (fun i => A i i) (fun i => B i i) h

private theorem matTrace7_sum (n : Nat) (F : Nat → Mat7) :
    matTrace7 (fun r c => sumN n (fun k => F k r c)) = sumN n (fun k => matTrace7 (F k)) := by
  unfold matTrace7
  exact sumN_swap 7 n (fun i k => F k i i)

private theorem matTrace7_sub (A B : Mat7) :
    matTrace7 (matSub7 A B) = cIntSub (matTrace7 A) (matTrace7 B) := by
  unfold matTrace7 matSub7
  exact sumN_sub 7 (fun i => A i i) (fun i => B i i)

private theorem matTrace7_scale (s : Int) (A : Mat7) :
    matTrace7 (fun r c => cIntScale s (A r c)) = cIntScale s (matTrace7 A) := by
  unfold matTrace7
  exact sumN_scale 7 s (fun i => A i i)

private theorem matTrace7_mul_const (c : CInt) (A : Mat7) :
    matTrace7 (fun r s => cIntMul c (A r s)) = cIntMul c (matTrace7 A) := by
  unfold matTrace7
  exact sumN_mul_left 7 c (fun i => A i i)

/-! ## 2. §8.1 Arbitrary-Dimension Complex Krein Realization and Spectral Weld -/

def euclidInnerN (n : Nat) (u v : Nat → CInt) : CInt :=
  sumN n (fun i => cIntMul (cIntConj (u i)) (v i))

def matVecMulN (n : Nat) (A : Nat → Nat → CInt) (v : Nat → CInt) : Nat → CInt :=
  fun i => sumN n (fun j => cIntMul (A i j) (v j))

def etaN (n : Nat) : Nat → Nat → CInt :=
  fun i j => bcond (Nat.beq (i + j + 1) n) (1, 0) (0, 0)

def kreinInnerN (n : Nat) (u v : Nat → CInt) : CInt :=
  euclidInnerN n u (matVecMulN n (etaN n) v)

def hilbertJ (n : Nat) (u v : Nat → CInt) : CInt :=
  kreinInnerN n u (matVecMulN n (etaN n) v)

def kreinAdjN (n : Nat) (A : Nat → Nat → CInt) : Nat → Nat → CInt :=
  matMulN n (etaN n) (matMulN n (matDagN A) (etaN n))

private theorem sg_nat_rev_lt {n i : Nat} (hi : i < n) : n - 1 - i < n := by
  cases n with
  | zero => exact False.elim (my_not_succ_le_zero hi)
  | succ m =>
    change m - i < m + 1
    exact Nat.succ_le_succ (Nat.sub_le m i)

private theorem sg_nat_rev_add {n i : Nat} (hi : i < n) : i + (n - 1 - i) + 1 = n := by
  cases n with
  | zero => exact False.elim (my_not_succ_le_zero hi)
  | succ m =>
    change i + (m - i) + 1 = m + 1
    have h : i + (m - i) = m := my_nat_add_sub_of_le (Nat.le_of_succ_le_succ hi)
    rw [h]

private theorem sg_nat_rev_unique {n i j : Nat} (hi : i < n) (heq : i + j + 1 = n) :
    j = n - 1 - i := by
  cases n with
  | zero => exact False.elim (my_not_succ_le_zero hi)
  | succ m =>
    have hij : i + j = m := Nat.noConfusion heq id
    change j = m - i
    have hsub : (i + j) - i = m - i := congrArg (fun x => x - i) hij
    rw [my_nat_add_sub_cancel_left i j] at hsub
    exact hsub

private theorem sg_nat_rev_unique_left {n i j : Nat} (hj : j < n) (heq : i + j + 1 = n) :
    i = n - 1 - j := by
  have heq' : j + i + 1 = n := by rw [Nat.add_comm j i]; exact heq
  exact sg_nat_rev_unique hj heq'

private theorem sg_nat_rev_rev {n i : Nat} (hi : i < n) : n - 1 - (n - 1 - i) = i := by
  cases n with
  | zero => exact False.elim (my_not_succ_le_zero hi)
  | succ m =>
    change m - (m - i) = i
    exact my_nat_sub_sub_self (Nat.le_of_succ_le_succ hi)

private theorem etaN_vec_eq (n : Nat) {i : Nat} (hi : i < n) (v : Nat → CInt) :
    matVecMulN n (etaN n) v i = v (n - 1 - i) := by
  unfold matVecMulN etaN
  have hk : n - 1 - i < n := sg_nat_rev_lt hi
  have hnz : ∀ j, j < n → j ≠ n - 1 - i →
      cIntMul (bcond (Nat.beq (i + j + 1) n) (1, 0) (0, 0)) (v j) = (0, 0) := by
    intro j _ hne
    cases hb : Nat.beq (i + j + 1) n
    · exact cInt_mul_zero_left (v j)
    · exact False.elim (hne (sg_nat_rev_unique hi (my_beq_sound (i + j + 1) n hb)))
  rw [sumN_single_nz n (n - 1 - i) hk _ hnz, sg_nat_rev_add hi, my_beq_refl n]
  exact cInt_mul_one_left (v (n - 1 - i))

private theorem etaN_vec_involutive (n : Nat) {i : Nat} (hi : i < n) (v : Nat → CInt) :
    matVecMulN n (etaN n) (matVecMulN n (etaN n) v) i = v i := by
  rw [etaN_vec_eq n hi _, etaN_vec_eq n (sg_nat_rev_lt hi) _, sg_nat_rev_rev hi]

theorem hilbertJ_eq_euclidean (n : Nat) (u v : Nat → CInt) :
    hilbertJ n u v = euclidInnerN n u v := by
  unfold hilbertJ kreinInnerN euclidInnerN
  apply sumN_congr_lt
  intro i hi
  rw [etaN_vec_involutive n hi v]

private def intSqNat : Int → Nat
  | .ofNat m => m * m
  | .negSucc m => (m + 1) * (m + 1)

private theorem intSq_eq_ofNat (a : Int) : a * a = Int.ofNat (intSqNat a) := by
  cases a <;> rfl

private def cIntNormSqNat (x : CInt) : Nat := intSqNat x.1 + intSqNat x.2

private theorem cInt_conj_mul_self (x : CInt) :
    cIntMul (cIntConj x) x = (Int.ofNat (cIntNormSqNat x), 0) := by
  cases x with | mk a b =>
  change (a * a - (-b) * b, a * b + (-b) * a) = (Int.ofNat (intSqNat a + intSqNat b), 0)
  refine prod_mk_eq ?_ ?_
  · rw [my_int_neg_mul, my_int_sub_eq_add_neg, my_int_neg_neg,
        intSq_eq_ofNat a, intSq_eq_ofNat b]; rfl
  · rw [my_int_neg_mul, my_int_mul_comm b a, my_int_add_neg_self]

private theorem intSqNat_pos_of_ne_zero {a : Int} (ha : a ≠ 0) :
    ∃ n : Nat, intSqNat a = n + 1 := by
  rcases my_int_sq_pos_of_ne_zero ha with ⟨n, hn⟩
  have heq : Int.ofNat (intSqNat a) = Int.ofNat (n + 1) := by
    rw [← intSq_eq_ofNat a, hn]
  exact ⟨n, @Eq.ndrec Int (Int.ofNat (intSqNat a))
    (fun z => match z with | .ofNat m => intSqNat a = m | .negSucc _ => True)
    rfl (Int.ofNat (n + 1)) heq⟩

private theorem cIntNormSqNat_pos {x : CInt} (hx : x ≠ (0, 0)) :
    ∃ m : Nat, cIntNormSqNat x = m + 1 := by
  cases x with | mk a b =>
  cases a with
  | ofNat ma =>
    cases ma with
    | zero =>
      have hb0 : b ≠ 0 := fun heq => hx (prod_mk_eq rfl heq)
      rcases intSqNat_pos_of_ne_zero hb0 with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      change 0 * 0 + intSqNat b = n + 1
      rw [Nat.zero_add, hn]
    | succ k =>
      have ha0 : Int.ofNat (k + 1) ≠ 0 := fun heq => by cases heq
      rcases intSqNat_pos_of_ne_zero ha0 with ⟨n, hn⟩
      refine ⟨n + intSqNat b, ?_⟩
      change intSqNat (Int.ofNat (k + 1)) + intSqNat b = (n + intSqNat b) + 1
      rw [hn, Nat.succ_add]
  | negSucc k =>
    have ha0 : Int.negSucc k ≠ 0 := fun heq => by cases heq
    rcases intSqNat_pos_of_ne_zero ha0 with ⟨n, hn⟩
    refine ⟨n + intSqNat b, ?_⟩
    change intSqNat (Int.negSucc k) + intSqNat b = (n + intSqNat b) + 1
    rw [hn, Nat.succ_add]

private def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private theorem sumN_ofNat_eq (n : Nat) (f : Nat → Nat) :
    sumN n (fun i => (Int.ofNat (f i), 0)) = (Int.ofNat (sumNat n f), 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntAdd (sumN k (fun i => (Int.ofNat (f i), 0))) (Int.ofNat (f k), 0) =
      (Int.ofNat (sumNat k f + f k), 0)
    rw [ih]; rfl

private theorem sumNat_pos_at : ∀ (n k : Nat), k < n →
    ∀ (f : Nat → Nat) (m0 : Nat), f k = m0 + 1 → ∃ m : Nat, sumNat n f = m + 1
  | 0, _, hk, _, _, _ => False.elim (my_not_succ_le_zero hk)
  | n + 1, k, hk, f, m0, hf => by
    cases my_lt_succ_cases hk with
    | inl hlt =>
      rcases sumNat_pos_at n k hlt f m0 hf with ⟨m', hm'⟩
      refine ⟨m' + f n, ?_⟩
      change sumNat n f + f n = (m' + f n) + 1
      rw [hm', Nat.succ_add]
    | inr heq =>
      refine ⟨sumNat n f + m0, ?_⟩
      change sumNat n f + f n = (sumNat n f + m0) + 1
      rw [← heq, hf]; rfl

theorem hilbertJ_pos_at (n k : Nat) (hk : k < n) (u : Nat → CInt) (hu : u k ≠ (0, 0)) :
    ∃ m : Nat, hilbertJ n u u = (Int.ofNat (m + 1), 0) := by
  rw [hilbertJ_eq_euclidean n u u]
  unfold euclidInnerN
  rw [sumN_congr n _ _ (fun i => cInt_conj_mul_self (u i)), sumN_ofNat_eq]
  rcases cIntNormSqNat_pos hu with ⟨m0, hm0⟩
  rcases sumNat_pos_at n k hk (fun i => cIntNormSqNat (u i)) m0 hm0 with ⟨m, hm⟩
  exact ⟨m, by rw [hm]⟩

theorem etaN_mul (n : Nat) (A : Nat → Nat → CInt) (i j : Nat) (hi : i < n) (hj : j < n) :
    matMulN n (etaN n) A i j = A (n - 1 - i) j ∧
    matMulN n A (etaN n) i j = A i (n - 1 - j) := by
  refine ⟨?_, ?_⟩
  · exact etaN_vec_eq n hi (fun k => A k j)
  · unfold matMulN etaN
    have hk : n - 1 - j < n := sg_nat_rev_lt hj
    have hnz : ∀ k, k < n → k ≠ n - 1 - j →
        cIntMul (A i k) (bcond (Nat.beq (k + j + 1) n) (1, 0) (0, 0)) = (0, 0) := by
      intro k _ hne
      cases hb : Nat.beq (k + j + 1) n
      · exact cInt_mul_zero_right (A i k)
      · exact False.elim (hne (sg_nat_rev_unique_left hj (my_beq_sound (k + j + 1) n hb)))
    have hadd : (n - 1 - j) + j + 1 = n := by
      rw [Nat.add_comm (n - 1 - j) j]
      exact sg_nat_rev_add hj
    rw [sumN_single_nz n (n - 1 - j) hk _ hnz, hadd, my_beq_refl n]
    exact cInt_mul_one_right (A i (n - 1 - j))

theorem etaN_involutive (n i j : Nat) (hi : i < n) (hj : j < n) :
    matMulN n (etaN n) (etaN n) i j = bcond (Nat.beq i j) (1, 0) (0, 0) := by
  rw [(etaN_mul n (etaN n) i j hi hj).1]
  unfold etaN
  have hbeq : Nat.beq ((n - 1 - i) + j + 1) n = Nat.beq i j := by
    cases hb : Nat.beq i j
    · cases hb2 : Nat.beq ((n - 1 - i) + j + 1) n
      · rfl
      · have h1 := sg_nat_rev_unique (sg_nat_rev_lt hi) (my_beq_sound ((n - 1 - i) + j + 1) n hb2)
        rw [sg_nat_rev_rev hi] at h1
        have hfalse : false = true :=
          Eq.trans hb.symm (Eq.trans (congrArg (fun x => Nat.beq x j) h1.symm) (my_beq_refl j))
        exact False.elim (false_ne_true_elim hfalse)
    · rw [my_beq_sound i j hb]
      have hadd : (n - 1 - j) + j + 1 = n := by
        rw [Nat.add_comm (n - 1 - j) j]
        exact sg_nat_rev_add hj
      rw [hadd, my_beq_refl n]
  rw [hbeq]

private theorem matVecMulN_assoc (n : Nat) (A B : Nat → Nat → CInt) (v : Nat → CInt) (i : Nat) :
    matVecMulN n (matMulN n A B) v i = matVecMulN n A (matVecMulN n B v) i := by
  unfold matVecMulN matMulN
  rw [sumN_congr n _ _ (fun k => (sumN_mul_right n (fun m => cIntMul (A i m) (B m k)) (v k)).symm),
      sumN_swap n n]
  apply sumN_congr
  intro m
  rw [sumN_congr n _ _ (fun k => cInt_mul_assoc (A i m) (B m k) (v k)), sumN_mul_left]

private theorem euclidInnerN_adjoint (n : Nat) (A : Nat → Nat → CInt) (u v : Nat → CInt) :
    euclidInnerN n (matVecMulN n A u) v = euclidInnerN n u (matVecMulN n (matDagN A) v) := by
  unfold euclidInnerN matVecMulN matDagN
  rw [sumN_congr n _ _ (fun i => by
        rw [sumN_conj, sumN_congr n _ _ (fun j => cInt_conj_mul (A i j) (u j)),
            ← sumN_mul_right]),
      sumN_swap n n]
  apply sumN_congr
  intro j
  have hterm : ∀ i, cIntMul (cIntMul (cIntConj (A i j)) (cIntConj (u j))) (v i) =
      cIntMul (cIntConj (u j)) (cIntMul (cIntConj (A i j)) (v i)) := by
    intro i
    rw [cInt_mul_comm (cIntConj (A i j)) (cIntConj (u j)), cInt_mul_assoc]
  rw [sumN_congr n _ _ hterm, sumN_mul_left]

theorem krein_adjoint_rel (n : Nat) (A : Nat → Nat → CInt) (u v : Nat → CInt) :
    kreinInnerN n (matVecMulN n A u) v = kreinInnerN n u (matVecMulN n (kreinAdjN n A) v) := by
  unfold kreinInnerN kreinAdjN
  rw [euclidInnerN_adjoint n A u (matVecMulN n (etaN n) v)]
  unfold euclidInnerN
  apply sumN_congr_lt
  intro i hi
  apply congrArg (cIntMul (cIntConj (u i)))
  rw [etaN_vec_eq n hi _,
      matVecMulN_assoc n (etaN n) (matMulN n (matDagN A) (etaN n)) v (n - 1 - i),
      etaN_vec_eq n (sg_nat_rev_lt hi) _, sg_nat_rev_rev hi,
      matVecMulN_assoc n (matDagN A) (etaN n) v i]

theorem parity_split_N (n : Nat) (v : Nat → CInt) :
    let vPlus : Nat → CInt := fun i => cIntAdd (v i) (matVecMulN n (etaN n) v i)
    let vMinus : Nat → CInt := fun i => cIntSub (v i) (matVecMulN n (etaN n) v i)
    (∀ i, i < n → cIntAdd (vPlus i) (vMinus i) = cIntScale 2 (v i)) ∧
    (∀ i, i < n → matVecMulN n (etaN n) vPlus i = vPlus i) ∧
    (∀ i, i < n → matVecMulN n (etaN n) vMinus i = cIntNeg (vMinus i)) ∧
    (euclidInnerN n vPlus vMinus = (0, 0) ∧ kreinInnerN n vPlus vMinus = (0, 0)) := by
  intro vPlus vMinus
  have hvPlus : ∀ i, i < n → matVecMulN n (etaN n) vPlus i = vPlus i := by
    intro i hi
    change matVecMulN n (etaN n) (fun k => cIntAdd (v k) (matVecMulN n (etaN n) v k)) i = _
    rw [etaN_vec_eq n hi _, etaN_vec_eq n (sg_nat_rev_lt hi) v, sg_nat_rev_rev hi,
        cInt_add_comm]
    change cIntAdd (v i) (v (n - 1 - i)) = cIntAdd (v i) (matVecMulN n (etaN n) v i)
    rw [etaN_vec_eq n hi v]
  have hvMinus : ∀ i, i < n → matVecMulN n (etaN n) vMinus i = cIntNeg (vMinus i) := by
    intro i hi
    change matVecMulN n (etaN n) (fun k => cIntSub (v k) (matVecMulN n (etaN n) v k)) i = _
    rw [etaN_vec_eq n hi _, etaN_vec_eq n (sg_nat_rev_lt hi) v, sg_nat_rev_rev hi]
    change cIntSub (v (n - 1 - i)) (v i) = cIntNeg (cIntSub (v i) (matVecMulN n (etaN n) v i))
    rw [etaN_vec_eq n hi v]
    exact (cInt_neg_sub (v i) (v (n - 1 - i))).symm
  have heuclid_neg : euclidInnerN n vPlus vMinus = cIntNeg (euclidInnerN n vPlus vMinus) := by
    have h1 : ∀ i, i < n → vPlus (n - 1 - i) = vPlus i := fun i hi => by
      have h := hvPlus i hi
      rw [etaN_vec_eq n hi vPlus] at h
      exact h
    have h2 : ∀ i, i < n → vMinus (n - 1 - i) = cIntNeg (vMinus i) := fun i hi => by
      have h := hvMinus i hi
      rw [etaN_vec_eq n hi vMinus] at h
      exact h
    have hpt : ∀ i, i < n → cIntMul (cIntConj (vPlus (n - 1 - i))) (vMinus (n - 1 - i)) =
        cIntNeg (cIntMul (cIntConj (vPlus i)) (vMinus i)) := fun i hi => by
      rw [h1 i hi, h2 i hi, cInt_mul_neg_right]
    have hrev : sumN n (fun i => cIntMul (cIntConj (vPlus (n - 1 - i))) (vMinus (n - 1 - i))) =
        cIntNeg (sumN n (fun i => cIntMul (cIntConj (vPlus i)) (vMinus i))) := by
      rw [sumN_congr_lt n (fun i => cIntMul (cIntConj (vPlus (n - 1 - i))) (vMinus (n - 1 - i)))
          (fun i => cIntNeg (cIntMul (cIntConj (vPlus i)) (vMinus i))) hpt, sumN_neg]
    unfold euclidInnerN
    rw [← hrev, sumN_rev n (fun j => cIntMul (cIntConj (vPlus j)) (vMinus j))]
  have heuclid_zero : euclidInnerN n vPlus vMinus = (0, 0) :=
    cInt_eq_neg_zero (euclidInnerN n vPlus vMinus) heuclid_neg
  have hkrein_zero : kreinInnerN n vPlus vMinus = (0, 0) := by
    unfold kreinInnerN euclidInnerN
    rw [sumN_congr_lt n _ _ (fun i hi => by rw [hvMinus i hi, cInt_mul_neg_right]),
        sumN_neg]
    have h_euc : (sumN n fun i => cIntMul (cIntConj (vPlus i)) (vMinus i)) = (0, 0) := heuclid_zero
    rw [h_euc]; rfl
  refine ⟨?_, hvPlus, hvMinus, heuclid_zero, hkrein_zero⟩
  intro i _
  exact cInt_add_add_sub (v i) (matVecMulN n (etaN n) v i)

theorem etaN_fp_ep (n : Nat) :
    (∀ v : Nat → CInt, (∀ i, i < n → matVecMulN n (etaN n) v i = v i) →
      kreinInnerN n v v = hilbertJ n v v) ∧
    (∀ (A : Nat → Nat → CInt) (r : Int) (v w : Nat → CInt),
      (∀ i j, i < n → j < n → kreinAdjN n A i j = A i j) →
      (∀ i, i < n → w i = cIntSub (matVecMulN n A v i) (cIntScale r (v i))) →
      (∀ i, i < n → matVecMulN n A w i = cIntScale r (w i)) →
      kreinInnerN n w w = (0, 0) ∧
      (∀ k, k < n → w k ≠ (0, 0) → ∃ m : Nat, hilbertJ n w w = (Int.ofNat (m + 1), 0))) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [hilbertJ_eq_euclidean]
    unfold kreinInnerN euclidInnerN
    exact sumN_congr_lt n _ _ (fun i hi => by rw [hv i hi])
  · intro A r v w hA hw_def hw_eig
    refine ⟨?_, ?_⟩
    · have h_w_right : kreinInnerN n w w =
          kreinInnerN n w (fun i => cIntSub (matVecMulN n A v i) (cIntScale r (v i))) := by
        unfold kreinInnerN euclidInnerN
        apply sumN_congr_lt
        intro i hi
        rw [etaN_vec_eq n hi w,
            etaN_vec_eq n hi (fun j => cIntSub (matVecMulN n A v j) (cIntScale r (v j))),
            hw_def (n - 1 - i) (sg_nat_rev_lt hi)]
      have h_sub : kreinInnerN n w (fun i => cIntSub (matVecMulN n A v i) (cIntScale r (v i))) =
          cIntSub (kreinInnerN n w (matVecMulN n A v)) (cIntScale r (kreinInnerN n w v)) := by
        unfold kreinInnerN euclidInnerN
        have hvec : ∀ i, i < n →
            matVecMulN n (etaN n) (fun j => cIntSub (matVecMulN n A v j) (cIntScale r (v j))) i =
            cIntSub (matVecMulN n (etaN n) (matVecMulN n A v) i)
                    (cIntScale r (matVecMulN n (etaN n) v i)) := by
          intro i hi
          rw [etaN_vec_eq n hi (fun j => cIntSub (matVecMulN n A v j) (cIntScale r (v j))),
              etaN_vec_eq n hi (matVecMulN n A v),
              etaN_vec_eq n hi v]
        have h_terms : ∀ i, i < n →
            cIntMul (cIntConj (w i)) (matVecMulN n (etaN n) (fun j => cIntSub (matVecMulN n A v j) (cIntScale r (v j))) i) =
            cIntSub (cIntMul (cIntConj (w i)) (matVecMulN n (etaN n) (matVecMulN n A v) i))
                    (cIntScale r (cIntMul (cIntConj (w i)) (matVecMulN n (etaN n) v i))) := by
          intro i hi
          rw [hvec i hi, cInt_mul_sub, cIntScale_mul_right]
        rw [sumN_congr_lt n _ _ h_terms, sumN_sub, sumN_scale]
      have h_adj : kreinInnerN n w (matVecMulN n A v) = kreinInnerN n (matVecMulN n A w) v := by
        have h_eq : kreinInnerN n w (matVecMulN n A v) =
            kreinInnerN n w (matVecMulN n (kreinAdjN n A) v) := by
          unfold kreinInnerN euclidInnerN
          apply sumN_congr_lt
          intro i hi
          rw [etaN_vec_eq n hi (matVecMulN n A v), etaN_vec_eq n hi (matVecMulN n (kreinAdjN n A) v)]
          have h_mv : matVecMulN n A v (n - 1 - i) = matVecMulN n (kreinAdjN n A) v (n - 1 - i) := by
            unfold matVecMulN
            apply sumN_congr_lt
            intro j hj
            rw [hA (n - 1 - i) j (sg_nat_rev_lt hi) hj]
          rw [h_mv]
        rw [h_eq, ← krein_adjoint_rel]
      have h_eig_left : kreinInnerN n (matVecMulN n A w) v = cIntScale r (kreinInnerN n w v) := by
        unfold kreinInnerN euclidInnerN
        have hterm : ∀ i, i < n →
            cIntMul (cIntConj (matVecMulN n A w i)) (matVecMulN n (etaN n) v i) =
            cIntScale r (cIntMul (cIntConj (w i)) (matVecMulN n (etaN n) v i)) := by
          intro i hi
          rw [hw_eig i hi, cIntScale_conj, cIntScale_mul_left]
        rw [sumN_congr_lt n _ _ hterm, sumN_scale]
      rw [h_w_right, h_sub, h_adj, h_eig_left, cInt_sub_eq, cInt_add_neg_self]
    · intro k hk hw
      exact hilbertJ_pos_at n k hk w hw

/-! ## 3. §8.2 Spin-3 Representation, W₆ Metric, R₃ Reversal, N₇ Ladder, Resolvent, and Jordan Chains -/

def Jz_3 : Mat7 := fun i j =>
  bcond (Nat.beq i j)
    (match i with
     | 0 => (3, 0) | 1 => (2, 0) | 2 => (1, 0) | 3 => (0, 0)
     | 4 => (-1, 0) | 5 => (-2, 0) | 6 => (-3, 0) | _ => (0, 0))
    (0, 0)

def Jp_3 : Mat7 := fun i j =>
  bcond (Nat.beq (i + 1) j)
    (match j with
     | 1 => (1, 0) | 2 => (2, 0) | 3 => (3, 0)
     | 4 => (4, 0) | 5 => (5, 0) | 6 => (6, 0) | _ => (0, 0))
    (0, 0)

def Jm_3 : Mat7 := fun i j =>
  bcond (Nat.beq (j + 1) i)
    (match j with
     | 0 => (6, 0) | 1 => (5, 0) | 2 => (4, 0)
     | 3 => (3, 0) | 4 => (2, 0) | 5 => (1, 0) | _ => (0, 0))
    (0, 0)

theorem spin3_comm_pm (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matSub7 (matMul7 Jp_3 Jm_3) (matMul7 Jm_3 Jp_3) i j =
      cIntMul (2, 0) (Jz_3 i j) :=
  check77_rfl (matSub7 (matMul7 Jp_3 Jm_3) (matMul7 Jm_3 Jp_3)) (fun r c => cIntMul (2, 0) (Jz_3 r c)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

theorem spin3_comm_zp (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matSub7 (matMul7 Jz_3 Jp_3) (matMul7 Jp_3 Jz_3) i j = Jp_3 i j :=
  check77_rfl (matSub7 (matMul7 Jz_3 Jp_3) (matMul7 Jp_3 Jz_3)) Jp_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

theorem spin3_comm_zm (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matSub7 (matMul7 Jz_3 Jm_3) (matMul7 Jm_3 Jz_3) i j = cIntNeg (Jm_3 i j) :=
  check77_rfl (matSub7 (matMul7 Jz_3 Jm_3) (matMul7 Jm_3 Jz_3)) (fun r c => cIntNeg (Jm_3 r c)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

def W6_mat : Mat7 := fun i j =>
  bcond (Nat.beq i j)
    (match i with
     | 0 => (60, 0) | 1 => (10, 0) | 2 => (4, 0) | 3 => (3, 0)
     | 4 => (4, 0) | 5 => (10, 0) | 6 => (60, 0) | _ => (0, 0))
    (0, 0)

theorem W6_ladder_hermitian (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 W6_mat Jp_3 i j = matMul7 (matDag7 Jm_3) W6_mat i j :=
  check77_rfl (matMul7 W6_mat Jp_3) (matMul7 (matDag7 Jm_3) W6_mat) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

def R3_mat : Mat7 := fun i j => bcond (Nat.beq (i + j) 6) (1, 0) (0, 0)

theorem R3_sq_id (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 R3_mat R3_mat i j = matId7 i j :=
  check77_rfl (matMul7 R3_mat R3_mat) matId7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

theorem R3_Jz_reversal (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 R3_mat (matMul7 Jz_3 R3_mat) i j = cIntNeg (Jz_3 i j) :=
  check77_rfl (matMul7 R3_mat (matMul7 Jz_3 R3_mat)) (fun r c => cIntNeg (Jz_3 r c)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

theorem R3_Jp_intertwine (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 R3_mat (matMul7 Jp_3 R3_mat) i j = Jm_3 i j :=
  check77_rfl (matMul7 R3_mat (matMul7 Jp_3 R3_mat)) Jm_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

def N7_2 : Mat7 := fun i j =>
  cIntSub (matAdd7 Jp_3 Jm_3 i j) (cIntMul (0, 2) (Jz_3 i j))

def N7_2_conj : Mat7 := fun i j => cIntConj (N7_2 i j)

private def listCIntToMat7 (L : List (List CInt)) : Mat7 := fun i j =>
  myGetD (myGetD L i []) j (0, 0)

private def N7_2_pow1_list : List (List CInt) := [
    [(0, -6), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6, 0), (0, -4), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (5, 0), (0, -2), (3, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (4, 0), (0, 0), (4, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (3, 0), (0, 2), (5, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 4), (6, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 6)]
  ]

private def N7_2_pow2_list : List (List CInt) := [
    [(-30, 0), (0, -10), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, -60), (0, 0), (0, -12), (6, 0), (0, 0), (0, 0), (0, 0)],
    [(30, 0), (0, -30), (18, 0), (0, -6), (12, 0), (0, 0), (0, 0)],
    [(0, 0), (20, 0), (0, -8), (24, 0), (0, 8), (20, 0), (0, 0)],
    [(0, 0), (0, 0), (12, 0), (0, 6), (18, 0), (0, 30), (30, 0)],
    [(0, 0), (0, 0), (0, 0), (6, 0), (0, 12), (0, 0), (0, 60)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 10), (-30, 0)]
  ]

private def N7_2_pow3_list : List (List CInt) := [
    [(0, 120), (-60, 0), (0, -24), (6, 0), (0, 0), (0, 0), (0, 0)],
    [(-360, 0), (0, -120), (0, 0), (0, -36), (24, 0), (0, 0), (0, 0)],
    [(0, -360), (0, 0), (0, -120), (90, 0), (0, 0), (60, 0), (0, 0)],
    [(120, 0), (0, -120), (120, 0), (0, 0), (120, 0), (0, 120), (120, 0)],
    [(0, 0), (60, 0), (0, 0), (90, 0), (0, 120), (0, 0), (0, 360)],
    [(0, 0), (0, 0), (24, 0), (0, 36), (0, 0), (0, 120), (-360, 0)],
    [(0, 0), (0, 0), (0, 0), (6, 0), (0, 24), (-60, 0), (0, -120)]
  ]

private def N7_2_pow4_list : List (List CInt) := [
    [(360, 0), (0, 240), (-144, 0), (0, -72), (24, 0), (0, 0), (0, 0)],
    [(0, 1440), (-840, 0), (0, -384), (72, 0), (0, -96), (120, 0), (0, 0)],
    [(-2160, 0), (0, -960), (120, 0), (0, -360), (480, 0), (0, 240), (360, 0)],
    [(0, -1440), (240, 0), (0, -480), (720, 0), (0, 480), (240, 0), (0, 1440)],
    [(360, 0), (0, -240), (480, 0), (0, 360), (120, 0), (0, 960), (-2160, 0)],
    [(0, 0), (120, 0), (0, 96), (72, 0), (0, 384), (-840, 0), (0, -1440)],
    [(0, 0), (0, 0), (24, 0), (0, 72), (-144, 0), (0, -240), (360, 0)]
  ]

private def N7_2_pow5_list : List (List CInt) := [
    [(0, -720), (600, 0), (0, 480), (-360, 0), (0, -240), (120, 0), (0, 0)],
    [(3600, 0), (0, 2880), (-2160, 0), (0, -1440), (720, 0), (0, 0), (720, 0)],
    [(0, 7200), (-5400, 0), (0, -3600), (1800, 0), (0, 0), (1800, 0), (0, 3600)],
    [(-7200, 0), (0, -4800), (2400, 0), (0, 0), (2400, 0), (0, 4800), (-7200, 0)],
    [(0, -3600), (1800, 0), (0, 0), (1800, 0), (0, 3600), (-5400, 0), (0, -7200)],
    [(720, 0), (0, 0), (720, 0), (0, 1440), (-2160, 0), (0, -2880), (3600, 0)],
    [(0, 0), (120, 0), (0, 240), (-360, 0), (0, -480), (600, 0), (0, 720)]
  ]

private def N7_2_pow6_list : List (List CInt) := [
    [(-720, 0), (0, -720), (720, 0), (0, 720), (-720, 0), (0, -720), (720, 0)],
    [(0, -4320), (4320, 0), (0, 4320), (-4320, 0), (0, -4320), (4320, 0), (0, 4320)],
    [(10800, 0), (0, 10800), (-10800, 0), (0, -10800), (10800, 0), (0, 10800), (-10800, 0)],
    [(0, 14400), (-14400, 0), (0, -14400), (14400, 0), (0, 14400), (-14400, 0), (0, -14400)],
    [(-10800, 0), (0, -10800), (10800, 0), (0, 10800), (-10800, 0), (0, -10800), (10800, 0)],
    [(0, -4320), (4320, 0), (0, 4320), (-4320, 0), (0, -4320), (4320, 0), (0, 4320)],
    [(720, 0), (0, 720), (-720, 0), (0, -720), (720, 0), (0, 720), (-720, 0)]
  ]

set_option maxHeartbeats 2000000

private theorem N7_2_pow1_eq : ∀ i j, i < 7 → j < 7 →
    matPow7 N7_2 1 i j = listCIntToMat7 N7_2_pow1_list i j :=
  check77_rfl (matPow7 N7_2 1) (listCIntToMat7 N7_2_pow1_list) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem N7_2_pow2_eq : ∀ i j, i < 7 → j < 7 →
    matPow7 N7_2 2 i j = listCIntToMat7 N7_2_pow2_list i j := by
  intro i j hi hj
  change matMul7 (matPow7 N7_2 1) N7_2 i j = _
  rw [matMul7_congr_left (matPow7 N7_2 1) (listCIntToMat7 N7_2_pow1_list) N7_2 N7_2_pow1_eq i j hi]
  exact check77_rfl (matMul7 (listCIntToMat7 N7_2_pow1_list) N7_2) (listCIntToMat7 N7_2_pow2_list) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem N7_2_pow3_eq : ∀ i j, i < 7 → j < 7 →
    matPow7 N7_2 3 i j = listCIntToMat7 N7_2_pow3_list i j := by
  intro i j hi hj
  change matMul7 (matPow7 N7_2 2) N7_2 i j = _
  rw [matMul7_congr_left (matPow7 N7_2 2) (listCIntToMat7 N7_2_pow2_list) N7_2 N7_2_pow2_eq i j hi]
  exact check77_rfl (matMul7 (listCIntToMat7 N7_2_pow2_list) N7_2) (listCIntToMat7 N7_2_pow3_list) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem N7_2_pow4_eq : ∀ i j, i < 7 → j < 7 →
    matPow7 N7_2 4 i j = listCIntToMat7 N7_2_pow4_list i j := by
  intro i j hi hj
  change matMul7 (matPow7 N7_2 3) N7_2 i j = _
  rw [matMul7_congr_left (matPow7 N7_2 3) (listCIntToMat7 N7_2_pow3_list) N7_2 N7_2_pow3_eq i j hi]
  exact check77_rfl (matMul7 (listCIntToMat7 N7_2_pow3_list) N7_2) (listCIntToMat7 N7_2_pow4_list) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem N7_2_pow5_eq : ∀ i j, i < 7 → j < 7 →
    matPow7 N7_2 5 i j = listCIntToMat7 N7_2_pow5_list i j := by
  intro i j hi hj
  change matMul7 (matPow7 N7_2 4) N7_2 i j = _
  rw [matMul7_congr_left (matPow7 N7_2 4) (listCIntToMat7 N7_2_pow4_list) N7_2 N7_2_pow4_eq i j hi]
  exact check77_rfl (matMul7 (listCIntToMat7 N7_2_pow4_list) N7_2) (listCIntToMat7 N7_2_pow5_list) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem N7_2_pow6_eq : ∀ i j, i < 7 → j < 7 →
    matPow7 N7_2 6 i j = listCIntToMat7 N7_2_pow6_list i j := by
  intro i j hi hj
  change matMul7 (matPow7 N7_2 5) N7_2 i j = _
  rw [matMul7_congr_left (matPow7 N7_2 5) (listCIntToMat7 N7_2_pow5_list) N7_2 N7_2_pow5_eq i j hi]
  exact check77_rfl (matMul7 (listCIntToMat7 N7_2_pow5_list) N7_2) (listCIntToMat7 N7_2_pow6_list) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

theorem N7_2_order7_nilpotent :
    (matPow7 N7_2 6 0 6 = (720, 0) ∧ matPow7 N7_2 6 0 6 ≠ (0, 0)) ∧
    (∀ i j, i < 7 → j < 7 → matPow7 N7_2 7 i j = (0, 0)) := by
  have h06 : matPow7 N7_2 6 0 6 = (720, 0) := N7_2_pow6_eq 0 6 lt07 lt67
  refine ⟨⟨h06, ?_⟩, ?_⟩
  · rw [h06]; intro h; cases h
  · intro i j hi hj
    change matMul7 (matPow7 N7_2 6) N7_2 i j = (0, 0)
    rw [matMul7_congr_left (matPow7 N7_2 6) (listCIntToMat7 N7_2_pow6_list) N7_2 N7_2_pow6_eq i j hi]
    exact check77_rfl (matMul7 (listCIntToMat7 N7_2_pow6_list) N7_2) (fun _ _ => (0, 0)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

theorem N7_2_traces_zero :
    matTrace7 (matPow7 N7_2 1) = (0, 0) ∧
    matTrace7 (matPow7 N7_2 2) = (0, 0) ∧
    matTrace7 (matPow7 N7_2 3) = (0, 0) ∧
    matTrace7 (matPow7 N7_2 4) = (0, 0) ∧
    matTrace7 (matPow7 N7_2 5) = (0, 0) ∧
    matTrace7 (matPow7 N7_2 6) = (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [matTrace7_congr _ _ (fun i hi => N7_2_pow1_eq i i hi hi)]; rfl
  · rw [matTrace7_congr _ _ (fun i hi => N7_2_pow2_eq i i hi hi)]; rfl
  · rw [matTrace7_congr _ _ (fun i hi => N7_2_pow3_eq i i hi hi)]; rfl
  · rw [matTrace7_congr _ _ (fun i hi => N7_2_pow4_eq i i hi hi)]; rfl
  · rw [matTrace7_congr _ _ (fun i hi => N7_2_pow5_eq i i hi hi)]; rfl
  · rw [matTrace7_congr _ _ (fun i hi => N7_2_pow6_eq i i hi hi)]; rfl

def G_tilde7 (w g : CInt) : Mat7 := fun i j =>
  sumN 7 (fun k =>
    cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N7_2 k i j))

def A_eff7 (w g : CInt) : Mat7 := fun i j =>
  cIntSub (cIntMul w (matId7 i j)) (cIntMul g (N7_2 i j))

private theorem cInt_coeff_shift_w (w g : CInt) :
    ∀ k, k < 7 → cIntMul w (cIntMul (cIntPow g k) (cIntPow w (6 - k))) =
      cIntMul (cIntPow g k) (cIntPow w (7 - k)) := by
  intro k hk
  have hshift : ∀ m : Nat, cIntMul w (cIntMul (cIntPow g k) (cIntPow w m)) =
      cIntMul (cIntPow g k) (cIntPow w (m + 1)) := by
    intro m
    change _ = cIntMul (cIntPow g k) (cIntMul (cIntPow w m) w)
    rw [← cInt_mul_assoc w (cIntPow g k) (cIntPow w m),
        cInt_mul_comm w (cIntPow g k),
        cInt_mul_assoc (cIntPow g k) w (cIntPow w m),
        cInt_mul_comm w (cIntPow w m)]
  have hsub : ∀ j, j < 7 → (6 - j) + 1 = 7 - j := fun j hj =>
    my_beq_sound ((6 - j) + 1) (7 - j)
      (checkNatLt_sound 7 (fun m => Nat.beq ((6 - m) + 1) (7 - m)) rfl j hj)
  rw [← hsub k hk]
  exact hshift (6 - k)

private theorem cInt_coeff_shift_g (w g : CInt) (k : Nat) :
    cIntMul g (cIntMul (cIntPow g k) (cIntPow w (6 - k))) =
      cIntMul (cIntPow g (k + 1)) (cIntPow w (6 - k)) := by
  change _ = cIntMul (cIntMul (cIntPow g k) g) (cIntPow w (6 - k))
  rw [← cInt_mul_assoc g (cIntPow g k) (cIntPow w (6 - k)),
      cInt_mul_comm g (cIntPow g k)]

private theorem telescope7 (t0 t1 t2 t3 t4 t5 t6 t7 : CInt) (h7 : t7 = (0, 0)) :
    cIntSub
      (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd t0 t1) t2) t3) t4) t5) t6)
      (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd t1 t2) t3) t4) t5) t6) t7) = t0 := by
  rw [h7, cInt_add_zero]
  rw [cInt_add_assoc t0 t1 t2,
      cInt_add_assoc t0 (cIntAdd t1 t2) t3,
      cInt_add_assoc t0 (cIntAdd (cIntAdd t1 t2) t3) t4,
      cInt_add_assoc t0 (cIntAdd (cIntAdd (cIntAdd t1 t2) t3) t4) t5,
      cInt_add_assoc t0 (cIntAdd (cIntAdd (cIntAdd (cIntAdd t1 t2) t3) t4) t5) t6]
  exact cInt_sub_add_cancel t0 _

private theorem generic_resolvent_left (N : Mat7)
    (hN7 : ∀ i j, i < 7 → j < 7 → matPow7 N 7 i j = (0, 0))
    (w g : CInt) (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 (fun r c => cIntSub (cIntMul w (matId7 r c)) (cIntMul g (N r c)))
            (fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c)))
            i j = cIntMul (cIntPow w 7) (matId7 i j) := by
  let G : Mat7 := fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c))
  change matMul7 (fun r c => cIntSub (cIntMul w (matId7 r c)) (cIntMul g (N r c))) G i j = _
  rw [matMul7_sub_left, matMul7_mul_left w matId7 G i j, matMul7_mul_left g N G i j, matMul7_id_left G i j hi]
  have hL : cIntMul w (G i j) =
      sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (7 - k))) (matPow7 N k i j)) := by
    change cIntMul w (sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k i j))) = _
    rw [← sumN_mul_left]
    apply sumN_congr_lt
    intro k hk
    rw [← cInt_mul_assoc w (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k i j),
        cInt_coeff_shift_w w g k hk]
  have hR : cIntMul g (matMul7 N G i j) =
      sumN 7 (fun k => cIntMul (cIntMul (cIntPow g (k + 1)) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j)) := by
    change cIntMul g (matMul7 N (fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c))) i j) = _
    rw [matMul7_sum_right 7 N (fun k r c => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c)) i j,
        ← sumN_mul_left]
    apply sumN_congr_lt
    intro k _
    rw [matMul7_mul_right (cIntMul (cIntPow g k) (cIntPow w (6 - k))) N (matPow7 N k) i j,
        matMul7_pow_comm N k i j hi hj,
        ← cInt_mul_assoc g (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j),
        cInt_coeff_shift_g w g k]
  rw [hL, hR]
  let T : Nat → CInt := fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (7 - k))) (matPow7 N k i j)
  have hL7 : sumN 7 T =
      cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (T 0) (T 1)) (T 2)) (T 3)) (T 4)) (T 5)) (T 6) := by
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0) (T 0)) (T 1)) (T 2)) (T 3)) (T 4)) (T 5)) (T 6) = _
    rw [cInt_zero_add]
  have hR7 : sumN 7 (fun k => cIntMul (cIntMul (cIntPow g (k + 1)) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j)) =
      cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (T 1) (T 2)) (T 3)) (T 4)) (T 5)) (T 6))
              (cIntMul (cIntMul (cIntPow g 7) (cIntPow w 0)) (matPow7 N 7 i j)) := by
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0) (T 1)) (T 2)) (T 3)) (T 4)) (T 5)) (T 6))
                   (cIntMul (cIntMul (cIntPow g 7) (cIntPow w 0)) (matPow7 N 7 i j)) = _
    rw [cInt_zero_add]
  change cIntSub (sumN 7 T) _ = _
  rw [hL7, hR7]
  have hnil : cIntMul (cIntMul (cIntPow g 7) (cIntPow w 0)) (matPow7 N 7 i j) = (0, 0) := by
    rw [hN7 i j hi hj, cInt_mul_zero_right]
  rw [telescope7 (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6) _ hnil]
  change cIntMul (cIntMul (1, 0) (cIntPow w 7)) (matId7 i j) = _
  rw [cInt_mul_one_left]

private theorem generic_resolvent_right (N : Mat7)
    (hN7 : ∀ i j, i < 7 → j < 7 → matPow7 N 7 i j = (0, 0))
    (w g : CInt) (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 (fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c)))
            (fun r c => cIntSub (cIntMul w (matId7 r c)) (cIntMul g (N r c)))
            i j = cIntMul (cIntPow w 7) (matId7 i j) := by
  let G : Mat7 := fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c))
  change matMul7 G (fun r c => cIntSub (cIntMul w (matId7 r c)) (cIntMul g (N r c))) i j = _
  rw [matMul7_sub_right, matMul7_mul_right w G matId7 i j, matMul7_mul_right g G N i j, matMul7_id_right G i j hj]
  have hL : cIntMul w (G i j) =
      sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (7 - k))) (matPow7 N k i j)) := by
    change cIntMul w (sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k i j))) = _
    rw [← sumN_mul_left]
    apply sumN_congr_lt
    intro k hk
    rw [← cInt_mul_assoc w (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k i j),
        cInt_coeff_shift_w w g k hk]
  have hR : cIntMul g (matMul7 G N i j) =
      sumN 7 (fun k => cIntMul (cIntMul (cIntPow g (k + 1)) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j)) := by
    change cIntMul g (matMul7 (fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c))) N i j) = _
    rw [matMul7_sum_left 7 (fun k r c => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k r c)) N i j,
        ← sumN_mul_left]
    apply sumN_congr_lt
    intro k _
    rw [matMul7_mul_left (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N k) N i j]
    change cIntMul g (cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j)) = _
    rw [← cInt_mul_assoc g (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j),
        cInt_coeff_shift_g w g k]
  rw [hL, hR]
  let T : Nat → CInt := fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow w (7 - k))) (matPow7 N k i j)
  have hL7 : sumN 7 T =
      cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (T 0) (T 1)) (T 2)) (T 3)) (T 4)) (T 5)) (T 6) := by
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0) (T 0)) (T 1)) (T 2)) (T 3)) (T 4)) (T 5)) (T 6) = _
    rw [cInt_zero_add]
  have hR7 : sumN 7 (fun k => cIntMul (cIntMul (cIntPow g (k + 1)) (cIntPow w (6 - k))) (matPow7 N (k + 1) i j)) =
      cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (T 1) (T 2)) (T 3)) (T 4)) (T 5)) (T 6))
              (cIntMul (cIntMul (cIntPow g 7) (cIntPow w 0)) (matPow7 N 7 i j)) := by
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0) (T 1)) (T 2)) (T 3)) (T 4)) (T 5)) (T 6))
                   (cIntMul (cIntMul (cIntPow g 7) (cIntPow w 0)) (matPow7 N 7 i j)) = _
    rw [cInt_zero_add]
  change cIntSub (sumN 7 T) _ = _
  rw [hL7, hR7]
  have hnil : cIntMul (cIntMul (cIntPow g 7) (cIntPow w 0)) (matPow7 N 7 i j) = (0, 0) := by
    rw [hN7 i j hi hj, cInt_mul_zero_right]
  rw [telescope7 (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6) _ hnil]
  change cIntMul (cIntMul (1, 0) (cIntPow w 7)) (matId7 i j) = _
  rw [cInt_mul_one_left]

theorem resolvent_telescope (w g : CInt) (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 (A_eff7 w g) (G_tilde7 w g) i j = cIntMul (cIntPow w 7) (matId7 i j) :=
  generic_resolvent_left N7_2 N7_2_order7_nilpotent.2 w g i j hi hj

def W6_inv60 : Mat7 := fun i j =>
  bcond (Nat.beq i j)
    (match i with
     | 0 => (1, 0) | 1 => (6, 0) | 2 => (15, 0) | 3 => (20, 0)
     | 4 => (15, 0) | 5 => (6, 0) | 6 => (1, 0) | _ => (0, 0))
    (0, 0)

theorem W6_inv60_exact (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 W6_inv60 W6_mat i j = cIntScale 60 (matId7 i j) :=
  check77_rfl (matMul7 W6_inv60 W6_mat) (fun r c => cIntScale 60 (matId7 r c)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

def Gamma7 (g : CInt) : Mat7 := fun i j =>
  cIntMul (cIntMul (2, 0) g) (matAdd7 Jz_3 (fun r c => bcond (Nat.beq r c) (3, 0) (0, 0)) i j)

private theorem int_mul_twelve_zero (a : Int) (h : (0 : Int) = (-12 : Int) * a) : a = 0 := by
  cases a with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ m =>
      change Int.ofNat 0 = Int.negSucc (12 * m + 11) at h
      cases h
  | negSucc m =>
    change Int.ofNat 0 = Int.ofNat (12 * (m + 1)) at h
    injection h with hm
    cases hm

private theorem nat_mul_two_cancel : ∀ m n : Nat, 2 * m = 2 * n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
    have h2 : Nat.succ (Nat.succ (2 * m)) = Nat.succ (Nat.succ (2 * n)) := h
    injection h2 with h1
    injection h1 with h'
    exact congrArg Nat.succ (nat_mul_two_cancel m n h')

private theorem int_mul_two_cancel (a b : Int) (h : 2 * a = 2 * b) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have h' : Int.ofNat (2 * m) = Int.ofNat (2 * n) := h
      injection h' with hn
      exact congrArg Int.ofNat (nat_mul_two_cancel m n hn)
    | negSucc n =>
      change Int.ofNat (2 * m) = Int.negSucc (2 * n + 1) at h
      cases h
  | negSucc m =>
    cases b with
    | ofNat n =>
      change Int.negSucc (2 * m + 1) = Int.ofNat (2 * n) at h
      cases h
    | negSucc n =>
      have h' : Int.negSucc (2 * m + 1) = Int.negSucc (2 * n + 1) := h
      injection h' with hn
      injection hn with hm
      exact congrArg Int.negSucc (nat_mul_two_cancel m n hm)

private theorem cInt_cancel_2i (x y : CInt) (h : cIntMul (0, 2) x = cIntMul (0, 2) y) : x = y := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  unfold cIntMul at h
  have h1 : 0 * x1 - 2 * x2 = 0 * y1 - 2 * y2 := congrArg Prod.fst h
  have h2 : 0 * x2 + 2 * x1 = 0 * y2 + 2 * y1 := congrArg Prod.snd h
  rw [my_int_mul_comm 0 x1, my_int_mul_zero x1, my_int_mul_comm 0 y1, my_int_mul_zero y1,
      my_int_sub_eq_add_neg 0 (2 * x2), my_int_sub_eq_add_neg 0 (2 * y2),
      my_int_zero_add, my_int_zero_add] at h1
  rw [my_int_mul_comm 0 x2, my_int_mul_zero x2, my_int_mul_comm 0 y2, my_int_mul_zero y2,
      my_int_zero_add, my_int_zero_add] at h2
  have hx1 : x1 = y1 := int_mul_two_cancel x1 y1 h2
  have hneg : -(-(2 * x2)) = -(-(2 * y2)) := congrArg Neg.neg h1
  rw [my_int_neg_neg (2 * x2), my_int_neg_neg (2 * y2)] at hneg
  have hx2 : x2 = y2 := int_mul_two_cancel x2 y2 hneg
  rw [hx1, hx2]

private theorem lorentz_g_real (w wb g : CInt)
    (hconj : wb = cIntConj w) (hdiff : cIntSub w wb = cIntMul (0, 12) g) :
    cIntConj g = g := by
  cases w with | mk w1 w2 =>
  cases g with | mk g1 g2 =>
  subst hconj
  unfold cIntSub cIntConj cIntMul at hdiff
  have hfst : w1 + -w1 = 0 * g1 - 12 * g2 := congrArg Prod.fst hdiff
  rw [my_int_add_neg_self w1, my_int_mul_comm 0 g1, my_int_mul_zero g1,
      my_int_sub_eq_add_neg 0 (12 * g2), my_int_zero_add, ← my_int_neg_mul 12 g2] at hfst
  have hg2 : g2 = 0 := int_mul_twelve_zero g2 hfst
  change (g1, -g2) = (g1, g2)
  rw [hg2]; rfl

private theorem matPow7_conj : ∀ (k i j : Nat), i < 7 → j < 7 →
    matPow7 N7_2_conj k i j = cIntConj (matPow7 N7_2 k i j)
  | 0, i, j, _, _ => by
    change matId7 i j = cIntConj (matId7 i j)
    unfold matId7
    cases Nat.beq i j <;> rfl
  | k + 1, i, j, hi, hj => by
    change matMul7 (matPow7 N7_2_conj k) N7_2_conj i j = cIntConj (matMul7 (matPow7 N7_2 k) N7_2 i j)
    unfold matMul7 matMulN
    rw [sumN_conj]
    apply sumN_congr_lt
    intro r hr
    change cIntMul (matPow7 N7_2_conj k i r) (cIntConj (N7_2 r j)) = _
    rw [matPow7_conj k i r hi hr, ← cInt_conj_mul]

private theorem W6_intertwine_N7 (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 (matDag7 N7_2) W6_mat i j = matMul7 W6_mat N7_2_conj i j :=
  check77_rfl (matMul7 (matDag7 N7_2) W6_mat) (matMul7 W6_mat N7_2_conj) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem W6_intertwine_id (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 (matDag7 matId7) W6_mat i j = matMul7 W6_mat matId7 i j :=
  check77_rfl (matMul7 (matDag7 matId7) W6_mat) (matMul7 W6_mat matId7) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem W6_intertwine_pow : ∀ (k i j : Nat), i < 7 → j < 7 →
    matMul7 (matDag7 (matPow7 N7_2 k)) W6_mat i j = matMul7 W6_mat (matPow7 N7_2_conj k) i j
  | 0, i, j, hi, hj => W6_intertwine_id i j hi hj
  | k + 1, i, j, hi, hj => by
    have hdag : ∀ r c, r < 7 → c < 7 →
        matDag7 (matPow7 N7_2 (k + 1)) r c = matMul7 (matDag7 (matPow7 N7_2 k)) (matDag7 N7_2) r c := by
      intro r c hr hc
      unfold matDag7 matDagN
      rw [← matMul7_pow_comm N7_2 k c r hc hr]
      unfold matMul7 matMulN
      rw [sumN_conj]
      apply sumN_congr_lt
      intro m _
      rw [cInt_conj_mul, cInt_mul_comm]
    rw [matMul7_congr_left (matDag7 (matPow7 N7_2 (k + 1)))
          (matMul7 (matDag7 (matPow7 N7_2 k)) (matDag7 N7_2)) W6_mat hdag i j hi,
        matMul7_assoc (matDag7 (matPow7 N7_2 k)) (matDag7 N7_2) W6_mat i j,
        matMul7_congr_right (matDag7 (matPow7 N7_2 k)) (matMul7 (matDag7 N7_2) W6_mat)
          (matMul7 W6_mat N7_2_conj) W6_intertwine_N7 i j hj,
        ← matMul7_assoc (matDag7 (matPow7 N7_2 k)) W6_mat N7_2_conj i j,
        matMul7_congr_left (matMul7 (matDag7 (matPow7 N7_2 k)) W6_mat)
          (matMul7 W6_mat (matPow7 N7_2_conj k)) N7_2_conj
          (fun r c hr hc => W6_intertwine_pow k r c hr hc) i j hi,
        matMul7_assoc W6_mat (matPow7 N7_2_conj k) N7_2_conj i j]
    rfl

private theorem W6_inv60_cancel_right (B : Mat7) (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 W6_inv60 (matMul7 W6_mat B) i j = cIntScale 60 (B i j) := by
  rw [← matMul7_assoc W6_inv60 W6_mat B i j,
      matMul7_congr_left (matMul7 W6_inv60 W6_mat) (fun r c => cIntScale 60 (matId7 r c))
        B W6_inv60_exact i j hi,
      matMul7_scale_left 60 matId7 B i j,
      matMul7_id_left B i j hi]

private def G_conj7 (wb g : CInt) : Mat7 := fun i j =>
  sumN 7 (fun k =>
    cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k))) (matPow7 N7_2_conj k i j))

private def A_eff7_conj (wb g : CInt) : Mat7 := fun i j =>
  cIntSub (cIntMul wb (matId7 i j)) (cIntMul g (N7_2_conj i j))

private theorem W6_G_dag_eq (w wb g : CInt)
    (hconj : wb = cIntConj w) (hg : cIntConj g = g)
    (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matMul7 W6_inv60 (matMul7 (matDag7 (G_tilde7 w g)) W6_mat) i j =
      cIntScale 60 (G_conj7 wb g i j) := by
  have hdag : ∀ r c, r < 7 → c < 7 →
      matDag7 (G_tilde7 w g) r c =
        sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k)))
                                 (matDag7 (matPow7 N7_2 k) r c)) := by
    intro r c _ _
    unfold matDag7 matDagN G_tilde7
    rw [sumN_conj]
    apply sumN_congr_lt
    intro k _
    rw [cInt_conj_mul, cInt_conj_mul, cIntConj_pow g k, cIntConj_pow w (6 - k), hg, ← hconj]
  rw [matMul7_congr_right W6_inv60 (matMul7 (matDag7 (G_tilde7 w g)) W6_mat)
        (matMul7 (fun r c => sumN 7 (fun k => cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k)))
                                                       (matDag7 (matPow7 N7_2 k) r c))) W6_mat)
        (fun r c hr hc => matMul7_congr_left _ _ W6_mat hdag r c hr) i j hj]
  rw [matMul7_congr_right W6_inv60 _
        (fun r c => sumN 7 (fun k => matMul7 (fun u v => cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k)))
                                                                 (matDag7 (matPow7 N7_2 k) u v)) W6_mat r c))
        (fun r c _ _ => matMul7_sum_left 7 (fun k u v => cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k)))
                                                                  (matDag7 (matPow7 N7_2 k) u v)) W6_mat r c)
        i j hj]
  rw [matMul7_sum_right 7 W6_inv60 _ i j]
  unfold G_conj7
  rw [← sumN_scale]
  apply sumN_congr_lt
  intro k _
  rw [matMul7_congr_right W6_inv60 _
        (fun r c => cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k))) (matMul7 (matDag7 (matPow7 N7_2 k)) W6_mat r c))
        (fun r c _ _ => matMul7_mul_left (cIntMul (cIntPow g k) (cIntPow wb (6 - k))) (matDag7 (matPow7 N7_2 k)) W6_mat r c)
        i j hj,
      matMul7_mul_right (cIntMul (cIntPow g k) (cIntPow wb (6 - k))) W6_inv60 _ i j,
      matMul7_congr_right W6_inv60 (matMul7 (matDag7 (matPow7 N7_2 k)) W6_mat)
        (matMul7 W6_mat (matPow7 N7_2_conj k)) (fun r c hr hc => W6_intertwine_pow k r c hr hc) i j hj,
      W6_inv60_cancel_right (matPow7 N7_2_conj k) i j hi hj,
      cIntScale_mul_right]

private theorem N7_2_diff_conj (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matSub7 N7_2 N7_2_conj i j = cIntMul (0, -4) (Jz_3 i j) :=
  check77_rfl (matSub7 N7_2 N7_2_conj) (fun r c => cIntMul (0, -4) (Jz_3 r c)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj

private theorem ward_A_diff (w wb g : CInt)
    (hdiff : cIntSub w wb = cIntMul (0, 12) g)
    (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matSub7 (A_eff7 w g) (A_eff7_conj wb g) i j = cIntMul (0, 2) (Gamma7 g i j) := by
  unfold matSub7 A_eff7 A_eff7_conj Gamma7 matAdd7
  rw [cInt_sub_eq, cInt_sub_eq, cInt_sub_eq]
  have hrearr :
      cIntAdd (cIntAdd (cIntMul w (matId7 i j)) (cIntNeg (cIntMul g (N7_2 i j))))
              (cIntNeg (cIntAdd (cIntMul wb (matId7 i j)) (cIntNeg (cIntMul g (N7_2_conj i j))))) =
      cIntSub (cIntMul (cIntSub w wb) (matId7 i j))
              (cIntMul g (matSub7 N7_2 N7_2_conj i j)) := by
    rw [cInt_neg_add, cInt_neg_neg,
        cInt_swap4 (cIntMul w (matId7 i j)) (cIntNeg (cIntMul g (N7_2 i j)))
                   (cIntNeg (cIntMul wb (matId7 i j))) (cIntMul g (N7_2_conj i j)),
        ← cInt_mul_neg_left wb (matId7 i j), ← cInt_add_mul, ← cInt_sub_eq w wb,
        ← cInt_mul_neg_right g (N7_2 i j), ← cInt_mul_add,
        cInt_add_comm (cIntNeg (N7_2 i j)) (N7_2_conj i j),
        ← cInt_sub_eq (N7_2_conj i j) (N7_2 i j),
        ← cInt_neg_sub (N7_2 i j) (N7_2_conj i j),
        cInt_mul_neg_right g (cIntSub (N7_2 i j) (N7_2_conj i j)),
        ← cInt_sub_eq]
    rfl
  rw [hrearr, hdiff, N7_2_diff_conj i j hi hj]
  have h12 : ((0, 12) : CInt) = cIntMul (0, 2) (cIntMul (2, 0) (3, 0)) := rfl
  have hneg4 : ((0, -4) : CInt) = cIntNeg (cIntMul (0, 2) (2, 0)) := rfl
  rw [h12, hneg4, cInt_mul_neg_left, cInt_mul_neg_right, cInt_sub_eq, cInt_neg_neg]
  have ht1 :
      cIntMul (cIntMul (cIntMul (0, 2) (cIntMul (2, 0) (3, 0))) g) (matId7 i j) =
      cIntMul (cIntMul (0, 2) (cIntMul (2, 0) g)) (cIntMul (3, 0) (matId7 i j)) := by
    rw [cInt_mul_assoc (0, 2) (cIntMul (2, 0) (3, 0)) g,
        cInt_mul_assoc (2, 0) (3, 0) g,
        cInt_mul_comm (3, 0) g,
        ← cInt_mul_assoc (2, 0) g (3, 0),
        ← cInt_mul_assoc (0, 2) (cIntMul (2, 0) g) (3, 0),
        cInt_mul_assoc (cIntMul (0, 2) (cIntMul (2, 0) g)) (3, 0) (matId7 i j)]
  have ht2 :
      cIntMul g (cIntMul (cIntMul (0, 2) (2, 0)) (Jz_3 i j)) =
      cIntMul (cIntMul (0, 2) (cIntMul (2, 0) g)) (Jz_3 i j) := by
    rw [← cInt_mul_assoc g (cIntMul (0, 2) (2, 0)) (Jz_3 i j),
        cInt_mul_comm g (cIntMul (0, 2) (2, 0)),
        cInt_mul_assoc (0, 2) (2, 0) g]
  rw [ht1, ht2,
      ← cInt_mul_add (cIntMul (0, 2) (cIntMul (2, 0) g)) (cIntMul (3, 0) (matId7 i j)) (Jz_3 i j),
      cInt_mul_assoc (0, 2) (cIntMul (2, 0) g) (cIntAdd (cIntMul (3, 0) (matId7 i j)) (Jz_3 i j)),
      cInt_add_comm (cIntMul (3, 0) (matId7 i j)) (Jz_3 i j)]
  have h3id : cIntMul (3, 0) (matId7 i j) = bcond (Nat.beq i j) (3, 0) (0, 0) := by
    unfold matId7; cases Nat.beq i j <;> rfl
  rw [h3id]

theorem lorentzian_trace_response (w wb g : CInt)
    (hconj : wb = cIntConj w) (hdiff : cIntSub w wb = cIntMul (0, 12) g) :
    matTrace7 (matMul7 (matMul7 (G_tilde7 w g) (Gamma7 g))
                       (matMul7 W6_inv60 (matMul7 (matDag7 (G_tilde7 w g)) W6_mat))) =
      cIntScale 2520 (cIntMul g (cIntPow (cIntMul w wb) 6)) := by
  have hg : cIntConj g = g := lorentz_g_real w wb g hconj hdiff
  let G := G_tilde7 w g
  let Gc := G_conj7 wb g
  let A := A_eff7 w g
  let Ac := A_eff7_conj wb g
  have hW_conj : ∀ i j, i < 7 → j < 7 → matPow7 N7_2_conj 7 i j = (0, 0) := by
    intro i j hi hj
    rw [matPow7_conj 7 i j hi hj, N7_2_order7_nilpotent.2 i j hi hj]; rfl
  have hG_A : ∀ i j, i < 7 → j < 7 → matMul7 G A i j = cIntMul (cIntPow w 7) (matId7 i j) :=
    generic_resolvent_right N7_2 N7_2_order7_nilpotent.2 w g
  have hAc_Gc : ∀ i j, i < 7 → j < 7 → matMul7 Ac Gc i j = cIntMul (cIntPow wb 7) (matId7 i j) :=
    generic_resolvent_left N7_2_conj hW_conj wb g
  have hLHS_scale :
      matTrace7 (matMul7 (matMul7 G (Gamma7 g)) (matMul7 W6_inv60 (matMul7 (matDag7 G) W6_mat))) =
      cIntScale 60 (matTrace7 (matMul7 (matMul7 G (Gamma7 g)) Gc)) := by
    rw [matTrace7_congr _ (matMul7 (matMul7 G (Gamma7 g)) (fun r c => cIntScale 60 (Gc r c)))
          (fun i hi => matMul7_congr_right _ _ (fun r c => cIntScale 60 (Gc r c))
            (fun r c hr hc => W6_G_dag_eq w wb g hconj hg r c hr hc) i i hi),
        matTrace7_congr _ (fun r c => cIntScale 60 (matMul7 (matMul7 G (Gamma7 g)) Gc r c))
          (fun i _ => matMul7_scale_right 60 (matMul7 G (Gamma7 g)) Gc i i),
        matTrace7_scale]
  have h2i_mat : ∀ i j, i < 7 → j < 7 →
      cIntMul (0, 2) (matMul7 (matMul7 G (Gamma7 g)) Gc i j) =
      cIntSub (cIntMul (cIntPow w 7) (Gc i j)) (cIntMul (cIntPow wb 7) (G i j)) := by
    intro i j hi hj
    have h1 : cIntMul (0, 2) (matMul7 (matMul7 G (Gamma7 g)) Gc i j) =
        matMul7 (matMul7 G (matSub7 A Ac)) Gc i j := by
      rw [← matMul7_mul_left (0, 2) (matMul7 G (Gamma7 g)) Gc i j,
          matMul7_congr_left _ (matMul7 G (fun r c => cIntMul (0, 2) (Gamma7 g r c))) Gc
            (fun r c _ _ => (matMul7_mul_right (0, 2) G (Gamma7 g) r c).symm) i j hi,
          matMul7_congr_left _ (matMul7 G (matSub7 A Ac)) Gc
            (fun r c _ hc => matMul7_congr_right G _ (matSub7 A Ac)
              (fun u v hu hv => (ward_A_diff w wb g hdiff u v hu hv).symm) r c hc) i j hi]
    have h2 : matMul7 (matMul7 G (matSub7 A Ac)) Gc i j =
        cIntSub (matMul7 (matMul7 G A) Gc i j) (matMul7 G (matMul7 Ac Gc) i j) := by
      rw [matMul7_congr_left (matMul7 G (matSub7 A Ac)) (fun r c => cIntSub (matMul7 G A r c) (matMul7 G Ac r c)) Gc
            (fun r c _ _ => matMul7_sub_right G A Ac r c) i j hi,
          matMul7_sub_left (matMul7 G A) (matMul7 G Ac) Gc i j,
          matMul7_assoc G Ac Gc i j]
    have h3 : matMul7 (matMul7 G A) Gc i j = cIntMul (cIntPow w 7) (Gc i j) := by
      rw [matMul7_congr_left (matMul7 G A) (fun r c => cIntMul (cIntPow w 7) (matId7 r c)) Gc hG_A i j hi,
          matMul7_mul_left (cIntPow w 7) matId7 Gc i j,
          matMul7_id_left Gc i j hi]
    have h4 : matMul7 G (matMul7 Ac Gc) i j = cIntMul (cIntPow wb 7) (G i j) := by
      rw [matMul7_congr_right G (matMul7 Ac Gc) (fun r c => cIntMul (cIntPow wb 7) (matId7 r c)) hAc_Gc i j hj,
          matMul7_mul_right (cIntPow wb 7) G matId7 i j,
          matMul7_id_right G i j hj]
    rw [h1, h2, h3, h4]
  have htr_G : matTrace7 G = cIntScale 7 (cIntPow w 6) := by
    unfold G G_tilde7
    rw [matTrace7_sum]
    have hterm : ∀ k, k < 7 →
        matTrace7 (fun r c => cIntMul (cIntMul (cIntPow g k) (cIntPow w (6 - k))) (matPow7 N7_2 k r c)) =
        bcond (Nat.beq k 0) (cIntScale 7 (cIntPow w 6)) (0, 0) := by
      intro k hk
      rw [matTrace7_mul_const]
      cases k with
      | zero =>
        change cIntMul (cIntMul (1, 0) (cIntPow w 6)) (matTrace7 matId7) = cIntScale 7 (cIntPow w 6)
        have htid : matTrace7 matId7 = (7, 0) := rfl
        rw [htid, cInt_mul_one_left, cInt_mul_comm, cIntMul_scalar]
      | succ k' =>
        have htr0 : matTrace7 (matPow7 N7_2 (k' + 1)) = (0, 0) := by
          cases k' with
          | zero => exact N7_2_traces_zero.1
          | succ k'' => cases k'' with
            | zero => exact N7_2_traces_zero.2.1
            | succ k''' => cases k''' with
              | zero => exact N7_2_traces_zero.2.2.1
              | succ k4 => cases k4 with
                | zero => exact N7_2_traces_zero.2.2.2.1
                | succ k5 => cases k5 with
                  | zero => exact N7_2_traces_zero.2.2.2.2.1
                  | succ k6 => cases k6 with
                    | zero => exact N7_2_traces_zero.2.2.2.2.2
                    | succ n =>
                      exact False.elim (my_not_succ_le_zero
                        (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                          (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                            (my_pred_le_pred hk))))))))
        rw [htr0, cInt_mul_zero_right]; rfl
    rw [sumN_congr_lt 7 _ _ hterm]
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
      (cIntScale 7 (cIntPow w 6))) (0, 0)) (0, 0)) (0, 0)) (0, 0)) (0, 0)) (0, 0) = _
    rw [cInt_zero_add, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero]
  have htr_Gc : matTrace7 Gc = cIntScale 7 (cIntPow wb 6) := by
    unfold Gc G_conj7
    rw [matTrace7_sum]
    have hterm : ∀ k, k < 7 →
        matTrace7 (fun r c => cIntMul (cIntMul (cIntPow g k) (cIntPow wb (6 - k))) (matPow7 N7_2_conj k r c)) =
        bcond (Nat.beq k 0) (cIntScale 7 (cIntPow wb 6)) (0, 0) := by
      intro k hk
      rw [matTrace7_mul_const]
      have hconj_tr : matTrace7 (matPow7 N7_2_conj k) = cIntConj (matTrace7 (matPow7 N7_2 k)) := by
        rw [matTrace7_congr (matPow7 N7_2_conj k) (fun r c => cIntConj (matPow7 N7_2 k r c))
              (fun i hi => matPow7_conj k i i hi hi)]
        exact (sumN_conj 7 (fun i => matPow7 N7_2 k i i)).symm
      rw [hconj_tr]
      cases k with
      | zero =>
        change cIntMul (cIntMul (1, 0) (cIntPow wb 6)) (cIntConj (matTrace7 matId7)) = cIntScale 7 (cIntPow wb 6)
        have htid : cIntConj (matTrace7 matId7) = (7, 0) := rfl
        rw [htid, cInt_mul_one_left, cInt_mul_comm, cIntMul_scalar]
      | succ k' =>
        have htr0 : matTrace7 (matPow7 N7_2 (k' + 1)) = (0, 0) := by
          cases k' with
          | zero => exact N7_2_traces_zero.1
          | succ k'' => cases k'' with
            | zero => exact N7_2_traces_zero.2.1
            | succ k''' => cases k''' with
              | zero => exact N7_2_traces_zero.2.2.1
              | succ k4 => cases k4 with
                | zero => exact N7_2_traces_zero.2.2.2.1
                | succ k5 => cases k5 with
                  | zero => exact N7_2_traces_zero.2.2.2.2.1
                  | succ k6 => cases k6 with
                    | zero => exact N7_2_traces_zero.2.2.2.2.2
                    | succ n =>
                      exact False.elim (my_not_succ_le_zero
                        (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                          (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                            (my_pred_le_pred hk))))))))
        rw [htr0]; change cIntMul _ (0, 0) = (0, 0); rw [cInt_mul_zero_right]
    rw [sumN_congr_lt 7 _ _ hterm]
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
      (cIntScale 7 (cIntPow wb 6))) (0, 0)) (0, 0)) (0, 0)) (0, 0)) (0, 0)) (0, 0) = _
    rw [cInt_zero_add, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero]
  apply cInt_cancel_2i
  rw [hLHS_scale, cIntScale_mul_right, ← matTrace7_mul_const (0, 2) (matMul7 (matMul7 G (Gamma7 g)) Gc)]
  rw [matTrace7_congr
        (fun r c => cIntMul (0, 2) (matMul7 (matMul7 G (Gamma7 g)) Gc r c))
        (matSub7 (fun r c => cIntMul (cIntPow w 7) (Gc r c)) (fun r c => cIntMul (cIntPow wb 7) (G r c)))
        (fun i hi => h2i_mat i i hi hi),
      matTrace7_sub, matTrace7_mul_const, matTrace7_mul_const, htr_Gc, htr_G]
  rw [cIntScale_mul_right, cIntScale_mul_right, ← cIntScale_sub, cIntScale_scale]
  have hp1 : cIntMul (cIntPow w 7) (cIntPow wb 6) = cIntMul (cIntPow (cIntMul w wb) 6) w := by
    change cIntMul (cIntMul (cIntPow w 6) w) (cIntPow wb 6) = _
    rw [cInt_mul_assoc (cIntPow w 6) w (cIntPow wb 6),
        cInt_mul_comm w (cIntPow wb 6),
        ← cInt_mul_assoc (cIntPow w 6) (cIntPow wb 6) w,
        ← cIntPow_mul w wb 6]
  have hp2 : cIntMul (cIntPow wb 7) (cIntPow w 6) = cIntMul (cIntPow (cIntMul w wb) 6) wb := by
    change cIntMul (cIntMul (cIntPow wb 6) wb) (cIntPow w 6) = _
    rw [cInt_mul_assoc (cIntPow wb 6) wb (cIntPow w 6),
        cInt_mul_comm wb (cIntPow w 6),
        ← cInt_mul_assoc (cIntPow wb 6) (cIntPow w 6) wb,
        cInt_mul_comm (cIntPow wb 6) (cIntPow w 6),
        ← cIntPow_mul w wb 6]
  rw [hp1, hp2, ← cInt_mul_sub, hdiff]
  have h12 : ((0, 12) : CInt) = cIntMul (0, 2) (6, 0) := rfl
  have hmul420 : (60 : Int) * 7 = 420 := rfl
  rw [hmul420, h12, ← cIntMul_scalar 420, ← cIntMul_scalar 2520]
  have hcomm_g : cIntMul (cIntMul (0, 2) (6, 0)) g = cIntMul (0, 2) (cIntMul (6, 0) g) := by
    rw [cInt_mul_assoc (0, 2) (6, 0) g]
  rw [hcomm_g,
      cInt_mul_comm (cIntPow (cIntMul w wb) 6) (cIntMul (0, 2) (cIntMul (6, 0) g)),
      ← cInt_mul_assoc (420, 0) (cIntMul (0, 2) (cIntMul (6, 0) g)) (cIntPow (cIntMul w wb) 6),
      ← cInt_mul_assoc (420, 0) (0, 2) (cIntMul (6, 0) g),
      cInt_mul_comm (420, 0) (0, 2),
      cInt_mul_assoc (0, 2) (420, 0) (cIntMul (6, 0) g),
      cInt_mul_assoc (0, 2) (cIntMul (420, 0) (cIntMul (6, 0) g)) (cIntPow (cIntMul w wb) 6),
      ← cInt_mul_assoc (420, 0) (6, 0) g]
  have hc420 : cIntMul (420, 0) (6, 0) = (2520, 0) := rfl
  rw [hc420, cInt_mul_assoc (2520, 0) g (cIntPow (cIntMul w wb) 6)]

/-! Adjugate blocks certifying 13 weight blocks and 7 odd Jordan chains of ad_{J_+} (lengths 1,3,5,7,9,11,13) -/

def adj_m6 : List (List Int) := [[1]]
def adj_m5 : List (List Int) := [[-6, -36], [-1, 6]]
def adj_m4 : List (List Int) := [[-360, -1800, -5400], [-66, 0, 990], [-5, 30, -75]]
def adj_m3 : List (List Int) := [[1320, 5280, 13200, 26400], [270, 360, -900, -5400], [22, -44, -110, 440], [1, -6, 15, -20]]
def adj_m2 : List (List Int) := [[237600, 712800, 1425600, 2376000, 3564000], [55440, 83160, 0, -277200, -831600], [4860, -2430, -16200, -8100, 72900], [231, -693, 0, 2310, -3465], [7, -42, 105, -140, 105]]
def adj_m1 : List (List Int) := [[-8553600, -17107200, -25660800, -34214400, -42768000, -51321600], [-2376000, -2851200, -1425600, 1900800, 7128000, 14256000], [-221760, 0, 332640, 443520, 0, -1330560], [-10800, 17280, 16200, -21600, -43200, 64800], [-330, 1188, -990, -1320, 2970, -1980], [-7, 42, -105, 140, -105, 42]]
def adj_p0 : List (List Int) := [[-68428800, -68428800, -68428800, -68428800, -68428800, -68428800, -68428800], [-25660800, -17107200, -8553600, 0, 8553600, 17107200, 25660800], [-2376000, 0, 1425600, 1900800, 1425600, 0, -2376000], [-110880, 110880, 110880, 0, -110880, -110880, 110880], [-3240, 7560, -1080, -6480, -1080, 7560, -3240], [-66, 264, -330, 0, 330, -264, 66], [-1, 6, -15, 20, -15, 6, -1]]
def adj_p1 : List (List Int) := [[769824000, 641520000, 513216000, 384912000, 256608000, 128304000], [71280000, 35640000, 9504000, -7128000, -14256000, -11880000], [3326400, 0, -1108800, -831600, 0, 554400], [97200, -64800, -32400, 24300, 25920, -16200], [1980, -2970, 1320, 990, -1188, 330], [30, -75, 100, -75, 30, -5]]
def adj_p2 : List (List Int) := [[35640000, 23760000, 14256000, 7128000, 2376000], [1663200, 554400, 0, -166320, -110880], [48600, -5400, -10800, -1620, 3240], [990, -660, 0, 198, -66], [15, -20, 15, -6, 1]]
def adj_p3 : List (List Int) := [[-2217600, -1108800, -443520, -110880], [-64800, -10800, 4320, 3240], [-1320, 330, 132, -66], [-20, 15, -6, 1]]
def adj_p4 : List (List Int) := [[-48600, -16200, -3240], [-990, 0, 66], [-15, 6, -1]]
def adj_p5 : List (List Int) := [[396, 66], [6, -1]]
def adj_p6 : List (List Int) := [[1]]

theorem jordan_chain_lengths_sum :
    1 + 3 + 5 + 7 + 9 + 11 + 13 = 49 := rfl

private def myGcdFuel : Nat → Nat → Nat → Nat :=
  fun f a b =>
    match f with
    | 0 => a
    | g + 1 =>
      match b with
      | 0 => a
      | _ => myGcdFuel g b (a % b)

private def listIntGcd : List Int → Nat
  | [] => 0
  | x :: xs => myGcdFuel 256 x.natAbs (listIntGcd xs)

private noncomputable def normalizeIntRow (r : List Int) : List Int :=
  let g := listIntGcd r
  bcond (Nat.ble g 1) r
    (let gi := Int.ofNat g
     bcond (r.all (fun x => myIntEq (x % gi) 0)) (r.map (fun x => x / gi)) r)

private def zipElim (piv c : Int) : List Int → List Int → List Int :=
  fun as bs =>
    match as with
    | [] => []
    | a :: as' =>
      match bs with
      | [] => []
      | b :: bs' => (piv * b - c * a) :: zipElim piv c as' bs'

private noncomputable def elimRow (piv : Int) (pivTail : List Int) : List Int → List Int
  | [] => []
  | c :: rt => normalizeIntRow (zipElim piv c pivTail rt)

private noncomputable def splitNonzeroPivot : List (List Int) → Option (List Int × List (List Int)) :=
  fun rs =>
    match rs with
    | [] => none
    | r :: rest =>
      match r with
      | [] => none
      | h :: _ =>
        bcond (myIntEq h 0)
          (match splitNonzeroPivot rest with
           | none => none
           | some (p, rest') => some (p, r :: rest'))
          (some (r, rest))

private noncomputable def fullRankGo : Nat → List (List Int) → Bool :=
  fun n rows =>
    match n with
    | 0 =>
      match rows with
      | [] => true
      | _ :: _ => false
    | m + 1 =>
      match rows with
      | [] => false
      | _ :: _ =>
        match splitNonzeroPivot rows with
        | none => false
        | some (pivRow, rest) =>
          match pivRow with
          | [] => false
          | piv :: pivTail => fullRankGo m (rest.map (elimRow piv pivTail))

noncomputable def fullRankIntMat (M : List (List Int)) : Bool :=
  let n := M.length
  myAnd (M.all (fun r => Nat.beq r.length n)) (fullRankGo n M)

def adjBlock : Int → List (List Int)
  | .negSucc 5 => adj_m6
  | .negSucc 4 => adj_m5
  | .negSucc 3 => adj_m4
  | .negSucc 2 => adj_m3
  | .negSucc 1 => adj_m2
  | .negSucc 0 => adj_m1
  | .ofNat 0   => adj_p0
  | .ofNat 1   => adj_p1
  | .ofNat 2   => adj_p2
  | .ofNat 3   => adj_p3
  | .ofNat 4   => adj_p4
  | .ofNat 5   => adj_p5
  | .ofNat 6   => adj_p6
  | _          => []

private def listIntGetD : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listIntGetD xs k

private def listListGetD : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listListGetD rs k

def embedAdjRow (d : Int) (row : List Int) : Mat7 := fun i j =>
  bcond (myAnd (Nat.blt i 7) (Nat.blt j 7))
    (match d with
     | .ofNat m => bcond (Nat.beq i (j + m)) (listIntGetD row j, 0) (0, 0)
     | .negSucc m => bcond (Nat.beq j (i + (m + 1))) (listIntGetD row i, 0) (0, 0))
    (0, 0)

def adjBasisVec (s : Nat) (d : Int) : Mat7 :=
  embedAdjRow d (listListGetD (adjBlock d) (s - d.natAbs))

private def jpLeftSpec (X : Mat7) (i j : Nat) : CInt :=
  match i with
  | 0 => X 1 j
  | 1 => cIntScale 2 (X 2 j)
  | 2 => cIntScale 3 (X 3 j)
  | 3 => cIntScale 4 (X 4 j)
  | 4 => cIntScale 5 (X 5 j)
  | 5 => cIntScale 6 (X 6 j)
  | _ => (0, 0)

private def jpRightSpec (X : Mat7) (i j : Nat) : CInt :=
  match j with
  | 1 => X i 0
  | 2 => cIntScale 2 (X i 1)
  | 3 => cIntScale 3 (X i 2)
  | 4 => cIntScale 4 (X i 3)
  | 5 => cIntScale 5 (X i 4)
  | 6 => cIntScale 6 (X i 5)
  | _ => (0, 0)

private def adJpFast (X : Mat7) (i j : Nat) : CInt :=
  cIntSub (jpLeftSpec X i j) (jpRightSpec X i j)

private theorem matMul7_Jp_left (X : Mat7) (i j : Nat) (hi : i < 7) :
    matMul7 Jp_3 X i j = jpLeftSpec X i j := by
  cases i with
  | zero =>
    unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
      (cIntMul (0, 0) (X 0 j))) (cIntMul (1, 0) (X 1 j))) (cIntMul (0, 0) (X 2 j)))
      (cIntMul (0, 0) (X 3 j))) (cIntMul (0, 0) (X 4 j))) (cIntMul (0, 0) (X 5 j)))
      (cIntMul (0, 0) (X 6 j)) = X 1 j
    rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
        cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_one_left,
        cInt_zero_add, cInt_zero_add, cInt_add_zero, cInt_add_zero, cInt_add_zero,
        cInt_add_zero, cInt_add_zero]
  | succ i1 => cases i1 with
    | zero =>
      unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
      change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
        (cIntMul (0, 0) (X 0 j))) (cIntMul (0, 0) (X 1 j))) (cIntMul (2, 0) (X 2 j)))
        (cIntMul (0, 0) (X 3 j))) (cIntMul (0, 0) (X 4 j))) (cIntMul (0, 0) (X 5 j)))
        (cIntMul (0, 0) (X 6 j)) = cIntScale 2 (X 2 j)
      rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
          cInt_mul_zero_left, cInt_mul_zero_left, cIntMul_scalar,
          cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_add_zero, cInt_add_zero,
          cInt_add_zero, cInt_add_zero]
    | succ i2 => cases i2 with
      | zero =>
        unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
        change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
          (cIntMul (0, 0) (X 0 j))) (cIntMul (0, 0) (X 1 j))) (cIntMul (0, 0) (X 2 j)))
          (cIntMul (3, 0) (X 3 j))) (cIntMul (0, 0) (X 4 j))) (cIntMul (0, 0) (X 5 j)))
          (cIntMul (0, 0) (X 6 j)) = cIntScale 3 (X 3 j)
        rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
            cInt_mul_zero_left, cInt_mul_zero_left, cIntMul_scalar,
            cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_add_zero,
            cInt_add_zero, cInt_add_zero]
      | succ i3 => cases i3 with
        | zero =>
          unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
          change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
            (cIntMul (0, 0) (X 0 j))) (cIntMul (0, 0) (X 1 j))) (cIntMul (0, 0) (X 2 j)))
            (cIntMul (0, 0) (X 3 j))) (cIntMul (4, 0) (X 4 j))) (cIntMul (0, 0) (X 5 j)))
            (cIntMul (0, 0) (X 6 j)) = cIntScale 4 (X 4 j)
          rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
              cInt_mul_zero_left, cInt_mul_zero_left, cIntMul_scalar,
              cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add,
              cInt_add_zero, cInt_add_zero]
        | succ i4 => cases i4 with
          | zero =>
            unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
            change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
              (cIntMul (0, 0) (X 0 j))) (cIntMul (0, 0) (X 1 j))) (cIntMul (0, 0) (X 2 j)))
              (cIntMul (0, 0) (X 3 j))) (cIntMul (0, 0) (X 4 j))) (cIntMul (5, 0) (X 5 j)))
              (cIntMul (0, 0) (X 6 j)) = cIntScale 5 (X 5 j)
            rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
                cInt_mul_zero_left, cInt_mul_zero_left, cIntMul_scalar,
                cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add,
                cInt_zero_add, cInt_add_zero]
          | succ i5 => cases i5 with
            | zero =>
              unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
              change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
                (cIntMul (0, 0) (X 0 j))) (cIntMul (0, 0) (X 1 j))) (cIntMul (0, 0) (X 2 j)))
                (cIntMul (0, 0) (X 3 j))) (cIntMul (0, 0) (X 4 j))) (cIntMul (0, 0) (X 5 j)))
                (cIntMul (6, 0) (X 6 j)) = cIntScale 6 (X 6 j)
              rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
                  cInt_mul_zero_left, cInt_mul_zero_left, cIntMul_scalar,
                  cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add,
                  cInt_zero_add, cInt_zero_add]
            | succ i6 => cases i6 with
              | zero =>
                unfold matMul7 matMulN sumN Jp_3 jpLeftSpec
                change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
                  (cIntMul (0, 0) (X 0 j))) (cIntMul (0, 0) (X 1 j))) (cIntMul (0, 0) (X 2 j)))
                  (cIntMul (0, 0) (X 3 j))) (cIntMul (0, 0) (X 4 j))) (cIntMul (0, 0) (X 5 j)))
                  (cIntMul (0, 0) (X 6 j)) = (0, 0)
                rw [cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left,
                    cInt_mul_zero_left, cInt_mul_zero_left, cInt_mul_zero_left]
                rfl
              | succ _ =>
                exact False.elim (my_not_succ_le_zero
                  (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                    (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                      (my_pred_le_pred hi))))))))

private theorem matMul7_Jp_right (X : Mat7) (i j : Nat) (hj : j < 7) :
    matMul7 X Jp_3 i j = jpRightSpec X i j := by
  cases j with
  | zero =>
    unfold matMul7 matMulN sumN Jp_3 jpRightSpec
    change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
      (cIntMul (X i 0) (0, 0))) (cIntMul (X i 1) (0, 0))) (cIntMul (X i 2) (0, 0)))
      (cIntMul (X i 3) (0, 0))) (cIntMul (X i 4) (0, 0))) (cIntMul (X i 5) (0, 0)))
      (cIntMul (X i 6) (0, 0)) = (0, 0)
    rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
        cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right]
    rfl
  | succ j1 => cases j1 with
    | zero =>
      unfold matMul7 matMulN sumN Jp_3 jpRightSpec
      change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
        (cIntMul (X i 0) (1, 0))) (cIntMul (X i 1) (0, 0))) (cIntMul (X i 2) (0, 0)))
        (cIntMul (X i 3) (0, 0))) (cIntMul (X i 4) (0, 0))) (cIntMul (X i 5) (0, 0)))
        (cIntMul (X i 6) (0, 0)) = X i 0
      rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
          cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_one_right,
          cInt_zero_add, cInt_add_zero, cInt_add_zero, cInt_add_zero, cInt_add_zero,
          cInt_add_zero, cInt_add_zero]
    | succ j2 => cases j2 with
      | zero =>
        unfold matMul7 matMulN sumN Jp_3 jpRightSpec
        change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
          (cIntMul (X i 0) (0, 0))) (cIntMul (X i 1) (2, 0))) (cIntMul (X i 2) (0, 0)))
          (cIntMul (X i 3) (0, 0))) (cIntMul (X i 4) (0, 0))) (cIntMul (X i 5) (0, 0)))
          (cIntMul (X i 6) (0, 0)) = cIntScale 2 (X i 1)
        rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
            cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_comm (X i 1) (2, 0), cIntMul_scalar,
            cInt_zero_add, cInt_zero_add, cInt_add_zero, cInt_add_zero, cInt_add_zero,
            cInt_add_zero, cInt_add_zero]
      | succ j3 => cases j3 with
        | zero =>
          unfold matMul7 matMulN sumN Jp_3 jpRightSpec
          change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
            (cIntMul (X i 0) (0, 0))) (cIntMul (X i 1) (0, 0))) (cIntMul (X i 2) (3, 0)))
            (cIntMul (X i 3) (0, 0))) (cIntMul (X i 4) (0, 0))) (cIntMul (X i 5) (0, 0)))
            (cIntMul (X i 6) (0, 0)) = cIntScale 3 (X i 2)
          rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
              cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_comm (X i 2) (3, 0), cIntMul_scalar,
              cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_add_zero, cInt_add_zero,
              cInt_add_zero, cInt_add_zero]
        | succ j4 => cases j4 with
          | zero =>
            unfold matMul7 matMulN sumN Jp_3 jpRightSpec
            change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
              (cIntMul (X i 0) (0, 0))) (cIntMul (X i 1) (0, 0))) (cIntMul (X i 2) (0, 0)))
              (cIntMul (X i 3) (4, 0))) (cIntMul (X i 4) (0, 0))) (cIntMul (X i 5) (0, 0)))
              (cIntMul (X i 6) (0, 0)) = cIntScale 4 (X i 3)
            rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
                cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_comm (X i 3) (4, 0), cIntMul_scalar,
                cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_add_zero,
                cInt_add_zero, cInt_add_zero]
          | succ j5 => cases j5 with
            | zero =>
              unfold matMul7 matMulN sumN Jp_3 jpRightSpec
              change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
                (cIntMul (X i 0) (0, 0))) (cIntMul (X i 1) (0, 0))) (cIntMul (X i 2) (0, 0)))
                (cIntMul (X i 3) (0, 0))) (cIntMul (X i 4) (5, 0))) (cIntMul (X i 5) (0, 0)))
                (cIntMul (X i 6) (0, 0)) = cIntScale 5 (X i 4)
              rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
                  cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_comm (X i 4) (5, 0), cIntMul_scalar,
                  cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add,
                  cInt_add_zero, cInt_add_zero]
            | succ j6 => cases j6 with
              | zero =>
                unfold matMul7 matMulN sumN Jp_3 jpRightSpec
                change cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (cIntAdd (0, 0)
                  (cIntMul (X i 0) (0, 0))) (cIntMul (X i 1) (0, 0))) (cIntMul (X i 2) (0, 0)))
                  (cIntMul (X i 3) (0, 0))) (cIntMul (X i 4) (0, 0))) (cIntMul (X i 5) (6, 0)))
                  (cIntMul (X i 6) (0, 0)) = cIntScale 6 (X i 5)
                rw [cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_zero_right,
                    cInt_mul_zero_right, cInt_mul_zero_right, cInt_mul_comm (X i 5) (6, 0), cIntMul_scalar,
                    cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add, cInt_zero_add,
                    cInt_zero_add, cInt_add_zero]
              | succ _ =>
                exact False.elim (my_not_succ_le_zero
                  (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                    (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                      (my_pred_le_pred hj))))))))

private theorem adJp_mat_eq_fast (X : Mat7) (i j : Nat) (hi : i < 7) (hj : j < 7) :
    matSub7 (matMul7 Jp_3 X) (matMul7 X Jp_3) i j = adJpFast X i j := by
  unfold matSub7 adJpFast
  rw [matMul7_Jp_left X i j hi, matMul7_Jp_right X i j hj]

private noncomputable def findNzRow (A : Mat7) (i : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | j + 1 => bcond (myCIntEq (A i j) (0, 0)) (findNzRow A i j) (some (i, j))

private theorem findNzRow_spec (A : Mat7) (i : Nat) :
    ∀ n r c, findNzRow A i n = some (r, c) → A r c ≠ (0, 0)
  | 0, _, _, h => by cases h
  | j + 1, r, c, h => by
    unfold findNzRow at h
    cases hb : myCIntEq (A i j) (0, 0)
    · rw [hb] at h
      change some (i, j) = some (r, c) at h
      injection h with hp
      have hr : i = r := congrArg Prod.fst hp
      have hc : j = c := congrArg Prod.snd hp
      rw [← hr, ← hc]
      intro hz; rw [hz] at hb
      exact false_ne_true_elim hb.symm
    · rw [hb] at h
      change findNzRow A i j = some (r, c) at h
      exact findNzRow_spec A i j r c h

private noncomputable def findNzMat (A : Mat7) : Nat → Option (Nat × Nat)
  | 0 => none
  | i + 1 =>
    match findNzRow A i 7 with
    | some p => some p
    | none => findNzMat A i

private theorem findNzMat_spec (A : Mat7) :
    ∀ n r c, findNzMat A n = some (r, c) → A r c ≠ (0, 0)
  | 0, _, _, h => by cases h
  | i + 1, r, c, h => by
    unfold findNzMat at h
    cases hf : findNzRow A i 7 with
    | some p =>
      rw [hf] at h
      cases p with | mk pr pc =>
      change some (pr, pc) = some (r, c) at h
      injection h with hp
      have hr : pr = r := congrArg Prod.fst hp
      have hc : pc = c := congrArg Prod.snd hp
      rw [← hr, ← hc]
      exact findNzRow_spec A i 7 pr pc hf
    | none =>
      rw [hf] at h
      exact findNzMat_spec A i r c h

private noncomputable def mat7Proportional (A B : Mat7) : Bool :=
  match findNzMat A 7 with
  | none => false
  | some (r, c) =>
    let a0 := A r c
    let b0 := B r c
    myAnd (!(myCIntEq b0 (0, 0)))
      (checkNatLt 7 (fun i => checkNatLt 7 (fun j =>
        myCIntEq (cIntMul (A i j) b0) (cIntMul a0 (B i j)))))

private theorem mat7Proportional_sound (A B : Mat7) (h : mat7Proportional A B = true) :
    ∃ a0 b0 : CInt, a0 ≠ (0, 0) ∧ b0 ≠ (0, 0) ∧
      ∀ i j, i < 7 → j < 7 → cIntMul (A i j) b0 = cIntMul a0 (B i j) := by
  unfold mat7Proportional at h
  cases hf : findNzMat A 7 with
  | none => rw [hf] at h; exact False.elim (false_ne_true_elim h)
  | some p =>
    cases p with | mk r c =>
    rw [hf] at h
    have ha0 : A r c ≠ (0, 0) := findNzMat_spec A 7 r c hf
    have hb0_b : (!(myCIntEq (B r c) (0, 0))) = true := and_true_left h
    have hb0 : B r c ≠ (0, 0) := by
      intro hz; rw [hz] at hb0_b; exact false_ne_true_elim hb0_b
    have hchk : ∀ i j, i < 7 → j < 7 → cIntMul (A i j) (B r c) = cIntMul (A r c) (B i j) :=
      fun i j hi hj => myCIntEq_sound _ _
        (checkNatLt_sound 7 _ (checkNatLt_sound 7 _ (and_true_right h) i hi) j hj)
    exact ⟨A r c, B r c, ha0, hb0, hchk⟩

private noncomputable def checkChain (s : Nat) : Bool :=
  myAnd
    (checkNatLt (2 * s) (fun k =>
      let d := (s : Int) - (k : Int)
      mat7Proportional (adJpFast (adjBasisVec s d)) (adjBasisVec s (d - 1))))
    (check77 (adJpFast (adjBasisVec s (-(s : Int)))) (fun _ _ => (0, 0)))

theorem adJp_jordan_chains_certified :
    (adj_m6.length + adj_m5.length + adj_m4.length + adj_m3.length + adj_m2.length +
     adj_m1.length + adj_p0.length + adj_p1.length + adj_p2.length + adj_p3.length +
     adj_p4.length + adj_p5.length + adj_p6.length = 49) ∧
    (fullRankIntMat adj_m6 = true ∧ fullRankIntMat adj_m5 = true ∧ fullRankIntMat adj_m4 = true ∧
     fullRankIntMat adj_m3 = true ∧ fullRankIntMat adj_m2 = true ∧ fullRankIntMat adj_m1 = true ∧
     fullRankIntMat adj_p0 = true ∧ fullRankIntMat adj_p1 = true ∧ fullRankIntMat adj_p2 = true ∧
     fullRankIntMat adj_p3 = true ∧ fullRankIntMat adj_p4 = true ∧ fullRankIntMat adj_p5 = true ∧
     fullRankIntMat adj_p6 = true) ∧
    (∀ s : Nat, s < 7 →
      (∀ k : Nat, k < 2 * s →
        let d := (s : Int) - (k : Int)
        ∃ c1 c2 : CInt, c1 ≠ (0, 0) ∧ c2 ≠ (0, 0) ∧
          ∀ i j, i < 7 → j < 7 →
            cIntMul (matSub7 (matMul7 Jp_3 (adjBasisVec s d))
                             (matMul7 (adjBasisVec s d) Jp_3) i j) c2 =
            cIntMul c1 (adjBasisVec s (d - 1) i j)) ∧
      (∀ i j, i < 7 → j < 7 →
        matSub7 (matMul7 Jp_3 (adjBasisVec s (-(s : Int))))
                (matMul7 (adjBasisVec s (-(s : Int))) Jp_3) i j = (0, 0))) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  have hall : checkNatLt 7 checkChain = true := rfl
  intro s hs
  have hchain : checkChain s = true := checkNatLt_sound 7 checkChain hall s hs
  refine ⟨?_, ?_⟩
  · intro k hk
    have hstep := checkNatLt_sound (2 * s) _ (and_true_left hchain) k hk
    rcases mat7Proportional_sound _ _ hstep with ⟨c1, c2, hc1, hc2, hprop⟩
    refine ⟨c1, c2, hc1, hc2, ?_⟩
    intro i j hi hj
    rw [adJp_mat_eq_fast _ i j hi hj]
    exact hprop i j hi hj
  · intro i j hi hj
    rw [adJp_mat_eq_fast _ i j hi hj]
    exact check77_sound (adJpFast (adjBasisVec s (-(s : Int)))) (fun _ _ => (0, 0))
      (and_true_right hchain) i j hi hj

/-! ## 4. §8.3 Discrete-to-Continuum Weld (Feshbach Projection Algebra) -/

theorem feshbach_block_inverse_algebra
    (c d : Int)
    (A Vd V B Rc S Gd : Nat → Nat → CInt)
    (nd nc : Nat)
    (_hB : ∀ i j, matMulN nc B Rc i j = bcond (Nat.beq i j) (c, 0) (0, 0))
    (hS_def : ∀ i j, S i j =
      cIntSub (cIntScale c (A i j))
              (sumN nc (fun k => cIntMul (Vd i k) (sumN nc (fun m => cIntMul (Rc k m) (V m j))))))
    (hS_inv : ∀ i j, matMulN nd S Gd i j = bcond (Nat.beq i j) (d, 0) (0, 0))
    (i j : Nat) (_hi : i < nd) (hj : j < nd) :
    cIntSub
      (matMulN nd A (fun r s => cIntScale (c * c) (Gd r s)) i j)
      (sumN nc (fun k => cIntMul (Vd i k)
        (sumN nd (fun m => cIntMul (cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k m)) (matId7 m j))))) =
      bcond (Nat.beq i j) (cIntScale (c * d) (1, 0)) (0, 0) := by
  let W : Nat → Nat → CInt := fun r s =>
    sumN nc (fun k => cIntMul (Vd r k) (sumN nc (fun m => cIntMul (Rc k m) (V m s))))
  have h1 : matMulN nd A (fun r s => cIntScale (c * c) (Gd r s)) i j =
      cIntScale c (matMulN nd (fun r s => cIntScale c (A r s)) Gd i j) := by
    rw [matMulN_scale_right nd (c * c) A Gd i j,
        matMulN_scale_left nd c A Gd i j,
        cIntScale_scale c c (matMulN nd A Gd i j)]
  have h2 : sumN nc (fun k => cIntMul (Vd i k)
      (sumN nd (fun m => cIntMul (cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k m)) (matId7 m j)))) =
      cIntScale c (matMulN nd W Gd i j) := by
    have hdelta : ∀ k,
        sumN nd (fun m => cIntMul (cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k m)) (matId7 m j)) =
        cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k j) := by
      intro k
      unfold matId7
      exact sumN_delta_right nd (fun m => cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k m)) j hj
    have hinner :
        sumN nc (fun k => cIntMul (Vd i k)
          (sumN nd (fun m => cIntMul (cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k m)) (matId7 m j)))) =
        sumN nc (fun k => cIntMul (Vd i k) (cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k j))) :=
      sumN_congr nc _ _ (fun k => by rw [hdelta k])
    rw [hinner]
    have hpull : sumN nc (fun k => cIntMul (Vd i k) (cIntScale c (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k j))) =
        cIntScale c (sumN nc (fun k => cIntMul (Vd i k) (matMulN nc Rc (fun u v => matMulN nd V Gd u v) k j))) := by
      rw [← sumN_scale]
      apply sumN_congr; intro k
      exact cIntScale_mul_right c (Vd i k) _
    rw [hpull]
    apply congrArg (cIntScale c)
    unfold matMulN W
    have hl :
        sumN nc (fun k => cIntMul (Vd i k) (sumN nc (fun m => cIntMul (Rc k m) (sumN nd (fun r => cIntMul (V m r) (Gd r j)))))) =
        sumN nc (fun k => sumN nc (fun m => sumN nd (fun r =>
          cIntMul (Vd i k) (cIntMul (Rc k m) (cIntMul (V m r) (Gd r j)))))) := by
      apply sumN_congr; intro k
      rw [← sumN_mul_left]
      apply sumN_congr; intro m
      rw [← sumN_mul_left, ← sumN_mul_left]
    have hr :
        sumN nd (fun r => cIntMul (sumN nc (fun k => cIntMul (Vd i k) (sumN nc (fun m => cIntMul (Rc k m) (V m r))))) (Gd r j)) =
        sumN nd (fun r => sumN nc (fun k => sumN nc (fun m =>
          cIntMul (Vd i k) (cIntMul (Rc k m) (cIntMul (V m r) (Gd r j)))))) := by
      apply sumN_congr; intro r
      rw [← sumN_mul_right]
      apply sumN_congr; intro k
      rw [cInt_mul_assoc, ← sumN_mul_right, ← sumN_mul_left]
      apply sumN_congr; intro m
      rw [cInt_mul_assoc]
    rw [hl, hr]
    rw [sumN_swap nc nc (fun k m => sumN nd (fun r => cIntMul (Vd i k) (cIntMul (Rc k m) (cIntMul (V m r) (Gd r j)))))]
    have hsw1 :
        sumN nc (fun m => sumN nc (fun k => sumN nd (fun r =>
          cIntMul (Vd i k) (cIntMul (Rc k m) (cIntMul (V m r) (Gd r j)))))) =
        sumN nc (fun m => sumN nd (fun r => sumN nc (fun k =>
          cIntMul (Vd i k) (cIntMul (Rc k m) (cIntMul (V m r) (Gd r j)))))) := by
      apply sumN_congr; intro m
      exact sumN_swap nc nd _
    rw [hsw1, sumN_swap nc nd _]
    apply sumN_congr; intro r
    exact sumN_swap nc nc _
  rw [h1, h2, ← cIntScale_sub, ← matMulN_sub_left nd (fun r s => cIntScale c (A r s)) W Gd i j]
  have hS_eq : matMulN nd (fun r s => cIntSub (cIntScale c (A r s)) (W r s)) Gd i j = matMulN nd S Gd i j := by
    unfold matMulN
    apply sumN_congr; intro r
    change cIntMul (cIntSub (cIntScale c (A i r)) (W i r)) (Gd r j) = cIntMul (S i r) (Gd r j)
    rw [← hS_def i r]
  rw [hS_eq, hS_inv i j]
  cases Nat.beq i j
  · change cIntScale c (0, 0) = (0, 0); exact cIntScale_zero_vec c
  · change (c * d, c * 0) = (c * d * 1, c * d * 0)
    rw [my_int_mul_zero c, my_int_mul_zero (c * d), my_int_mul_one (c * d)]

/-! ## 5. §8.4 Dimension 7 and the 49-element Weyl-Heisenberg Frame -/

abbrev Zeta7 := Int × Int × Int × Int × Int × Int

private def z7Zero : Zeta7 := (0, 0, 0, 0, 0, 0)
private def z7One  : Zeta7 := (1, 0, 0, 0, 0, 0)

def z7Add (a b : Zeta7) : Zeta7 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
   a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

def z7Neg (a : Zeta7) : Zeta7 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2.1, -a.2.2.2.2.2)

def z7Sub (a b : Zeta7) : Zeta7 := z7Add a (z7Neg b)

def z7Scale (s : Int) (a : Zeta7) : Zeta7 :=
  (s * a.1, s * a.2.1, s * a.2.2.1, s * a.2.2.2.1, s * a.2.2.2.2.1, s * a.2.2.2.2.2)

def z7MulZeta (a : Zeta7) : Zeta7 :=
  (-a.2.2.2.2.2, a.1 - a.2.2.2.2.2, a.2.1 - a.2.2.2.2.2,
   a.2.2.1 - a.2.2.2.2.2, a.2.2.2.1 - a.2.2.2.2.2, a.2.2.2.2.1 - a.2.2.2.2.2)

def z7Pow (n : Nat) : Zeta7 :=
  match n % 7 with
  | 0 => (1, 0, 0, 0, 0, 0)
  | 1 => (0, 1, 0, 0, 0, 0)
  | 2 => (0, 0, 1, 0, 0, 0)
  | 3 => (0, 0, 0, 1, 0, 0)
  | 4 => (0, 0, 0, 0, 1, 0)
  | 5 => (0, 0, 0, 0, 0, 1)
  | _ => (-1, -1, -1, -1, -1, -1)

def z7Conj (a : Zeta7) : Zeta7 :=
  (a.1 - a.2.1, -a.2.1, a.2.2.2.2.2 - a.2.1,
   a.2.2.2.2.1 - a.2.1, a.2.2.2.1 - a.2.1, a.2.2.1 - a.2.1)

def z7Mul (a b : Zeta7) : Zeta7 :=
  let b1 := z7MulZeta b
  let b2 := z7MulZeta b1
  let b3 := z7MulZeta b2
  let b4 := z7MulZeta b3
  let b5 := z7MulZeta b4
  z7Add (z7Scale a.1 b)
    (z7Add (z7Scale a.2.1 b1)
      (z7Add (z7Scale a.2.2.1 b2)
        (z7Add (z7Scale a.2.2.2.1 b3)
          (z7Add (z7Scale a.2.2.2.2.1 b4)
                 (z7Scale a.2.2.2.2.2 b5)))))

def z7Sum7 (f : Nat → Zeta7) : Zeta7 :=
  (List.range 7).foldl (fun acc k => z7Add acc (f k)) (0, 0, 0, 0, 0, 0)

private noncomputable def myZ7Eq (a b : Zeta7) : Bool :=
  myAnd (myAnd (myAnd (myAnd (myAnd (myIntEq a.1 b.1) (myIntEq a.2.1 b.2.1))
    (myIntEq a.2.2.1 b.2.2.1)) (myIntEq a.2.2.2.1 b.2.2.2.1))
    (myIntEq a.2.2.2.2.1 b.2.2.2.2.1)) (myIntEq a.2.2.2.2.2 b.2.2.2.2.2)

private theorem myZ7Eq_sound (a b : Zeta7) (h : myZ7Eq a b = true) : a = b := by
  have h5 := myIntEq_sound _ _ (and_true_right h)
  have h04 := and_true_left h
  have h4 := myIntEq_sound _ _ (and_true_right h04)
  have h03 := and_true_left h04
  have h3 := myIntEq_sound _ _ (and_true_right h03)
  have h02 := and_true_left h03
  have h2 := myIntEq_sound _ _ (and_true_right h02)
  have h01 := and_true_left h02
  have h1 := myIntEq_sound _ _ (and_true_right h01)
  have h0 := myIntEq_sound _ _ (and_true_left h01)
  exact prod_mk_eq h0 (prod_mk_eq h1 (prod_mk_eq h2 (prod_mk_eq h3 (prod_mk_eq h4 h5))))

private theorem z7Add_zero_left (a : Zeta7) : z7Add z7Zero a = a := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Add z7Zero
  rw [my_int_zero_add a0, my_int_zero_add a1, my_int_zero_add a2,
      my_int_zero_add a3, my_int_zero_add a4, my_int_zero_add a5]

private theorem z7Add_zero_right (a : Zeta7) : z7Add a z7Zero = a := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Add z7Zero
  rw [my_int_add_zero a0, my_int_add_zero a1, my_int_add_zero a2,
      my_int_add_zero a3, my_int_add_zero a4, my_int_add_zero a5]

private theorem z7Add_comm (a b : Zeta7) : z7Add a b = z7Add b a := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  cases b with | mk b0 s1 => cases s1 with | mk b1 s2 =>
  cases s2 with | mk b2 s3 => cases s3 with | mk b3 s4 =>
  cases s4 with | mk b4 b5 =>
  unfold z7Add
  rw [my_int_add_comm a0 b0, my_int_add_comm a1 b1, my_int_add_comm a2 b2,
      my_int_add_comm a3 b3, my_int_add_comm a4 b4, my_int_add_comm a5 b5]

private theorem z7Add_assoc (a b c : Zeta7) :
    z7Add (z7Add a b) c = z7Add a (z7Add b c) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  cases b with | mk b0 s1 => cases s1 with | mk b1 s2 =>
  cases s2 with | mk b2 s3 => cases s3 with | mk b3 s4 =>
  cases s4 with | mk b4 b5 =>
  cases c with | mk c0 t1 => cases t1 with | mk c1 t2 =>
  cases t2 with | mk c2 t3 => cases t3 with | mk c3 t4 =>
  cases t4 with | mk c4 c5 =>
  unfold z7Add
  rw [my_int_add_assoc a0 b0 c0, my_int_add_assoc a1 b1 c1, my_int_add_assoc a2 b2 c2,
      my_int_add_assoc a3 b3 c3, my_int_add_assoc a4 b4 c4, my_int_add_assoc a5 b5 c5]

private theorem z7_swap4 (a b c d : Zeta7) :
    z7Add (z7Add a b) (z7Add c d) = z7Add (z7Add a c) (z7Add b d) := by
  rw [z7Add_assoc a b (z7Add c d), ← z7Add_assoc b c d, z7Add_comm b c,
      z7Add_assoc c b d, ← z7Add_assoc a c (z7Add b d)]

private theorem z7Add_neg_self (a : Zeta7) : z7Add a (z7Neg a) = z7Zero := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Add z7Neg z7Zero
  rw [my_int_add_neg_self a0, my_int_add_neg_self a1, my_int_add_neg_self a2,
      my_int_add_neg_self a3, my_int_add_neg_self a4, my_int_add_neg_self a5]

private theorem z7Scale_zero (a : Zeta7) : z7Scale 0 a = z7Zero := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Scale z7Zero
  rw [my_int_mul_comm 0 a0, my_int_mul_zero a0,
      my_int_mul_comm 0 a1, my_int_mul_zero a1,
      my_int_mul_comm 0 a2, my_int_mul_zero a2,
      my_int_mul_comm 0 a3, my_int_mul_zero a3,
      my_int_mul_comm 0 a4, my_int_mul_zero a4,
      my_int_mul_comm 0 a5, my_int_mul_zero a5]

private theorem z7Scale_zero_vec (s : Int) : z7Scale s z7Zero = z7Zero := by
  unfold z7Scale z7Zero
  rw [my_int_mul_zero s]

private theorem z7Scale_one (a : Zeta7) : z7Scale 1 a = a := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Scale
  rw [my_int_one_mul a0, my_int_one_mul a1, my_int_one_mul a2,
      my_int_one_mul a3, my_int_one_mul a4, my_int_one_mul a5]

private theorem z7Scale_add (s : Int) (a b : Zeta7) :
    z7Scale s (z7Add a b) = z7Add (z7Scale s a) (z7Scale s b) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  cases b with | mk b0 s1 => cases s1 with | mk b1 s2 =>
  cases s2 with | mk b2 s3 => cases s3 with | mk b3 s4 =>
  cases s4 with | mk b4 b5 =>
  unfold z7Scale z7Add
  rw [my_int_mul_add s a0 b0, my_int_mul_add s a1 b1, my_int_mul_add s a2 b2,
      my_int_mul_add s a3 b3, my_int_mul_add s a4 b4, my_int_mul_add s a5 b5]

private theorem z7Add_scale (s t : Int) (a : Zeta7) :
    z7Scale (s + t) a = z7Add (z7Scale s a) (z7Scale t a) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Scale z7Add
  rw [my_int_add_mul s t a0, my_int_add_mul s t a1, my_int_add_mul s t a2,
      my_int_add_mul s t a3, my_int_add_mul s t a4, my_int_add_mul s t a5]

private theorem z7Scale_scale (s t : Int) (a : Zeta7) :
    z7Scale s (z7Scale t a) = z7Scale (s * t) a := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Scale
  rw [my_int_mul_assoc s t a0, my_int_mul_assoc s t a1, my_int_mul_assoc s t a2,
      my_int_mul_assoc s t a3, my_int_mul_assoc s t a4, my_int_mul_assoc s t a5]

private theorem z7Scale_neg (s : Int) (a : Zeta7) : z7Scale (-s) a = z7Neg (z7Scale s a) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Scale z7Neg
  rw [my_int_neg_mul s a0, my_int_neg_mul s a1, my_int_neg_mul s a2,
      my_int_neg_mul s a3, my_int_neg_mul s a4, my_int_neg_mul s a5]

private theorem z7Scale_neg_vec (s : Int) (a : Zeta7) : z7Scale s (z7Neg a) = z7Neg (z7Scale s a) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Scale z7Neg
  rw [my_int_mul_neg s a0, my_int_mul_neg s a1, my_int_mul_neg s a2,
      my_int_mul_neg s a3, my_int_mul_neg s a4, my_int_mul_neg s a5]

private theorem z7MulZeta_add (a b : Zeta7) :
    z7MulZeta (z7Add a b) = z7Add (z7MulZeta a) (z7MulZeta b) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  cases b with | mk b0 s1 => cases s1 with | mk b1 s2 =>
  cases s2 with | mk b2 s3 => cases s3 with | mk b3 s4 =>
  cases s4 with | mk b4 b5 =>
  unfold z7MulZeta z7Add
  rw [my_int_neg_add a5 b5,
      my_int_add_sub_add a0 b0 a5 b5, my_int_add_sub_add a1 b1 a5 b5,
      my_int_add_sub_add a2 b2 a5 b5, my_int_add_sub_add a3 b3 a5 b5,
      my_int_add_sub_add a4 b4 a5 b5]

private theorem z7MulZeta_scale (s : Int) (a : Zeta7) :
    z7MulZeta (z7Scale s a) = z7Scale s (z7MulZeta a) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7MulZeta z7Scale
  rw [my_int_mul_neg s a5,
      my_int_mul_sub s a0 a5, my_int_mul_sub s a1 a5,
      my_int_mul_sub s a2 a5, my_int_mul_sub s a3 a5,
      my_int_mul_sub s a4 a5]

private theorem z7Mul_zero_right (a : Zeta7) : z7Mul a z7Zero = z7Zero := by
  have hL : z7Mul a z7Zero =
      z7Add (z7Scale a.1 z7Zero)
        (z7Add (z7Scale a.2.1 (z7MulZeta z7Zero))
          (z7Add (z7Scale a.2.2.1 (z7MulZeta (z7MulZeta z7Zero)))
            (z7Add (z7Scale a.2.2.2.1 (z7MulZeta (z7MulZeta (z7MulZeta z7Zero))))
              (z7Add (z7Scale a.2.2.2.2.1 (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta z7Zero)))))
                     (z7Scale a.2.2.2.2.2 (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta z7Zero)))))))))) := rfl
  rw [hL]
  have h1 : z7MulZeta z7Zero = z7Zero := rfl
  repeat rw [h1]
  repeat rw [z7Scale_zero_vec]
  rfl

private theorem z7Mul_zero_left (b : Zeta7) : z7Mul z7Zero b = z7Zero := by
  unfold z7Mul z7Zero; dsimp only
  rw [z7Scale_zero, z7Scale_zero, z7Scale_zero, z7Scale_zero, z7Scale_zero, z7Scale_zero]
  rfl

private theorem z7Mul_add_left (a b c : Zeta7) :
    z7Mul (z7Add a b) c = z7Add (z7Mul a c) (z7Mul b c) := by
  unfold z7Mul; dsimp only
  change z7Add (z7Scale (a.1 + b.1) c)
    (z7Add (z7Scale (a.2.1 + b.2.1) (z7MulZeta c))
      (z7Add (z7Scale (a.2.2.1 + b.2.2.1) (z7MulZeta (z7MulZeta c)))
        (z7Add (z7Scale (a.2.2.2.1 + b.2.2.2.1) (z7MulZeta (z7MulZeta (z7MulZeta c))))
          (z7Add (z7Scale (a.2.2.2.2.1 + b.2.2.2.2.1) (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta c)))))
                 (z7Scale (a.2.2.2.2.2 + b.2.2.2.2.2) (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta c)))))))))) = _
  rw [z7Add_scale a.1 b.1, z7Add_scale a.2.1 b.2.1, z7Add_scale a.2.2.1 b.2.2.1,
      z7Add_scale a.2.2.2.1 b.2.2.2.1, z7Add_scale a.2.2.2.2.1 b.2.2.2.2.1,
      z7Add_scale a.2.2.2.2.2 b.2.2.2.2.2]
  rw [z7_swap4 (z7Scale a.2.2.2.2.1 _) (z7Scale b.2.2.2.2.1 _) (z7Scale a.2.2.2.2.2 _) (z7Scale b.2.2.2.2.2 _),
      z7_swap4 (z7Scale a.2.2.2.1 _) (z7Scale b.2.2.2.1 _) _ _,
      z7_swap4 (z7Scale a.2.2.1 _) (z7Scale b.2.2.1 _) _ _,
      z7_swap4 (z7Scale a.2.1 _) (z7Scale b.2.1 _) _ _,
      z7_swap4 (z7Scale a.1 _) (z7Scale b.1 _) _ _]

private theorem z7Mul_add_right (a b c : Zeta7) :
    z7Mul a (z7Add b c) = z7Add (z7Mul a b) (z7Mul a c) := by
  unfold z7Mul; dsimp only
  rw [z7MulZeta_add b c,
      z7MulZeta_add (z7MulZeta b) (z7MulZeta c),
      z7MulZeta_add (z7MulZeta (z7MulZeta b)) (z7MulZeta (z7MulZeta c)),
      z7MulZeta_add (z7MulZeta (z7MulZeta (z7MulZeta b))) (z7MulZeta (z7MulZeta (z7MulZeta c))),
      z7MulZeta_add (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b)))) (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta c))))]
  rw [z7Scale_add a.1 b c, z7Scale_add a.2.1 _ _, z7Scale_add a.2.2.1 _ _,
      z7Scale_add a.2.2.2.1 _ _, z7Scale_add a.2.2.2.2.1 _ _, z7Scale_add a.2.2.2.2.2 _ _]
  rw [z7_swap4 (z7Scale a.2.2.2.2.1 _) (z7Scale a.2.2.2.2.1 _) (z7Scale a.2.2.2.2.2 _) (z7Scale a.2.2.2.2.2 _),
      z7_swap4 (z7Scale a.2.2.2.1 _) (z7Scale a.2.2.2.1 _) _ _,
      z7_swap4 (z7Scale a.2.2.1 _) (z7Scale a.2.2.1 _) _ _,
      z7_swap4 (z7Scale a.2.1 _) (z7Scale a.2.1 _) _ _,
      z7_swap4 (z7Scale a.1 b) (z7Scale a.1 c) _ _]

private theorem z7Mul_scale_left (s : Int) (a b : Zeta7) :
    z7Mul (z7Scale s a) b = z7Scale s (z7Mul a b) := by
  unfold z7Mul; dsimp only
  change z7Add (z7Scale (s * a.1) b)
    (z7Add (z7Scale (s * a.2.1) (z7MulZeta b))
      (z7Add (z7Scale (s * a.2.2.1) (z7MulZeta (z7MulZeta b)))
        (z7Add (z7Scale (s * a.2.2.2.1) (z7MulZeta (z7MulZeta (z7MulZeta b))))
          (z7Add (z7Scale (s * a.2.2.2.2.1) (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b)))))
                 (z7Scale (s * a.2.2.2.2.2) (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b)))))))))) = _
  rw [← z7Scale_scale s a.1, ← z7Scale_scale s a.2.1, ← z7Scale_scale s a.2.2.1,
      ← z7Scale_scale s a.2.2.2.1, ← z7Scale_scale s a.2.2.2.2.1, ← z7Scale_scale s a.2.2.2.2.2]
  rw [← z7Scale_add, ← z7Scale_add, ← z7Scale_add, ← z7Scale_add, ← z7Scale_add]

private theorem z7Mul_scale_right (s : Int) (a b : Zeta7) :
    z7Mul a (z7Scale s b) = z7Scale s (z7Mul a b) := by
  unfold z7Mul; dsimp only
  rw [z7MulZeta_scale s b,
      z7MulZeta_scale s (z7MulZeta b),
      z7MulZeta_scale s (z7MulZeta (z7MulZeta b)),
      z7MulZeta_scale s (z7MulZeta (z7MulZeta (z7MulZeta b))),
      z7MulZeta_scale s (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b))))]
  rw [z7Scale_scale a.1 s, z7Scale_scale a.2.1 s, z7Scale_scale a.2.2.1 s,
      z7Scale_scale a.2.2.2.1 s, z7Scale_scale a.2.2.2.2.1 s, z7Scale_scale a.2.2.2.2.2 s,
      my_int_mul_comm a.1 s, my_int_mul_comm a.2.1 s, my_int_mul_comm a.2.2.1 s,
      my_int_mul_comm a.2.2.2.1 s, my_int_mul_comm a.2.2.2.2.1 s, my_int_mul_comm a.2.2.2.2.2 s,
      ← z7Scale_scale s a.1, ← z7Scale_scale s a.2.1, ← z7Scale_scale s a.2.2.1,
      ← z7Scale_scale s a.2.2.2.1, ← z7Scale_scale s a.2.2.2.2.1, ← z7Scale_scale s a.2.2.2.2.2]
  rw [← z7Scale_add, ← z7Scale_add, ← z7Scale_add, ← z7Scale_add, ← z7Scale_add]

private theorem z7Mul_one_right (a : Zeta7) : z7Mul a z7One = a := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  have hb1 : z7MulZeta z7One = ((0, 1, 0, 0, 0, 0) : Zeta7) := rfl
  have hb2 : z7MulZeta ((0, 1, 0, 0, 0, 0) : Zeta7) = ((0, 0, 1, 0, 0, 0) : Zeta7) := rfl
  have hb3 : z7MulZeta ((0, 0, 1, 0, 0, 0) : Zeta7) = ((0, 0, 0, 1, 0, 0) : Zeta7) := rfl
  have hb4 : z7MulZeta ((0, 0, 0, 1, 0, 0) : Zeta7) = ((0, 0, 0, 0, 1, 0) : Zeta7) := rfl
  have hb5 : z7MulZeta ((0, 0, 0, 0, 1, 0) : Zeta7) = ((0, 0, 0, 0, 0, 1) : Zeta7) := rfl
  unfold z7Mul; dsimp only
  rw [hb1, hb2, hb3, hb4, hb5]
  unfold z7One z7Scale z7Add; dsimp only
  rw [my_int_mul_one, my_int_mul_one, my_int_mul_one, my_int_mul_one, my_int_mul_one, my_int_mul_one]
  repeat rw [my_int_mul_zero]
  repeat (first | rw [my_int_add_zero] | rw [my_int_zero_add])

private theorem z7_decomp (a : Zeta7) :
    a = z7Add (z7Scale a.1 (z7Pow 0))
          (z7Add (z7Scale a.2.1 (z7Pow 1))
            (z7Add (z7Scale a.2.2.1 (z7Pow 2))
              (z7Add (z7Scale a.2.2.2.1 (z7Pow 3))
                (z7Add (z7Scale a.2.2.2.2.1 (z7Pow 4))
                       (z7Scale a.2.2.2.2.2 (z7Pow 5)))))) := by
  cases a with | mk a0 r1 => cases r1 with | mk a1 r2 =>
  cases r2 with | mk a2 r3 => cases r3 with | mk a3 r4 =>
  cases r4 with | mk a4 a5 =>
  unfold z7Pow z7Scale z7Add; dsimp only
  rw [my_int_mul_one, my_int_mul_one, my_int_mul_one, my_int_mul_one, my_int_mul_one, my_int_mul_one]
  repeat rw [my_int_mul_zero]
  repeat (first | rw [my_int_add_zero] | rw [my_int_zero_add])

private theorem z7_e_mul_0 (b : Zeta7) : z7Mul (z7Pow 0) b = b := by
  unfold z7Pow z7Mul; dsimp only
  repeat rw [z7Scale_zero]
  rw [z7Scale_one]
  repeat (first | rw [z7Add_zero_right] | rw [z7Add_zero_left])

private theorem z7_e_mul_1 (b : Zeta7) : z7Mul (z7Pow 1) b = z7MulZeta b := by
  unfold z7Pow z7Mul; dsimp only
  repeat rw [z7Scale_zero]
  rw [z7Scale_one]
  repeat (first | rw [z7Add_zero_right] | rw [z7Add_zero_left])

private theorem z7_e_mul_2 (b : Zeta7) : z7Mul (z7Pow 2) b = z7MulZeta (z7MulZeta b) := by
  unfold z7Pow z7Mul; dsimp only
  repeat rw [z7Scale_zero]
  rw [z7Scale_one]
  repeat (first | rw [z7Add_zero_right] | rw [z7Add_zero_left])

private theorem z7_e_mul_3 (b : Zeta7) : z7Mul (z7Pow 3) b = z7MulZeta (z7MulZeta (z7MulZeta b)) := by
  unfold z7Pow z7Mul; dsimp only
  repeat rw [z7Scale_zero]
  rw [z7Scale_one]
  repeat (first | rw [z7Add_zero_right] | rw [z7Add_zero_left])

private theorem z7_e_mul_4 (b : Zeta7) : z7Mul (z7Pow 4) b = z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b))) := by
  unfold z7Pow z7Mul; dsimp only
  repeat rw [z7Scale_zero]
  rw [z7Scale_one]
  repeat (first | rw [z7Add_zero_right] | rw [z7Add_zero_left])

private theorem z7_e_mul_5 (b : Zeta7) :
    z7Mul (z7Pow 5) b = z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b)))) := by
  unfold z7Pow z7Mul; dsimp only
  repeat rw [z7Scale_zero]
  rw [z7Scale_one]
  repeat (first | rw [z7Add_zero_right] | rw [z7Add_zero_left])

private theorem z7_sixth_basis (m : Nat) (hm : m < 6) :
    z7Mul ((-1, -1, -1, -1, -1, -1) : Zeta7) (z7Pow m) =
      z7MulZeta (z7Mul (z7Pow 5) (z7Pow m)) := by
  have hchk : checkNatLt 6 (fun m =>
      myZ7Eq (z7Mul ((-1, -1, -1, -1, -1, -1) : Zeta7) (z7Pow m))
             (z7MulZeta (z7Mul (z7Pow 5) (z7Pow m)))) = true := rfl
  exact myZ7Eq_sound _ _ (checkNatLt_sound 6 _ hchk m hm)

private theorem z7_sixth (b : Zeta7) :
    z7Mul ((-1, -1, -1, -1, -1, -1) : Zeta7) b = z7MulZeta (z7Mul (z7Pow 5) b) := by
  rw [z7_decomp b]
  repeat rw [z7Mul_add_right]
  repeat rw [z7Mul_scale_right]
  repeat rw [z7MulZeta_add]
  repeat rw [z7MulZeta_scale]
  rw [z7_sixth_basis 0 lt06, z7_sixth_basis 1 lt16, z7_sixth_basis 2 lt26,
      z7_sixth_basis 3 lt36, z7_sixth_basis 4 lt46, z7_sixth_basis 5 lt56]

private theorem z7Mul_e_zeta (k : Nat) (hk : k < 6) (b : Zeta7) :
    z7Mul (z7MulZeta (z7Pow k)) b = z7MulZeta (z7Mul (z7Pow k) b) := by
  cases k with
  | zero =>
    change z7Mul (z7Pow 1) b = z7MulZeta (z7Mul (z7Pow 0) b)
    rw [z7_e_mul_1, z7_e_mul_0]
  | succ k1 => cases k1 with
    | zero =>
      change z7Mul (z7Pow 2) b = z7MulZeta (z7Mul (z7Pow 1) b)
      rw [z7_e_mul_2, z7_e_mul_1]
    | succ k2 => cases k2 with
      | zero =>
        change z7Mul (z7Pow 3) b = z7MulZeta (z7Mul (z7Pow 2) b)
        rw [z7_e_mul_3, z7_e_mul_2]
      | succ k3 => cases k3 with
        | zero =>
          change z7Mul (z7Pow 4) b = z7MulZeta (z7Mul (z7Pow 3) b)
          rw [z7_e_mul_4, z7_e_mul_3]
        | succ k4 => cases k4 with
          | zero =>
            change z7Mul (z7Pow 5) b = z7MulZeta (z7Mul (z7Pow 4) b)
            rw [z7_e_mul_5, z7_e_mul_4]
          | succ k5 => cases k5 with
            | zero =>
              change z7Mul ((-1, -1, -1, -1, -1, -1) : Zeta7) b = z7MulZeta (z7Mul (z7Pow 5) b)
              exact z7_sixth b
            | succ _ =>
              exact False.elim (my_not_succ_le_zero
                (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                  (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred hk)))))))

private theorem z7Mul_zeta_left (a b : Zeta7) :
    z7Mul (z7MulZeta a) b = z7MulZeta (z7Mul a b) := by
  rw [z7_decomp a]
  repeat rw [z7MulZeta_add]
  repeat rw [z7MulZeta_scale]
  repeat rw [z7Mul_add_left]
  repeat rw [z7Mul_scale_left]
  repeat rw [z7MulZeta_add]
  repeat rw [z7MulZeta_scale]
  rw [z7Mul_e_zeta 0 lt06 b, z7Mul_e_zeta 1 lt16 b, z7Mul_e_zeta 2 lt26 b,
      z7Mul_e_zeta 3 lt36 b, z7Mul_e_zeta 4 lt46 b, z7Mul_e_zeta 5 lt56 b]

theorem z7Mul_assoc (a b c : Zeta7) :
    z7Mul (z7Mul a b) c = z7Mul a (z7Mul b c) := by
  have hL : z7Mul a b =
      z7Add (z7Scale a.1 b)
        (z7Add (z7Scale a.2.1 (z7MulZeta b))
          (z7Add (z7Scale a.2.2.1 (z7MulZeta (z7MulZeta b)))
            (z7Add (z7Scale a.2.2.2.1 (z7MulZeta (z7MulZeta (z7MulZeta b))))
              (z7Add (z7Scale a.2.2.2.2.1 (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b)))))
                     (z7Scale a.2.2.2.2.2 (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta b)))))))))) := rfl
  have hR : z7Mul a (z7Mul b c) =
      z7Add (z7Scale a.1 (z7Mul b c))
        (z7Add (z7Scale a.2.1 (z7MulZeta (z7Mul b c)))
          (z7Add (z7Scale a.2.2.1 (z7MulZeta (z7MulZeta (z7Mul b c))))
            (z7Add (z7Scale a.2.2.2.1 (z7MulZeta (z7MulZeta (z7MulZeta (z7Mul b c)))))
              (z7Add (z7Scale a.2.2.2.2.1 (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7Mul b c))))))
                     (z7Scale a.2.2.2.2.2 (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7MulZeta (z7Mul b c))))))))))) := rfl
  rw [hL, hR]
  repeat rw [z7Mul_add_left]
  repeat rw [z7Mul_scale_left]
  repeat rw [z7Mul_zeta_left]

private theorem z7Sum7_expand (f : Nat → Zeta7) :
    z7Sum7 f =
      z7Add (z7Add (z7Add (z7Add (z7Add (z7Add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6) := by
  unfold z7Sum7
  have h : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  rw [h]
  change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6) = _
  rw [z7Add_zero_left]

private theorem z7Sum7_zero : z7Sum7 (fun _ => z7Zero) = z7Zero := rfl

private theorem z7Sum7_congr (f g : Nat → Zeta7) (h : ∀ k, k < 7 → f k = g k) :
    z7Sum7 f = z7Sum7 g := by
  rw [z7Sum7_expand, z7Sum7_expand,
      h 0 lt07, h 1 lt17, h 2 lt27, h 3 lt37,
      h 4 lt47, h 5 lt57, h 6 lt67]

private theorem z7Sum7_add (f g : Nat → Zeta7) :
    z7Sum7 (fun k => z7Add (f k) (g k)) = z7Add (z7Sum7 f) (z7Sum7 g) := by
  rw [z7Sum7_expand, z7Sum7_expand, z7Sum7_expand]
  rw [z7_swap4 (f 0) (g 0) (f 1) (g 1),
      z7_swap4 (z7Add (f 0) (f 1)) (z7Add (g 0) (g 1)) (f 2) (g 2),
      z7_swap4 _ _ (f 3) (g 3),
      z7_swap4 _ _ (f 4) (g 4),
      z7_swap4 _ _ (f 5) (g 5),
      z7_swap4 _ _ (f 6) (g 6)]

private theorem z7Sum7_mul_left (c : Zeta7) (f : Nat → Zeta7) :
    z7Sum7 (fun k => z7Mul c (f k)) = z7Mul c (z7Sum7 f) := by
  rw [z7Sum7_expand, z7Sum7_expand]
  repeat rw [z7Mul_add_right]

private theorem z7Sum7_mul_right (f : Nat → Zeta7) (c : Zeta7) :
    z7Sum7 (fun k => z7Mul (f k) c) = z7Mul (z7Sum7 f) c := by
  rw [z7Sum7_expand, z7Sum7_expand]
  repeat rw [z7Mul_add_left]

private theorem z7Sum7_swap (F : Nat → Nat → Zeta7) :
    z7Sum7 (fun i => z7Sum7 (fun j => F i j)) =
      z7Sum7 (fun j => z7Sum7 (fun i => F i j)) := by
  rw [z7Sum7_expand (fun i => z7Sum7 (fun j => F i j))]
  repeat rw [← z7Sum7_add]
  apply z7Sum7_congr; intro j _
  exact (z7Sum7_expand (fun i => F i j)).symm

private theorem z7Sum7_cond (b : Bool) (f : Nat → Zeta7) :
    z7Sum7 (fun k => bcond b (f k) z7Zero) = bcond b (z7Sum7 f) z7Zero := by
  cases b
  · exact z7Sum7_zero
  · rfl

private theorem z7Sum7_delta (x : Zeta7) (t : Nat) (ht : t < 7) :
    z7Sum7 (fun k => bcond (Nat.beq k t) x z7Zero) = x := by
  rw [z7Sum7_expand]
  cases t with
  | zero =>
    change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add x z7Zero) z7Zero) z7Zero) z7Zero) z7Zero) z7Zero = x
    repeat rw [z7Add_zero_right]
  | succ t1 => cases t1 with
    | zero =>
      change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero x) z7Zero) z7Zero) z7Zero) z7Zero) z7Zero = x
      rw [z7Add_zero_left]; repeat rw [z7Add_zero_right]
    | succ t2 => cases t2 with
      | zero =>
        change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero z7Zero) x) z7Zero) z7Zero) z7Zero) z7Zero = x
        rw [z7Add_zero_left, z7Add_zero_left]; repeat rw [z7Add_zero_right]
      | succ t3 => cases t3 with
        | zero =>
          change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero z7Zero) z7Zero) x) z7Zero) z7Zero) z7Zero = x
          rw [z7Add_zero_left, z7Add_zero_left, z7Add_zero_left]; repeat rw [z7Add_zero_right]
        | succ t4 => cases t4 with
          | zero =>
            change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero z7Zero) z7Zero) z7Zero) x) z7Zero) z7Zero = x
            rw [z7Add_zero_left, z7Add_zero_left, z7Add_zero_left, z7Add_zero_left]; repeat rw [z7Add_zero_right]
          | succ t5 => cases t5 with
            | zero =>
              change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero z7Zero) z7Zero) z7Zero) z7Zero) x) z7Zero = x
              rw [z7Add_zero_left, z7Add_zero_left, z7Add_zero_left, z7Add_zero_left, z7Add_zero_left, z7Add_zero_right]
            | succ t6 => cases t6 with
              | zero =>
                change z7Add (z7Add (z7Add (z7Add (z7Add (z7Add z7Zero z7Zero) z7Zero) z7Zero) z7Zero) z7Zero) x = x
                repeat rw [z7Add_zero_left]
              | succ _ =>
                exact False.elim (my_not_succ_le_zero
                  (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                    (my_pred_le_pred (my_pred_le_pred (my_pred_le_pred
                      (my_pred_le_pred ht))))))))

private theorem z7Conj_cond (b : Bool) (x : Zeta7) :
    z7Conj (bcond b x z7Zero) = bcond b (z7Conj x) z7Zero := by
  cases b <;> rfl

private theorem z7Mul_cond_both (b1 b2 : Bool) (x y : Zeta7) :
    z7Mul (bcond b1 x z7Zero) (bcond b2 y z7Zero) = bcond (b1 && b2) (z7Mul x y) z7Zero := by
  cases b1 <;> cases b2
  · exact z7Mul_zero_left z7Zero
  · exact z7Mul_zero_left y
  · exact z7Mul_zero_right x
  · rfl

theorem z7_orthogonality_sum (d : Nat) (hd : d < 7) :
    z7Sum7 (fun q => z7Pow ((d * q) % 7)) =
      bcond (Nat.beq d 0) (7, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0) :=
  check7_elim
    (fun d => z7Sum7 (fun q => z7Pow ((d * q) % 7)) =
      bcond (Nat.beq d 0) (7, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0))
    rfl rfl rfl rfl rfl rfl rfl d hd

def whEntry (p q i j : Nat) : Zeta7 :=
  bcond (Nat.beq i ((j + p) % 7)) (z7Pow ((q * j) % 7)) (0, 0, 0, 0, 0, 0)

def whDagEntry (p q i j : Nat) : Zeta7 :=
  z7Conj (whEntry p q j i)

def whTrace (p q r s : Nat) : Zeta7 :=
  z7Sum7 (fun i => z7Sum7 (fun j => z7Mul (whDagEntry p q i j) (whEntry r s j i)))

private theorem z7_conj_pow_ortho_1 (s j : Nat) (hs : s < 7) (hj : j < 7) :
    z7Sum7 (fun q => z7Mul (z7Conj (z7Pow ((q * s) % 7))) (z7Pow ((q * j) % 7))) =
      bcond (Nat.beq s j) (7, 0, 0, 0, 0, 0) z7Zero :=
  check77_rfl
    (fun s j => z7Sum7 (fun q => z7Mul (z7Conj (z7Pow ((q * s) % 7))) (z7Pow ((q * j) % 7))))
    (fun s j => bcond (Nat.beq s j) (7, 0, 0, 0, 0, 0) z7Zero)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl s j hs hj

private theorem z7_conj_pow_ortho_2 (q s : Nat) (hq : q < 7) (hs : s < 7) :
    z7Sum7 (fun i => z7Mul (z7Conj (z7Pow ((q * i) % 7))) (z7Pow ((s * i) % 7))) =
      bcond (Nat.beq q s) (7, 0, 0, 0, 0, 0) z7Zero :=
  check77_rfl
    (fun q s => z7Sum7 (fun i => z7Mul (z7Conj (z7Pow ((q * i) % 7))) (z7Pow ((s * i) % 7))))
    (fun q s => bcond (Nat.beq q s) (7, 0, 0, 0, 0, 0) z7Zero)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl q s hq hs

private theorem wh_p_shift_sum (p r i : Nat) (hp : p < 7) (hr : r < 7) (hi : i < 7) (X : Zeta7) :
    z7Sum7 (fun j => bcond (Nat.beq j ((i + p) % 7) && Nat.beq j ((i + r) % 7)) X z7Zero) =
      bcond (Nat.beq p r) X z7Zero := by
  have hmod : checkNatLt 7 (fun p => checkNatLt 7 (fun r => checkNatLt 7 (fun i =>
      myAnd (Nat.blt ((i + p) % 7) 7) (myBoolEqv (Nat.beq ((i + p) % 7) ((i + r) % 7)) (Nat.beq p r))))) = true := rfl
  have hm := checkNatLt_sound 7 _ (checkNatLt_sound 7 _ (checkNatLt_sound 7 _ hmod p hp) r hr) i hi
  have hlt_b : Nat.blt ((i + p) % 7) 7 = true := and_true_left hm
  have hlt : (i + p) % 7 < 7 := by
    have hlt_sound : ∀ x, Nat.blt x 7 = true → x < 7 := fun x hx =>
      match x with
      | 0 => lt07
      | 1 => lt17
      | 2 => lt27
      | 3 => lt37
      | 4 => lt47
      | 5 => lt57
      | 6 => lt67
      | k + 7 => False.elim (false_ne_true_elim hx)
    exact hlt_sound ((i + p) % 7) hlt_b
  have heqv : myBoolEqv (Nat.beq ((i + p) % 7) ((i + r) % 7)) (Nat.beq p r) = true := and_true_right hm
  have hbeq_eq : Nat.beq ((i + p) % 7) ((i + r) % 7) = Nat.beq p r := myBoolEqv_sound heqv
  have hand : ∀ j, (Nat.beq j ((i + p) % 7) && Nat.beq j ((i + r) % 7)) =
      (Nat.beq p r && Nat.beq j ((i + p) % 7)) := by
    intro j
    cases h1 : Nat.beq j ((i + p) % 7)
    · cases Nat.beq p r <;> rfl
    · have hj : j = (i + p) % 7 := my_beq_sound j ((i + p) % 7) h1
      have h2 : Nat.beq j ((i + r) % 7) = Nat.beq ((i + p) % 7) ((i + r) % 7) :=
        congrArg (fun x => Nat.beq x ((i + r) % 7)) hj
      rw [h2, hbeq_eq]
      cases Nat.beq p r <;> rfl
  rw [z7Sum7_congr _ _ (fun j _ => by rw [hand j])]
  have hcond : ∀ j, bcond (Nat.beq p r && Nat.beq j ((i + p) % 7)) X z7Zero =
      bcond (Nat.beq p r) (bcond (Nat.beq j ((i + p) % 7)) X z7Zero) z7Zero := by
    intro j; cases Nat.beq p r <;> rfl
  rw [z7Sum7_congr _ _ (fun j _ => hcond j), z7Sum7_cond, z7Sum7_delta X ((i + p) % 7) hlt]

theorem wh_trace_orthogonality (p q r s : Nat) (hp : p < 7) (hq : q < 7) (hr : r < 7) (hs : s < 7) :
    whTrace p q r s =
      bcond (Nat.beq p r && Nat.beq q s) (7, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0) := by
  unfold whTrace whDagEntry whEntry
  have h1 : ∀ i, i < 7 →
      z7Sum7 (fun j => z7Mul (z7Conj (bcond (Nat.beq j ((i + p) % 7)) (z7Pow ((q * i) % 7)) z7Zero))
                             (bcond (Nat.beq j ((i + r) % 7)) (z7Pow ((s * i) % 7)) z7Zero)) =
      bcond (Nat.beq p r) (z7Mul (z7Conj (z7Pow ((q * i) % 7))) (z7Pow ((s * i) % 7))) z7Zero := by
    intro i hi
    have hinner : ∀ j, j < 7 →
        z7Mul (z7Conj (bcond (Nat.beq j ((i + p) % 7)) (z7Pow ((q * i) % 7)) z7Zero))
              (bcond (Nat.beq j ((i + r) % 7)) (z7Pow ((s * i) % 7)) z7Zero) =
        bcond (Nat.beq j ((i + p) % 7) && Nat.beq j ((i + r) % 7))
             (z7Mul (z7Conj (z7Pow ((q * i) % 7))) (z7Pow ((s * i) % 7))) z7Zero := by
      intro j _
      rw [z7Conj_cond, z7Mul_cond_both]
    rw [z7Sum7_congr _ _ hinner]
    exact wh_p_shift_sum p r i hp hr hi _
  change z7Sum7 (fun i => z7Sum7 (fun j =>
      z7Mul (z7Conj (bcond (Nat.beq j ((i + p) % 7)) (z7Pow ((q * i) % 7)) z7Zero))
            (bcond (Nat.beq j ((i + r) % 7)) (z7Pow ((s * i) % 7)) z7Zero))) = _
  rw [z7Sum7_congr _ _ h1, z7Sum7_cond, z7_conj_pow_ortho_2 q s hq hs]
  cases Nat.beq p r <;> cases Nat.beq q s <;> rfl

private theorem wh_recon_kernel (r s i j : Nat) (hr : r < 7) (hs : s < 7) (hi : i < 7) (hj : j < 7) :
    z7Sum7 (fun p => z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j))) =
      bcond (Nat.beq r i && Nat.beq s j) (7, 0, 0, 0, 0, 0) z7Zero := by
  unfold whDagEntry whEntry
  have hq_pull : ∀ p, p < 7 →
      z7Sum7 (fun q => z7Mul (z7Conj (bcond (Nat.beq r ((s + p) % 7)) (z7Pow ((q * s) % 7)) z7Zero))
                             (bcond (Nat.beq i ((j + p) % 7)) (z7Pow ((q * j) % 7)) z7Zero)) =
      bcond (Nat.beq r ((s + p) % 7) && Nat.beq i ((j + p) % 7))
           (bcond (Nat.beq s j) (7, 0, 0, 0, 0, 0) z7Zero) z7Zero := by
    intro p _
    have hq_in : ∀ q, q < 7 →
        z7Mul (z7Conj (bcond (Nat.beq r ((s + p) % 7)) (z7Pow ((q * s) % 7)) z7Zero))
              (bcond (Nat.beq i ((j + p) % 7)) (z7Pow ((q * j) % 7)) z7Zero) =
        bcond (Nat.beq r ((s + p) % 7) && Nat.beq i ((j + p) % 7))
             (z7Mul (z7Conj (z7Pow ((q * s) % 7))) (z7Pow ((q * j) % 7))) z7Zero := by
      intro q _
      rw [z7Conj_cond, z7Mul_cond_both]
    rw [z7Sum7_congr _ _ hq_in, z7Sum7_cond, z7_conj_pow_ortho_1 s j hs hj]
  change z7Sum7 (fun p => z7Sum7 (fun q =>
      z7Mul (z7Conj (bcond (Nat.beq r ((s + p) % 7)) (z7Pow ((q * s) % 7)) z7Zero))
            (bcond (Nat.beq i ((j + p) % 7)) (z7Pow ((q * j) % 7)) z7Zero))) = _
  rw [z7Sum7_congr _ _ hq_pull]
  cases hsj : Nat.beq s j
  · have hz : ∀ p, p < 7 →
        bcond (Nat.beq r ((s + p) % 7) && Nat.beq i ((j + p) % 7))
             (bcond false (7, 0, 0, 0, 0, 0) z7Zero) z7Zero = z7Zero := by
      intro p _
      cases Nat.beq r ((s + p) % 7) && Nat.beq i ((j + p) % 7) <;> rfl
    rw [z7Sum7_congr _ _ hz, z7Sum7_zero]
    cases Nat.beq r i <;> rfl
  · have hs_eq_j : s = j := my_beq_sound s j hsj
    have hcond_simp : ∀ p, p < 7 →
        bcond (Nat.beq r ((s + p) % 7) && Nat.beq i ((j + p) % 7))
             (bcond true (7, 0, 0, 0, 0, 0) z7Zero) z7Zero =
        bcond (Nat.beq r ((j + p) % 7) && Nat.beq i ((j + p) % 7))
             (7, 0, 0, 0, 0, 0) z7Zero := by
      intro p _
      have hr_eq : Nat.beq r ((s + p) % 7) = Nat.beq r ((j + p) % 7) :=
        congrArg (fun x => Nat.beq r ((x + p) % 7)) hs_eq_j
      rw [hr_eq]
      cases Nat.beq r ((j + p) % 7) && Nat.beq i ((j + p) % 7) <;> rfl
    rw [z7Sum7_congr _ _ hcond_simp]
    have hp_chk : checkNatLt 7 (fun r => checkNatLt 7 (fun i => checkNatLt 7 (fun j =>
        myZ7Eq (z7Sum7 (fun p => bcond (Nat.beq r ((j + p) % 7) && Nat.beq i ((j + p) % 7))
                                      (7, 0, 0, 0, 0, 0) z7Zero))
               (bcond (Nat.beq r i) (7, 0, 0, 0, 0, 0) z7Zero)))) = true := rfl
    have heq := myZ7Eq_sound _ _
      (checkNatLt_sound 7 _ (checkNatLt_sound 7 _ (checkNatLt_sound 7 _ hp_chk r hr) i hi) j hj)
    rw [heq]
    cases Nat.beq r i <;> rfl

theorem wh_operator_reconstruction
    (A : Nat → Nat → Zeta7) (i j : Nat) (hi : i < 7) (hj : j < 7) :
    z7Sum7 (fun p => z7Sum7 (fun q =>
      let tr_coeff := z7Sum7 (fun r => z7Sum7 (fun s => z7Mul (A r s) (whDagEntry p q s r)))
      z7Mul tr_coeff (whEntry p q i j))) =
      z7Scale 7 (A i j) := by
  have h1 : ∀ p q, p < 7 → q < 7 →
      z7Mul (z7Sum7 (fun r => z7Sum7 (fun s => z7Mul (A r s) (whDagEntry p q s r)))) (whEntry p q i j) =
      z7Sum7 (fun r => z7Sum7 (fun s => z7Mul (A r s) (z7Mul (whDagEntry p q s r) (whEntry p q i j)))) := by
    intro p q _ _
    rw [← z7Sum7_mul_right]
    apply z7Sum7_congr; intro r _
    rw [← z7Sum7_mul_right]
    apply z7Sum7_congr; intro s _
    exact z7Mul_assoc (A r s) (whDagEntry p q s r) (whEntry p q i j)
  have h2 : ∀ p, p < 7 →
      z7Sum7 (fun q => z7Mul (z7Sum7 (fun r => z7Sum7 (fun s => z7Mul (A r s) (whDagEntry p q s r)))) (whEntry p q i j)) =
      z7Sum7 (fun r => z7Sum7 (fun s => z7Mul (A r s) (z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j))))) := by
    intro p hp
    rw [z7Sum7_congr _ _ (fun q hq => h1 p q hp hq), z7Sum7_swap]
    apply z7Sum7_congr; intro r _
    rw [z7Sum7_swap]
    apply z7Sum7_congr; intro s _
    exact z7Sum7_mul_left (A r s) (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j))
  rw [z7Sum7_congr _ _ h2, z7Sum7_swap]
  have h3 : ∀ r, r < 7 →
      z7Sum7 (fun p => z7Sum7 (fun s => z7Mul (A r s) (z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j))))) =
      z7Sum7 (fun s => z7Mul (A r s) (z7Sum7 (fun p => z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j))))) := by
    intro r _
    rw [z7Sum7_swap]
    apply z7Sum7_congr; intro s _
    exact z7Sum7_mul_left (A r s) (fun p => z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j)))
  rw [z7Sum7_congr _ _ h3]
  have h4 : ∀ r, r < 7 →
      z7Sum7 (fun s => z7Mul (A r s) (z7Sum7 (fun p => z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j))))) =
      bcond (Nat.beq r i) (z7Mul (A r j) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero := by
    intro r hr
    have h4in : ∀ s, s < 7 →
        z7Mul (A r s) (z7Sum7 (fun p => z7Sum7 (fun q => z7Mul (whDagEntry p q s r) (whEntry p q i j)))) =
        bcond (Nat.beq s j) (bcond (Nat.beq r i) (z7Mul (A r s) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero) z7Zero := by
      intro s hs
      rw [wh_recon_kernel r s i j hr hs hi hj]
      cases hbs : Nat.beq s j
      · cases Nat.beq r i <;> exact z7Mul_zero_right (A r s)
      · have hs_eq_j : s = j := my_beq_sound s j hbs
        rw [hs_eq_j]
        cases Nat.beq r i
        · exact z7Mul_zero_right (A r j)
        · rfl
    rw [z7Sum7_congr _ _ h4in]
    have h_in_j : ∀ s, s < 7 →
        bcond (Nat.beq s j) (bcond (Nat.beq r i) (z7Mul (A r s) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero) z7Zero =
        bcond (Nat.beq s j) (bcond (Nat.beq r i) (z7Mul (A r j) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero) z7Zero := by
      intro s _
      cases hbs : Nat.beq s j
      · rfl
      · rw [my_beq_sound s j hbs]
    rw [z7Sum7_congr _ _ h_in_j]
    exact z7Sum7_delta (bcond (Nat.beq r i) (z7Mul (A r j) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero) j hj
  rw [z7Sum7_congr _ _ h4]
  have h5 : ∀ r, r < 7 →
      bcond (Nat.beq r i) (z7Mul (A r j) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero =
      bcond (Nat.beq r i) (z7Mul (A i j) ((7, 0, 0, 0, 0, 0) : Zeta7)) z7Zero := by
    intro r _
    cases hbr : Nat.beq r i
    · rfl
    · rw [my_beq_sound r i hbr]
  rw [z7Sum7_congr _ _ h5, z7Sum7_delta (z7Mul (A i j) ((7, 0, 0, 0, 0, 0) : Zeta7)) i hi]
  have h7 : ((7, 0, 0, 0, 0, 0) : Zeta7) = z7Scale 7 z7One := rfl
  rw [h7, z7Mul_scale_right, z7Mul_one_right]

private def sumNatZ7 : Nat → (Nat → Zeta7) → Zeta7
  | 0, _ => z7Zero
  | n + 1, f => z7Add (sumNatZ7 n f) (f n)

private theorem sumNatZ7_zero (n : Nat) : sumNatZ7 n (fun _ => z7Zero) = z7Zero := by
  induction n with
  | zero => rfl
  | succ k ih => change z7Add (sumNatZ7 k _) z7Zero = z7Zero; rw [ih, z7Add_zero_right]

private theorem sumNatZ7_congr : ∀ (n : Nat) (f g : Nat → Zeta7),
    (∀ k, k < n → f k = g k) → sumNatZ7 n f = sumNatZ7 n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    change z7Add (sumNatZ7 k f) (f k) = z7Add (sumNatZ7 k g) (g k)
    rw [sumNatZ7_congr k f g (fun m hm => h m (Nat.le.step hm)), h k Nat.le.refl]

private theorem sumNatZ7_add (n : Nat) (f g : Nat → Zeta7) :
    sumNatZ7 n (fun k => z7Add (f k) (g k)) = z7Add (sumNatZ7 n f) (sumNatZ7 n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change z7Add (sumNatZ7 k (fun m => z7Add (f m) (g m))) (z7Add (f k) (g k)) =
      z7Add (z7Add (sumNatZ7 k f) (f k)) (z7Add (sumNatZ7 k g) (g k))
    rw [ih, z7_swap4]

private theorem sumNatZ7_scale (n : Nat) (s : Int) (f : Nat → Zeta7) :
    sumNatZ7 n (fun k => z7Scale s (f k)) = z7Scale s (sumNatZ7 n f) := by
  induction n with
  | zero => exact (z7Scale_zero_vec s).symm
  | succ k ih =>
    change z7Add (sumNatZ7 k (fun m => z7Scale s (f m))) (z7Scale s (f k)) =
      z7Scale s (z7Add (sumNatZ7 k f) (f k))
    rw [ih, ← z7Scale_add]

private theorem sumNatZ7_mul_right (n : Nat) (f : Nat → Zeta7) (c : Zeta7) :
    z7Mul (sumNatZ7 n f) c = sumNatZ7 n (fun k => z7Mul (f k) c) := by
  induction n with
  | zero => exact z7Mul_zero_left c
  | succ k ih =>
    change z7Mul (z7Add (sumNatZ7 k f) (f k)) c = z7Add (sumNatZ7 k (fun m => z7Mul (f m) c)) (z7Mul (f k) c)
    rw [z7Mul_add_left, ih]

private theorem sumNatZ7_single_nz : ∀ (n b : Nat) (hb : b < n) (g : Nat → Zeta7),
    (∀ a, a < n → a ≠ b → g a = z7Zero) → sumNatZ7 n g = g b
  | 0, _, hb, _, _ => False.elim (my_not_succ_le_zero hb)
  | k + 1, b, hb, g, hz => by
    cases my_lt_succ_cases hb with
    | inl hlt =>
      change z7Add (sumNatZ7 k g) (g k) = g b
      have hk_ne : k ≠ b := fun heq => my_ne_of_lt hlt heq.symm
      rw [sumNatZ7_single_nz k b hlt g (fun a ha hne => hz a (Nat.le.step ha) hne),
          hz k Nat.le.refl hk_ne, z7Add_zero_right]
    | inr heq =>
      have hzeros : sumNatZ7 k g = z7Zero := by
        rw [sumNatZ7_congr k g (fun _ => z7Zero)
              (fun a ha => hz a (Nat.le.step ha) (fun h => my_ne_of_lt ha (Eq.trans h heq)))]
        exact sumNatZ7_zero k
      rw [heq]
      change z7Add (sumNatZ7 k g) (g k) = g k
      rw [hzeros, z7Add_zero_left]

private theorem sumNatZ7_const (n : Nat) (x : Zeta7) :
    sumNatZ7 n (fun _ => x) = z7Scale (Int.ofNat n) x := by
  induction n with
  | zero => exact (z7Scale_zero x).symm
  | succ k ih =>
    change z7Add (sumNatZ7 k (fun _ => x)) x = z7Scale (Int.ofNat k + 1) x
    rw [ih, z7Add_scale (Int.ofNat k) 1 x, z7Scale_one x]

theorem sic_49_idempotent_projection (b : Nat) (hb : b < 49)
    (Pi : Nat → Zeta7)
    (h_sic : ∀ a, a < 49 →
      z7Mul (Pi a) (Pi a) = Pi a ∧
      (∀ c, c < 49 → c ≠ a → z7Mul (Pi a) (Pi c) = (0, 0, 0, 0, 0, 0))) :
    let sum_terms := (List.range 49).foldl (fun acc a =>
      let coeff := bcond (Nat.beq a b) (8 : Int) (1 : Int)
      z7Add acc (z7Scale coeff (Pi a))) (0, 0, 0, 0, 0, 0)
    z7Mul sum_terms (Pi b) = z7Scale 8 (Pi b) := by
  intro sum_terms
  have hfold : sum_terms = sumNatZ7 49 (fun a => z7Scale (bcond (Nat.beq a b) (8 : Int) (1 : Int)) (Pi a)) := rfl
  rw [hfold, sumNatZ7_mul_right]
  have hnz : ∀ a, a < 49 → a ≠ b →
      z7Mul (z7Scale (bcond (Nat.beq a b) (8 : Int) (1 : Int)) (Pi a)) (Pi b) = z7Zero := by
    intro a ha hne
    rw [z7Mul_scale_left, (h_sic a ha).2 b hb hne.symm]
    exact z7Scale_zero_vec _
  rw [sumNatZ7_single_nz 49 b hb _ hnz, my_beq_refl b]
  change z7Mul (z7Scale 8 (Pi b)) (Pi b) = z7Scale 8 (Pi b)
  rw [z7Mul_scale_left, (h_sic b hb).1]

theorem sic_49_dual_frame_identity (b : Nat) (hb : b < 49)
    (Pi : Nat → Zeta7)
    (h_sum : (List.range 49).foldl (fun acc a => z7Add acc (Pi a)) (0, 0, 0, 0, 0, 0) =
      z7Scale 7 (1, 0, 0, 0, 0, 0)) :
    let sum_terms := (List.range 49).foldl (fun acc a =>
      let coeff := bcond (Nat.beq a b) (8 : Int) (1 : Int)
      let dual := z7Sub (z7Scale 8 (Pi a)) (1, 0, 0, 0, 0, 0)
      z7Add acc (z7Scale coeff dual)) (0, 0, 0, 0, 0, 0)
    sum_terms = z7Scale 56 (Pi b) := by
  intro sum_terms
  have hfold : sum_terms = sumNatZ7 49 (fun a =>
      z7Scale (bcond (Nat.beq a b) (8 : Int) (1 : Int)) (z7Sub (z7Scale 8 (Pi a)) z7One)) := rfl
  have hsum49 : sumNatZ7 49 Pi = z7Scale 7 z7One := h_sum
  have hsplit : ∀ a,
      z7Scale (bcond (Nat.beq a b) (8 : Int) (1 : Int)) (z7Sub (z7Scale 8 (Pi a)) z7One) =
      z7Add (z7Sub (z7Scale 8 (Pi a)) z7One)
            (bcond (Nat.beq a b) (z7Scale 7 (z7Sub (z7Scale 8 (Pi a)) z7One)) z7Zero) := by
    intro a
    cases Nat.beq a b
    · change z7Scale 1 _ = z7Add _ z7Zero
      rw [z7Scale_one, z7Add_zero_right]
    · change z7Scale (1 + 7) _ = z7Add _ (z7Scale 7 _)
      rw [z7Add_scale 1 7 _, z7Scale_one]
  rw [hfold, sumNatZ7_congr 49 _ _ (fun a _ => hsplit a), sumNatZ7_add]
  have hpart1 : sumNatZ7 49 (fun a => z7Sub (z7Scale 8 (Pi a)) z7One) = z7Scale 7 z7One := by
    have hsub : ∀ a, z7Sub (z7Scale 8 (Pi a)) z7One = z7Add (z7Scale 8 (Pi a)) (z7Neg z7One) := fun _ => rfl
    rw [sumNatZ7_congr 49 _ _ (fun a _ => hsub a), sumNatZ7_add, sumNatZ7_scale, hsum49,
        sumNatZ7_const 49 (z7Neg z7One), z7Scale_scale 8 7 z7One]
    change z7Add (z7Scale 56 z7One) (z7Scale 49 (z7Neg z7One)) = z7Scale 7 z7One
    rw [z7Scale_neg_vec 49 z7One, ← z7Scale_neg 49 z7One, ← z7Add_scale 56 (-49) z7One]
    rfl
  have hpart2 : sumNatZ7 49 (fun a => bcond (Nat.beq a b) (z7Scale 7 (z7Sub (z7Scale 8 (Pi a)) z7One)) z7Zero) =
      z7Scale 7 (z7Sub (z7Scale 8 (Pi b)) z7One) := by
    have hnz : ∀ a, a < 49 → a ≠ b →
        bcond (Nat.beq a b) (z7Scale 7 (z7Sub (z7Scale 8 (Pi a)) z7One)) z7Zero = z7Zero := by
      intro a _ hne
      cases hb_eq : Nat.beq a b
      · rfl
      · exact False.elim (hne (my_beq_sound a b hb_eq))
    rw [sumNatZ7_single_nz 49 b hb _ hnz, my_beq_refl b]; rfl
  rw [hpart1, hpart2]
  unfold z7Sub
  rw [z7Scale_add 7 (z7Scale 8 (Pi b)) (z7Neg z7One),
      z7Scale_scale 7 8 (Pi b), z7Scale_neg_vec 7 z7One]
  have h78 : (7 : Int) * 8 = 56 := rfl
  rw [h78, z7Add_comm (z7Scale 56 (Pi b)) (z7Neg (z7Scale 7 z7One)),
      ← z7Add_assoc (z7Scale 7 z7One) (z7Neg (z7Scale 7 z7One)) (z7Scale 56 (Pi b)),
      z7Add_neg_self (z7Scale 7 z7One), z7Add_zero_left]

#print axioms my_int_add_neg_self
#print axioms my_int_sub_zero
#print axioms my_int_mul_sub
#print axioms my_int_sub_mul
#print axioms my_int_add_sub_add
#print axioms my_int_sq_pos_of_ne_zero
#print axioms my_not_succ_le_zero
#print axioms my_lt_or_eq_of_le
#print axioms my_lt_succ_cases
#print axioms my_ne_of_lt
#print axioms lt06
#print axioms lt16
#print axioms lt26
#print axioms lt36
#print axioms lt46
#print axioms lt56
#print axioms lt07
#print axioms lt17
#print axioms lt27
#print axioms lt37
#print axioms lt47
#print axioms lt57
#print axioms lt67
#print axioms false_ne_true_elim
#print axioms and_true_left
#print axioms and_true_right
#print axioms myBoolEqv_sound
#print axioms check7_elim
#print axioms checkNatLt_sound
#print axioms my_beq_refl
#print axioms my_beq_sound
#print axioms myIntEq_sound
#print axioms prod_mk_eq
#print axioms myCIntEq_sound
#print axioms row7
#print axioms check77_sound
#print axioms check77_rfl
#print axioms my_pred_le_pred
#print axioms my_nat_mul_zero
#print axioms my_int_mul_zero
#print axioms my_int_zero_mul
#print axioms my_nat_mul_one
#print axioms my_int_mul_one
#print axioms my_nat_one_mul
#print axioms my_int_one_mul
#print axioms my_nat_zero_add
#print axioms my_int_zero_add
#print axioms my_int_neg_neg
#print axioms my_int_neg_mul
#print axioms cInt_zero_add
#print axioms cInt_add_comm
#print axioms cInt_add_neg_self
#print axioms cInt_neg_add
#print axioms cInt_neg_neg
#print axioms cInt_sub_eq
#print axioms cInt_sub_add_cancel
#print axioms cInt_neg_sub
#print axioms cInt_swap4
#print axioms cInt_eq_neg_zero
#print axioms cInt_mul_zero_left
#print axioms cInt_mul_zero_right
#print axioms cInt_mul_one_left
#print axioms cInt_mul_one_right
#print axioms cInt_mul_comm
#print axioms cInt_mul_add
#print axioms cInt_add_mul
#print axioms cInt_mul_neg_left
#print axioms cInt_mul_neg_right
#print axioms cInt_mul_sub
#print axioms cInt_sub_mul
#print axioms cInt_conj_mul
#print axioms cInt_conj_add
#print axioms cInt_mul_assoc
#print axioms cIntConj_pow
#print axioms cIntPow_mul
#print axioms cIntMul_scalar
#print axioms cIntScale_zero_vec
#print axioms cIntScale_add
#print axioms cIntScale_sub
#print axioms cIntScale_scale
#print axioms cIntScale_conj
#print axioms cIntScale_mul_left
#print axioms cIntScale_mul_right
#print axioms cInt_add_add_sub
#print axioms sumN_zero
#print axioms sumN_congr
#print axioms sumN_congr_lt
#print axioms sumN_add
#print axioms sumN_neg
#print axioms sumN_sub
#print axioms sumN_mul_left
#print axioms sumN_mul_right
#print axioms sumN_scale
#print axioms sumN_conj
#print axioms sumN_swap
#print axioms sumN_single_nz
#print axioms sumN_delta_right
#print axioms sumN_delta_left
#print axioms nat_sub_self
#print axioms sumN_succ_shift
#print axioms my_nat_succ_sub
#print axioms my_nat_add_sub_of_le
#print axioms my_nat_add_sub_cancel_left
#print axioms my_nat_sub_sub_self
#print axioms sg_nat_rev_step
#print axioms sumN_rev
#print axioms matMulN_scale_left
#print axioms matMulN_scale_right
#print axioms matMulN_sub_left
#print axioms matMul7_congr_left
#print axioms matMul7_congr_right
#print axioms matMul7_assoc
#print axioms matMul7_id_left
#print axioms matMul7_id_right
#print axioms matMul7_mul_left
#print axioms matMul7_mul_right
#print axioms matMul7_scale_left
#print axioms matMul7_scale_right
#print axioms matMul7_sub_left
#print axioms matMul7_sub_right
#print axioms matMul7_sum_left
#print axioms matMul7_sum_right
#print axioms matMul7_pow_comm
#print axioms matTrace7_congr
#print axioms matTrace7_sum
#print axioms matTrace7_sub
#print axioms matTrace7_scale
#print axioms matTrace7_mul_const
#print axioms sg_nat_rev_lt
#print axioms sg_nat_rev_add
#print axioms sg_nat_rev_unique
#print axioms sg_nat_rev_unique_left
#print axioms sg_nat_rev_rev
#print axioms etaN_vec_eq
#print axioms etaN_vec_involutive
#print axioms hilbertJ_eq_euclidean
#print axioms intSq_eq_ofNat
#print axioms cInt_conj_mul_self
#print axioms intSqNat_pos_of_ne_zero
#print axioms cIntNormSqNat_pos
#print axioms sumN_ofNat_eq
#print axioms sumNat_pos_at
#print axioms hilbertJ_pos_at
#print axioms etaN_mul
#print axioms etaN_involutive
#print axioms matVecMulN_assoc
#print axioms euclidInnerN_adjoint
#print axioms krein_adjoint_rel
#print axioms parity_split_N
#print axioms etaN_fp_ep
#print axioms spin3_comm_pm
#print axioms spin3_comm_zp
#print axioms spin3_comm_zm
#print axioms W6_ladder_hermitian
#print axioms R3_sq_id
#print axioms R3_Jz_reversal
#print axioms R3_Jp_intertwine
#print axioms N7_2_pow1_eq
#print axioms N7_2_pow2_eq
#print axioms N7_2_pow3_eq
#print axioms N7_2_pow4_eq
#print axioms N7_2_pow5_eq
#print axioms N7_2_pow6_eq
#print axioms N7_2_order7_nilpotent
#print axioms N7_2_traces_zero
#print axioms cInt_coeff_shift_w
#print axioms cInt_coeff_shift_g
#print axioms telescope7
#print axioms generic_resolvent_left
#print axioms generic_resolvent_right
#print axioms resolvent_telescope
#print axioms W6_inv60_exact
#print axioms int_mul_twelve_zero
#print axioms nat_mul_two_cancel
#print axioms int_mul_two_cancel
#print axioms cInt_cancel_2i
#print axioms lorentz_g_real
#print axioms matPow7_conj
#print axioms W6_intertwine_N7
#print axioms W6_intertwine_id
#print axioms W6_intertwine_pow
#print axioms W6_inv60_cancel_right
#print axioms W6_G_dag_eq
#print axioms N7_2_diff_conj
#print axioms ward_A_diff
#print axioms lorentzian_trace_response
#print axioms jordan_chain_lengths_sum
#print axioms matMul7_Jp_left
#print axioms matMul7_Jp_right
#print axioms adJp_mat_eq_fast
#print axioms findNzRow_spec
#print axioms findNzMat_spec
#print axioms mat7Proportional_sound
#print axioms adJp_jordan_chains_certified
#print axioms feshbach_block_inverse_algebra
#print axioms myZ7Eq_sound
#print axioms z7Add_zero_left
#print axioms z7Add_zero_right
#print axioms z7Add_comm
#print axioms z7Add_assoc
#print axioms z7_swap4
#print axioms z7Add_neg_self
#print axioms z7Scale_zero
#print axioms z7Scale_zero_vec
#print axioms z7Scale_one
#print axioms z7Scale_add
#print axioms z7Add_scale
#print axioms z7Scale_scale
#print axioms z7Scale_neg
#print axioms z7Scale_neg_vec
#print axioms z7MulZeta_add
#print axioms z7MulZeta_scale
#print axioms z7Mul_zero_right
#print axioms z7Mul_zero_left
#print axioms z7Mul_add_left
#print axioms z7Mul_add_right
#print axioms z7Mul_scale_left
#print axioms z7Mul_scale_right
#print axioms z7Mul_one_right
#print axioms z7_decomp
#print axioms z7_e_mul_0
#print axioms z7_e_mul_1
#print axioms z7_e_mul_2
#print axioms z7_e_mul_3
#print axioms z7_e_mul_4
#print axioms z7_e_mul_5
#print axioms z7_sixth_basis
#print axioms z7_sixth
#print axioms z7Mul_e_zeta
#print axioms z7Mul_zeta_left
#print axioms z7Mul_assoc
#print axioms z7Sum7_expand
#print axioms z7Sum7_zero
#print axioms z7Sum7_congr
#print axioms z7Sum7_add
#print axioms z7Sum7_mul_left
#print axioms z7Sum7_mul_right
#print axioms z7Sum7_swap
#print axioms z7Sum7_cond
#print axioms z7Sum7_delta
#print axioms z7Conj_cond
#print axioms z7Mul_cond_both
#print axioms z7_orthogonality_sum
#print axioms z7_conj_pow_ortho_1
#print axioms z7_conj_pow_ortho_2
#print axioms wh_p_shift_sum
#print axioms wh_trace_orthogonality
#print axioms wh_recon_kernel
#print axioms wh_operator_reconstruction
#print axioms sumNatZ7_zero
#print axioms sumNatZ7_congr
#print axioms sumNatZ7_add
#print axioms sumNatZ7_scale
#print axioms sumNatZ7_mul_right
#print axioms sumNatZ7_single_nz
#print axioms sumNatZ7_const
#print axioms sic_49_idempotent_projection
#print axioms sic_49_dual_frame_identity

end Imscribing.SpectralGeometry7D
