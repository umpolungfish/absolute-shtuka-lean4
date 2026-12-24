/-
  Imscribing/BridgeUniversal.lean
  Universal (∀ η : Int) zero-axiom bridge, Yukawa-domain, and elliptic proofs.
  Pure Lean 4 Init without propext, Classical.choice, or Quot.sound.
-/

namespace Imscribing.BridgeUniversal

/-! ## 1. Pure Nat & Int ring lemmas (zero Init.Data.Int lemmas, zero propext) -/

theorem nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_succ_add (m n : Nat) : Nat.succ m + n = Nat.succ (m + n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (nat_zero_add a).symm
  | succ k ih =>
    change Nat.succ (a + k) = Nat.succ k + a
    rw [nat_succ_add]
    exact congrArg Nat.succ ih

theorem nat_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem nat_zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 0 * k + 0 = 0
    rw [ih]

theorem nat_mul_one (n : Nat) : n * 1 = n := by
  change n * 0 + n = n
  rw [nat_mul_zero, nat_zero_add]

theorem nat_one_mul (n : Nat) : 1 * n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 1 * k + 1 = k + 1
    rw [ih]

theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * (b + k) + a = a * b + (a * k + a)
    rw [ih, nat_add_assoc]

theorem nat_succ_mul (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + (a + 1) = (a * k + a) + (k + 1)
    rw [ih, nat_add_assoc, ← nat_add_assoc k a 1, nat_add_comm k a,
        nat_add_assoc a k 1, ← nat_add_assoc (a * k)]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih, nat_add_assoc (a * k) (b * k), ← nat_add_assoc (b * k) a b,
        nat_add_comm (b * k) a, nat_add_assoc a (b * k) b, ← nat_add_assoc (a * k)]

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, nat_mul_add]

theorem nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => exact (nat_zero_mul a).symm
  | succ k ih =>
    change a * k + a = Nat.succ k * a
    rw [ih, nat_succ_mul]

theorem nat_sub_zero (n : Nat) : n - 0 = n := rfl

theorem nat_zero_sub (n : Nat) : 0 - n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.pred (0 - k) = 0
    rw [ih]; rfl

theorem nat_succ_sub_succ (m n : Nat) : (m + 1) - (n + 1) = m - n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.pred ((m + 1) - (k + 1)) = Nat.pred (m - k)
    rw [ih]

private def toPair : Int → Nat × Nat
  | .ofNat n   => (n, 0)
  | .negSucc n => (0, n + 1)

private theorem zOf_succ_succ (p n : Nat) :
    Int.subNatNat (p + 1) (n + 1) = Int.subNatNat p n := by
  unfold Int.subNatNat
  rw [nat_succ_sub_succ n p, nat_succ_sub_succ p n]

private theorem zOf_add_cancel (p n k : Nat) :
    Int.subNatNat (p + k) (n + k) = Int.subNatNat p n := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [← nat_add_assoc p m 1, ← nat_add_assoc n m 1, zOf_succ_succ, ih]

private theorem zOf_eq_of_zEq {p1 n1 p2 n2 : Nat} (h : p1 + n2 = p2 + n1) :
    Int.subNatNat p1 n1 = Int.subNatNat p2 n2 := by
  calc Int.subNatNat p1 n1
      = Int.subNatNat (p1 + n2) (n1 + n2) := (zOf_add_cancel p1 n1 n2).symm
    _ = Int.subNatNat (p2 + n1) (n1 + n2) := by rw [h]
    _ = Int.subNatNat (p2 + n1) (n2 + n1) := by rw [nat_add_comm n1 n2]
    _ = Int.subNatNat p2 n2 := zOf_add_cancel p2 n2 n1

private theorem zOf_zero (p : Nat) : Int.subNatNat p 0 = Int.ofNat p := by
  unfold Int.subNatNat
  rw [nat_zero_sub, nat_sub_zero]

private theorem zero_zOf_succ (n : Nat) : Int.subNatNat 0 (n + 1) = Int.negSucc n := by
  unfold Int.subNatNat
  rw [nat_sub_zero]

private theorem zOf_succ_one (m : Nat) : Int.subNatNat (m + 1) 1 = Int.ofNat m := by
  rw [zOf_succ_succ m 0, zOf_zero m]

private theorem zOf_toPair (a : Int) :
    Int.subNatNat (toPair a).1 (toPair a).2 = a := by
  cases a with
  | ofNat n   => exact zOf_zero n
  | negSucc n => exact zero_zOf_succ n

theorem nat_negOfNat_eq_zOf (k : Nat) :
    Int.negOfNat k = Int.subNatNat 0 k := by
  cases k with
  | zero => rfl
  | succ m => exact (zero_zOf_succ m).symm

private theorem zOf_neg (p n : Nat) :
    -Int.subNatNat p n = Int.subNatNat n p := by
  induction n generalizing p with
  | zero =>
    rw [zOf_zero p]
    cases p with
    | zero => rfl
    | succ k => exact (zero_zOf_succ k).symm
  | succ m ih =>
    cases p with
    | zero =>
      rw [zero_zOf_succ m, zOf_zero (m + 1)]
      rfl
    | succ k =>
      rw [zOf_succ_succ k m, zOf_succ_succ m k]
      exact ih k

private theorem zOf_add_ofNat (p1 n1 p2 : Nat) :
    Int.subNatNat p1 n1 + Int.ofNat p2 = Int.subNatNat (p1 + p2) n1 := by
  induction n1 generalizing p1 with
  | zero =>
    rw [zOf_zero p1, zOf_zero (p1 + p2)]
    rfl
  | succ m ih =>
    cases p1 with
    | zero =>
      rw [zero_zOf_succ m, nat_zero_add p2]
      rfl
    | succ k =>
      rw [zOf_succ_succ k m, nat_succ_add k p2, zOf_succ_succ (k + p2) m]
      exact ih k

private theorem zOf_add_negSucc (p1 n1 n2 : Nat) :
    Int.subNatNat p1 n1 + Int.negSucc n2 = Int.subNatNat p1 (n1 + (n2 + 1)) := by
  induction n1 generalizing p1 with
  | zero =>
    rw [zOf_zero p1, nat_zero_add (n2 + 1)]
    rfl
  | succ m ih =>
    cases p1 with
    | zero =>
      rw [zero_zOf_succ m]
      have hidx : (m + 1) + (n2 + 1) = (m + n2 + 1) + 1 := by
        rw [nat_add_assoc m 1 (n2 + 1), nat_add_comm 1 (n2 + 1),
            ← nat_add_assoc m (n2 + 1) 1, ← nat_add_assoc m n2 1]
      rw [hidx, zero_zOf_succ (m + n2 + 1)]
      rfl
    | succ k =>
      rw [zOf_succ_succ k m, nat_succ_add m (n2 + 1), zOf_succ_succ k (m + (n2 + 1))]
      exact ih k

private theorem zOf_add (p1 n1 p2 n2 : Nat) :
    Int.subNatNat p1 n1 + Int.subNatNat p2 n2 = Int.subNatNat (p1 + p2) (n1 + n2) := by
  induction n2 generalizing p2 with
  | zero =>
    rw [zOf_zero p2, nat_add_zero n1]
    exact zOf_add_ofNat p1 n1 p2
  | succ m ih =>
    cases p2 with
    | zero =>
      rw [zero_zOf_succ m, nat_add_zero p1]
      exact zOf_add_negSucc p1 n1 m
    | succ k =>
      rw [zOf_succ_succ k m, ih k]
      apply zOf_eq_of_zEq
      have hL : (p1 + k) + (n1 + (m + 1)) = (p1 + k + (n1 + m)) + 1 := by
        rw [← nat_add_assoc n1 m 1, ← nat_add_assoc (p1 + k) (n1 + m) 1]
      have hR : p1 + (k + 1) + (n1 + m) = (p1 + k + (n1 + m)) + 1 := by
        rw [← nat_add_assoc p1 k 1, nat_add_assoc (p1 + k) 1 (n1 + m),
            nat_add_comm 1 (n1 + m), ← nat_add_assoc (p1 + k) (n1 + m) 1]
      exact hL.trans hR.symm

private theorem zOf_mul_ofNat (p1 n1 p2 : Nat) :
    Int.subNatNat p1 n1 * Int.ofNat p2 = Int.subNatNat (p1 * p2) (n1 * p2) := by
  induction n1 generalizing p1 with
  | zero =>
    rw [zOf_zero p1, nat_zero_mul p2, zOf_zero (p1 * p2)]
    rfl
  | succ m ih =>
    cases p1 with
    | zero =>
      rw [zero_zOf_succ m, nat_zero_mul p2]
      change Int.negOfNat ((m + 1) * p2) = Int.subNatNat 0 ((m + 1) * p2)
      exact nat_negOfNat_eq_zOf ((m + 1) * p2)
    | succ k =>
      rw [zOf_succ_succ k m, ih k]
      apply zOf_eq_of_zEq
      rw [nat_add_mul k 1 p2, nat_add_mul m 1 p2, nat_one_mul p2,
          nat_add_comm (m * p2) p2, ← nat_add_assoc (k * p2) p2 (m * p2)]

private theorem zOf_mul_negSucc (p1 n1 n2 : Nat) :
    Int.subNatNat p1 n1 * Int.negSucc n2 =
      Int.subNatNat (n1 * (n2 + 1)) (p1 * (n2 + 1)) := by
  induction n1 generalizing p1 with
  | zero =>
    rw [zOf_zero p1, nat_zero_mul (n2 + 1)]
    change Int.negOfNat (p1 * (n2 + 1)) = Int.subNatNat 0 (p1 * (n2 + 1))
    exact nat_negOfNat_eq_zOf (p1 * (n2 + 1))
  | succ m ih =>
    cases p1 with
    | zero =>
      rw [zero_zOf_succ m, nat_zero_mul (n2 + 1), zOf_zero ((m + 1) * (n2 + 1))]
      rfl
    | succ k =>
      rw [zOf_succ_succ k m, ih k]
      apply zOf_eq_of_zEq
      rw [nat_add_mul m 1 (n2 + 1), nat_add_mul k 1 (n2 + 1), nat_one_mul (n2 + 1),
          nat_add_comm (k * (n2 + 1)) (n2 + 1),
          ← nat_add_assoc (m * (n2 + 1)) (n2 + 1) (k * (n2 + 1))]

private theorem zOf_mul (p1 n1 p2 n2 : Nat) :
    Int.subNatNat p1 n1 * Int.subNatNat p2 n2 =
      Int.subNatNat (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  induction n2 generalizing p2 with
  | zero =>
    rw [zOf_zero p2, nat_mul_zero p1, nat_mul_zero n1, nat_add_zero (p1 * p2),
        nat_zero_add (n1 * p2)]
    exact zOf_mul_ofNat p1 n1 p2
  | succ m ih =>
    cases p2 with
    | zero =>
      rw [zero_zOf_succ m, nat_mul_zero p1, nat_mul_zero n1, nat_zero_add (n1 * (m + 1)),
          nat_add_zero (p1 * (m + 1))]
      exact zOf_mul_negSucc p1 n1 m
    | succ k =>
      rw [zOf_succ_succ k m, ih k]
      apply zOf_eq_of_zEq
      have h1 : p1 * (k + 1) + n1 * (m + 1) = (p1 * k + n1 * m) + (p1 + n1) := by
        rw [nat_mul_add p1 k 1, nat_mul_add n1 m 1, nat_mul_one p1, nat_mul_one n1,
            nat_add_assoc (p1 * k) p1 (n1 * m + n1), ← nat_add_assoc p1 (n1 * m) n1,
            nat_add_comm p1 (n1 * m), nat_add_assoc (n1 * m) p1 n1,
            ← nat_add_assoc (p1 * k) (n1 * m) (p1 + n1)]
      have h2 : p1 * (m + 1) + n1 * (k + 1) = (p1 * m + n1 * k) + (p1 + n1) := by
        rw [nat_mul_add p1 m 1, nat_mul_add n1 k 1, nat_mul_one p1, nat_mul_one n1,
            nat_add_assoc (p1 * m) p1 (n1 * k + n1), ← nat_add_assoc p1 (n1 * k) n1,
            nat_add_comm p1 (n1 * k), nat_add_assoc (n1 * k) p1 n1,
            ← nat_add_assoc (p1 * m) (n1 * k) (p1 + n1)]
      rw [h1, h2, nat_add_assoc (p1 * k + n1 * m) (p1 + n1) (p1 * m + n1 * k),
          nat_add_comm (p1 + n1) (p1 * m + n1 * k),
          ← nat_add_assoc (p1 * k + n1 * m) (p1 * m + n1 * k) (p1 + n1)]

theorem nat_swap4 (u v w t : Nat) :
    (u + v) + (w + t) = (u + w) + (v + t) := by
  rw [nat_add_assoc u v (w + t), ← nat_add_assoc v w t, nat_add_comm v w,
      nat_add_assoc w v t, ← nat_add_assoc u w (v + t)]

theorem my_int_add_zero (a : Int) : a + 0 = a := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [← zOf_toPair a, h0, zOf_add, nat_add_zero, nat_add_zero, zOf_toPair]

theorem my_int_zero_add (a : Int) : 0 + a = a := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [← zOf_toPair a, h0, zOf_add, nat_zero_add, nat_zero_add, zOf_toPair]

theorem my_int_add_comm (a b : Int) : a + b = b + a := by
  rw [← zOf_toPair a, ← zOf_toPair b, zOf_add, zOf_add,
      nat_add_comm (toPair a).1 (toPair b).1, nat_add_comm (toPair a).2 (toPair b).2]

theorem my_int_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  rw [← zOf_toPair a, ← zOf_toPair b, ← zOf_toPair c,
      zOf_add, zOf_add, zOf_add, zOf_add, nat_add_assoc, nat_add_assoc]

theorem my_int_mul_zero (a : Int) : a * 0 = 0 := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [← zOf_toPair a, h0, zOf_mul, nat_mul_zero, nat_mul_zero]

theorem my_int_zero_mul (a : Int) : 0 * a = 0 := by
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [← zOf_toPair a, h0, zOf_mul, nat_zero_mul, nat_zero_mul]

theorem my_int_mul_one (a : Int) : a * 1 = a := by
  have h1 : (1 : Int) = Int.subNatNat 1 0 := rfl
  rw [← zOf_toPair a, h1, zOf_mul,
      nat_mul_one, nat_mul_zero, nat_mul_zero, nat_mul_one,
      nat_add_zero, nat_zero_add, zOf_toPair]

theorem my_int_one_mul (a : Int) : 1 * a = a := by
  have h1 : (1 : Int) = Int.subNatNat 1 0 := rfl
  rw [← zOf_toPair a, h1, zOf_mul,
      nat_one_mul, nat_zero_mul, nat_one_mul, nat_zero_mul,
      nat_add_zero, nat_add_zero, zOf_toPair]

theorem my_int_mul_comm (a b : Int) : a * b = b * a := by
  rw [← zOf_toPair a, ← zOf_toPair b, zOf_mul, zOf_mul]
  apply zOf_eq_of_zEq
  rw [nat_mul_comm (toPair a).1 (toPair b).1, nat_mul_comm (toPair a).2 (toPair b).2,
      nat_mul_comm (toPair b).1 (toPair a).2, nat_mul_comm (toPair b).2 (toPair a).1,
      nat_add_comm ((toPair a).2 * (toPair b).1) ((toPair a).1 * (toPair b).2)]

theorem my_int_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rw [← zOf_toPair a, ← zOf_toPair b, ← zOf_toPair c,
      zOf_add, zOf_mul, zOf_mul, zOf_mul, zOf_add]
  apply zOf_eq_of_zEq
  rw [nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  have hp :
      ((toPair a).1 * (toPair b).1 + (toPair a).1 * (toPair c).1) +
      ((toPair a).2 * (toPair b).2 + (toPair a).2 * (toPair c).2) =
      ((toPair a).1 * (toPair b).1 + (toPair a).2 * (toPair b).2) +
      ((toPair a).1 * (toPair c).1 + (toPair a).2 * (toPair c).2) :=
    nat_swap4 _ _ _ _
  have hn :
      ((toPair a).1 * (toPair b).2 + (toPair a).1 * (toPair c).2) +
      ((toPair a).2 * (toPair b).1 + (toPair a).2 * (toPair c).1) =
      ((toPair a).1 * (toPair b).2 + (toPair a).2 * (toPair b).1) +
      ((toPair a).1 * (toPair c).2 + (toPair a).2 * (toPair c).1) :=
    nat_swap4 _ _ _ _
  rw [hp, hn]

theorem my_int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [my_int_mul_comm (a + b) c, my_int_mul_add, my_int_mul_comm c a, my_int_mul_comm c b]

theorem my_int_mul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rw [← zOf_toPair a, ← zOf_toPair b, ← zOf_toPair c,
      zOf_mul, zOf_mul, zOf_mul, zOf_mul]
  apply zOf_eq_of_zEq
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have hp :
      ((toPair a).1 * ((toPair b).1 * (toPair c).1) + (toPair a).2 * ((toPair b).2 * (toPair c).1)) +
      ((toPair a).1 * ((toPair b).2 * (toPair c).2) + (toPair a).2 * ((toPair b).1 * (toPair c).2)) =
      ((toPair a).1 * ((toPair b).1 * (toPair c).1) + (toPair a).1 * ((toPair b).2 * (toPair c).2)) +
      ((toPair a).2 * ((toPair b).1 * (toPair c).2) + (toPair a).2 * ((toPair b).2 * (toPair c).1)) := by
    rw [nat_swap4, nat_add_comm ((toPair a).2 * ((toPair b).2 * (toPair c).1))
                                ((toPair a).2 * ((toPair b).1 * (toPair c).2))]
  have hn :
      ((toPair a).1 * ((toPair b).1 * (toPair c).2) + (toPair a).2 * ((toPair b).2 * (toPair c).2)) +
      ((toPair a).1 * ((toPair b).2 * (toPair c).1) + (toPair a).2 * ((toPair b).1 * (toPair c).1)) =
      ((toPair a).1 * ((toPair b).1 * (toPair c).2) + (toPair a).1 * ((toPair b).2 * (toPair c).1)) +
      ((toPair a).2 * ((toPair b).1 * (toPair c).1) + (toPair a).2 * ((toPair b).2 * (toPair c).2)) := by
    rw [nat_swap4, nat_add_comm ((toPair a).2 * ((toPair b).2 * (toPair c).2))
                                ((toPair a).2 * ((toPair b).1 * (toPair c).1))]
  rw [hp, hn]

theorem my_int_neg_mul (a b : Int) : -a * b = -(a * b) := by
  rw [← zOf_toPair a, ← zOf_toPair b, zOf_neg, zOf_mul, zOf_mul, zOf_neg,
      nat_add_comm ((toPair a).2 * (toPair b).1),
      nat_add_comm ((toPair a).2 * (toPair b).2)]

theorem my_int_mul_neg (a b : Int) : a * -b = -(a * b) := by
  rw [my_int_mul_comm a (-b), my_int_neg_mul, my_int_mul_comm]

theorem my_int_neg_neg (a : Int) : - -a = a := by
  rw [← zOf_toPair a, zOf_neg, zOf_neg, zOf_toPair]

theorem my_int_sub_eq_add_neg (a b : Int) : a - b = a + -b := rfl

/-! ## 2. Pure structural list helpers (avoiding GetElem? / Nat.decLt) -/

def myGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, .zero, _ => a
  | _ :: as, .succ n, d => myGetD as n d

def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: myMap f as

def myFoldl {α β : Type} (f : β → α → β) (init : β) : List α → β
  | [] => init
  | a :: as => myFoldl f (f init a) as

def myRange4 : List Nat := [0, 1, 2, 3]
def myRange7 : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-! ## 3. Verified univariate Int polynomial reflection -/

def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | a :: ps, [] => a :: ps
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

def polySub (p q : List Int) : List Int :=
  polyAdd p (polyScale (-1) q)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

def isZeroInt : Int → Bool
  | .ofNat .zero => true
  | .ofNat (.succ _) => false
  | .negSucc _ => false

def polyTrim : List Int → List Int
  | [] => []
  | a :: ps =>
    let ts := polyTrim ps
    match ts with
    | [] => cond (isZeroInt a) [] [a]
    | t :: ts' => a :: t :: ts'

theorem eval_polyAdd (p q : List Int) (x : Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => exact (my_int_zero_add _).symm
  | cons a ps ih =>
    cases q with
    | nil => exact (my_int_add_zero _).symm
    | cons b qs =>
      change (a + b) + x * evalPoly (polyAdd ps qs) x =
        (a + x * evalPoly ps x) + (b + x * evalPoly qs x)
      rw [ih qs, my_int_mul_add, my_int_add_assoc a b,
          ← my_int_add_assoc b (x * evalPoly ps x),
          my_int_add_comm b (x * evalPoly ps x),
          my_int_add_assoc, my_int_add_assoc]

theorem eval_polyScale (c : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by
  induction p with
  | nil => exact (my_int_mul_zero c).symm
  | cons a ps ih =>
    change c * a + x * evalPoly (polyScale c ps) x = c * (a + x * evalPoly ps x)
    rw [ih, my_int_mul_add, ← my_int_mul_assoc x c (evalPoly ps x),
        my_int_mul_comm x c, my_int_mul_assoc c x (evalPoly ps x)]

theorem eval_polySub (p q : List Int) (x : Int) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  unfold polySub
  rw [eval_polyAdd, eval_polyScale, my_int_neg_mul, my_int_one_mul, my_int_sub_eq_add_neg]

theorem eval_polyMul (p q : List Int) (x : Int) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => exact (my_int_zero_mul _).symm
  | cons a ps ih =>
    change evalPoly (polyAdd (polyScale a q) (0 :: polyMul ps q)) x =
      (a + x * evalPoly ps x) * evalPoly q x
    rw [eval_polyAdd, eval_polyScale]
    change a * evalPoly q x + (0 + x * evalPoly (polyMul ps q) x) = _
    rw [my_int_zero_add, ih, ← my_int_mul_assoc x (evalPoly ps x) (evalPoly q x),
        ← my_int_add_mul]

theorem eval_polyTrim (p : List Int) (x : Int) :
    evalPoly (polyTrim p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    change evalPoly
      (match polyTrim ps with
       | [] => cond (isZeroInt a) [] [a]
       | t :: ts' => a :: t :: ts') x = a + x * evalPoly ps x
    cases h : polyTrim ps with
    | nil =>
      have hps : evalPoly ps x = 0 := by rw [← ih, h]; rfl
      rw [hps, my_int_mul_zero, my_int_add_zero]
      cases a with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ k =>
          change Int.ofNat (Nat.succ k) + x * 0 = Int.ofNat (Nat.succ k)
          rw [my_int_mul_zero, my_int_add_zero]
      | negSucc k =>
        change Int.negSucc k + x * 0 = Int.negSucc k
        rw [my_int_mul_zero, my_int_add_zero]
    | cons t ts' =>
      change a + x * evalPoly (t :: ts') x = a + x * evalPoly ps x
      rw [← h, ih]

inductive PolyExpr where
  | const : Int → PolyExpr
  | var   : PolyExpr
  | add   : PolyExpr → PolyExpr → PolyExpr
  | sub   : PolyExpr → PolyExpr → PolyExpr
  | neg   : PolyExpr → PolyExpr
  | mul   : PolyExpr → PolyExpr → PolyExpr

def evalExpr : PolyExpr → Int → Int
  | .const c, _ => c
  | .var,     x => x
  | .add a b, x => evalExpr a x + evalExpr b x
  | .sub a b, x => evalExpr a x - evalExpr b x
  | .neg a,   x => -evalExpr a x
  | .mul a b, x => evalExpr a x * evalExpr b x

def toPoly : PolyExpr → List Int
  | .const c => [c]
  | .var     => [0, 1]
  | .add a b => polyAdd (toPoly a) (toPoly b)
  | .sub a b => polySub (toPoly a) (toPoly b)
  | .neg a   => polyScale (-1) (toPoly a)
  | .mul a b => polyMul (toPoly a) (toPoly b)

theorem eval_toPoly (e : PolyExpr) (x : Int) :
    evalPoly (toPoly e) x = evalExpr e x := by
  induction e with
  | const c =>
    change c + x * 0 = c
    rw [my_int_mul_zero, my_int_add_zero]
  | var =>
    change 0 + x * (1 + x * 0) = x
    rw [my_int_mul_zero, my_int_add_zero, my_int_mul_one, my_int_zero_add]
  | add a b iha ihb =>
    change evalPoly (polyAdd (toPoly a) (toPoly b)) x = evalExpr a x + evalExpr b x
    rw [eval_polyAdd, iha, ihb]
  | sub a b iha ihb =>
    change evalPoly (polySub (toPoly a) (toPoly b)) x = evalExpr a x - evalExpr b x
    rw [eval_polySub, iha, ihb]
  | neg a iha =>
    change evalPoly (polyScale (-1) (toPoly a)) x = -evalExpr a x
    rw [eval_polyScale, iha, my_int_neg_mul, my_int_one_mul]
  | mul a b iha ihb =>
    change evalPoly (polyMul (toPoly a) (toPoly b)) x = evalExpr a x * evalExpr b x
    rw [eval_polyMul, iha, ihb]

theorem poly_eq_of_trim (p q : List Int) (h : polyTrim p = polyTrim q) (x : Int) :
    evalPoly p x = evalPoly q x := by
  rw [← eval_polyTrim p x, h, eval_polyTrim q x]

theorem poly_list_eq_expr (p : List Int) (e : PolyExpr)
    (h : polyTrim p = polyTrim (toPoly e)) (x : Int) :
    evalPoly p x = evalExpr e x := by
  rw [poly_eq_of_trim p (toPoly e) h x, eval_toPoly]

theorem expr_eq_expr (e1 e2 : PolyExpr)
    (h : polyTrim (toPoly e1) = polyTrim (toPoly e2)) (x : Int) :
    evalExpr e1 x = evalExpr e2 x := by
  rw [← eval_toPoly e1 x, poly_eq_of_trim (toPoly e1) (toPoly e2) h x, eval_toPoly e2 x]

/-! ## 4. Complex polynomial arithmetic Z[i][η] -/

abbrev CInt := Int × Int
abbrev CPoly := List Int × List Int

def cIntAdd (a b : CInt) : CInt := (a.1 + b.1, a.2 + b.2)
def cIntSub (a b : CInt) : CInt := (a.1 - b.1, a.2 - b.2)
def cIntMul (a b : CInt) : CInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cIntConj (a : CInt) : CInt := (a.1, -a.2)

def evalCPoly (p : CPoly) (η : Int) : CInt :=
  (evalPoly p.1 η, evalPoly p.2 η)

def cPolyAdd (p q : CPoly) : CPoly := (polyAdd p.1 q.1, polyAdd p.2 q.2)
def cPolySub (p q : CPoly) : CPoly := (polySub p.1 q.1, polySub p.2 q.2)
def cPolyMul (p q : CPoly) : CPoly :=
  (polySub (polyMul p.1 q.1) (polyMul p.2 q.2),
   polyAdd (polyMul p.1 q.2) (polyMul p.2 q.1))
def cPolyConj (p : CPoly) : CPoly := (p.1, polyScale (-1) p.2)
def cPolyTrim (p : CPoly) : CPoly := (polyTrim p.1, polyTrim p.2)

theorem eval_cPolyAdd (p q : CPoly) (η : Int) :
    evalCPoly (cPolyAdd p q) η = cIntAdd (evalCPoly p η) (evalCPoly q η) := by
  unfold evalCPoly cPolyAdd cIntAdd
  rw [eval_polyAdd, eval_polyAdd]

theorem eval_cPolySub (p q : CPoly) (η : Int) :
    evalCPoly (cPolySub p q) η = cIntSub (evalCPoly p η) (evalCPoly q η) := by
  unfold evalCPoly cPolySub cIntSub
  rw [eval_polySub, eval_polySub]

theorem eval_cPolyMul (p q : CPoly) (η : Int) :
    evalCPoly (cPolyMul p q) η = cIntMul (evalCPoly p η) (evalCPoly q η) := by
  unfold evalCPoly cPolyMul cIntMul
  rw [eval_polySub, eval_polyAdd, eval_polyMul, eval_polyMul, eval_polyMul, eval_polyMul]

theorem eval_cPolyConj (p : CPoly) (η : Int) :
    evalCPoly (cPolyConj p) η = cIntConj (evalCPoly p η) := by
  unfold evalCPoly cPolyConj cIntConj
  rw [eval_polyScale, my_int_neg_mul, my_int_one_mul]

theorem cPoly_eq_of_trim (p q : CPoly) (h : cPolyTrim p = cPolyTrim q) (η : Int) :
    evalCPoly p η = evalCPoly q η := by
  unfold evalCPoly
  rw [poly_eq_of_trim p.1 q.1 (congrArg Prod.fst h) η,
      poly_eq_of_trim p.2 q.2 (congrArg Prod.snd h) η]

/-! ## 5. Constructive positivity via Int.ofNat witnesses -/

theorem int_sq_ofNat (a : Int) : ∃ n : Nat, a * a = Int.ofNat n := by
  cases a with
  | ofNat k => exact ⟨k * k, rfl⟩
  | negSucc k => exact ⟨(k + 1) * (k + 1), rfl⟩

def PosOffset (c : Nat) (v : Int) : Prop :=
  ∃ k : Nat, v = Int.ofNat (k + (c + 1))

theorem posOffset_ne_zero {c : Nat} {v : Int} (h : PosOffset c v) : v ≠ 0 := by
  rcases h with ⟨k, hk⟩
  intro hz
  rw [hz] at hk
  cases hk

theorem posOffset_pos {c : Nat} {v : Int} (h : PosOffset c v) : 0 < v := by
  rcases h with ⟨k, hk⟩
  rw [hk]
  change Int.NonNeg (Int.ofNat (k + (c + 1)) - (0 + 1))
  have hs : Int.ofNat (k + (c + 1)) - (0 + 1) = Int.ofNat (k + c) := by
    change Int.subNatNat (k + c + 1) 1 = Int.ofNat (k + c)
    exact zOf_succ_one (k + c)
  rw [hs]
  exact Int.NonNeg.mk (k + c)

private theorem ofNat_quad2 {a1 : Nat} (c : Nat) (η : Int) :
    ∃ k : Nat,
      Int.ofNat a1 * (η * η) + Int.ofNat (c + 1) = Int.ofNat (k + (c + 1)) := by
  rcases int_sq_ofNat η with ⟨s, hs⟩
  rw [hs]
  exact ⟨a1 * s, rfl⟩

private theorem ofNat_quad4 {a2 a1 : Nat} (c : Nat) (η : Int) :
    ∃ k : Nat,
      Int.ofNat a2 * ((η * η) * (η * η)) + Int.ofNat a1 * (η * η) + Int.ofNat (c + 1) =
        Int.ofNat (k + (c + 1)) := by
  rcases int_sq_ofNat η with ⟨s, hs⟩
  rcases int_sq_ofNat (η * η) with ⟨q, hq⟩
  rw [hq, hs]
  exact ⟨a2 * q + a1 * s, rfl⟩

private theorem ofNat_quad6 {a3 a2 a1 : Nat} (c : Nat) (η : Int) :
    ∃ k : Nat,
      Int.ofNat a3 * ((η * η) * (η * η) * (η * η)) +
      Int.ofNat a2 * ((η * η) * (η * η)) +
      Int.ofNat a1 * (η * η) + Int.ofNat (c + 1) =
        Int.ofNat (k + (c + 1)) := by
  rcases int_sq_ofNat η with ⟨s, hs⟩
  rcases int_sq_ofNat (η * η) with ⟨q, hq⟩
  have h6 : (η * η) * (η * η) * (η * η) = Int.ofNat (q * s) := by
    rw [hq, hs]; rfl
  rw [h6, hq, hs]
  exact ⟨a3 * (q * s) + a2 * q + a1 * s, rfl⟩

/-! ## 6. Radical-free Gram matrices G_tilde and K_tilde from C_eta -/

def C_eta_mat : List (List CPoly) :=
  [ [([1], []),    ([], []),     ([], [])],
    [([1], []),    ([1], []),    ([], [])],
    [([1], []),    ([1], []),    ([1], [])],
    [([], [0, 1]), ([1], []),    ([1], [])],
    [([1], []),    ([], [0, 1]), ([1], [])],
    [([], []),     ([1], []),    ([], [0, 1])],
    [([], []),     ([], []),     ([1], [])] ]

def W6_int : List Int := [60, 10, 4, 3, 4, 10, 60]

def w6Go (s : Int) (i j : Nat) : List Int → List (List CPoly) → CPoly
  | [], _ => ([], [])
  | _ :: _, [] => ([], [])
  | wk :: ws, row :: rs =>
    let a := myGetD row i ([], [])
    let b := myGetD row j ([], [])
    let term := cPolyMul ([s * wk], []) (cPolyMul (cPolyConj a) b)
    cPolyAdd term (w6Go s i j ws rs)

def w6Entry (s : Int) (i j : Nat) : CPoly :=
  w6Go s i j W6_int C_eta_mat

def G_tilde (i j : Nat) : CPoly := w6Entry (cond (Nat.beq i 1) 2 1) i j
def K_tilde (i j : Nat) : CPoly := w6Entry (cond (Nat.beq i 2) 1 3) i j

def det2Poly (a b c d : CPoly) : CPoly :=
  cPolySub (cPolyMul a d) (cPolyMul b c)

def det3Poly (m : Nat → Nat → CPoly) : CPoly :=
  cPolyAdd
    (cPolySub
      (cPolyMul (m 0 0) (det2Poly (m 1 1) (m 1 2) (m 2 1) (m 2 2)))
      (cPolyMul (m 0 1) (det2Poly (m 1 0) (m 1 2) (m 2 0) (m 2 2))))
    (cPolyMul (m 0 2) (det2Poly (m 1 0) (m 1 1) (m 2 0) (m 2 1)))

private def x2 : PolyExpr := .mul .var .var
private def x4 : PolyExpr := .mul x2 x2
private def x6 : PolyExpr := .mul x4 x2
private def x8 : PolyExpr := .mul x4 x4

private def poly2 (a1 a0 : Int) : PolyExpr :=
  .add (.mul (.const a1) x2) (.const a0)

private def poly4 (a2 a1 a0 : Int) : PolyExpr :=
  .add (.add (.mul (.const a2) x4) (.mul (.const a1) x2)) (.const a0)

private def poly6 (a3 a2 a1 a0 : Int) : PolyExpr :=
  .add (.add (.add (.mul (.const a3) x6) (.mul (.const a2) x4)) (.mul (.const a1) x2)) (.const a0)

theorem Gtilde_m1_pos_univ (η : Int) :
    PosOffset 77 (evalCPoly (G_tilde 0 0) η).1 := by
  have hm := poly_list_eq_expr (G_tilde 0 0).1 (poly2 3 78) rfl η
  change PosOffset 77 (evalPoly (G_tilde 0 0).1 η)
  rw [hm]
  exact ofNat_quad2 (a1 := 3) 77 η

theorem Gtilde_m2_pos_univ (η : Int) :
    PosOffset 3819 (evalCPoly (det2Poly (G_tilde 0 0) (G_tilde 0 1)
                                       (G_tilde 1 0) (G_tilde 1 1)) η).1 := by
  have hm := poly_list_eq_expr
    (det2Poly (G_tilde 0 0) (G_tilde 0 1) (G_tilde 1 0) (G_tilde 1 1)).1
    (poly4 24 784 3820) rfl η
  change PosOffset 3819 (evalPoly _ η)
  rw [hm]
  exact ofNat_quad4 (a2 := 24) (a1 := 784) 3819 η

theorem Gtilde_det_pos_univ (η : Int) :
    PosOffset 263255 (evalCPoly (det3Poly G_tilde) η).1 := by
  have hm := poly_list_eq_expr (det3Poly G_tilde).1 (poly6 240 9256 85672 263256) rfl η
  change PosOffset 263255 (evalPoly _ η)
  rw [hm]
  exact ofNat_quad6 (a3 := 240) (a2 := 9256) (a1 := 85672) 263255 η

theorem Gtilde_cyclic_im_univ (η : Int) :
    (evalCPoly (cPolyMul (G_tilde 0 1) (cPolyMul (G_tilde 1 2) (G_tilde 2 0))) η).2 =
      4 * η * (511 - 9 * (η * η)) := by
  let rhs : PolyExpr := .mul (.mul (.const 4) .var) (.sub (.const 511) (.mul (.const 9) x2))
  exact poly_list_eq_expr
    (cPolyMul (G_tilde 0 1) (cPolyMul (G_tilde 1 2) (G_tilde 2 0))).2 rhs rfl η

/-! ## 7. Characteristic polynomial of K_tilde & trace-bound matrix L_tilde -/

def trK_tilde : CPoly := cPolyAdd (K_tilde 0 0) (cPolyAdd (K_tilde 1 1) (K_tilde 2 2))

def c2K_tilde : CPoly :=
  cPolyAdd
    (det2Poly (K_tilde 0 0) (K_tilde 0 1) (K_tilde 1 0) (K_tilde 1 1))
    (cPolyAdd
      (det2Poly (K_tilde 0 0) (K_tilde 0 2) (K_tilde 2 0) (K_tilde 2 2))
      (det2Poly (K_tilde 1 1) (K_tilde 1 2) (K_tilde 2 1) (K_tilde 2 2)))

def L_tilde (i j : Nat) : CPoly :=
  cond (Nat.beq i j) (cPolySub trK_tilde (K_tilde i j)) (cPolySub ([], []) (K_tilde i j))

theorem Ktilde_charpoly_coeff_univ (η : Int) :
    (evalCPoly trK_tilde η).1 = 31 * (η * η) + 386 ∧
    (evalCPoly c2K_tilde η).1 = 318 * ((η * η) * (η * η)) + 8034 * (η * η) + 39216 ∧
    (evalCPoly (det3Poly K_tilde) η).1 =
      1080 * ((η * η) * (η * η) * (η * η)) + 41652 * ((η * η) * (η * η)) +
      385524 * (η * η) + 1184652 := by
  refine ⟨?_, ?_, ?_⟩
  · exact poly_list_eq_expr trK_tilde.1 (poly2 31 386) rfl η
  · exact poly_list_eq_expr c2K_tilde.1 (poly4 318 8034 39216) rfl η
  · exact poly_list_eq_expr (det3Poly K_tilde).1 (poly6 1080 41652 385524 1184652) rfl η

theorem c1_c2_sub_c3_eq_detL_univ (η : Int) :
    evalCPoly (cPolySub (cPolyMul trK_tilde c2K_tilde) (det3Poly K_tilde)) η =
      evalCPoly (det3Poly L_tilde) η :=
  cPoly_eq_of_trim (cPolySub (cPolyMul trK_tilde c2K_tilde) (det3Poly K_tilde)) (det3Poly L_tilde) rfl η

theorem Ltilde_diag_pos_univ (η : Int) :
    PosOffset 151 (evalCPoly (L_tilde 0 0) η).1 ∧
    PosOffset 304 (evalCPoly (L_tilde 1 1) η).1 ∧
    PosOffset 314 (evalCPoly (L_tilde 2 2) η).1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := poly_list_eq_expr (L_tilde 0 0).1 (poly2 22 152) rfl η
    change PosOffset 151 (evalPoly (L_tilde 0 0).1 η); rw [h]
    exact ofNat_quad2 (a1 := 22) 151 η
  · have h := poly_list_eq_expr (L_tilde 1 1).1 (poly2 19 305) rfl η
    change PosOffset 304 (evalPoly (L_tilde 1 1).1 η); rw [h]
    exact ofNat_quad2 (a1 := 19) 304 η
  · have h := poly_list_eq_expr (L_tilde 2 2).1 (poly2 21 315) rfl η
    change PosOffset 314 (evalPoly (L_tilde 2 2).1 η); rw [h]
    exact ofNat_quad2 (a1 := 21) 314 η

theorem Ltilde_m2_pos_univ (η : Int) :
    PosOffset 44595 (evalCPoly (det2Poly (L_tilde 0 0) (L_tilde 0 1) (L_tilde 1 0) (L_tilde 1 1)) η).1 ∧
    PosOffset 47687 (evalCPoly (det2Poly (L_tilde 0 0) (L_tilde 0 2) (L_tilde 2 0) (L_tilde 2 2)) η).1 ∧
    PosOffset 95927 (evalCPoly (det2Poly (L_tilde 1 1) (L_tilde 1 2) (L_tilde 2 1) (L_tilde 2 2)) η).1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := poly_list_eq_expr
      (det2Poly (L_tilde 0 0) (L_tilde 0 1) (L_tilde 1 0) (L_tilde 1 1)).1
      (poly4 418 9589 44596) rfl η
    change PosOffset 44595 (evalPoly _ η); rw [h]
    exact ofNat_quad4 (a2 := 418) (a1 := 9589) 44595 η
  · have h := poly_list_eq_expr
      (det2Poly (L_tilde 0 0) (L_tilde 0 2) (L_tilde 2 0) (L_tilde 2 2)).1
      (poly4 462 10095 47688) rfl η
    change PosOffset 47687 (evalPoly _ η); rw [h]
    exact ofNat_quad4 (a2 := 462) (a1 := 10095) 47687 η
  · have h := poly_list_eq_expr
      (det2Poly (L_tilde 1 1) (L_tilde 1 2) (L_tilde 2 1) (L_tilde 2 2)).1
      (poly4 399 12282 95928) rfl η
    change PosOffset 95927 (evalPoly _ η); rw [h]
    exact ofNat_quad4 (a2 := 399) (a1 := 12282) 95927 η

theorem Ltilde_det_pos_univ (η : Int) :
    PosOffset 13952723 (evalCPoly (det3Poly L_tilde) η).1 := by
  have h := poly_list_eq_expr (det3Poly L_tilde).1 (poly6 8778 330150 3931296 13952724) rfl η
  change PosOffset 13952723 (evalPoly _ η); rw [h]
  exact ofNat_quad6 (a3 := 8778) (a2 := 330150) (a1 := 3931296) 13952723 η

/-! ## 8. Universal discriminant, modular denominator, elliptic syzygy, and M_tr -/

def discPhiPoly : CPoly := ([257, 0, -135, 0, -27], [0, -254, 0, -14])
def I_etaPoly   : CPoly := ([13], [0, -3])
def J_etaPoly   : CPoly := ([43, 0, 27], [0, 9])
def D_modPoly   : List Int := [66049, 0, -4874, 0, 11459, 0, 7486, 0, 729]

theorem elliptic_syzygy_univ (η : Int) :
    cIntSub
      (cIntMul (4, 0) (cIntMul (evalCPoly I_etaPoly η)
                               (cIntMul (evalCPoly I_etaPoly η) (evalCPoly I_etaPoly η))))
      (cIntMul (evalCPoly J_etaPoly η) (evalCPoly J_etaPoly η)) =
    cIntMul (27, 0) (evalCPoly discPhiPoly η) := by
  let lhs := cPolyMul ([4], []) (cPolyMul I_etaPoly (cPolyMul I_etaPoly I_etaPoly))
  let full := cPolySub lhs (cPolyMul J_etaPoly J_etaPoly)
  let rhs := cPolyMul ([27], []) discPhiPoly
  have h : evalCPoly full η = evalCPoly rhs η := cPoly_eq_of_trim full rhs rfl η
  have h4 : evalCPoly ([4], []) η = (4, 0) := by
    change (4 + η * 0, 0) = (4, 0)
    rw [my_int_mul_zero, my_int_add_zero]
  have h27 : evalCPoly ([27], []) η = (27, 0) := by
    change (27 + η * 0, 0) = (27, 0)
    rw [my_int_mul_zero, my_int_add_zero]
  rw [← h4, ← h27, ← eval_cPolyMul ([27], []) discPhiPoly η, ← h]
  dsimp only [full, lhs]
  rw [eval_cPolySub, eval_cPolyMul, eval_cPolyMul, eval_cPolyMul, eval_cPolyMul]

theorem Dmod_completed_square_univ (η : Int) :
    11459 * evalPoly D_modPoly η =
      11459 * (729 * ((η * η * (η * η)) * (η * η * (η * η))) +
               7486 * (((η * η) * (η * η)) * (η * η))) +
      (11459 * (η * η) - 2437) * (11459 * (η * η) - 2437) +
      750916522 := by
  let base : PolyExpr := .add (.const 66049)
    (.add (.mul (.const (-4874)) x2)
      (.add (.mul (.const 11459) x4)
        (.add (.mul (.const 7486) x6) (.mul (.const 729) x8))))
  let lhs : PolyExpr := .mul (.const 11459) base
  let sqTerm : PolyExpr := .sub (.mul (.const 11459) x2) (.const 2437)
  let rhs : PolyExpr := .add (.add (.mul (.const 11459)
    (.add (.mul (.const 729) x8) (.mul (.const 7486) x6)))
    (.mul sqTerm sqTerm)) (.const 750916522)
  have h1 : evalPoly D_modPoly η = evalExpr base η :=
    poly_list_eq_expr D_modPoly base rfl η
  have h2 : evalExpr lhs η = evalExpr rhs η := expr_eq_expr lhs rhs rfl η
  change 11459 * evalPoly D_modPoly η = evalExpr rhs η
  rw [h1]
  exact h2

theorem Dmod_pos_univ (η : Int) :
    PosOffset 750916521 (11459 * evalPoly D_modPoly η) := by
  rw [Dmod_completed_square_univ η]
  rcases int_sq_ofNat (11459 * (η * η) - 2437) with ⟨sq, hsq⟩
  rw [hsq]
  rcases int_sq_ofNat η with ⟨s, hs⟩
  rcases int_sq_ofNat (η * η) with ⟨q, hq⟩
  rcases int_sq_ofNat (η * η * (η * η)) with ⟨o, ho⟩
  have h6 : ((η * η) * (η * η)) * (η * η) = Int.ofNat (q * s) := by rw [hq, hs]; rfl
  rw [ho, h6]
  exact ⟨11459 * (729 * o + 7486 * (q * s)) + sq, rfl⟩

theorem discPhi_norm_sq_eq_Dmod (η : Int) :
    (evalCPoly discPhiPoly η).1 * (evalCPoly discPhiPoly η).1 +
    (evalCPoly discPhiPoly η).2 * (evalCPoly discPhiPoly η).2 = evalPoly D_modPoly η := by
  have h1 := congrArg Prod.fst (eval_cPolyMul discPhiPoly (cPolyConj discPhiPoly) η)
  rw [eval_cPolyConj] at h1
  have htrim : evalPoly (cPolyMul discPhiPoly (cPolyConj discPhiPoly)).1 η = evalPoly D_modPoly η :=
    poly_eq_of_trim (cPolyMul discPhiPoly (cPolyConj discPhiPoly)).1 D_modPoly rfl η
  calc
    (evalCPoly discPhiPoly η).1 * (evalCPoly discPhiPoly η).1 +
    (evalCPoly discPhiPoly η).2 * (evalCPoly discPhiPoly η).2
      = (evalCPoly discPhiPoly η).1 * (evalCPoly discPhiPoly η).1 -
        (evalCPoly discPhiPoly η).2 * (-(evalCPoly discPhiPoly η).2) := by
          rw [my_int_mul_neg, my_int_sub_eq_add_neg, my_int_neg_neg]
    _ = (cIntMul (evalCPoly discPhiPoly η) (cIntConj (evalCPoly discPhiPoly η))).1 := rfl
    _ = evalPoly (cPolyMul discPhiPoly (cPolyConj discPhiPoly)).1 η := h1.symm
    _ = evalPoly D_modPoly η := htrim

theorem discPhi_ne_zero_univ (η : Int) :
    evalCPoly discPhiPoly η ≠ (0, 0) := by
  intro hz
  have hre : (evalCPoly discPhiPoly η).1 = 0 := congrArg Prod.fst hz
  have him : (evalCPoly discPhiPoly η).2 = 0 := congrArg Prod.snd hz
  have hns : evalPoly D_modPoly η = 0 := by
    rw [← discPhi_norm_sq_eq_Dmod η, hre, him]; rfl
  exact posOffset_ne_zero (Dmod_pos_univ η) (by rw [hns]; rfl)

abbrev CMat4 := List (List CPoly)

def cMatMul4 (A B : CMat4) : CMat4 :=
  myMap (fun i =>
    myMap (fun j =>
      cPolyTrim (myFoldl cPolyAdd ([], []) (myMap (fun k =>
        cPolyMul (myGetD (myGetD A i []) k ([], [])) (myGetD (myGetD B k []) j ([], [])))
        myRange4)))
      myRange4)
    myRange4

def cMatId4 : CMat4 :=
  myMap (fun i =>
    myMap (fun j => cond (Nat.beq i j) ([1], []) ([], [])) myRange4)
    myRange4

def cMatPow4 : CMat4 → Nat → CMat4
  | _, .zero   => cMatId4
  | A, .succ n => cMatMul4 (cMatPow4 A n) A

def cMatTrace4 (A : CMat4) : CPoly :=
  cPolyTrim (myFoldl cPolyAdd ([], []) (myMap (fun i => myGetD (myGetD A i []) i ([], [])) myRange4))

def T_Phi_poly : CMat4 :=
  [ [([], []),   ([], []),   ([], []),   ([-1], [])],
    [([1], []),  ([], []),   ([], []),   ([-1], [])],
    [([], []),   ([1], []),  ([], []),   ([-1], [])],
    [([], []),   ([], []),   ([1], []),  ([], [0, -1])] ]

def M_tr_poly (i j : Nat) : CPoly :=
  cMatTrace4 (cMatPow4 T_Phi_poly (i + j))

def T_tr_table : List CPoly :=
  myMap (fun k => cMatTrace4 (cMatPow4 T_Phi_poly k)) myRange7

def M_tr_cached (i j : Nat) : CPoly :=
  myGetD T_tr_table (i + j) ([], [])

def det4Poly (m : Nat → Nat → CPoly) : CPoly :=
  let m0 := fun r c => match c with
    | .zero => m (r + 1) 1 | .succ .zero => m (r + 1) 2 | .succ (.succ _) => m (r + 1) 3
  let m1 := fun r c => match c with
    | .zero => m (r + 1) 0 | .succ .zero => m (r + 1) 2 | .succ (.succ _) => m (r + 1) 3
  let m2 := fun r c => match c with
    | .zero => m (r + 1) 0 | .succ .zero => m (r + 1) 1 | .succ (.succ _) => m (r + 1) 3
  let m3 := fun r c => match c with
    | .zero => m (r + 1) 0 | .succ .zero => m (r + 1) 1 | .succ (.succ _) => m (r + 1) 2
  let t0 := cPolyMul (m 0 0) (det3Poly m0)
  let t1 := cPolyMul (m 0 1) (det3Poly m1)
  let t2 := cPolyMul (m 0 2) (det3Poly m2)
  let t3 := cPolyMul (m 0 3) (det3Poly m3)
  cPolySub (cPolyAdd t0 t2) (cPolyAdd t1 t3)

inductive Idx4 where | c0 | c1 | c2 | c3

def Idx4.toNat : Idx4 → Nat
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2
  | .c3 => 3

theorem M_tr_entries_match (i j : Idx4) (η : Int) :
    evalCPoly (M_tr_poly i.toNat j.toNat) η = evalCPoly (M_tr_cached i.toNat j.toNat) η := by
  cases i <;> cases j <;> rfl

theorem det_M_tr_eq_disc_univ (η : Int) :
    evalCPoly (det4Poly M_tr_cached) η = evalCPoly discPhiPoly η :=
  cPoly_eq_of_trim (det4Poly M_tr_cached) discPhiPoly rfl η

#print axioms Gtilde_m1_pos_univ
#print axioms Gtilde_m2_pos_univ
#print axioms Gtilde_det_pos_univ
#print axioms Gtilde_cyclic_im_univ
#print axioms Ktilde_charpoly_coeff_univ
#print axioms c1_c2_sub_c3_eq_detL_univ
#print axioms Ltilde_diag_pos_univ
#print axioms Ltilde_m2_pos_univ
#print axioms Ltilde_det_pos_univ
#print axioms elliptic_syzygy_univ
#print axioms Dmod_completed_square_univ
#print axioms Dmod_pos_univ
#print axioms discPhi_norm_sq_eq_Dmod
#print axioms discPhi_ne_zero_univ
#print axioms det_M_tr_eq_disc_univ
#print axioms M_tr_entries_match

/-! ## 9. Universal Im(j) numerator, CP-zero remainders, and Cayley-Hamilton -/

def P_modPoly : List Int := [-167141, 0, -153878, 0, -32508, 0, 729]

theorem im_j_num_univ (η : Int) :
    (evalCPoly (cPolyMul ([256], [])
      (cPolyMul (cPolyMul I_etaPoly (cPolyMul I_etaPoly I_etaPoly))
                (cPolyConj discPhiPoly))) η).2 =
      -256 * η * evalPoly P_modPoly η := by
  let lhs := cPolyMul ([256], [])
    (cPolyMul (cPolyMul I_etaPoly (cPolyMul I_etaPoly I_etaPoly))
              (cPolyConj discPhiPoly))
  let rhsPoly := polyMul [0, -256] P_modPoly
  have h := poly_eq_of_trim lhs.2 rhsPoly rfl η
  have hmul := eval_polyMul [0, -256] P_modPoly η
  have h256 : evalPoly [0, -256] η = -256 * η := by
    change 0 + η * (-256 + η * 0) = -256 * η
    rw [my_int_mul_zero, my_int_add_zero, my_int_zero_add, my_int_mul_comm]
  change evalPoly lhs.2 η = -256 * η * evalPoly P_modPoly η
  rw [h, hmul, h256]

theorem Pmod_cp_remainder_univ (η : Int) :
    9 * evalPoly P_modPoly η =
      (9 * (η * η) - 511) *
        (729 * ((η * η) * (η * η)) + 8883 * (η * η) + 350479) +
      177590500 := by
  let qExpr : PolyExpr :=
    .add (.add (.mul (.const 729) x4) (.mul (.const 8883) x2)) (.const 350479)
  let rhs : PolyExpr :=
    .add (.mul (.sub (.mul (.const 9) x2) (.const 511)) qExpr) (.const 177590500)
  have h1 := poly_list_eq_expr (polyScale 9 P_modPoly) rhs rfl η
  rw [eval_polyScale] at h1
  exact h1

theorem Dmod_cp_remainder_univ (η : Int) :
    729 * evalPoly D_modPoly η =
      (9 * (η * η) - 511) *
        (59049 * ((η * η) * (η * η) * (η * η)) +
         3959037 * ((η * η) * (η * η)) +
         225713502 * (η * η) + 12815116264) +
      6548572560625 := by
  let qExpr : PolyExpr :=
    .add (.add (.add (.mul (.const 59049) x6) (.mul (.const 3959037) x4))
               (.mul (.const 225713502) x2))
         (.const 12815116264)
  let rhs : PolyExpr :=
    .add (.mul (.sub (.mul (.const 9) x2) (.const 511)) qExpr)
         (.const 6548572560625)
  have h1 := poly_list_eq_expr (polyScale 729 D_modPoly) rhs rfl η
  rw [eval_polyScale] at h1
  exact h1

def cMatAdd4 (A B : CMat4) : CMat4 :=
  myMap (fun i =>
    myMap (fun j =>
      cPolyTrim (cPolyAdd (myGetD (myGetD A i []) j ([], []))
                          (myGetD (myGetD B i []) j ([], []))))
      myRange4)
    myRange4

def cMatScale4 (s : CPoly) (A : CMat4) : CMat4 :=
  myMap (fun i =>
    myMap (fun j =>
      cPolyTrim (cPolyMul s (myGetD (myGetD A i []) j ([], []))))
      myRange4)
    myRange4

def T_Phi_CH : CMat4 :=
  cMatAdd4 (cMatPow4 T_Phi_poly 4)
    (cMatAdd4 (cMatScale4 ([], [0, 1]) (cMatPow4 T_Phi_poly 3))
      (cMatAdd4 (cMatPow4 T_Phi_poly 2)
        (cMatAdd4 T_Phi_poly cMatId4)))

private def zeroMat4 : CMat4 :=
  myMap (fun _ => myMap (fun _ => ([], [])) myRange4) myRange4

private theorem T_Phi_CH_eq_zero : T_Phi_CH = zeroMat4 := rfl

theorem T_Phi_cayley_hamilton_univ (i j : Idx4) (η : Int) :
    evalCPoly (myGetD (myGetD T_Phi_CH i.toNat []) j.toNat ([], [])) η = (0, 0) := by
  rw [T_Phi_CH_eq_zero]
  cases i <;> cases j <;> rfl

def discYdEta0Poly : List Int :=
  [301181440000, 45177216000, 15447073600, -4597242720,
   274738100, 22714244, 13693521]

private def pS1 : List Int := [-540000, -40000, 3069, 3700]
private def pS2 : List Int := [0, 0, 31, 59]
private def pS3 : List Int := [0, 0, -1, 1]
private def pS4 : List Int := [-7507, 23692]
private def pS5 : List Int := [-64, 86]
private def pS6 : List Int := [-4, 3]
private def pS7 : List Int := [30894, 32000]

private def sosPoly : List Int :=
  polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd
    (polyMul pS1 pS1) (polyMul pS2 pS2))
    (polyScale 7 (polyMul pS3 pS3)))
    [0, 0, 0, 0, 0, 0, 33])
    (polyMul [0, 0, 1] (polyMul pS4 pS4)))
    (polyMul [0, 0, 1] (polyMul pS5 pS5)))
    (polyMul [0, 0, 1] (polyMul pS6 pS6)))
    [0, 0, 0, 0, 102])
    (polyMul pS7 pS7))
    [0, 0, 16081234439])
    [8627000764]

theorem discYd_eta0_sos_univ (τ : Int) :
    PosOffset 8627000763 (evalPoly discYdEta0Poly τ) := by
  have h := poly_eq_of_trim discYdEta0Poly sosPoly rfl τ
  have hm1 := poly_list_eq_expr [0, 0, 0, 0, 0, 0, 33] (.mul (.const 33) x6) rfl τ
  have hm2 := poly_list_eq_expr [0, 0, 1] x2 rfl τ
  have hm3 := poly_list_eq_expr [0, 0, 0, 0, 102] (.mul (.const 102) x4) rfl τ
  have hm4 := poly_list_eq_expr [0, 0, 16081234439] (.mul (.const 16081234439) x2) rfl τ
  have hm5 := poly_list_eq_expr [8627000764] (.const 8627000764) rfl τ
  change PosOffset 8627000763 (evalPoly discYdEta0Poly τ)
  rw [h]
  unfold sosPoly
  rw [eval_polyAdd, eval_polyAdd, eval_polyAdd, eval_polyAdd, eval_polyAdd,
      eval_polyAdd, eval_polyAdd, eval_polyAdd, eval_polyAdd, eval_polyAdd,
      eval_polyMul, eval_polyMul, eval_polyScale, eval_polyMul,
      eval_polyMul, eval_polyMul, eval_polyMul, eval_polyMul,
      eval_polyMul, eval_polyMul, eval_polyMul,
      hm1, hm2, hm3, hm4, hm5]
  rcases int_sq_ofNat (evalPoly pS1 τ) with ⟨n1, hn1⟩
  rcases int_sq_ofNat (evalPoly pS2 τ) with ⟨n2, hn2⟩
  rcases int_sq_ofNat (evalPoly pS3 τ) with ⟨n3, hn3⟩
  rcases int_sq_ofNat (evalPoly pS4 τ) with ⟨n4, hn4⟩
  rcases int_sq_ofNat (evalPoly pS5 τ) with ⟨n5, hn5⟩
  rcases int_sq_ofNat (evalPoly pS6 τ) with ⟨n6, hn6⟩
  rcases int_sq_ofNat (evalPoly pS7 τ) with ⟨n7, hn7⟩
  rcases int_sq_ofNat τ with ⟨st, hst⟩
  rcases int_sq_ofNat (τ * τ) with ⟨qt, hqt⟩
  have h6 : (τ * τ) * (τ * τ) * (τ * τ) = Int.ofNat (qt * st) := by
    rw [hqt, hst]; rfl
  change PosOffset 8627000763
    ((((((((((evalPoly pS1 τ * evalPoly pS1 τ + evalPoly pS2 τ * evalPoly pS2 τ) +
      7 * (evalPoly pS3 τ * evalPoly pS3 τ)) + 33 * ((τ * τ) * (τ * τ) * (τ * τ))) +
      (τ * τ) * (evalPoly pS4 τ * evalPoly pS4 τ)) +
      (τ * τ) * (evalPoly pS5 τ * evalPoly pS5 τ)) +
      (τ * τ) * (evalPoly pS6 τ * evalPoly pS6 τ)) +
      102 * ((τ * τ) * (τ * τ))) +
      evalPoly pS7 τ * evalPoly pS7 τ) + 16081234439 * (τ * τ)) + 8627000764)
  rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, h6, hqt, hst]
  exact ⟨n1 + n2 + 7 * n3 + 33 * (qt * st) + st * n4 +
         st * n5 + st * n6 + 102 * qt + n7 + 16081234439 * st, rfl⟩

def trL_tilde : CPoly :=
  cPolyAdd (L_tilde 0 0) (cPolyAdd (L_tilde 1 1) (L_tilde 2 2))

def c2L_tilde : CPoly :=
  cPolyAdd
    (det2Poly (L_tilde 0 0) (L_tilde 0 1) (L_tilde 1 0) (L_tilde 1 1))
    (cPolyAdd
      (det2Poly (L_tilde 0 0) (L_tilde 0 2) (L_tilde 2 0) (L_tilde 2 2))
      (det2Poly (L_tilde 1 1) (L_tilde 1 2) (L_tilde 2 1) (L_tilde 2 2)))

theorem Ltilde_tr_c2_pos_univ (η : Int) :
    PosOffset 771 (evalCPoly trL_tilde η).1 ∧
    PosOffset 188211 (evalCPoly c2L_tilde η).1 := by
  refine ⟨?_, ?_⟩
  · have h := poly_list_eq_expr trL_tilde.1 (poly2 62 772) rfl η
    change PosOffset 771 (evalPoly trL_tilde.1 η); rw [h]
    exact ofNat_quad2 (a1 := 62) 771 η
  · have h := poly_list_eq_expr c2L_tilde.1 (poly4 1279 31966 188212) rfl η
    change PosOffset 188211 (evalPoly c2L_tilde.1 η); rw [h]
    exact ofNat_quad4 (a2 := 1279) (a1 := 31966) 188211 η

theorem tb_m1_pos_univ (a_n t_n : Nat) (η : Int) :
    PosOffset a_n
      (Int.ofNat (a_n + 1) + Int.ofNat t_n * (evalCPoly (L_tilde 0 0) η).1) := by
  rcases (Ltilde_diag_pos_univ η).1 with ⟨k, hk⟩
  rw [hk]
  refine ⟨t_n * (k + 152), ?_⟩
  change Int.ofNat ((a_n + 1) + t_n * (k + 152)) =
    Int.ofNat (t_n * (k + 152) + (a_n + 1))
  rw [nat_add_comm (a_n + 1) (t_n * (k + 152))]

#print axioms im_j_num_univ
#print axioms Pmod_cp_remainder_univ
#print axioms Dmod_cp_remainder_univ
#print axioms T_Phi_cayley_hamilton_univ
#print axioms discYd_eta0_sos_univ
#print axioms Ltilde_tr_c2_pos_univ
#print axioms tb_m1_pos_univ

/-! ## 10. η_CP Δ_y SOS, off-diagonal & rank-1 impossibilities, 2x2 tbMat -/

theorem my_int_neg_add (a b : Int) : -(a + b) = -a + -b := by
  rw [← zOf_toPair a, ← zOf_toPair b, zOf_add, zOf_neg, zOf_neg, zOf_neg, zOf_add]

def discYdEtaCPPoly : List Int :=
  [10003760353440000, -83698128290448000, 295576335906264000,
   -571475284999153920, 645796866589545636, -407082822157234188,
   112008798482038081]

private def pU  : List Int := [-1, 2]
private def pU2 : List Int := polyMul pU pU
private def pU4 : List Int := polyMul pU2 pU2
private def pU6 : List Int := polyMul pU4 pU2

private def pQ1 : List Int := [-55496862, 76000000]
private def pQ2 : List Int := [-4482650, 2]
private def pQ3 : List Int := [-546743792, 668000000]
private def pQ4 : List Int := [-28311, 20000]
private def pQ5 : List Int := [-9946, 2]
private def pQ6 : List Int := [-566764313, 767153962]
private def pQ7 : List Int := [-36620, 20000]
private def pQ8 : List Int := [-6971, 2]

private def sosCPPoly : List Int :=
  polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd
    (polyAdd (polyAdd (polyAdd
      (polyMul pQ1 pQ1) (polyMul pQ2 pQ2))
      (polyMul pU4 (polyMul pQ3 pQ3)))
      (polyMul pU4 (polyMul pQ4 pQ4)))
      (polyMul pU4 (polyMul pQ5 pQ5)))
      (polyMul pU2 (polyMul pQ6 pQ6)))
      (polyMul pU2 (polyMul pQ7 pQ7)))
      (polyMul pU2 (polyMul pQ8 pQ8)))
      (polyScale 452798382038080 pU6))
      (polyScale 100000094602507 pU4))
      (polyScale 16413267393029114 pU2))
      [24038036664644]

theorem discYd_etaCP_sos_univ (τ : Int) :
    PosOffset 24038036664643 (64 * evalPoly discYdEtaCPPoly τ) := by
  have h := poly_eq_of_trim (polyScale 64 discYdEtaCPPoly) sosCPPoly rfl τ
  rw [eval_polyScale] at h
  have hc : evalPoly [24038036664644] τ = 24038036664644 := by
    change 24038036664644 + τ * 0 = 24038036664644
    rw [my_int_mul_zero, my_int_add_zero]
  rw [h]
  unfold sosCPPoly pU6 pU4 pU2
  repeat (first | rw [eval_polyAdd] | rw [eval_polyScale] | rw [eval_polyMul])
  rw [hc]
  rcases int_sq_ofNat (evalPoly pQ1 τ) with ⟨n1, hn1⟩
  rcases int_sq_ofNat (evalPoly pQ2 τ) with ⟨n2, hn2⟩
  rcases int_sq_ofNat (evalPoly pQ3 τ) with ⟨n3, hn3⟩
  rcases int_sq_ofNat (evalPoly pQ4 τ) with ⟨n4, hn4⟩
  rcases int_sq_ofNat (evalPoly pQ5 τ) with ⟨n5, hn5⟩
  rcases int_sq_ofNat (evalPoly pQ6 τ) with ⟨n6, hn6⟩
  rcases int_sq_ofNat (evalPoly pQ7 τ) with ⟨n7, hn7⟩
  rcases int_sq_ofNat (evalPoly pQ8 τ) with ⟨n8, hn8⟩
  rcases int_sq_ofNat (evalPoly pU τ) with ⟨nu, hnu⟩
  have hu2 : evalPoly pU τ * evalPoly pU τ = Int.ofNat nu := hnu
  have hu4 : Int.ofNat nu * Int.ofNat nu = Int.ofNat (nu * nu) := rfl
  have hu6 : Int.ofNat (nu * nu) * Int.ofNat nu = Int.ofNat ((nu * nu) * nu) := rfl
  rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hu2, hu4, hu6]
  exact ⟨n1 + n2 + (nu * nu) * n3 + (nu * nu) * n4 + (nu * nu) * n5 +
         nu * n6 + nu * n7 + nu * n8 +
         452798382038080 * ((nu * nu) * nu) +
         100000094602507 * (nu * nu) +
         16413267393029114 * nu, rfl⟩

theorem Gtilde_offdiag_nonzero_univ (η : Int) :
    PosOffset 195 (evalCPoly (cPolyMul (G_tilde 0 1) (cPolyConj (G_tilde 0 1))) η).1 ∧
    PosOffset 195 (evalCPoly (cPolyMul (G_tilde 1 2) (cPolyConj (G_tilde 1 2))) η).1 ∧
    PosOffset 63  (evalCPoly (cPolyMul (G_tilde 0 2) (cPolyConj (G_tilde 0 2))) η).1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := poly_list_eq_expr
      (cPolyMul (G_tilde 0 1) (cPolyConj (G_tilde 0 1))).1 (poly2 1 196) rfl η
    change PosOffset 195 (evalPoly _ η); rw [h]
    exact ofNat_quad2 (a1 := 1) 195 η
  · have h := poly_list_eq_expr
      (cPolyMul (G_tilde 1 2) (cPolyConj (G_tilde 1 2))).1 (poly2 144 196) rfl η
    change PosOffset 195 (evalPoly _ η); rw [h]
    exact ofNat_quad2 (a1 := 144) 195 η
  · have h := poly_list_eq_expr
      (cPolyMul (G_tilde 0 2) (cPolyConj (G_tilde 0 2))).1 (poly2 9 64) rfl η
    change PosOffset 63 (evalPoly _ η); rw [h]
    exact ofNat_quad2 (a1 := 9) 63 η

theorem rank1_cross_ratio_impossible_univ (τ : Int) :
    ¬ (13 * τ + 56 = 0 ∧ 15 * τ - 56 = 0) ∧
    ¬ (281 * τ - 126 = 0 ∧ 125 * τ - 126 = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    let lhs : PolyExpr :=
      .sub (.mul (.const 15) (.add (.mul (.const 13) .var) (.const 56)))
           (.mul (.const 13) (.sub (.mul (.const 15) .var) (.const 56)))
    have hc := expr_eq_expr lhs (.const 1568) rfl τ
    have hz : evalExpr lhs τ = 0 := by
      change 15 * (13 * τ + 56) - 13 * (15 * τ - 56) = 0
      rw [h1, h2]; rfl
    rw [hz] at hc
    cases hc
  · rintro ⟨h1, h2⟩
    let lhs : PolyExpr :=
      .sub (.mul (.const 125) (.sub (.mul (.const 281) .var) (.const 126)))
           (.mul (.const 281) (.sub (.mul (.const 125) .var) (.const 126)))
    have hc := expr_eq_expr lhs (.const 19656) rfl τ
    have hz : evalExpr lhs τ = 0 := by
      change 125 * (281 * τ - 126) - 281 * (125 * τ - 126) = 0
      rw [h1, h2]; rfl
    rw [hz] at hc
    cases hc

theorem Ltilde_diag_im_zero (η : Int) :
    (evalCPoly (L_tilde 0 0) η).2 = 0 ∧
    (evalCPoly (L_tilde 1 1) η).2 = 0 ∧
    (evalCPoly (L_tilde 2 2) η).2 = 0 :=
  ⟨poly_eq_of_trim (L_tilde 0 0).2 [] rfl η,
   poly_eq_of_trim (L_tilde 1 1).2 [] rfl η,
   poly_eq_of_trim (L_tilde 2 2).2 [] rfl η⟩

theorem cIntScale_mul2 (t : Int) (u v : CInt) :
    (cIntMul (t * u.1, t * u.2) (t * v.1, t * v.2)).1 = (t * t) * (cIntMul u v).1 := by
  unfold cIntMul
  change (t * u.1) * (t * v.1) - (t * u.2) * (t * v.2) = (t * t) * (u.1 * v.1 - u.2 * v.2)
  have h1 : ∀ x y : Int, (t * x) * (t * y) = (t * t) * (x * y) := by
    intro x y
    rw [my_int_mul_assoc t x (t * y), ← my_int_mul_assoc x t y,
        my_int_mul_comm x t, my_int_mul_assoc t x y, ← my_int_mul_assoc t t (x * y)]
  rw [h1 u.1 v.1, h1 u.2 v.2, my_int_sub_eq_add_neg,
      ← my_int_mul_neg (t * t) (u.2 * v.2),
      ← my_int_mul_add (t * t) (u.1 * v.1) (-(u.2 * v.2)),
      ← my_int_sub_eq_add_neg (u.1 * v.1) (u.2 * v.2)]

private theorem int_diag_mul2 (a t l00 l11 : Int) :
    (a + t * l00) * (a + t * l11) =
      (a * a + a * t * (l00 + l11)) + (t * t) * (l00 * l11) := by
  rw [my_int_add_mul a (t * l00) (a + t * l11),
      my_int_mul_add a a (t * l11), my_int_mul_add (t * l00) a (t * l11),
      my_int_mul_comm (t * l00) a, ← my_int_mul_assoc a t l11,
      ← my_int_mul_assoc a t l00]
  have hlt : (t * l00) * (t * l11) = (t * t) * (l00 * l11) := by
    rw [my_int_mul_assoc t l00 (t * l11), ← my_int_mul_assoc l00 t l11,
        my_int_mul_comm l00 t, my_int_mul_assoc t l00 l11,
        ← my_int_mul_assoc t t (l00 * l11)]
  rw [hlt, my_int_add_assoc (a * a) (a * t * l11) (a * t * l00 + (t * t) * (l00 * l11)),
      ← my_int_add_assoc (a * t * l11) (a * t * l00) ((t * t) * (l00 * l11)),
      my_int_add_comm (a * t * l11) (a * t * l00),
      ← my_int_mul_add (a * t) l00 l11,
      ← my_int_add_assoc (a * a) (a * t * (l00 + l11)) ((t * t) * (l00 * l11))]

def tbEntry (a t : Int) (i j : Nat) (η : Int) : CInt :=
  let l := evalCPoly (L_tilde i j) η
  cond (Nat.beq i j) (a + t * l.1, t * l.2) (t * l.1, t * l.2)

def det2CInt (a b c d : CInt) : CInt := cIntSub (cIntMul a d) (cIntMul b c)

theorem tb_m2_pos_univ (a_n t_n : Nat) (η : Int) :
    PosOffset (a_n * a_n + 2 * a_n)
      (det2CInt (tbEntry (Int.ofNat (a_n + 1)) (Int.ofNat t_n) 0 0 η)
                (tbEntry (Int.ofNat (a_n + 1)) (Int.ofNat t_n) 0 1 η)
                (tbEntry (Int.ofNat (a_n + 1)) (Int.ofNat t_n) 1 0 η)
                (tbEntry (Int.ofNat (a_n + 1)) (Int.ofNat t_n) 1 1 η)).1 := by
  let a : Int := Int.ofNat (a_n + 1)
  let t : Int := Int.ofNat t_n
  rcases Ltilde_diag_im_zero η with ⟨hi0, hi1, _⟩
  rcases (Ltilde_diag_pos_univ η).1 with ⟨k0, hk0⟩
  rcases (Ltilde_diag_pos_univ η).2.1 with ⟨k1, hk1⟩
  rcases (Ltilde_m2_pos_univ η).1 with ⟨k2, hk2⟩
  have hdet2 :
      (det2CInt (tbEntry a t 0 0 η) (tbEntry a t 0 1 η)
                 (tbEntry a t 1 0 η) (tbEntry a t 1 1 η)).1 =
        (a * a + a * t * ((evalCPoly (L_tilde 0 0) η).1 + (evalCPoly (L_tilde 1 1) η).1)) +
        (t * t) * (evalCPoly (det2Poly (L_tilde 0 0) (L_tilde 0 1) (L_tilde 1 0) (L_tilde 1 1)) η).1 := by
    unfold det2CInt tbEntry cIntSub cIntMul
    change ((a + t * (evalCPoly (L_tilde 0 0) η).1) * (a + t * (evalCPoly (L_tilde 1 1) η).1) -
            (t * (evalCPoly (L_tilde 0 0) η).2) * (t * (evalCPoly (L_tilde 1 1) η).2)) -
           (cIntMul (t * (evalCPoly (L_tilde 0 1) η).1, t * (evalCPoly (L_tilde 0 1) η).2)
                    (t * (evalCPoly (L_tilde 1 0) η).1, t * (evalCPoly (L_tilde 1 0) η).2)).1 = _
    have hsz : ∀ x : Int, x - 0 = x := fun x => my_int_add_zero x
    rw [hi0, hi1, my_int_mul_zero, my_int_zero_mul, hsz]
    rw [int_diag_mul2, cIntScale_mul2]
    unfold det2Poly
    rw [eval_cPolySub, eval_cPolyMul, eval_cPolyMul]
    change (a * a + a * t * ((evalCPoly (L_tilde 0 0) η).1 + (evalCPoly (L_tilde 1 1) η).1)) +
           (t * t) * ((evalCPoly (L_tilde 0 0) η).1 * (evalCPoly (L_tilde 1 1) η).1) -
           (t * t) * (cIntMul (evalCPoly (L_tilde 0 1) η) (evalCPoly (L_tilde 1 0) η)).1 =
           (a * a + a * t * ((evalCPoly (L_tilde 0 0) η).1 + (evalCPoly (L_tilde 1 1) η).1)) +
           (t * t) * (cIntSub (cIntMul (evalCPoly (L_tilde 0 0) η) (evalCPoly (L_tilde 1 1) η))
                              (cIntMul (evalCPoly (L_tilde 0 1) η) (evalCPoly (L_tilde 1 0) η))).1
    have hd : (cIntSub (cIntMul (evalCPoly (L_tilde 0 0) η) (evalCPoly (L_tilde 1 1) η))
                       (cIntMul (evalCPoly (L_tilde 0 1) η) (evalCPoly (L_tilde 1 0) η))).1 =
        (evalCPoly (L_tilde 0 0) η).1 * (evalCPoly (L_tilde 1 1) η).1 -
        (cIntMul (evalCPoly (L_tilde 0 1) η) (evalCPoly (L_tilde 1 0) η)).1 := by
      unfold cIntSub cIntMul
      change ((evalCPoly (L_tilde 0 0) η).1 * (evalCPoly (L_tilde 1 1) η).1 -
              (evalCPoly (L_tilde 0 0) η).2 * (evalCPoly (L_tilde 1 1) η).2) - _ = _
      rw [hi0, hi1, my_int_zero_mul, hsz]
    rw [hd, my_int_sub_eq_add_neg, my_int_add_assoc,
        ← my_int_mul_neg (t * t), ← my_int_mul_add (t * t), ← my_int_sub_eq_add_neg]
  change PosOffset (a_n * a_n + 2 * a_n)
    (det2CInt (tbEntry a t 0 0 η) (tbEntry a t 0 1 η)
              (tbEntry a t 1 0 η) (tbEntry a t 1 1 η)).1
  rw [hdet2, hk0, hk1, hk2]
  have ha : (a_n + 1) * (a_n + 1) = (a_n * a_n + 2 * a_n) + 1 := by
    have h2a : 2 * a_n = a_n + a_n := by rw [nat_succ_mul 1 a_n, nat_one_mul]
    rw [nat_add_mul a_n 1 (a_n + 1), nat_mul_add a_n a_n 1, nat_mul_one a_n,
        nat_one_mul (a_n + 1), nat_add_assoc (a_n * a_n) a_n (a_n + 1),
        ← nat_add_assoc a_n a_n 1, ← h2a, ← nat_add_assoc (a_n * a_n) (2 * a_n) 1]
  refine ⟨(a_n + 1) * t_n * ((k0 + 152) + (k1 + 305)) + t_n * t_n * (k2 + 44596), ?_⟩
  change Int.ofNat (((a_n + 1) * (a_n + 1) + (a_n + 1) * t_n * ((k0 + 152) + (k1 + 305))) +
                    t_n * t_n * (k2 + 44596)) =
    Int.ofNat (((a_n + 1) * t_n * ((k0 + 152) + (k1 + 305)) + t_n * t_n * (k2 + 44596)) +
               ((a_n * a_n + 2 * a_n) + 1))
  rw [ha, nat_add_assoc (((a_n * a_n + 2 * a_n) + 1)) ((a_n + 1) * t_n * ((k0 + 152) + (k1 + 305))) _,
      nat_add_comm ((a_n * a_n + 2 * a_n) + 1) _]

#print axioms discYd_etaCP_sos_univ
#print axioms Gtilde_offdiag_nonzero_univ
#print axioms rank1_cross_ratio_impossible_univ
#print axioms tb_m2_pos_univ

/-! ## 11. Full 3x3 Sylvester minor positivity tb_m3_pos_univ -/

def cIntNeg (x : CInt) : CInt := (-x.1, -x.2)
def cIntScale (s : Int) (x : CInt) : CInt := (s * x.1, s * x.2)

def det3CInt (m : Nat → Nat → CInt) : CInt :=
  cIntAdd
    (cIntSub
      (cIntMul (m 0 0) (det2CInt (m 1 1) (m 1 2) (m 2 1) (m 2 2)))
      (cIntMul (m 0 1) (det2CInt (m 1 0) (m 1 2) (m 2 0) (m 2 2))))
    (cIntMul (m 0 2) (det2CInt (m 1 0) (m 1 1) (m 2 0) (m 2 1)))

theorem det3CInt_congr (m1 m2 : Nat → Nat → CInt)
    (h : ∀ i j, m1 i j = m2 i j) : det3CInt m1 = det3CInt m2 := by
  unfold det3CInt det2CInt
  rw [h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, h 2 0, h 2 1, h 2 2]

theorem cInt_add_zero (x : CInt) : cIntAdd x (0, 0) = x := by
  cases x; unfold cIntAdd; rw [my_int_add_zero, my_int_add_zero]

theorem cInt_zero_add (x : CInt) : cIntAdd (0, 0) x = x := by
  cases x; unfold cIntAdd; rw [my_int_zero_add, my_int_zero_add]

theorem cInt_add_comm (x y : CInt) : cIntAdd x y = cIntAdd y x := by
  unfold cIntAdd; rw [my_int_add_comm x.1 y.1, my_int_add_comm x.2 y.2]

theorem cInt_add_assoc (x y z : CInt) :
    cIntAdd (cIntAdd x y) z = cIntAdd x (cIntAdd y z) := by
  unfold cIntAdd; rw [my_int_add_assoc, my_int_add_assoc]

theorem cInt_sub_eq (x y : CInt) : cIntSub x y = cIntAdd x (cIntNeg y) := rfl

theorem cInt_sub_zero (x : CInt) : cIntSub x (0, 0) = x := by
  cases x with | mk x1 x2 =>
  unfold cIntSub; change (x1 - 0, x2 - 0) = (x1, x2)
  rw [my_int_sub_eq_add_neg, my_int_sub_eq_add_neg]
  change (x1 + 0, x2 + 0) = (x1, x2)
  rw [my_int_add_zero, my_int_add_zero]

theorem cInt_neg_add (x y : CInt) :
    cIntNeg (cIntAdd x y) = cIntAdd (cIntNeg x) (cIntNeg y) := by
  unfold cIntNeg cIntAdd; rw [my_int_neg_add, my_int_neg_add]

theorem cInt_swap4 (u v w t : CInt) :
    cIntAdd (cIntAdd u v) (cIntAdd w t) = cIntAdd (cIntAdd u w) (cIntAdd v t) := by
  rw [cInt_add_assoc u v (cIntAdd w t), ← cInt_add_assoc v w t,
      cInt_add_comm v w, cInt_add_assoc w v t, ← cInt_add_assoc u w (cIntAdd v t)]

theorem cInt_rearrange6 (X Y Z W U V : CInt) :
    cIntAdd (cIntAdd (cIntAdd X Y) Z) (cIntAdd (cIntAdd W U) V) =
      cIntAdd (cIntAdd X (cIntAdd W Y)) (cIntAdd (cIntAdd U Z) V) := by
  rw [cInt_add_assoc (cIntAdd X Y) Z (cIntAdd (cIntAdd W U) V),
      ← cInt_add_assoc Z (cIntAdd W U) V,
      cInt_add_comm Z (cIntAdd W U),
      ← cInt_add_assoc (cIntAdd X Y) (cIntAdd (cIntAdd W U) Z) V,
      cInt_add_assoc W U Z,
      cInt_swap4 X Y W (cIntAdd U Z),
      cInt_add_assoc X W (cIntAdd Y (cIntAdd U Z)),
      ← cInt_add_assoc W Y (cIntAdd U Z),
      ← cInt_add_assoc X (cIntAdd W Y) (cIntAdd U Z),
      cInt_add_assoc (cIntAdd X (cIntAdd W Y)) (cIntAdd U Z) V]

theorem cInt_mul_comm (x y : CInt) : cIntMul x y = cIntMul y x := by
  unfold cIntMul
  rw [my_int_mul_comm x.1 y.1, my_int_mul_comm x.2 y.2,
      my_int_mul_comm x.1 y.2, my_int_mul_comm x.2 y.1,
      my_int_add_comm (y.2 * x.1) (y.1 * x.2)]

theorem my_int_swap4 (u v w t : Int) :
    (u + v) + (w + t) = (u + w) + (v + t) := by
  rw [my_int_add_assoc u v (w + t), ← my_int_add_assoc v w t,
      my_int_add_comm v w, my_int_add_assoc w v t, ← my_int_add_assoc u w (v + t)]

theorem cInt_mul_add (x y z : CInt) :
    cIntMul x (cIntAdd y z) = cIntAdd (cIntMul x y) (cIntMul x z) := by
  unfold cIntMul cIntAdd
  rw [my_int_mul_add, my_int_mul_add, my_int_mul_add, my_int_mul_add,
      my_int_sub_eq_add_neg (x.1 * y.1 + x.1 * z.1), my_int_neg_add,
      my_int_sub_eq_add_neg (x.1 * y.1), my_int_sub_eq_add_neg (x.1 * z.1),
      my_int_swap4 (x.1 * y.1) (x.1 * z.1) (-(x.2 * y.2)) (-(x.2 * z.2)),
      my_int_swap4 (x.1 * y.2) (x.1 * z.2) (x.2 * y.1) (x.2 * z.1)]

theorem cInt_add_mul (x y z : CInt) :
    cIntMul (cIntAdd x y) z = cIntAdd (cIntMul x z) (cIntMul y z) := by
  rw [cInt_mul_comm (cIntAdd x y) z, cInt_mul_add, cInt_mul_comm z x, cInt_mul_comm z y]

theorem cInt_neg_mul (x y : CInt) :
    cIntMul (cIntNeg x) y = cIntNeg (cIntMul x y) := by
  unfold cIntMul cIntNeg
  rw [my_int_neg_mul, my_int_neg_mul, my_int_neg_mul, my_int_neg_mul,
      my_int_sub_eq_add_neg (-(x.1 * y.1)),
      my_int_sub_eq_add_neg (x.1 * y.1), my_int_neg_add,
      my_int_neg_add (x.1 * y.2) (x.2 * y.1)]

theorem cInt_mul_neg (x y : CInt) :
    cIntMul x (cIntNeg y) = cIntNeg (cIntMul x y) := by
  rw [cInt_mul_comm, cInt_neg_mul, cInt_mul_comm]

theorem cIntScale_add (s : Int) (x y : CInt) :
    cIntScale s (cIntAdd x y) = cIntAdd (cIntScale s x) (cIntScale s y) := by
  unfold cIntScale cIntAdd; rw [my_int_mul_add, my_int_mul_add]

theorem cIntScale_neg (s : Int) (x : CInt) :
    cIntNeg (cIntScale s x) = cIntScale s (cIntNeg x) := by
  unfold cIntNeg cIntScale; rw [my_int_mul_neg, my_int_mul_neg]

theorem cIntScale_scale (s t : Int) (x : CInt) :
    cIntScale s (cIntScale t x) = cIntScale (s * t) x := by
  unfold cIntScale; rw [my_int_mul_assoc, my_int_mul_assoc]

theorem cIntScale_mul_left (s : Int) (x y : CInt) :
    cIntMul (cIntScale s x) y = cIntScale s (cIntMul x y) := by
  unfold cIntMul cIntScale
  rw [my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc,
      my_int_sub_eq_add_neg, my_int_sub_eq_add_neg (x.1 * y.1),
      my_int_mul_add, my_int_mul_neg, my_int_mul_add]

theorem cIntScale_mul_right (s : Int) (x y : CInt) :
    cIntMul x (cIntScale s y) = cIntScale s (cIntMul x y) := by
  rw [cInt_mul_comm, cIntScale_mul_left, cInt_mul_comm]

theorem cIntMul_scalar (a : Int) (x : CInt) :
    cIntMul (a, 0) x = cIntScale a x := by
  unfold cIntMul cIntScale
  rw [my_int_zero_mul, my_int_zero_mul]
  change (a * x.1 + 0, a * x.2 + 0) = (a * x.1, a * x.2)
  rw [my_int_add_zero, my_int_add_zero]

theorem cIntMul_scalar_right (a : Int) (x : CInt) :
    cIntMul x (a, 0) = cIntScale a x := by
  rw [cInt_mul_comm, cIntMul_scalar]

theorem cIntScale_zero_vec (s : Int) : cIntScale s (0, 0) = (0, 0) := by
  unfold cIntScale; rw [my_int_mul_zero]

def evalHom4 (a t : Int) (h : CInt × CInt × CInt × CInt) : CInt :=
  cIntAdd (cIntAdd (cIntScale (a * a * a) h.1) (cIntScale (a * a * t) h.2.1))
          (cIntAdd (cIntScale (a * t * t) h.2.2.1) (cIntScale (t * t * t) h.2.2.2))

private theorem evalHom4_add (a t : Int) (u v : CInt × CInt × CInt × CInt) :
    cIntAdd (evalHom4 a t u) (evalHom4 a t v) =
      evalHom4 a t (cIntAdd u.1 v.1, cIntAdd u.2.1 v.2.1,
                    cIntAdd u.2.2.1 v.2.2.1, cIntAdd u.2.2.2 v.2.2.2) := by
  unfold evalHom4
  rw [cInt_swap4 (cIntAdd (cIntScale (a * a * a) u.1) (cIntScale (a * a * t) u.2.1)) _
                 (cIntAdd (cIntScale (a * a * a) v.1) (cIntScale (a * a * t) v.2.1)) _,
      cInt_swap4 (cIntScale (a * a * a) u.1) _ (cIntScale (a * a * a) v.1) _,
      cInt_swap4 (cIntScale (a * t * t) u.2.2.1) _ (cIntScale (a * t * t) v.2.2.1) _,
      cIntScale_add, cIntScale_add, cIntScale_add, cIntScale_add]

private theorem evalHom4_sub (a t : Int) (u v : CInt × CInt × CInt × CInt) :
    cIntSub (evalHom4 a t u) (evalHom4 a t v) =
      evalHom4 a t (cIntSub u.1 v.1, cIntSub u.2.1 v.2.1,
                    cIntSub u.2.2.1 v.2.2.1, cIntSub u.2.2.2 v.2.2.2) := by
  unfold evalHom4
  rw [cInt_sub_eq, cInt_neg_add, cInt_neg_add, cInt_neg_add,
      cInt_swap4 (cIntAdd (cIntScale (a * a * a) u.1) (cIntScale (a * a * t) u.2.1)) _
                 (cIntAdd (cIntNeg (cIntScale (a * a * a) v.1)) (cIntNeg (cIntScale (a * a * t) v.2.1))) _,
      cInt_swap4 (cIntScale (a * a * a) u.1) _ (cIntNeg (cIntScale (a * a * a) v.1)) _,
      cInt_swap4 (cIntScale (a * t * t) u.2.2.1) _ (cIntNeg (cIntScale (a * t * t) v.2.2.1)) _,
      cIntScale_neg, cIntScale_neg, cIntScale_neg, cIntScale_neg,
      ← cIntScale_add, ← cIntScale_add, ← cIntScale_add, ← cIntScale_add,
      ← cInt_sub_eq, ← cInt_sub_eq, ← cInt_sub_eq, ← cInt_sub_eq]

private theorem det2_diag_hom (a t : Int) (l00 l01 l10 l11 : CInt) :
    det2CInt (cIntAdd (a, 0) (cIntScale t l00)) (cIntScale t l01)
             (cIntScale t l10) (cIntAdd (a, 0) (cIntScale t l11)) =
      cIntAdd (cIntAdd (a * a, 0) (cIntScale (a * t) (cIntAdd l00 l11)))
              (cIntScale (t * t) (det2CInt l00 l01 l10 l11)) := by
  unfold det2CInt
  rw [cInt_add_mul, cInt_mul_add, cInt_mul_add, cIntMul_scalar, cIntMul_scalar,
      cIntMul_scalar_right, cIntScale_mul_left, cIntScale_mul_right,
      cIntScale_mul_left, cIntScale_mul_right,
      cIntScale_scale, cIntScale_scale, cIntScale_scale, cIntScale_scale]
  have haa : cIntScale a (a, 0) = (a * a, 0) := by
    unfold cIntScale; rw [my_int_mul_zero]
  rw [haa, cInt_add_assoc (a * a, 0), ← cInt_add_assoc (cIntScale (a * t) l11),
      cInt_add_comm (cIntScale (a * t) l11) (cIntScale (a * t) l00),
      ← cIntScale_add, ← cInt_add_assoc (a * a, 0),
      cInt_sub_eq, cInt_add_assoc, cIntScale_neg, ← cIntScale_add, ← cInt_sub_eq]

private theorem det2_row1_hom (a t : Int) (l10 l12 l20 l22 : CInt) :
    det2CInt (cIntScale t l10) (cIntScale t l12)
             (cIntScale t l20) (cIntAdd (a, 0) (cIntScale t l22)) =
      cIntAdd (cIntScale (a * t) l10) (cIntScale (t * t) (det2CInt l10 l12 l20 l22)) := by
  unfold det2CInt
  rw [cInt_mul_add, cIntMul_scalar_right, cIntScale_scale, cIntScale_mul_left,
      cIntScale_mul_right, cIntScale_scale, cIntScale_mul_left, cIntScale_mul_right,
      cIntScale_scale, cInt_sub_eq, cInt_add_assoc, cIntScale_neg,
      ← cIntScale_add, ← cInt_sub_eq]

private theorem det2_row2_hom (a t : Int) (l10 l11 l20 l21 : CInt) :
    det2CInt (cIntScale t l10) (cIntAdd (a, 0) (cIntScale t l11))
             (cIntScale t l20) (cIntScale t l21) =
      cIntAdd (cIntNeg (cIntScale (a * t) l20))
              (cIntScale (t * t) (det2CInt l10 l11 l20 l21)) := by
  unfold det2CInt
  rw [cInt_add_mul, cIntMul_scalar, cIntScale_scale, cIntScale_mul_left,
      cIntScale_mul_right, cIntScale_scale, cIntScale_mul_left, cIntScale_mul_right,
      cIntScale_scale, cInt_sub_eq, cInt_neg_add, ← cInt_add_assoc,
      cInt_add_comm (cIntScale (t * t) (cIntMul l10 l21)) (cIntNeg (cIntScale (a * t) l20)),
      cInt_add_assoc, cIntScale_neg (t * t), ← cIntScale_add, ← cInt_sub_eq]

theorem cInt_det3_shift (a t : Int) (L : Nat → Nat → CInt) :
    det3CInt (fun i j => cond (Nat.beq i j) (cIntAdd (a, 0) (cIntScale t (L i j)))
                                            (cIntScale t (L i j))) =
      evalHom4 a t
        ((1, 0),
         cIntAdd (L 0 0) (cIntAdd (L 1 1) (L 2 2)),
         cIntAdd (det2CInt (L 0 0) (L 0 1) (L 1 0) (L 1 1))
                 (cIntAdd (det2CInt (L 0 0) (L 0 2) (L 2 0) (L 2 2))
                          (det2CInt (L 1 1) (L 1 2) (L 2 1) (L 2 2))),
         det3CInt L) := by
  unfold det3CInt
  change cIntAdd (cIntSub
      (cIntMul (cIntAdd (a, 0) (cIntScale t (L 0 0)))
        (det2CInt (cIntAdd (a, 0) (cIntScale t (L 1 1))) (cIntScale t (L 1 2))
                  (cIntScale t (L 2 1)) (cIntAdd (a, 0) (cIntScale t (L 2 2)))))
      (cIntMul (cIntScale t (L 0 1))
        (det2CInt (cIntScale t (L 1 0)) (cIntScale t (L 1 2))
                  (cIntScale t (L 2 0)) (cIntAdd (a, 0) (cIntScale t (L 2 2))))))
    (cIntMul (cIntScale t (L 0 2))
      (det2CInt (cIntScale t (L 1 0)) (cIntAdd (a, 0) (cIntScale t (L 1 1)))
                (cIntScale t (L 2 0)) (cIntScale t (L 2 1)))) = _
  rw [det2_diag_hom, det2_row1_hom, det2_row2_hom]
  let d11 := det2CInt (L 1 1) (L 1 2) (L 2 1) (L 2 2)
  let d01 := det2CInt (L 1 0) (L 1 2) (L 2 0) (L 2 2)
  let d02 := det2CInt (L 1 0) (L 1 1) (L 2 0) (L 2 1)
  have ht0 :
      cIntMul (cIntAdd (a, 0) (cIntScale t (L 0 0)))
        (cIntAdd (cIntAdd (a * a, 0) (cIntScale (a * t) (cIntAdd (L 1 1) (L 2 2))))
                 (cIntScale (t * t) d11)) =
      evalHom4 a t ((1, 0), cIntAdd (L 0 0) (cIntAdd (L 1 1) (L 2 2)),
                    cIntAdd (cIntMul (L 0 0) (cIntAdd (L 1 1) (L 2 2))) d11,
                    cIntMul (L 0 0) d11) := by
    rw [cInt_add_mul, cInt_mul_add, cInt_mul_add, cInt_mul_add, cInt_mul_add,
        cIntMul_scalar, cIntMul_scalar, cIntMul_scalar,
        cIntMul_scalar_right, cIntScale_mul_left, cIntScale_mul_left,
        cIntScale_mul_right, cIntScale_mul_right,
        cIntScale_scale, cIntScale_scale, cIntScale_scale, cIntScale_scale, cIntScale_scale]
    have ha3 : cIntScale a (a * a, 0) = cIntScale (a * a * a) (1, 0) := by
      unfold cIntScale; rw [my_int_mul_zero, my_int_mul_zero, my_int_mul_one, my_int_mul_assoc]
    have hm1 : a * (a * t) = a * a * t := (my_int_mul_assoc a a t).symm
    have hm3 : a * (t * t) = a * t * t := (my_int_mul_assoc a t t).symm
    have hm4 : t * (a * t) = a * t * t := by
      rw [← my_int_mul_assoc t a t, my_int_mul_comm t a]
    have hm5 : t * (t * t) = t * t * t := (my_int_mul_assoc t t t).symm
    rw [ha3, hm1, hm3, hm4, hm5, cInt_rearrange6, ← cIntScale_add, ← cIntScale_add]
    rfl
  have ht1 :
      cIntMul (cIntScale t (L 0 1)) (cIntAdd (cIntScale (a * t) (L 1 0)) (cIntScale (t * t) d01)) =
      evalHom4 a t ((0, 0), (0, 0), cIntMul (L 0 1) (L 1 0), cIntMul (L 0 1) d01) := by
    rw [cInt_mul_add, cIntScale_mul_left, cIntScale_mul_right, cIntScale_scale,
        cIntScale_mul_left, cIntScale_mul_right, cIntScale_scale]
    have h1 : t * (a * t) = a * t * t := by
      rw [← my_int_mul_assoc t a t, my_int_mul_comm t a]
    have h2 : t * (t * t) = t * t * t := (my_int_mul_assoc t t t).symm
    rw [h1, h2]; unfold evalHom4
    rw [cIntScale_zero_vec, cIntScale_zero_vec, cInt_add_zero, cInt_zero_add]
  have ht2 :
      cIntMul (cIntScale t (L 0 2))
        (cIntAdd (cIntNeg (cIntScale (a * t) (L 2 0))) (cIntScale (t * t) d02)) =
      evalHom4 a t ((0, 0), (0, 0), cIntNeg (cIntMul (L 0 2) (L 2 0)), cIntMul (L 0 2) d02) := by
    rw [cInt_mul_add, cInt_mul_neg, cIntScale_mul_left, cIntScale_mul_right, cIntScale_scale,
        cIntScale_neg, cIntScale_mul_left, cIntScale_mul_right, cIntScale_scale]
    have h1 : t * (a * t) = a * t * t := by
      rw [← my_int_mul_assoc t a t, my_int_mul_comm t a]
    have h2 : t * (t * t) = t * t * t := (my_int_mul_assoc t t t).symm
    rw [h1, h2]; unfold evalHom4
    rw [cIntScale_zero_vec, cIntScale_zero_vec, cInt_add_zero, cInt_zero_add]
  rw [ht0, ht1, ht2, evalHom4_sub, evalHom4_add]
  have hs0 : cIntAdd (cIntSub (1, 0) (0, 0)) (0, 0) = (1, 0) := by
    rw [cInt_sub_zero, cInt_add_zero]
  have hs1 : cIntAdd (cIntSub (cIntAdd (L 0 0) (cIntAdd (L 1 1) (L 2 2))) (0, 0)) (0, 0) =
      cIntAdd (L 0 0) (cIntAdd (L 1 1) (L 2 2)) := by
    rw [cInt_sub_zero, cInt_add_zero]
  have hs2 :
      cIntAdd (cIntSub (cIntAdd (cIntMul (L 0 0) (cIntAdd (L 1 1) (L 2 2))) d11)
                       (cIntMul (L 0 1) (L 1 0)))
              (cIntNeg (cIntMul (L 0 2) (L 2 0))) =
      cIntAdd (det2CInt (L 0 0) (L 0 1) (L 1 0) (L 1 1))
              (cIntAdd (det2CInt (L 0 0) (L 0 2) (L 2 0) (L 2 2)) d11) := by
    rw [cInt_mul_add, cInt_sub_eq,
        cInt_add_assoc (cIntAdd (cIntMul (L 0 0) (L 1 1)) (cIntMul (L 0 0) (L 2 2))) d11,
        cInt_add_comm d11 (cIntNeg (cIntMul (L 0 1) (L 1 0))),
        cInt_swap4 (cIntMul (L 0 0) (L 1 1)) (cIntMul (L 0 0) (L 2 2))
                   (cIntNeg (cIntMul (L 0 1) (L 1 0))) d11,
        cInt_add_assoc (cIntAdd (cIntMul (L 0 0) (L 1 1)) (cIntNeg (cIntMul (L 0 1) (L 1 0))))
                       (cIntAdd (cIntMul (L 0 0) (L 2 2)) d11)
                       (cIntNeg (cIntMul (L 0 2) (L 2 0))),
        cInt_add_assoc (cIntMul (L 0 0) (L 2 2)) d11 (cIntNeg (cIntMul (L 0 2) (L 2 0))),
        cInt_add_comm d11 (cIntNeg (cIntMul (L 0 2) (L 2 0))),
        ← cInt_add_assoc (cIntMul (L 0 0) (L 2 2)) (cIntNeg (cIntMul (L 0 2) (L 2 0))) d11]
    unfold det2CInt
    rfl
  rw [hs0, hs1, hs2]

theorem eval_det2Poly (a b c d : CPoly) (η : Int) :
    evalCPoly (det2Poly a b c d) η =
      det2CInt (evalCPoly a η) (evalCPoly b η) (evalCPoly c η) (evalCPoly d η) := by
  unfold det2Poly det2CInt
  rw [eval_cPolySub, eval_cPolyMul, eval_cPolyMul]

theorem eval_det3Poly (m : Nat → Nat → CPoly) (η : Int) :
    evalCPoly (det3Poly m) η = det3CInt (fun i j => evalCPoly (m i j) η) := by
  unfold det3Poly det3CInt
  rw [eval_cPolyAdd, eval_cPolySub, eval_cPolyMul, eval_cPolyMul, eval_cPolyMul,
      eval_det2Poly, eval_det2Poly, eval_det2Poly]

private theorem tbEntry_eq_shift (a t : Int) (i j : Nat) (η : Int) :
    tbEntry a t i j η =
      cond (Nat.beq i j)
        (cIntAdd (a, 0) (cIntScale t (evalCPoly (L_tilde i j) η)))
        (cIntScale t (evalCPoly (L_tilde i j) η)) := by
  unfold tbEntry cIntAdd cIntScale
  cases Nat.beq i j
  · rfl
  · change (a + t * (evalCPoly (L_tilde i j) η).1, t * (evalCPoly (L_tilde i j) η).2) =
      (a + t * (evalCPoly (L_tilde i j) η).1, 0 + t * (evalCPoly (L_tilde i j) η).2)
    rw [my_int_zero_add]

theorem tb_m3_pos_univ (a_n t_n : Nat) (η : Int) :
    PosOffset (a_n * a_n * a_n + 3 * (a_n * a_n) + 3 * a_n)
      (det3CInt (fun i j => tbEntry (Int.ofNat (a_n + 1)) (Int.ofNat t_n) i j η)).1 := by
  let a : Int := Int.ofNat (a_n + 1)
  let t : Int := Int.ofNat t_n
  rcases Ltilde_tr_c2_pos_univ η with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  rcases Ltilde_det_pos_univ η with ⟨k3, hk3⟩
  have hcongr :
      det3CInt (fun i j => tbEntry a t i j η) =
      det3CInt (fun i j => cond (Nat.beq i j)
        (cIntAdd (a, 0) (cIntScale t (evalCPoly (L_tilde i j) η)))
        (cIntScale t (evalCPoly (L_tilde i j) η))) :=
    det3CInt_congr _ _ (fun i j => tbEntry_eq_shift a t i j η)
  have hdet3 :
      (det3CInt (fun i j => tbEntry a t i j η)).1 =
        (a * a * a + a * a * t * (evalCPoly trL_tilde η).1) +
        (a * t * t * (evalCPoly c2L_tilde η).1 + t * t * t * (evalCPoly (det3Poly L_tilde) η).1) := by
    rw [hcongr, cInt_det3_shift]
    unfold evalHom4 cIntScale
    have htr : (cIntAdd (evalCPoly (L_tilde 0 0) η)
                 (cIntAdd (evalCPoly (L_tilde 1 1) η) (evalCPoly (L_tilde 2 2) η))).1 =
        (evalCPoly trL_tilde η).1 := by
      unfold trL_tilde; rw [eval_cPolyAdd, eval_cPolyAdd]
    have hc2 : (cIntAdd (det2CInt (evalCPoly (L_tilde 0 0) η) (evalCPoly (L_tilde 0 1) η)
                                  (evalCPoly (L_tilde 1 0) η) (evalCPoly (L_tilde 1 1) η))
                 (cIntAdd (det2CInt (evalCPoly (L_tilde 0 0) η) (evalCPoly (L_tilde 0 2) η)
                                    (evalCPoly (L_tilde 2 0) η) (evalCPoly (L_tilde 2 2) η))
                          (det2CInt (evalCPoly (L_tilde 1 1) η) (evalCPoly (L_tilde 1 2) η)
                                    (evalCPoly (L_tilde 2 1) η) (evalCPoly (L_tilde 2 2) η)))).1 =
        (evalCPoly c2L_tilde η).1 := by
      unfold c2L_tilde; rw [eval_cPolyAdd, eval_cPolyAdd, eval_det2Poly, eval_det2Poly, eval_det2Poly]
    rw [htr, hc2, ← eval_det3Poly L_tilde η, my_int_mul_one]
    rfl
  change PosOffset _ (det3CInt (fun i j => tbEntry a t i j η)).1
  rw [hdet3, hk1, hk2, hk3]
  have ha3 : (a_n + 1) * (a_n + 1) * (a_n + 1) =
      (a_n * a_n * a_n + 3 * (a_n * a_n) + 3 * a_n) + 1 := by
    let xp1 : PolyExpr := .add .var (.const 1)
    let lhsE : PolyExpr := .mul (.mul xp1 xp1) xp1
    let rhsE : PolyExpr :=
      .add (.add (.add (.mul x2 .var) (.mul (.const 3) x2)) (.mul (.const 3) .var)) (.const 1)
    have he := expr_eq_expr lhsE rhsE rfl (Int.ofNat a_n)
    exact Int.ofNat.inj he
  refine ⟨(a_n + 1) * (a_n + 1) * t_n * (k1 + 772) +
          ((a_n + 1) * t_n * t_n * (k2 + 188212) + t_n * t_n * t_n * (k3 + 13952724)), ?_⟩
  change Int.ofNat (((a_n + 1) * (a_n + 1) * (a_n + 1) + (a_n + 1) * (a_n + 1) * t_n * (k1 + 772)) +
      ((a_n + 1) * t_n * t_n * (k2 + 188212) + t_n * t_n * t_n * (k3 + 13952724))) =
    Int.ofNat ((a_n + 1) * (a_n + 1) * t_n * (k1 + 772) +
      ((a_n + 1) * t_n * t_n * (k2 + 188212) + t_n * t_n * t_n * (k3 + 13952724)) +
      ((a_n * a_n * a_n + 3 * (a_n * a_n) + 3 * a_n) + 1))
  rw [ha3, nat_add_assoc ((a_n * a_n * a_n + 3 * (a_n * a_n) + 3 * a_n) + 1),
      nat_add_comm ((a_n * a_n * a_n + 3 * (a_n * a_n) + 3 * a_n) + 1)]

#print axioms tb_m3_pos_univ

end Imscribing.BridgeUniversal
