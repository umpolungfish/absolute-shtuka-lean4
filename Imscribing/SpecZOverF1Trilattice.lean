import Imscribing.SpecZOverF1
import Init.Omega

namespace Imscribing.SpecZOverF1

open PlasmaShtuka

/-! ## 1. Valuation Corollaries & Constructive Prime Infinitude (`⊢`) -/

theorem vp_one {p : Nat} (hp : 2 ≤ p) : vp p 1 = 0 := by
  apply vp_eq_zero_of_not_dvd hp (by omega)
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk
  | succ m =>
    have h1 : 1 ≤ m + 1 := by omega
    have hge : p ≤ p * (m + 1) := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * (m + 1) := Nat.mul_le_mul_left p h1
    omega

theorem vp_prime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    vp p q = 0 := by
  have hqpos : 0 < q := by have := hq.1; omega
  apply vp_eq_zero_of_not_dvd hp.1 hqpos
  intro hd
  cases hq.2 p hd with
  | inl h1 => have := hp.1; omega
  | inr hpq => exact hne hpq

private theorem pow_pos_local (p e : Nat) (hp : 0 < p) : 0 < p ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hp

theorem vp_pow {p k : Nat} (hp : IsPrime p) : vp p (p ^ k) = k := by
  induction k with
  | zero =>
    change vp p 1 = 0
    exact vp_one hp.1
  | succ k ih =>
    have hppos : 0 < p := by have := hp.1; omega
    have hpkpos : 0 < p ^ k := pow_pos_local p k hppos
    rw [Nat.pow_succ, vp_mul hp hpkpos hppos, ih, vp_prime_self hp]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    dsimp [fact]
    exact Nat.mul_pos (Nat.zero_lt_succ k) ih

private theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    dsimp [fact]
    by_cases hkm : k ≤ m
    · rcases ih hkm with ⟨c, hc⟩
      refine ⟨(m + 1) * c, ?_⟩
      rw [hc, ← Nat.mul_assoc, Nat.mul_comm (m + 1) k, Nat.mul_assoc]
    · have heq : k = m + 1 := by omega
      rw [heq]
      exact ⟨fact m, rfl⟩

/-- Constructive Euclid infinitude of primes (`⊢: ∀n∃y(rank(y) > n)` over `Spec(ℤ)`). -/
theorem exists_prime_gt (n : Nat) : ∃ p : Nat, n < p ∧ IsPrime p := by
  have hf := fact_pos n
  have h2 : 2 ≤ fact n + 1 := by omega
  have hmd := minDiv_prime h2
  let p := minDiv (fact n + 1)
  have hp : IsPrime p := hmd.1
  have hdvd : p ∣ fact n + 1 := hmd.2.2
  have hnot : ¬ (p ≤ n) := by
    intro hpn
    have hp2 := hp.1
    have h1 : p ∣ fact n := dvd_fact (by omega) hpn
    rcases h1 with ⟨a, ha⟩
    rcases hdvd with ⟨b, hb⟩
    by_cases hba : b ≤ a
    · have hle : p * b ≤ p * a := Nat.mul_le_mul_left p hba
      omega
    · have hab : a + 1 ≤ b := by omega
      have hle : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p hab
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  exact ⟨p, by omega, hp⟩

theorem specZ_unbounded_primes (n : Nat) :
    ∃ p : Nat, n < p ∧ ∃ hp : IsPrime p, SpecZPoint.prime p hp ≠ .generic := by
  rcases exists_prime_gt n with ⟨p, hlt, hp⟩
  exact ⟨p, hlt, hp, by intro h; cases h⟩


/-! ## 2. Commutative Ring & Swap Involution on `ℤ ⊗_{𝔽₁} ℤ` (`⊣`) -/

namespace TensorList

def neg : TensorList → TensorList
  | [] => []
  | (c, u, v) :: rest => (-c, u, v) :: neg rest

theorem coeffAt_neg (xs : TensorList) (a b : Int) :
    coeffAt (neg xs) a b = - coeffAt xs a b := by
  induction xs with
  | nil => simp [neg, coeffAt]
  | cons x rest ih =>
    rcases x with ⟨c, u, v⟩
    simp only [neg, coeffAt, ih]
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b
    · rw [if_pos h, if_pos h]; omega
    · rw [if_neg h, if_neg h]; omega

theorem equiv_congr_neg {xs ys : TensorList} (h : equiv xs ys) :
    equiv (neg xs) (neg ys) := by
  intro a b
  rw [coeffAt_neg, coeffAt_neg, h a b]

theorem diagEval_neg (xs : TensorList) :
    diagEval (neg xs) = - diagEval xs := by
  induction xs with
  | nil => simp [neg, diagEval]
  | cons x rest ih =>
    rcases x with ⟨c, u, v⟩
    simp only [neg, diagEval, ih, Int.neg_mul]
    omega

def swap : TensorList → TensorList
  | [] => []
  | (c, u, v) :: rest => (c, v, u) :: swap rest

theorem coeffAt_swap (xs : TensorList) (a b : Int) :
    coeffAt (swap xs) a b = coeffAt xs b a := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨c, u, v⟩
    simp only [swap, coeffAt, ih]
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ v = a ∧ u = b
    · have h' : b ≠ 0 ∧ a ≠ 0 ∧ u = b ∧ v = a := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      rw [if_pos h, if_pos h']
    · have h' : ¬ (b ≠ 0 ∧ a ≠ 0 ∧ u = b ∧ v = a) := by
        rintro ⟨hb, ha, hu, hv⟩; exact h ⟨ha, hb, hv, hu⟩
      rw [if_neg h, if_neg h']

theorem equiv_congr_swap {xs ys : TensorList} (h : equiv xs ys) :
    equiv (swap xs) (swap ys) := by
  intro a b
  rw [coeffAt_swap, coeffAt_swap, h b a]

theorem diagEval_swap (xs : TensorList) : diagEval (swap xs) = diagEval xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨c, u, v⟩
    simp only [swap, diagEval, ih, Int.mul_comm u v]

theorem equiv_one_mul (xs : TensorList) : equiv (mul [(1, 1, 1)] xs) xs := by
  intro a b
  simp only [mul, coeffAt_append, coeffAt, Int.add_zero]
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨c, u, v⟩
    simp only [List.map, coeffAt, mulTerm, Int.one_mul, ih]

theorem equiv_mul_one (xs : TensorList) : equiv (mul xs [(1, 1, 1)]) xs := by
  intro a b
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨c, u, v⟩
    simp only [mul, List.map, List.nil_append, List.cons_append, coeffAt, mulTerm, Int.mul_one, ih]

theorem mul_nil_right (xs : TensorList) : mul xs [] = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [mul, ih]

theorem equiv_mul_append_left (xs₁ xs₂ ys : TensorList) :
    equiv (mul (xs₁ ++ xs₂) ys) (mul xs₁ ys ++ mul xs₂ ys) := by
  induction xs₁ with
  | nil => intro a b; rfl
  | cons x rest ih =>
    intro a b
    simp only [List.cons_append, mul, coeffAt_append]
    rw [ih a b, coeffAt_append]
    omega

theorem equiv_mul_append_right (xs ys₁ ys₂ : TensorList) :
    equiv (mul xs (ys₁ ++ ys₂)) (mul xs ys₁ ++ mul xs ys₂) := by
  induction xs with
  | nil => intro a b; rfl
  | cons x rest ih =>
    intro a b
    simp only [mul, List.map_append, coeffAt_append]
    rw [ih a b, coeffAt_append]
    omega

private theorem equiv_mul_singleton (x y : Int × Int × Int) :
    equiv (mul [x] [y]) (mul [y] [x]) := by
  rcases x with ⟨c₁, u₁, v₁⟩
  rcases y with ⟨c₂, u₂, v₂⟩
  intro a b
  simp only [mul, List.map, List.nil_append, coeffAt, mulTerm]
  rw [Int.mul_comm c₁ c₂, Int.mul_comm u₁ u₂, Int.mul_comm v₁ v₂]

private theorem equiv_mul_singleton_list (x : Int × Int × Int) (ys : TensorList) :
    equiv (mul [x] ys) (mul ys [x]) := by
  induction ys with
  | nil =>
    rw [mul_nil_right [x]]
    intro a b; rfl
  | cons y rest ih =>
    have hcons : y :: rest = [y] ++ rest := rfl
    intro a b
    have h1 := equiv_mul_append_right [x] [y] rest a b
    have h2 := equiv_mul_append_left [y] rest [x] a b
    rw [hcons, h1, h2, coeffAt_append, coeffAt_append, equiv_mul_singleton x y a b, ih a b]

theorem equiv_mul_comm (xs ys : TensorList) : equiv (mul xs ys) (mul ys xs) := by
  induction xs with
  | nil =>
    rw [mul_nil_right ys]
    intro a b; rfl
  | cons x rest ih =>
    have hcons : x :: rest = [x] ++ rest := rfl
    intro a b
    have h1 := equiv_mul_append_left [x] rest ys a b
    have h2 := equiv_mul_append_right ys [x] rest a b
    rw [hcons, h1, h2, coeffAt_append, coeffAt_append, equiv_mul_singleton_list x ys a b, ih a b]

private theorem equiv_mul_singleton_assoc (x y z : Int × Int × Int) :
    equiv (mul (mul [x] [y]) [z]) (mul [x] (mul [y] [z])) := by
  rcases x with ⟨c₁, u₁, v₁⟩
  rcases y with ⟨c₂, u₂, v₂⟩
  rcases z with ⟨c₃, u₃, v₃⟩
  intro a b
  simp only [mul, List.map, List.append_nil, coeffAt, mulTerm, Int.mul_assoc]

private theorem equiv_mul_assoc_11z (x y : Int × Int × Int) (zs : TensorList) :
    equiv (mul (mul [x] [y]) zs) (mul [x] (mul [y] zs)) := by
  induction zs with
  | nil =>
    intro a b
    have h1 : mul (mul [x] [y]) [] = [] := mul_nil_right _
    have h2 : mul [y] [] = [] := mul_nil_right _
    have h3 : mul [x] [] = [] := mul_nil_right _
    rw [h1, h2, h3]
  | cons z rest ih =>
    have hcons : z :: rest = [z] ++ rest := rfl
    intro a b
    have hl := equiv_mul_append_right (mul [x] [y]) [z] rest a b
    have hr1 := equiv_congr_mul_right [x] (equiv_mul_append_right [y] [z] rest) a b
    have hr2 := equiv_mul_append_right [x] (mul [y] [z]) (mul [y] rest) a b
    rw [hcons, hl, hr1, hr2, coeffAt_append, coeffAt_append,
        equiv_mul_singleton_assoc x y z a b, ih a b]

private theorem equiv_mul_assoc_1yz (x : Int × Int × Int) (ys zs : TensorList) :
    equiv (mul (mul [x] ys) zs) (mul [x] (mul ys zs)) := by
  induction ys with
  | nil =>
    intro a b
    change coeffAt (mul (mul [x] []) zs) a b = coeffAt (mul [x] []) a b
    rw [mul_nil_right [x]]
    rfl
  | cons y rest ih =>
    have hcons : y :: rest = [y] ++ rest := rfl
    intro a b
    have hl1 := equiv_congr_mul_left zs (equiv_mul_append_right [x] [y] rest) a b
    have hl2 := equiv_mul_append_left (mul [x] [y]) (mul [x] rest) zs a b
    have hr1 := equiv_congr_mul_right [x] (equiv_mul_append_left [y] rest zs) a b
    have hr2 := equiv_mul_append_right [x] (mul [y] zs) (mul rest zs) a b
    rw [hcons, hl1, hl2, hr1, hr2, coeffAt_append, coeffAt_append,
        equiv_mul_assoc_11z x y zs a b, ih a b]

theorem equiv_mul_assoc (xs ys zs : TensorList) :
    equiv (mul (mul xs ys) zs) (mul xs (mul ys zs)) := by
  induction xs with
  | nil => intro a b; rfl
  | cons x rest ih =>
    have hcons : x :: rest = [x] ++ rest := rfl
    intro a b
    have hl1 := equiv_congr_mul_left zs (equiv_mul_append_left [x] rest ys) a b
    have hl2 := equiv_mul_append_left (mul [x] ys) (mul rest ys) zs a b
    have hr1 := equiv_mul_append_left [x] rest (mul ys zs) a b
    rw [hcons, hl1, hl2, hr1, coeffAt_append, coeffAt_append,
        equiv_mul_assoc_1yz x ys zs a b, ih a b]

end TensorList

namespace ZRingTensorF1

def neg (x : ZRingTensorF1) : ZRingTensorF1 :=
  Quotient.liftOn x (fun xs => Quotient.mk tensorSetoid (TensorList.neg xs))
    (fun _ _ h => Quotient.sound (TensorList.equiv_congr_neg h))

def sub (x y : ZRingTensorF1) : ZRingTensorF1 := add x (neg y)

def swapRing (x : ZRingTensorF1) : ZRingTensorF1 :=
  Quotient.liftOn x (fun xs => Quotient.mk tensorSetoid (TensorList.swap xs))
    (fun _ _ h => Quotient.sound (TensorList.equiv_congr_swap h))

def inlRing (a : Int) : ZRingTensorF1 := pure a 1
def inrRing (b : Int) : ZRingTensorF1 := pure 1 b

theorem zero_add (x : ZRingTensorF1) : add zero x = x := by
  refine Quotient.inductionOn x (fun xs => ?_)
  exact Quotient.sound (fun _ _ => by simp [TensorList.coeffAt])

theorem add_zero (x : ZRingTensorF1) : add x zero = x := by
  refine Quotient.inductionOn x (fun xs => ?_)
  exact Quotient.sound (fun a b => by rw [TensorList.coeffAt_append]; simp [TensorList.coeffAt])

theorem add_left_neg (x : ZRingTensorF1) : add (neg x) x = zero := by
  refine Quotient.inductionOn x (fun xs => ?_)
  exact Quotient.sound (fun a b => by
    rw [TensorList.coeffAt_append, TensorList.coeffAt_neg]
    simp [TensorList.coeffAt]; omega)

theorem one_mul (x : ZRingTensorF1) : mul one x = x := by
  refine Quotient.inductionOn x (fun xs => ?_)
  exact Quotient.sound (TensorList.equiv_one_mul xs)

theorem mul_one (x : ZRingTensorF1) : mul x one = x := by
  refine Quotient.inductionOn x (fun xs => ?_)
  exact Quotient.sound (TensorList.equiv_mul_one xs)

theorem mul_comm (x y : ZRingTensorF1) : mul x y = mul y x := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  exact Quotient.sound (TensorList.equiv_mul_comm xs ys)

theorem mul_assoc (x y z : ZRingTensorF1) : mul (mul x y) z = mul x (mul y z) := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  refine Quotient.inductionOn z (fun zs => ?_)
  exact Quotient.sound (TensorList.equiv_mul_assoc xs ys zs)

theorem left_distrib (x y z : ZRingTensorF1) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  refine Quotient.inductionOn z (fun zs => ?_)
  exact Quotient.sound (TensorList.equiv_mul_append_right xs ys zs)

theorem right_distrib (x y z : ZRingTensorF1) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  refine Quotient.inductionOn z (fun zs => ?_)
  exact Quotient.sound (TensorList.equiv_mul_append_left xs ys zs)

theorem diagRingHom_neg (x : ZRingTensorF1) : diagRingHom (neg x) = - diagRingHom x := by
  refine Quotient.inductionOn x (fun xs => TensorList.diagEval_neg xs)

theorem diagRingHom_swapRing (x : ZRingTensorF1) :
    diagRingHom (swapRing x) = diagRingHom x := by
  refine Quotient.inductionOn x (fun xs => TensorList.diagEval_swap xs)

theorem swapRing_involutive (x : ZRingTensorF1) : swapRing (swapRing x) = x := by
  refine Quotient.inductionOn x (fun xs => ?_)
  exact Quotient.sound (fun a b => by rw [TensorList.coeffAt_swap, TensorList.coeffAt_swap])

theorem inlRing_zero : inlRing 0 = zero := by
  apply Quotient.sound
  intro a b
  simp only [TensorList.coeffAt, Int.add_zero]
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ (0 : Int) = a ∧ (1 : Int) = b
  · exfalso; exact h.1 h.2.2.1.symm
  · rw [if_neg h]

theorem inlRing_mul (a b : Int) : inlRing (a * b) = mul (inlRing a) (inlRing b) := by
  dsimp only [inlRing]
  rw [pure_mul, Int.mul_one]

/-- Non-additivity in `ℤ ⊗_{𝔽₁} ℤ` with exact collapse under `diagRingHom`. -/
theorem non_additivity_in_tensor :
    inlRing (2 + 3) ≠ add (inlRing 2) (inlRing 3) ∧
    diagRingHom (inlRing (2 + 3)) = diagRingHom (add (inlRing 2) (inlRing 3)) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h51 := (Quotient.exact h) 5 1
    have hne : TensorList.coeffAt [(1, 5, 1)] 5 1 ≠
        TensorList.coeffAt ([(1, 2, 1)] ++ [(1, 3, 1)]) 5 1 := by decide
    exact hne h51
  · dsimp only [inlRing]
    rw [diagRingHom_add, diagRingHom_surjective, diagRingHom_surjective, diagRingHom_surjective]

end ZRingTensorF1


/-! ## 3. Adelic Frobenius Split/Fuse (`⊙: μ ∘ δ = id`) -/

def deltaAdelic (n : Int) (hn : n ≠ 0) : AdelicPlasmaNumber :=
  composeAdelicPlasma n hn

def muAdelic (x : AdelicPlasmaNumber) : Int :=
  ZRingTensorF1.diagRingHom x.ringTensor

theorem mu_comp_delta_eq_id (n : Int) (hn : n ≠ 0) :
    muAdelic (deltaAdelic n hn) = n :=
  (deltaAdelic n hn).ringLift

theorem mu_comp_delta_arakelov (n : Int) (hn : n ≠ 0) :
    let d := deltaAdelic n hn
    (match d.archSign with
      | .neg => -(d.archNorm : Int)
      | .zero => 0
      | .pos => (d.archNorm : Int)) = n ∧
    prodPrimesUpTo d.archNorm d.archNorm = d.archNorm := by
  dsimp only [deltaAdelic, composeAdelicPlasma]
  refine ⟨?_, arakelov_product_formula_int n hn⟩
  by_cases hneg : n < 0
  · have hs : SignHyper.signOfInt n = .neg := by
      dsimp [SignHyper.signOfInt]; rw [if_pos hneg]
    rw [hs]
    dsimp only
    omega
  · have hpos : 0 < n := by omega
    have hs : SignHyper.signOfInt n = .pos := by
      dsimp [SignHyper.signOfInt]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hs]
    dsimp only
    omega


/-! ## 4. Formal Bridge CCR (`⋈: [∂_x, x] = I`) and 8×8 Bell Braid YBE (`⊡`) -/

def shiftX (f : List Int) : List Int := 0 :: f

def derivAux (k : Nat) : List Int → List Int
  | [] => []
  | c :: rest => ((k : Int) * c) :: derivAux (k + 1) rest

def derivP : List Int → List Int
  | [] => []
  | _ :: rest => derivAux 1 rest

def polyCoeff : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: rest, k + 1 => polyCoeff rest k

private theorem polyCoeff_derivAux (m : Nat) (f : List Int) (k : Nat) :
    polyCoeff (derivAux m f) k = ((m + k : Nat) : Int) * polyCoeff f k := by
  induction f generalizing m k with
  | nil => simp [derivAux, polyCoeff, Int.mul_zero]
  | cons c rest ih =>
    cases k with
    | zero => simp [derivAux, polyCoeff]
    | succ k =>
      dsimp only [derivAux, polyCoeff]
      rw [ih (m + 1) k]
      have heq : m + 1 + k = m + (k + 1) := by omega
      rw [heq]

theorem polyCoeff_derivP (f : List Int) (k : Nat) :
    polyCoeff (derivP f) k = ((k + 1 : Nat) : Int) * polyCoeff f (k + 1) := by
  cases f with
  | nil => simp [derivP, polyCoeff, Int.mul_zero]
  | cons _ rest =>
    dsimp only [derivP, polyCoeff]
    rw [polyCoeff_derivAux 1 rest k]
    have heq : 1 + k = k + 1 := by omega
    rw [heq]

theorem poly_ccr (f : List Int) (k : Nat) :
    polyCoeff (derivP (shiftX f)) k - polyCoeff (shiftX (derivP f)) k = polyCoeff f k := by
  rw [polyCoeff_derivP (shiftX f) k]
  cases k with
  | zero =>
    dsimp only [shiftX, polyCoeff]
    have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]
    omega
  | succ k =>
    dsimp only [shiftX, polyCoeff]
    rw [polyCoeff_derivP f k]
    have hsucc : ((k + 1 + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]
    omega

theorem poly_ccr_hbar (hbar : Int) (f : List Int) (k : Nat) :
    hbar * polyCoeff (derivP (shiftX f)) k - hbar * polyCoeff (shiftX (derivP f)) k =
    hbar * polyCoeff f k := by
  have h := congrArg (hbar * ·) (poly_ccr f k)
  have hsub : ∀ x y : Int, x - y = x + -y := fun _ _ => by omega
  dsimp only at h
  rw [hsub, Int.mul_add, Int.mul_neg] at h
  omega

def bellR4 : Nat → Nat → Int
  | 0, 0 => 1 | 0, 3 => 1
  | 1, 1 => 1 | 1, 2 => -1
  | 2, 1 => 1 | 2, 2 => 1
  | 3, 0 => -1 | 3, 3 => 1
  | _, _ => 0

def bellR12 (i j : Fin 8) : Int :=
  if i.val % 2 == j.val % 2 then bellR4 (i.val / 2) (j.val / 2) else 0

def bellR23 (i j : Fin 8) : Int :=
  if i.val / 4 == j.val / 4 then bellR4 (i.val % 4) (j.val % 4) else 0

def sum8 (f : Fin 8 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩

def matMul8 (A B : Fin 8 → Fin 8 → Int) (i j : Fin 8) : Int :=
  sum8 fun k => A i k * B k j

private def allLt (n : Nat) (P : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allLt k P && P k

private theorem allLt_true {n : Nat} {P : Nat → Bool} (h : allLt n P = true) :
    ∀ i, i < n → P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    change (allLt k P && P k) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    by_cases hik : i = k
    · rw [hik]; exact h.2
    · exact ih h.1 i (by omega)

private def mat8EqB (A B : Fin 8 → Fin 8 → Int) : Bool :=
  allLt 8 fun i => allLt 8 fun j =>
    if hi : i < 8 then
      if hj : j < 8 then A ⟨i, hi⟩ ⟨j, hj⟩ == B ⟨i, hi⟩ ⟨j, hj⟩
      else true
    else true

private theorem mat8EqB_sound {A B : Fin 8 → Fin 8 → Int} (h : mat8EqB A B = true) :
    A = B := by
  funext x y
  rcases x with ⟨i, hi⟩
  rcases y with ⟨j, hj⟩
  have hrow := allLt_true h i hi
  have hcell := allLt_true hrow j hj
  change (if hi' : i < 8 then if hj' : j < 8 then
      A ⟨i, hi'⟩ ⟨j, hj'⟩ == B ⟨i, hi'⟩ ⟨j, hj'⟩ else true else true) = true at hcell
  rw [dif_pos hi, dif_pos hj] at hcell
  exact beq_iff_eq.mp hcell

theorem bell_ybe :
    matMul8 (matMul8 bellR12 bellR23) bellR12 =
    matMul8 (matMul8 bellR23 bellR12) bellR23 :=
  mat8EqB_sound (by decide)

theorem bell_nonabelian :
    matMul8 bellR12 bellR23 ≠ matMul8 bellR23 bellR12 := by
  intro h
  have h05 := congrFun (congrFun h ⟨0, by decide⟩) ⟨5, by decide⟩
  have hne : matMul8 bellR12 bellR23 ⟨0, by decide⟩ ⟨5, by decide⟩ ≠
      matMul8 bellR23 bellR12 ⟨0, by decide⟩ ⟨5, by decide⟩ := by decide
  exact hne h05


/-! ## 5. Re-Entrant `SIXTEEN_3` Trilattice `M = <S, ≤_t, ≤_f, ≤_i, Inc, μ, δ, W>` & Adelic Lift -/

namespace Trilattice16

private theorem bool_beq_self (b : Bool) : (b == b) = true := by
  cases b <;> rfl

def pow4EqB (x y : Powerset 4) : Bool :=
  (x ⟨0, by decide⟩ == y ⟨0, by decide⟩) &&
  (x ⟨1, by decide⟩ == y ⟨1, by decide⟩) &&
  (x ⟨2, by decide⟩ == y ⟨2, by decide⟩) &&
  (x ⟨3, by decide⟩ == y ⟨3, by decide⟩)

theorem pow4EqB_iff {x y : Powerset 4} : pow4EqB x y = true ↔ x = y := by
  constructor
  · intro h
    funext ⟨i, hi⟩
    dsimp [pow4EqB] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    match i with
    | 0 => exact beq_iff_eq.mp h.1.1.1
    | 1 => exact beq_iff_eq.mp h.1.1.2
    | 2 => exact beq_iff_eq.mp h.1.2
    | 3 => exact beq_iff_eq.mp h.2
  · intro h
    subst h
    simp [pow4EqB, bool_beq_self]

theorem pow4_ne_of_eqB_false {x y : Powerset 4} (h : pow4EqB x y = false) : x ≠ y := by
  intro heq
  have ht : pow4EqB x y = true := pow4EqB_iff.mpr heq
  rw [ht] at h
  cases h

private def pow4FromBits (b0 b1 b2 b3 : Bool) : Powerset 4 :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

private theorem pow4_eq_bits (x : Powerset 4) :
    x = pow4FromBits (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩) := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

private def allBool (f : Bool → Bool) : Bool := f false && f true

private theorem allBool_true {f : Bool → Bool} (h : allBool f = true) (b : Bool) :
    f b = true := by
  change (f false && f true) = true at h
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def allPow4 (P : Powerset 4 → Bool) : Bool :=
  allBool fun b0 => allBool fun b1 => allBool fun b2 => allBool fun b3 =>
    P (pow4FromBits b0 b1 b2 b3)

private theorem allPow4_sound {P : Powerset 4 → Bool} (h : allPow4 P = true)
    (x : Powerset 4) : P x = true := by
  rw [pow4_eq_bits x]
  exact allBool_true
    (allBool_true
      (allBool_true
        (allBool_true h (x ⟨0, by decide⟩))
        (x ⟨1, by decide⟩))
      (x ⟨2, by decide⟩))
    (x ⟨3, by decide⟩)

def leOfSigns (s x y : Powerset 4) : Prop :=
  ∀ i : Fin 4, match s i with
    | true  => x i = true → y i = true
    | false => y i = true → x i = true

def joinOfSigns (s x y : Powerset 4) : Powerset 4 :=
  fun i => match s i with
    | true  => x i || y i
    | false => x i && y i

def meetOfSigns (s x y : Powerset 4) : Powerset 4 :=
  fun i => match s i with
    | true  => x i && y i
    | false => x i || y i

def botOfSigns (s : Powerset 4) : Powerset 4 := fun i => !(s i)
def topOfSigns (s : Powerset 4) : Powerset 4 := fun i => s i

theorem leOfSigns_refl (s x : Powerset 4) : leOfSigns s x x := by
  intro i
  cases s i <;> exact fun h => h

theorem leOfSigns_antisymm {s x y : Powerset 4}
    (h1 : leOfSigns s x y) (h2 : leOfSigns s y x) : x = y := by
  funext i
  have a := h1 i
  have b := h2 i
  cases hs : s i
  · rw [hs] at a b
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rw [hs] at a b
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem leOfSigns_trans {s x y z : Powerset 4}
    (h1 : leOfSigns s x y) (h2 : leOfSigns s y z) : leOfSigns s x z := by
  intro i
  have a := h1 i
  have b := h2 i
  cases hs : s i
  · rw [hs] at a b
    exact fun hz => a (b hz)
  · rw [hs] at a b
    exact fun hx => b (a hx)

theorem botOfSigns_le (s x : Powerset 4) : leOfSigns s (botOfSigns s) x := by
  intro i
  dsimp [botOfSigns]
  cases s i <;> cases x i <;> decide

theorem le_topOfSigns (s x : Powerset 4) : leOfSigns s x (topOfSigns s) := by
  intro i
  dsimp [topOfSigns]
  cases s i <;> cases x i <;> decide

theorem le_joinOfSigns_left (s x y : Powerset 4) : leOfSigns s x (joinOfSigns s x y) := by
  intro i
  dsimp [joinOfSigns]
  cases s i <;> cases x i <;> cases y i <;> decide

theorem le_joinOfSigns_right (s x y : Powerset 4) : leOfSigns s y (joinOfSigns s x y) := by
  intro i
  dsimp [joinOfSigns]
  cases s i <;> cases x i <;> cases y i <;> decide

theorem joinOfSigns_le {s x y z : Powerset 4}
    (h1 : leOfSigns s x z) (h2 : leOfSigns s y z) : leOfSigns s (joinOfSigns s x y) z := by
  intro i
  have a := h1 i
  have b := h2 i
  dsimp [joinOfSigns]
  cases hs : s i
  · rw [hs] at a b
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
  · rw [hs] at a b
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all

theorem meetOfSigns_le_left (s x y : Powerset 4) : leOfSigns s (meetOfSigns s x y) x := by
  intro i
  dsimp [meetOfSigns]
  cases s i <;> cases x i <;> cases y i <;> decide

theorem meetOfSigns_le_right (s x y : Powerset 4) : leOfSigns s (meetOfSigns s x y) y := by
  intro i
  dsimp [meetOfSigns]
  cases s i <;> cases x i <;> cases y i <;> decide

theorem le_meetOfSigns {s x y z : Powerset 4}
    (h1 : leOfSigns s z x) (h2 : leOfSigns s z y) : leOfSigns s z (meetOfSigns s x y) := by
  intro i
  have a := h1 i
  have b := h2 i
  dsimp [meetOfSigns]
  cases hs : s i
  · rw [hs] at a b
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
  · rw [hs] at a b
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all

theorem meetOfSigns_joinOfSigns_distrib (s x y z : Powerset 4) :
    meetOfSigns s x (joinOfSigns s y z) =
    joinOfSigns s (meetOfSigns s x y) (meetOfSigns s x z) := by
  funext i
  dsimp [meetOfSigns, joinOfSigns]
  cases s i <;> cases x i <;> cases y i <;> cases z i <;> rfl

private def chkSign (s x y : Bool) : Bool :=
  match s with | true => !x || y | false => !y || x

private theorem chkSign_iff (s x y : Bool) :
    chkSign s x y = true ↔
      (match s with | true => x = true → y = true | false => y = true → x = true) := by
  cases s <;> cases x <;> cases y <;> decide

def leOfSignsB (s x y : Powerset 4) : Bool :=
  chkSign (s ⟨0, by decide⟩) (x ⟨0, by decide⟩) (y ⟨0, by decide⟩) &&
  chkSign (s ⟨1, by decide⟩) (x ⟨1, by decide⟩) (y ⟨1, by decide⟩) &&
  chkSign (s ⟨2, by decide⟩) (x ⟨2, by decide⟩) (y ⟨2, by decide⟩) &&
  chkSign (s ⟨3, by decide⟩) (x ⟨3, by decide⟩) (y ⟨3, by decide⟩)

theorem leOfSignsB_iff (s x y : Powerset 4) :
    leOfSignsB s x y = true ↔ leOfSigns s x y := by
  constructor
  · intro h ⟨i, hi⟩
    dsimp [leOfSignsB] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    match i with
    | 0 => exact (chkSign_iff _ _ _).mp h.1.1.1
    | 1 => exact (chkSign_iff _ _ _).mp h.1.1.2
    | 2 => exact (chkSign_iff _ _ _).mp h.1.2
    | 3 => exact (chkSign_iff _ _ _).mp h.2
  · intro h
    dsimp [leOfSignsB]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨(chkSign_iff _ _ _).mpr (h ⟨0, by decide⟩),
             (chkSign_iff _ _ _).mpr (h ⟨1, by decide⟩)⟩,
             (chkSign_iff _ _ _).mpr (h ⟨2, by decide⟩)⟩,
             (chkSign_iff _ _ _).mpr (h ⟨3, by decide⟩)⟩

/-- Four independent lattice orderings of `SIXTEEN_3`: `≤_i`, `≤_t`, `≤_f`, `≤_c`. -/
def signsI : Powerset 4 := fun _ => true
def signsT : Powerset 4 := fun i => match i.val with | 0 => true  | 1 => false | 2 => true  | _ => false
def signsF : Powerset 4 := fun i => match i.val with | 0 => false | 1 => true  | 2 => true  | _ => false
def signsC : Powerset 4 := fun i => match i.val with | 0 => true  | 1 => true  | 2 => false | _ => false

def le_i := leOfSigns signsI
def le_t := leOfSigns signsT
def le_f := leOfSigns signsF
def le_c := leOfSigns signsC

private theorem not_same_of_witness {s₁ s₂ a b : Powerset 4}
    (h : leOfSignsB s₁ a b ≠ leOfSignsB s₂ a b) :
    ¬ (∀ x y, leOfSigns s₁ x y ↔ leOfSigns s₂ x y) := by
  intro heq
  have hab := heq a b
  rw [← leOfSignsB_iff s₁, ← leOfSignsB_iff s₂] at hab
  cases hb1 : leOfSignsB s₁ a b <;> cases hb2 : leOfSignsB s₂ a b <;> simp_all

private theorem not_dual_of_witness {s₁ s₂ a b : Powerset 4}
    (h : leOfSignsB s₁ a b ≠ leOfSignsB s₂ b a) :
    ¬ (∀ x y, leOfSigns s₁ x y ↔ leOfSigns s₂ y x) := by
  intro heq
  have hab := heq a b
  rw [← leOfSignsB_iff s₁, ← leOfSignsB_iff s₂] at hab
  cases hb1 : leOfSignsB s₁ a b <;> cases hb2 : leOfSignsB s₂ b a <;> simp_all

/-- Core5 & Atom Generators in `Powerset 4`. -/
def valN  : Powerset 4 := fun _ => false
def valT  : Powerset 4 := fun i => i.val == 0
def valF  : Powerset 4 := fun i => i.val == 1
def valt  : Powerset 4 := fun i => i.val == 2
def valTF : Powerset 4 := fun i => i.val == 0 || i.val == 1
def valB  : Powerset 4 := fun _ => true

theorem orders_mutually_distinct_and_nondual :
    (¬ (∀ x y, le_i x y ↔ le_t x y)) ∧ (¬ (∀ x y, le_i x y ↔ le_t y x)) ∧
    (¬ (∀ x y, le_i x y ↔ le_f x y)) ∧ (¬ (∀ x y, le_i x y ↔ le_f y x)) ∧
    (¬ (∀ x y, le_i x y ↔ le_c x y)) ∧ (¬ (∀ x y, le_i x y ↔ le_c y x)) ∧
    (¬ (∀ x y, le_t x y ↔ le_f x y)) ∧ (¬ (∀ x y, le_t x y ↔ le_f y x)) ∧
    (¬ (∀ x y, le_t x y ↔ le_c x y)) ∧ (¬ (∀ x y, le_t x y ↔ le_c y x)) ∧
    (¬ (∀ x y, le_f x y ↔ le_c x y)) ∧ (¬ (∀ x y, le_f x y ↔ le_c y x)) :=
  ⟨not_same_of_witness (a := valN) (b := valF) (by decide),
   not_dual_of_witness (a := valN) (b := valT) (by decide),
   not_same_of_witness (a := valN) (b := valT) (by decide),
   not_dual_of_witness (a := valN) (b := valF) (by decide),
   not_same_of_witness (a := valN) (b := valt) (by decide),
   not_dual_of_witness (a := valN) (b := valT) (by decide),
   not_same_of_witness (a := valN) (b := valT) (by decide),
   not_dual_of_witness (a := valN) (b := valt) (by decide),
   not_same_of_witness (a := valN) (b := valF) (by decide),
   not_dual_of_witness (a := valN) (b := valT) (by decide),
   not_same_of_witness (a := valN) (b := valt) (by decide),
   not_dual_of_witness (a := valN) (b := valF) (by decide)⟩

/-- Surjective non-injective `Core5` fold (`μ`) and embedding (`δ`). -/
inductive Core5
  | N | T | F | TF | B
  deriving DecidableEq, Repr

def embedCore5 : Core5 → Powerset 4
  | .N  => valN
  | .T  => valT
  | .F  => valF
  | .TF => valTF
  | .B  => valB

def fold16 (x : Powerset 4) : Core5 :=
  if x ⟨2, by decide⟩ || x ⟨3, by decide⟩ then .B
  else match x ⟨0, by decide⟩, x ⟨1, by decide⟩ with
    | false, false => .N
    | true,  false => .T
    | false, true  => .F
    | true,  true  => .TF

theorem fold_embed_eq_id (c : Core5) : fold16 (embedCore5 c) = c := by
  cases c <;> rfl

theorem fold_non_injective : fold16 valB = fold16 valt ∧ valB ≠ valt :=
  ⟨rfl, pow4_ne_of_eqB_false (by decide)⟩

/-- Non-commutative Inclosure `inc16` and implication arrow `arrow16`. -/
def arrow16 (x y : Powerset 4) : Powerset 4 :=
  fun i => match i.val with
    | 0 => !(x ⟨0, by decide⟩) || y ⟨0, by decide⟩
    | 1 => !(x ⟨1, by decide⟩) || y ⟨1, by decide⟩
    | _ => x i && y i

def inc16 (x : Powerset 4) : Powerset 4 :=
  if x ⟨2, by decide⟩ || x ⟨3, by decide⟩ then valB
  else if x ⟨1, by decide⟩ then valTF
  else valT

theorem inc_distinction : inc16 valN ≠ valN ∧ inc16 (inc16 valN) ≠ valN :=
  ⟨pow4_ne_of_eqB_false (by decide), pow4_ne_of_eqB_false (by decide)⟩

theorem inc_noncommutative :
    inc16 (arrow16 valT valF) ≠ inc16 (arrow16 valF valT) :=
  pow4_ne_of_eqB_false (by decide)

theorem inc_idempotent (x : Powerset 4) : inc16 (inc16 x) = inc16 x :=
  pow4EqB_iff.mp
    (allPow4_sound (P := fun y => pow4EqB (inc16 (inc16 y)) (inc16 y)) (by decide) x)

theorem inc_fixed_point_B : inc16 valB = valB :=
  pow4EqB_iff.mp rfl

theorem inc_fixed_point_paradox : inc16 valTF = valTF :=
  pow4EqB_iff.mp rfl

theorem inc_le_i (x : Powerset 4) : le_i x (inc16 x) :=
  (leOfSignsB_iff signsI x (inc16 x)).mp
    (allPow4_sound (P := fun y => leOfSignsB signsI y (inc16 y)) (by decide) x)

/-- Monotonic informational walk `W` along `≤_i` converging to `[B]`. -/
def walkStep (x : Powerset 4) : Powerset 4 :=
  if !(x ⟨0, by decide⟩) then fun i => if i.val == 0 then true else x i
  else if !(x ⟨1, by decide⟩) then fun i => if i.val == 1 then true else x i
  else if !(x ⟨2, by decide⟩) then fun i => if i.val == 2 then true else x i
  else fun i => if i.val == 3 then true else x i

def walkN : Nat → Powerset 4 → Powerset 4
  | 0, x => x
  | k + 1, x => walkN k (walkStep x)

theorem walkStep_le_i (x : Powerset 4) : le_i x (walkStep x) :=
  (leOfSignsB_iff signsI x (walkStep x)).mp
    (allPow4_sound (P := fun y => leOfSignsB signsI y (walkStep y)) (by decide) x)

theorem walkStep_strict_lt_B {x : Powerset 4} (hne : x ≠ valB) :
    x ≠ walkStep x := by
  intro heq
  apply hne
  apply pow4EqB_iff.mp
  have h1 : pow4EqB x (walkStep x) = true := pow4EqB_iff.mpr heq
  have h2 : (!(pow4EqB x (walkStep x)) || pow4EqB x valB) = true :=
    allPow4_sound (P := fun y => !(pow4EqB y (walkStep y)) || pow4EqB y valB) (by decide) x
  rw [h1] at h2
  exact h2

theorem walk_converges_to_B : walkN 4 valN = valB ∧ walkStep valB = valB :=
  ⟨pow4EqB_iff.mp rfl, pow4EqB_iff.mp rfl⟩

end Trilattice16


/-! ## 6. Embedding `AdelicPlasmaNumber` over `Spec(ℤ)` into `SIXTEEN_3` -/

private theorem intMulNz {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have hmul : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  have h0 : (a * b).natAbs = 0 := by rw [hab]; rfl
  rw [h0] at hmul
  cases ha' : a.natAbs with
  | zero => omega
  | succ m =>
    cases hb' : b.natAbs with
    | zero => omega
    | succ k =>
      rw [ha', hb'] at hmul
      have hpos : 0 < (m + 1) * (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
      omega

/-- Lifts `(AdelicPlasmaNumber, x : SpecZPoint)` into `Powerset 4`:
    bit 0 = unit at `x`, bit 1 = vanishing at `x`, bit 2 = `archSign = +1`, bit 3 = `archSign = -1`. -/
noncomputable def adelicState16 (n : AdelicPlasmaNumber) (x : SpecZPoint) : Powerset 4 :=
  fun i => match i.val with
    | 0 => match krasnerReduction x n.value with | .zero => false | .one => true
    | 1 => match krasnerReduction x n.value with | .zero => true  | .one => false
    | 2 => match n.archSign with | .pos => true | _ => false
    | _ => match n.archSign with | .neg => true | _ => false

/-- Moat `ℤ₂` parity (`≺`) and local Krasner dichotomy at every `(n, x)`. -/
theorem adelicState16_parity_and_dichotomy (n : AdelicPlasmaNumber) (x : SpecZPoint) :
    (adelicState16 n x ⟨0, by decide⟩ != adelicState16 n x ⟨1, by decide⟩) = true ∧
    (adelicState16 n x ⟨2, by decide⟩ != adelicState16 n x ⟨3, by decide⟩) = true := by
  refine ⟨?_, ?_⟩
  · dsimp [adelicState16]
    cases krasnerReduction x n.value <;> rfl
  · dsimp [adelicState16]
    rw [n.signExact]
    have hnz := n.nonzero
    by_cases hneg : n.value < 0
    · have hs : SignHyper.signOfInt n.value = .neg := by
        dsimp [SignHyper.signOfInt]; rw [if_pos hneg]
      rw [hs]; rfl
    · have hpos : 0 < n.value := by omega
      have hs : SignHyper.signOfInt n.value = .pos := by
        dsimp [SignHyper.signOfInt]; rw [if_neg (by omega), if_neg (by omega)]
      rw [hs]; rfl

theorem adelicState16_mul_unit (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) (x : SpecZPoint) :
    adelicState16 (composeAdelicPlasma (a * b) (intMulNz ha hb)) x ⟨0, by decide⟩ =
    (adelicState16 (composeAdelicPlasma a ha) x ⟨0, by decide⟩ &&
     adelicState16 (composeAdelicPlasma b hb) x ⟨0, by decide⟩) := by
  dsimp [adelicState16, composeAdelicPlasma]
  rw [(krasnerReduction_hom x a b).2.2.1]
  cases krasnerReduction x a <;> cases krasnerReduction x b <;> rfl

#print axioms vp_one
#print axioms vp_prime_ne
#print axioms pow_pos_local
#print axioms vp_pow
#print axioms fact_pos
#print axioms dvd_fact
#print axioms exists_prime_gt
#print axioms specZ_unbounded_primes
#print axioms mu_comp_delta_eq_id
#print axioms mu_comp_delta_arakelov
#print axioms polyCoeff_derivAux
#print axioms polyCoeff_derivP
#print axioms poly_ccr
#print axioms poly_ccr_hbar
#print axioms allLt_true
#print axioms mat8EqB_sound
#print axioms bell_ybe
#print axioms bell_nonabelian
#print axioms intMulNz
#print axioms adelicState16_parity_and_dichotomy
#print axioms adelicState16_mul_unit

end Imscribing.SpecZOverF1