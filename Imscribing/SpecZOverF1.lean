import Imscribing.PlasmaInclosure
import Init.Omega

namespace Imscribing.SpecZOverF1

open PlasmaShtuka

/-! ## 1. Base `𝔽₁`, Pointed Monoids `Mon₀`, and Archimedean Sign Hyperfield `𝕊` -/

private theorem int_mul_nz {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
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

private theorem int_mul_eq_zero_or {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exact absurd h (int_mul_nz ha hb)

private theorem natCast_mul_eq (p m : Nat) : ((p * m : Nat) : Int) = (p : Int) * (m : Int) := by
  induction p with
  | zero => simp [Nat.zero_mul, Int.zero_mul]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul]
    have hcast : ((k * m + m : Nat) : Int) = ((k * m : Nat) : Int) + (m : Int) := by omega
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, ih, hsucc, Int.add_mul, Int.one_mul]

private theorem nat_pos_of_mul_eq {p q n : Nat} (hn : 0 < n) (h : p * q = n) : 0 < q := by
  cases q with
  | zero => rw [Nat.mul_zero] at h; omega
  | succ _ => exact Nat.zero_lt_succ _

/-- Commutative monoid with absorbing zero (object of `Mon₀` / `𝔽₁`-algebras). -/
structure PointedMonoid where
  carrier   : Type
  zero      : carrier
  one       : carrier
  mul       : carrier → carrier → carrier
  zero_mul  : ∀ x, mul zero x = zero
  mul_zero  : ∀ x, mul x zero = zero
  one_mul   : ∀ x, mul one x = x
  mul_one   : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm  : ∀ x y, mul x y = mul y x

/-- Morphism of pointed commutative monoids (`𝔽₁`-algebra homomorphisms). -/
structure Mon0Hom (M N : PointedMonoid) where
  toFun    : M.carrier → N.carrier
  map_zero : toFun M.zero = N.zero
  map_one  : toFun M.one = N.one
  map_mul  : ∀ x y, toFun (M.mul x y) = N.mul (toFun x) (toFun y)

theorem Mon0Hom.ext {M N : PointedMonoid} {f g : Mon0Hom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f0 fz fo fm =>
    cases g with
    | mk g0 gz go gm =>
      have hf : f0 = g0 := funext h
      cases hf
      rfl

def Mon0Hom.comp {M N P : PointedMonoid} (g : Mon0Hom N P) (f : Mon0Hom M N) : Mon0Hom M P where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one  := by rw [f.map_one, g.map_one]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- The field with one element `𝔽₁ = {0, 1}` realized on `Krasner` under `krasnerMul`. -/
@[reducible] def F1Mon : PointedMonoid where
  carrier   := Krasner
  zero      := .zero
  one       := .one
  mul       := krasnerMul
  zero_mul  := by intro x; cases x <;> rfl
  mul_zero  := by intro x; cases x <;> rfl
  one_mul   := by intro x; cases x <;> rfl
  mul_one   := by intro x; cases x <;> rfl
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  mul_comm  := by intro x y; cases x <;> cases y <;> rfl

/-- Initiality of `𝔽₁` in `Mon₀` (dual to the terminal morphism `Spec(M) → Spec(𝔽₁)`). -/
theorem F1_initial (M : PointedMonoid) :
    ∃ f : Mon0Hom F1Mon M, ∀ g : Mon0Hom F1Mon M, g = f := by
  let f0 : Mon0Hom F1Mon M :=
    { toFun    := fun x => match x with | .zero => M.zero | .one => M.one
      map_zero := rfl
      map_one  := rfl
      map_mul  := by
        intro x y
        cases x <;> cases y
        · exact (M.zero_mul M.zero).symm
        · exact (M.zero_mul M.one).symm
        · exact (M.mul_zero M.one).symm
        · exact (M.one_mul M.one).symm }
  refine ⟨f0, fun g => ?_⟩
  apply Mon0Hom.ext
  intro x
  cases x
  · exact g.map_zero
  · exact g.map_one

/-- The multiplicative pointed monoid `(ℤ, *, 1, 0)`. -/
@[reducible] def ZMon : PointedMonoid where
  carrier   := Int
  zero      := 0
  one       := 1
  mul       := (· * ·)
  zero_mul  := Int.zero_mul
  mul_zero  := Int.mul_zero
  one_mul   := Int.one_mul
  mul_one   := Int.mul_one
  mul_assoc := Int.mul_assoc
  mul_comm  := Int.mul_comm

/-- Structure map `𝔽₁ → ℤ` dual to `Spec(ℤ) → Spec(𝔽₁)`. -/
def f1ToZ : Mon0Hom F1Mon ZMon where
  toFun    := fun x => match x with | .zero => 0 | .one => 1
  map_zero := rfl
  map_one  := rfl
  map_mul  := by intro x y; cases x <;> cases y <;> rfl

/-- The Archimedean sign hyperfield `𝕊 = {-1, 0, +1}` as a `PlasmaAlgebra`. -/
inductive SignHyper
  | neg | zero | pos
  deriving DecidableEq, Repr

namespace SignHyper

def hadd : SignHyper → SignHyper → NonEmptySet SignHyper
  | .zero, y     => ⟨fun z => z = y, ⟨y, rfl⟩⟩
  | x,     .zero => ⟨fun z => z = x, ⟨x, rfl⟩⟩
  | .pos,  .pos  => ⟨fun z => z = .pos, ⟨.pos, rfl⟩⟩
  | .neg,  .neg  => ⟨fun z => z = .neg, ⟨.neg, rfl⟩⟩
  | .pos,  .neg  => ⟨fun _ => True, ⟨.zero, trivial⟩⟩
  | .neg,  .pos  => ⟨fun _ => True, ⟨.zero, trivial⟩⟩

def mul : SignHyper → SignHyper → SignHyper
  | .zero, _     => .zero
  | _,     .zero => .zero
  | .pos,  y     => y
  | .neg,  .pos  => .neg
  | .neg,  .neg  => .pos

def hneg : SignHyper → NonEmptySet SignHyper
  | .zero => ⟨fun z => z = .zero, ⟨.zero, rfl⟩⟩
  | .pos  => ⟨fun z => z = .neg,  ⟨.neg, rfl⟩⟩
  | .neg  => ⟨fun z => z = .pos,  ⟨.pos, rfl⟩⟩

instance instPlasmaAlgebraSignHyper : PlasmaAlgebra SignHyper where
  zero := .zero
  one := .pos
  nontrivial := by intro h; cases h
  hadd := hadd
  hmul := mul
  hneg := hneg
  hadd_comm := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [NonEmptySet.mem, hadd]
  hadd_weak_unit := by
    intro a; cases a <;> simp [NonEmptySet.mem, hadd]
  hadd_weak_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c
    · exact ⟨.neg,  ⟨.neg,  .neg,  rfl, rfl, rfl⟩,     ⟨.neg,  .neg,  rfl, rfl, rfl⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .zero, rfl, rfl, rfl⟩,     ⟨.neg,  .neg,  rfl, rfl, rfl⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .pos,  rfl, rfl, trivial⟩, ⟨.neg,  .neg,  rfl, trivial, rfl⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .neg,  rfl, rfl, rfl⟩,     ⟨.neg,  .neg,  rfl, rfl, rfl⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .zero, rfl, rfl, rfl⟩,     ⟨.neg,  .zero, rfl, rfl, rfl⟩⟩
    · exact ⟨.zero, ⟨.neg,  .pos,  rfl, rfl, trivial⟩, ⟨.neg,  .pos,  rfl, rfl, trivial⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .neg,  trivial, rfl, rfl⟩, ⟨.neg,  .neg,  rfl, trivial, rfl⟩⟩
    · exact ⟨.zero, ⟨.zero, .zero, trivial, rfl, rfl⟩, ⟨.neg,  .pos,  rfl, rfl, trivial⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .pos,  trivial, rfl, rfl⟩, ⟨.neg,  .pos,  rfl, rfl, trivial⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .neg,  rfl, rfl, rfl⟩,     ⟨.zero, .neg,  rfl, rfl, rfl⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .zero, rfl, rfl, rfl⟩,     ⟨.zero, .neg,  rfl, rfl, rfl⟩⟩
    · exact ⟨.zero, ⟨.neg,  .pos,  rfl, rfl, trivial⟩, ⟨.zero, .zero, rfl, trivial, rfl⟩⟩
    · exact ⟨.neg,  ⟨.zero, .neg,  rfl, rfl, rfl⟩,     ⟨.zero, .neg,  rfl, rfl, rfl⟩⟩
    · exact ⟨.zero, ⟨.zero, .zero, rfl, rfl, rfl⟩,     ⟨.zero, .zero, rfl, rfl, rfl⟩⟩
    · exact ⟨.pos,  ⟨.zero, .pos,  rfl, rfl, rfl⟩,     ⟨.zero, .pos,  rfl, rfl, rfl⟩⟩
    · exact ⟨.zero, ⟨.pos,  .neg,  rfl, rfl, trivial⟩, ⟨.zero, .zero, rfl, trivial, rfl⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .zero, rfl, rfl, rfl⟩,     ⟨.zero, .pos,  rfl, rfl, rfl⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .pos,  rfl, rfl, rfl⟩,     ⟨.zero, .pos,  rfl, rfl, rfl⟩⟩
    · exact ⟨.neg,  ⟨.neg,  .neg,  trivial, rfl, rfl⟩, ⟨.pos,  .neg,  rfl, rfl, trivial⟩⟩
    · exact ⟨.zero, ⟨.zero, .zero, trivial, rfl, rfl⟩, ⟨.pos,  .neg,  rfl, rfl, trivial⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .pos,  trivial, rfl, rfl⟩, ⟨.pos,  .pos,  rfl, trivial, rfl⟩⟩
    · exact ⟨.zero, ⟨.pos,  .neg,  rfl, rfl, trivial⟩, ⟨.pos,  .neg,  rfl, rfl, trivial⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .zero, rfl, rfl, rfl⟩,     ⟨.pos,  .zero, rfl, rfl, rfl⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .pos,  rfl, rfl, rfl⟩,     ⟨.pos,  .pos,  rfl, rfl, rfl⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .neg,  rfl, rfl, trivial⟩, ⟨.pos,  .pos,  rfl, trivial, rfl⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .zero, rfl, rfl, rfl⟩,     ⟨.pos,  .pos,  rfl, rfl, rfl⟩⟩
    · exact ⟨.pos,  ⟨.pos,  .pos,  rfl, rfl, rfl⟩,     ⟨.pos,  .pos,  rfl, rfl, rfl⟩⟩
  hneg_weak_inv := by
    intro a
    cases a
    · exact ⟨.neg, .pos, rfl, rfl, trivial⟩
    · exact ⟨.zero, .zero, rfl, rfl, rfl⟩
    · exact ⟨.pos, .neg, rfl, rfl, trivial⟩
  hmul_one_left := by
    intro a; cases a <;> rfl
  hmul_distrib_weak := by
    intro c a b x hx
    rcases hx with ⟨s, hs, rfl⟩
    cases c <;> cases a <;> cases b <;> cases s <;>
      simp [NonEmptySet.mem, hadd, mul] at hs ⊢

/-- Quotient `𝕊 / {±1} → 𝕂` onto the Krasner hyperfield `K = {0, 1}`. -/
def absToKrasner : SignHyper → Krasner
  | .zero => .zero
  | .pos  => .one
  | .neg  => .one

theorem absToKrasner_hom (a b : SignHyper) :
    absToKrasner (mul a b) = krasnerMul (absToKrasner a) (absToKrasner b) ∧
    (∀ c, c ∈ₚ hadd a b → absToKrasner c ∈ₚ krasnerHAdd (absToKrasner a) (absToKrasner b)) := by
  refine ⟨by cases a <;> cases b <;> rfl, ?_⟩
  intro c hc
  cases a <;> cases b <;> cases c <;> simp [NonEmptySet.mem, hadd, krasnerHAdd, absToKrasner] at hc ⊢

def signOfInt (x : Int) : SignHyper :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

private theorem signOfInt_of_neg {x : Int} (h : x < 0) : signOfInt x = .neg := by
  dsimp [signOfInt]; rw [if_pos h]

private theorem signOfInt_of_zero {x : Int} (h : x = 0) : signOfInt x = .zero := by
  rw [h]; decide

private theorem signOfInt_of_pos {x : Int} (h : 0 < x) : signOfInt x = .pos := by
  dsimp [signOfInt]; rw [if_neg (by omega), if_neg (by omega)]

private theorem int_mul_pos_of_neg {x y : Int} (hx : x < 0) (hy : y < 0) : 0 < x * y := by
  have h1 : 0 < -x := by omega
  have h2 : 0 < -y := by omega
  have h3 : 0 < (-x) * (-y) := Int.mul_pos h1 h2
  rw [Int.neg_mul, Int.mul_neg] at h3
  omega

private theorem int_mul_neg_of_pos_neg {x y : Int} (hx : 0 < x) (hy : y < 0) : x * y < 0 := by
  have h2 : 0 < -y := by omega
  have h3 : 0 < x * (-y) := Int.mul_pos hx h2
  rw [Int.mul_neg] at h3
  omega

private theorem int_mul_neg_of_neg_pos {x y : Int} (hx : x < 0) (hy : 0 < y) : x * y < 0 := by
  have h1 : 0 < -x := by omega
  have h3 : 0 < (-x) * y := Int.mul_pos h1 hy
  rw [Int.neg_mul] at h3
  omega

theorem signOfInt_hom (x y : Int) :
    signOfInt (x * y) = mul (signOfInt x) (signOfInt y) ∧
    signOfInt (x + y) ∈ₚ hadd (signOfInt x) (signOfInt y) := by
  refine ⟨?_, ?_⟩
  · by_cases hx0 : x < 0
    · have hsx := signOfInt_of_neg hx0
      by_cases hy0 : y < 0
      · have hsy := signOfInt_of_neg hy0
        have hsxy := signOfInt_of_pos (int_mul_pos_of_neg hx0 hy0)
        rw [hsx, hsy, hsxy]; rfl
      · by_cases hye : y = 0
        · have hsy := signOfInt_of_zero hye
          have hsxy : signOfInt (x * y) = .zero := by
            rw [signOfInt_of_zero (show x * y = 0 by rw [hye, Int.mul_zero])]
          rw [hsx, hsy, hsxy]; rfl
        · have hyp : 0 < y := by omega
          have hsy := signOfInt_of_pos hyp
          have hsxy := signOfInt_of_neg (int_mul_neg_of_neg_pos hx0 hyp)
          rw [hsx, hsy, hsxy]; rfl
    · by_cases hxe : x = 0
      · have hsx := signOfInt_of_zero hxe
        have hsxy : signOfInt (x * y) = .zero := by
          rw [signOfInt_of_zero (show x * y = 0 by rw [hxe, Int.zero_mul])]
        rw [hsx, hsxy]; rfl
      · have hxp : 0 < x := by omega
        have hsx := signOfInt_of_pos hxp
        by_cases hy0 : y < 0
        · have hsy := signOfInt_of_neg hy0
          have hsxy := signOfInt_of_neg (int_mul_neg_of_pos_neg hxp hy0)
          rw [hsx, hsy, hsxy]; rfl
        · by_cases hye : y = 0
          · have hsy := signOfInt_of_zero hye
            have hsxy : signOfInt (x * y) = .zero := by
              rw [signOfInt_of_zero (show x * y = 0 by rw [hye, Int.mul_zero])]
            rw [hsx, hsy, hsxy]; rfl
          · have hyp : 0 < y := by omega
            have hsy := signOfInt_of_pos hyp
            have hsxy := signOfInt_of_pos (Int.mul_pos hxp hyp)
            rw [hsx, hsy, hsxy]; rfl
  · by_cases hx0 : x < 0
    · have hsx := signOfInt_of_neg hx0
      by_cases hy0 : y < 0
      · have hsy := signOfInt_of_neg hy0
        have hsum_neg : x + y < 0 := by omega
        have hsxy := signOfInt_of_neg hsum_neg
        rw [hsx, hsy, hsxy]; rfl
      · by_cases hye : y = 0
        · have hsy := signOfInt_of_zero hye
          have hsxy : signOfInt (x + y) = .neg := by rw [hye, Int.add_zero]; exact hsx
          rw [hsx, hsy, hsxy]; rfl
        · have hyp : 0 < y := by omega
          have hsy := signOfInt_of_pos hyp
          rw [hsx, hsy]; exact trivial
    · by_cases hxe : x = 0
      · have hs0 : signOfInt 0 = .zero := rfl
        have hxy : x + y = y := by omega
        rw [hxy]
        show signOfInt y ∈ₚ hadd (signOfInt x) (signOfInt y)
        rw [hxe, hs0]
        cases signOfInt y <;> rfl
      · have hxp : 0 < x := by omega
        have hsx := signOfInt_of_pos hxp
        by_cases hy0 : y < 0
        · have hsy := signOfInt_of_neg hy0
          rw [hsx, hsy]; exact trivial
        · by_cases hye : y = 0
          · have hsy := signOfInt_of_zero hye
            have hsxy : signOfInt (x + y) = .pos := by rw [hye, Int.add_zero]; exact hsx
            rw [hsx, hsy, hsxy]; rfl
          · have hyp : 0 < y := by omega
            have hsy := signOfInt_of_pos hyp
            have hsum_pos : 0 < x + y := by omega
            have hsxy := signOfInt_of_pos hsum_pos
            rw [hsx, hsy, hsxy]; rfl

end SignHyper


/-! ## 2. Primes, `Spec(ℤ) ⟶ Spec(𝔽₁)` (`Spec(ℤ)/𝔽₁`), and Krasner Reduction Stalks -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem nat_half_lt {q n : Nat} (hq : 0 < q) (h2 : 2 * q ≤ n) : q < n := by
  rw [Nat.two_mul] at h2; omega

private theorem nat_lt_succ_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c + 1) : a ≤ c := by omega

private theorem dvd_mod_zero {a b : Nat} (ha : 0 < a) : a ∣ b ↔ b % a = 0 := by
  constructor
  · rintro ⟨k, rfl⟩; exact Nat.mul_mod_right a k
  · intro hm
    have hdm := Nat.div_add_mod b a
    rw [hm, Nat.add_zero] at hdm
    exact ⟨b / a, hdm.symm⟩

private theorem dvd_le_pos {a b : Nat} (hb : 0 < b) (h : a ∣ b) : a ≤ b := by
  rcases h with ⟨k, rfl⟩
  cases k with
  | zero => simp at hb
  | succ m =>
    have h1 : 1 ≤ m + 1 := by omega
    calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * (m + 1) := Nat.mul_le_mul_left a h1

private theorem nat_mul_cancel_left {c x y : Nat} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  by_cases hlt : x < y
  · have hmul : c * (x + 1) ≤ c * y := Nat.mul_le_mul_left c hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · by_cases hgt : y < x
    · have hmul : c * (y + 1) ≤ c * x := Nat.mul_le_mul_left c hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    · omega

private theorem euclid_aux (p b : Nat) (hp : IsPrime p) :
    ∀ r : Nat, 0 < r → r < p → p ∣ r * b → p ∣ b := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hrpos hrlt hdvd
    let q := p / r
    let r' := p % r
    have hdm : r * q + r' = p := Nat.div_add_mod p r
    have hr'lt : r' < r := Nat.mod_lt p hrpos
    cases hr'z : r' with
    | zero =>
      have hdiv : r ∣ p := ⟨q, by rw [← hdm, hr'z, Nat.add_zero]⟩
      cases hp.2 r hdiv with
      | inl h1 => rw [h1, Nat.one_mul] at hdvd; exact hdvd
      | inr hp' => exfalso; omega
    | succ _ =>
      have hr'pos : 0 < r' := by rw [hr'z]; omega
      rcases hdvd with ⟨m, hm⟩
      have hsum : r' * b + p * (q * m) = p * b := by
        calc r' * b + p * (q * m)
          _ = r' * b + (p * m) * q := by rw [Nat.mul_comm q m, ← Nat.mul_assoc]
          _ = r' * b + (r * b) * q := by rw [← hm]
          _ = r' * b + (r * q) * b := by rw [Nat.mul_assoc, Nat.mul_comm b q, ← Nat.mul_assoc]
          _ = (r' + r * q) * b     := (Nat.add_mul r' (r * q) b).symm
          _ = p * b                := by rw [Nat.add_comm r' (r * q), hdm]
      have hle_qm : q * m ≤ b := by
        by_cases hlt : b < q * m
        · have hmul : p * (b + 1) ≤ p * (q * m) := Nat.mul_le_mul_left p hlt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          have hppos : 0 < p := by have := hp.1; omega
          omega
        · omega
      have hr'dvd : p ∣ r' * b := by
        refine ⟨b - q * m, ?_⟩
        have hadd : (b - q * m) + q * m = b := by omega
        have hmul : p * (b - q * m) + p * (q * m) = p * b := by rw [← Nat.mul_add, hadd]
        omega
      exact ih r' hr'lt hr'pos (by omega) hr'dvd

/-- **Euclid's Lemma** (`IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b`). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hppos : 0 < p := by have := hp.1; omega
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    let r := a % p
    have hrlt : r < p := Nat.mod_lt a hppos
    have hrpos : 0 < r := by
      by_cases hrz : r = 0
      · exfalso; exact ha ((dvd_mod_zero hppos).mpr hrz)
      · omega
    have hdm : p * (a / p) + r = a := Nat.div_add_mod a p
    have hsum : r * b + p * ((a / p) * b) = a * b := by
      calc r * b + p * ((a / p) * b)
        _ = r * b + (p * (a / p)) * b := by rw [Nat.mul_assoc]
        _ = (r + p * (a / p)) * b     := (Nat.add_mul r (p * (a / p)) b).symm
        _ = a * b                     := by rw [Nat.add_comm r _, hdm]
    rcases h with ⟨m, hm⟩
    have hle : (a / p) * b ≤ m := by
      by_cases hlt : m < (a / p) * b
      · have hmul : p * (m + 1) ≤ p * ((a / p) * b) := Nat.mul_le_mul_left p hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · omega
    have hrdvd : p ∣ r * b := by
      refine ⟨m - (a / p) * b, ?_⟩
      have hadd : (m - (a / p) * b) + (a / p) * b = m := by omega
      have hmul : p * (m - (a / p) * b) + p * ((a / p) * b) = p * m := by rw [← Nat.mul_add, hadd]
      omega
    exact euclid_aux p b hp r hrpos hrlt hrdvd

theorem prime_int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rcases h with ⟨k, hk⟩
  have hnat : p ∣ a.natAbs * b.natAbs := by
    refine ⟨k.natAbs, ?_⟩
    have h1 : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
    have h2 : ((p : Int) * k).natAbs = p * k.natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [← h1, hk, h2]
  cases prime_dvd_mul hp hnat with
  | inl ha =>
    left
    rcases ha with ⟨m, hm⟩
    have hm' : ((a.natAbs : Nat) : Int) = (p : Int) * (m : Int) := by
      have hc := congrArg Int.ofNat hm
      simpa [natCast_mul_eq] using hc
    by_cases hneg : a < 0
    · refine ⟨-(m : Int), ?_⟩
      have habs : (a.natAbs : Int) = -a := by omega
      rw [Int.mul_neg]; omega
    · refine ⟨(m : Int), ?_⟩
      have habs : (a.natAbs : Int) = a := by omega
      omega
  | inr hb =>
    right
    rcases hb with ⟨m, hm⟩
    have hm' : ((b.natAbs : Nat) : Int) = (p : Int) * (m : Int) := by
      have hc := congrArg Int.ofNat hm
      simpa [natCast_mul_eq] using hc
    by_cases hneg : b < 0
    · refine ⟨-(m : Int), ?_⟩
      have habs : (b.natAbs : Int) = -b := by omega
      rw [Int.mul_neg]; omega
    · refine ⟨(m : Int), ?_⟩
      have habs : (b.natAbs : Int) = b := by omega
      omega

/-- Points of `Spec(ℤ)`: generic `(0)` and closed prime points `(p)`. -/
inductive SpecZPoint
  | generic
  | prime (p : Nat) (hp : IsPrime p)

/-- The single point of `Spec(𝔽₁)`. -/
abbrev SpecF1Point := Unit

def SpecZPoint.memIdeal (n : Int) : SpecZPoint → Prop
  | .generic   => n = 0
  | .prime p _ => (p : Int) ∣ n

theorem SpecZPoint.memIdeal_zero (x : SpecZPoint) : x.memIdeal 0 := by
  cases x with
  | generic => rfl
  | prime p _ => exact ⟨0, by omega⟩

theorem SpecZPoint.memIdeal_one_false (x : SpecZPoint) : ¬ x.memIdeal 1 := by
  cases x with
  | generic => intro h; cases h
  | prime p hp =>
    rintro ⟨k, hk⟩
    have hp2 := hp.1
    have h1 : (1 : Nat) = p * k.natAbs := by
      have := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul] using this
    cases hk0 : k.natAbs with
    | zero => rw [hk0, Nat.mul_zero] at h1; omega
    | succ m =>
      rw [hk0] at h1
      have hge : 2 ≤ p * (m + 1) := by
        calc 2 ≤ p := hp2
          _ = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * (m + 1) := Nat.mul_le_mul_left p (by omega)
      omega

theorem SpecZPoint.memIdeal_add {a b : Int} (x : SpecZPoint)
    (ha : x.memIdeal a) (hb : x.memIdeal b) : x.memIdeal (a + b) := by
  cases x with
  | generic => simp [memIdeal] at ha hb ⊢; omega
  | prime p _ =>
    rcases ha with ⟨k, hk⟩
    rcases hb with ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [Int.mul_add, ← hk, ← hl]

theorem SpecZPoint.memIdeal_mul_iff {a b : Int} (x : SpecZPoint) :
    x.memIdeal (a * b) ↔ x.memIdeal a ∨ x.memIdeal b := by
  cases x with
  | generic =>
    simp only [memIdeal]
    constructor
    · exact int_mul_eq_zero_or
    · intro h
      cases h with
      | inl ha => rw [ha, Int.zero_mul]
      | inr hb => rw [hb, Int.mul_zero]
  | prime p hp =>
    constructor
    · intro h; exact prime_int_dvd_mul hp h
    · intro h
      cases h with
      | inl ha => rcases ha with ⟨k, hk⟩; exact ⟨k * b, by rw [hk, Int.mul_assoc]⟩
      | inr hb =>
        rcases hb with ⟨k, hk⟩
        refine ⟨a * k, ?_⟩
        rw [hk, Int.mul_comm a ((p : Int) * k), Int.mul_assoc, Int.mul_comm k a, ← Int.mul_assoc]

/-- Basic Zariski open `D(n) = { x ∈ Spec(ℤ) | n ∉ x }`. -/
def zariskiOpen (n : Int) (x : SpecZPoint) : Prop := ¬ x.memIdeal n

theorem zariskiOpen_zero (x : SpecZPoint) : ¬ zariskiOpen 0 x :=
  fun h => h (SpecZPoint.memIdeal_zero x)

theorem zariskiOpen_one (x : SpecZPoint) : zariskiOpen 1 x :=
  SpecZPoint.memIdeal_one_false x

theorem zariskiOpen_mul (a b : Int) (x : SpecZPoint) :
    zariskiOpen (a * b) x ↔ zariskiOpen a x ∧ zariskiOpen b x := by
  simp only [zariskiOpen, SpecZPoint.memIdeal_mul_iff]
  constructor
  · intro h; exact ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩
  · rintro ⟨ha, hb⟩ (h1 | h2)
    · exact ha h1
    · exact hb h2

/-- Relative scheme morphism `Spec(ℤ) ⟶ Spec(𝔽₁)` (`Spec(ℤ) / Spec(𝔽₁)`). -/
def specZOverF1 : SpecZPoint → SpecF1Point := fun _ => ()

theorem specF1_terminal (X : Type) (f g : X → SpecF1Point) : f = g :=
  funext fun x => by cases f x; cases g x; rfl

/-- Local hyperfield reduction `κ_x : ℤ → 𝕂` (`Krasner`) at `x ∈ Spec(ℤ) / Spec(𝔽₁)`. -/
noncomputable def krasnerReduction (x : SpecZPoint) (n : Int) : Krasner :=
  letI := Classical.propDecidable (x.memIdeal n)
  if x.memIdeal n then .zero else .one

theorem krasnerReduction_hom (x : SpecZPoint) (a b : Int) :
    krasnerReduction x 0 = .zero ∧
    krasnerReduction x 1 = .one ∧
    krasnerReduction x (a * b) = krasnerMul (krasnerReduction x a) (krasnerReduction x b) ∧
    krasnerReduction x (a + b) ∈ₚ krasnerHAdd (krasnerReduction x a) (krasnerReduction x b) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [krasnerReduction, SpecZPoint.memIdeal_zero]
  · simp [krasnerReduction, SpecZPoint.memIdeal_one_false]
  · simp only [krasnerReduction, SpecZPoint.memIdeal_mul_iff]
    by_cases ha : x.memIdeal a <;> by_cases hb : x.memIdeal b <;>
      simp [ha, hb, krasnerMul]
  · simp only [krasnerReduction, NonEmptySet.mem]
    by_cases ha : x.memIdeal a <;> by_cases hb : x.memIdeal b
    · have hab := SpecZPoint.memIdeal_add x ha hb
      simp [ha, hb, hab, krasnerHAdd]
    · have hnab : ¬ x.memIdeal (a + b) := by
        intro hab
        have hneg : x.memIdeal (-a) := by
          cases x with
          | generic => simp [SpecZPoint.memIdeal] at ha ⊢; omega
          | prime p _ => rcases ha with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg, ← hk]⟩
        have hb' := SpecZPoint.memIdeal_add x hab hneg
        have heq : a + b + -a = b := by omega
        rw [heq] at hb'
        exact hb hb'
      simp [ha, hb, hnab, krasnerHAdd]
    · have hnab : ¬ x.memIdeal (a + b) := by
        intro hab
        have hneg : x.memIdeal (-b) := by
          cases x with
          | generic => simp [SpecZPoint.memIdeal] at hb ⊢; omega
          | prime p _ => rcases hb with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg, ← hk]⟩
        have ha' := SpecZPoint.memIdeal_add x hab hneg
        have heq : a + b + -b = a := by omega
        rw [heq] at ha'
        exact ha ha'
      simp [ha, hb, hnab, krasnerHAdd]
    · by_cases hab : x.memIdeal (a + b) <;> simp [ha, hb, hab, krasnerHAdd]


/-! ## 3. Monoid & Ring Tensor Products `ℤ ⊗_{𝔽₁} ℤ` (Algebraic Dual) -/

/-- Pointed-monoid smash tensor product `ℤ_mon ⊗_{𝔽₁} ℤ_mon`. -/
inductive ZMonTensorF1
  | zero
  | pair (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0)
  deriving DecidableEq, Repr

namespace ZMonTensorF1

def smashMk (a b : Int) : ZMonTensorF1 :=
  if h : a ≠ 0 ∧ b ≠ 0 then .pair a b h.1 h.2 else .zero

def one : ZMonTensorF1 := .pair 1 1 (by decide) (by decide)

def mul : ZMonTensorF1 → ZMonTensorF1 → ZMonTensorF1
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pair a₁ b₁ ha₁ hb₁, .pair a₂ b₂ ha₂ hb₂ =>
    .pair (a₁ * a₂) (b₁ * b₂) (int_mul_nz ha₁ ha₂) (int_mul_nz hb₁ hb₂)

theorem mul_comm_self (x y : ZMonTensorF1) : mul x y = mul y x := by
  cases x <;> cases y <;> simp [mul, Int.mul_comm]

@[reducible] def toMonoid : PointedMonoid where
  carrier   := ZMonTensorF1
  zero      := .zero
  one       := one
  mul       := mul
  zero_mul  := by intro x; cases x <;> rfl
  mul_zero  := by intro x; cases x <;> rfl
  one_mul   := by intro x; cases x with | zero => rfl | pair a b ha hb => simp [one, mul, Int.one_mul]
  mul_one   := by intro x; cases x with | zero => rfl | pair a b ha hb => simp [one, mul, Int.mul_one]
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> simp [mul, Int.mul_assoc]
  mul_comm  := mul_comm_self

def inl : Mon0Hom ZMon toMonoid where
  toFun a := smashMk a 1
  map_zero := by simp [ZMon, toMonoid, smashMk]
  map_one  := rfl
  map_mul x y := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp [ZMon, toMonoid, smashMk, hx, hy, mul]
    · simp [ZMon, toMonoid, smashMk, hx, hy, mul]
    · simp [ZMon, toMonoid, smashMk, hx, hy, mul]
    · have hxy : x * y ≠ 0 := int_mul_nz hx hy
      simp [ZMon, toMonoid, smashMk, hx, hy, hxy, mul, Int.mul_one]

def inr : Mon0Hom ZMon toMonoid where
  toFun b := smashMk 1 b
  map_zero := by simp [ZMon, toMonoid, smashMk]
  map_one  := rfl
  map_mul x y := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp [ZMon, toMonoid, smashMk, hx, hy, mul]
    · simp [ZMon, toMonoid, smashMk, hx, hy, mul]
    · simp [ZMon, toMonoid, smashMk, hx, hy, mul]
    · have hxy : x * y ≠ 0 := int_mul_nz hx hy
      simp [ZMon, toMonoid, smashMk, hx, hy, hxy, mul, Int.one_mul]

/-- Universal coproduct property of `ℤ ⊗_{𝔽₁} ℤ` in `Mon₀`. -/
theorem universal_coproduct (T : PointedMonoid) (f g : Mon0Hom ZMon T) :
    ∃ h : Mon0Hom toMonoid T,
      (Mon0Hom.comp h inl = f ∧ Mon0Hom.comp h inr = g) ∧
      (∀ k : Mon0Hom toMonoid T, Mon0Hom.comp k inl = f → Mon0Hom.comp k inr = g → k = h) := by
  let h0 : Mon0Hom toMonoid T :=
    { toFun := fun x => match x with
        | .zero => T.zero
        | .pair a b _ _ => T.mul (f.toFun a) (g.toFun b)
      map_zero := rfl
      map_one  := by simp only [toMonoid, one, f.map_one, g.map_one, T.one_mul]
      map_mul  := by
        intro x y
        cases x with
        | zero => simp [toMonoid, mul, T.zero_mul]
        | pair a₁ b₁ _ _ =>
          cases y with
          | zero => simp [toMonoid, mul, T.mul_zero]
          | pair a₂ b₂ _ _ =>
            simp only [toMonoid, mul, f.map_mul, g.map_mul]
            calc T.mul (T.mul (f.toFun a₁) (f.toFun a₂)) (T.mul (g.toFun b₁) (g.toFun b₂))
              _ = T.mul (f.toFun a₁) (T.mul (f.toFun a₂) (T.mul (g.toFun b₁) (g.toFun b₂))) := T.mul_assoc _ _ _
              _ = T.mul (f.toFun a₁) (T.mul (T.mul (f.toFun a₂) (g.toFun b₁)) (g.toFun b₂)) := by rw [T.mul_assoc (f.toFun a₂)]
              _ = T.mul (f.toFun a₁) (T.mul (T.mul (g.toFun b₁) (f.toFun a₂)) (g.toFun b₂)) := by rw [T.mul_comm (f.toFun a₂)]
              _ = T.mul (f.toFun a₁) (T.mul (g.toFun b₁) (T.mul (f.toFun a₂) (g.toFun b₂))) := by rw [T.mul_assoc (g.toFun b₁)]
              _ = T.mul (T.mul (f.toFun a₁) (g.toFun b₁)) (T.mul (f.toFun a₂) (g.toFun b₂)) := (T.mul_assoc _ _ _).symm }
  refine ⟨h0, ⟨?_, ?_⟩, ?_⟩
  · apply Mon0Hom.ext; intro a
    by_cases ha : a = 0
    · simp [Mon0Hom.comp, h0, inl, smashMk, ha, f.map_zero]
    · simp [Mon0Hom.comp, h0, inl, smashMk, ha, g.map_one, T.mul_one]
  · apply Mon0Hom.ext; intro b
    by_cases hb : b = 0
    · simp [Mon0Hom.comp, h0, inr, smashMk, hb, g.map_zero]
    · simp [Mon0Hom.comp, h0, inr, smashMk, hb, f.map_one, T.one_mul]
  · intro k hkl hkr
    apply Mon0Hom.ext; intro x
    cases x with
    | zero => exact k.map_zero
    | pair a b ha hb =>
      have hsplit : ZMonTensorF1.pair a b ha hb = toMonoid.mul (inl.toFun a) (inr.toFun b) := by
        simp [toMonoid, inl, inr, smashMk, ha, hb, mul, Int.mul_one, Int.one_mul]
      have hl : k.toFun (inl.toFun a) = f.toFun a := congrArg (fun m => m.toFun a) hkl
      have hr : k.toFun (inr.toFun b) = g.toFun b := congrArg (fun m => m.toFun b) hkr
      calc k.toFun (pair a b ha hb)
        _ = k.toFun (toMonoid.mul (inl.toFun a) (inr.toFun b)) := by rw [hsplit]
        _ = T.mul (k.toFun (inl.toFun a)) (k.toFun (inr.toFun b)) := k.map_mul _ _
        _ = T.mul (f.toFun a) (g.toFun b) := by rw [hl, hr]
        _ = h0.toFun (pair a b ha hb) := rfl

/-- Diagonal multiplication map `Δ* : ℤ ⊗_{𝔽₁} ℤ → ℤ`, `a ⊗ b ↦ a * b`. -/
def diagFold : Mon0Hom toMonoid ZMon where
  toFun := fun x => match x with | .zero => 0 | .pair a b _ _ => a * b
  map_zero := rfl
  map_one  := rfl
  map_mul  := by
    intro x y
    cases x with
    | zero => simp [toMonoid, ZMon, mul]
    | pair a₁ b₁ _ _ =>
      cases y with
      | zero => simp [toMonoid, ZMon, mul]
      | pair a₂ b₂ _ _ =>
        simp only [toMonoid, ZMon, mul]
        calc (a₁ * a₂) * (b₁ * b₂)
          _ = a₁ * (a₂ * (b₁ * b₂)) := Int.mul_assoc _ _ _
          _ = a₁ * ((a₂ * b₁) * b₂) := by rw [← Int.mul_assoc a₂]
          _ = a₁ * ((b₁ * a₂) * b₂) := by rw [Int.mul_comm a₂ b₁]
          _ = a₁ * (b₁ * (a₂ * b₂)) := by rw [Int.mul_assoc b₁]
          _ = (a₁ * b₁) * (a₂ * b₂) := (Int.mul_assoc _ _ _).symm

theorem non_collapse_monoid : inl.toFun (2 : Int) ≠ inr.toFun (2 : Int) := by decide

theorem diagFold_sections (a : Int) :
    diagFold.toFun (inl.toFun a) = a ∧ diagFold.toFun (inr.toFun a) = a := by
  by_cases ha : a = 0
  · simp [diagFold, inl, inr, smashMk, ha]
  · simp [diagFold, inl, inr, smashMk, ha, Int.mul_one, Int.one_mul]

/-- Swap involution `τ : a ⊗ b ↦ b ⊗ a`. -/
def swap : Mon0Hom toMonoid toMonoid where
  toFun := fun x => match x with | .zero => .zero | .pair a b ha hb => .pair b a hb ha
  map_zero := rfl
  map_one  := rfl
  map_mul  := by intro x y; cases x <;> cases y <;> rfl

theorem swap_involutive (x : ZMonTensorF1) : swap.toFun (swap.toFun x) = x := by
  cases x <;> rfl

end ZMonTensorF1

/-- Linearized Ring Tensor Product `ℤ ⊗_{𝔽₁} ℤ := ℤ[ℤ^• ∧ ℤ^•]`. -/
abbrev TensorList := List (Int × Int × Int)

namespace TensorList

def coeffAt (xs : TensorList) (a b : Int) : Int :=
  match xs with
  | [] => 0
  | (c, u, v) :: rest =>
    (if a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b then c else 0) + coeffAt rest a b

def diagEval (xs : TensorList) : Int :=
  match xs with
  | [] => 0
  | (c, u, v) :: rest => c * (u * v) + diagEval rest

def mulTerm (t₁ t₂ : Int × Int × Int) : Int × Int × Int :=
  (t₁.1 * t₂.1, t₁.2.1 * t₂.2.1, t₁.2.2 * t₂.2.2)

def mul (xs ys : TensorList) : TensorList :=
  match xs with
  | [] => []
  | x :: rest => (ys.map (mulTerm x)) ++ mul rest ys

theorem coeffAt_append (xs ys : TensorList) (a b : Int) :
    coeffAt (xs ++ ys) a b = coeffAt xs a b + coeffAt ys a b := by
  induction xs with
  | nil => simp [coeffAt]
  | cons x rest ih => simp [coeffAt, ih]; omega

theorem diagEval_append (xs ys : TensorList) :
    diagEval (xs ++ ys) = diagEval xs + diagEval ys := by
  induction xs with
  | nil => simp [diagEval]
  | cons x rest ih => simp [diagEval, ih]; omega

private theorem mul_term_sum (x : Int × Int × Int) (ys : TensorList) :
    diagEval (ys.map (mulTerm x)) = (x.1 * (x.2.1 * x.2.2)) * diagEval ys := by
  rcases x with ⟨c₁, a₁, b₁⟩
  induction ys with
  | nil => simp [diagEval, Int.mul_zero]
  | cons y rest ih =>
    rcases y with ⟨c₂, a₂, b₂⟩
    simp only [List.map, diagEval, mulTerm, ih]
    rw [Int.mul_add]
    have hterm : (c₁ * c₂) * ((a₁ * a₂) * (b₁ * b₂)) =
        (c₁ * (a₁ * b₁)) * (c₂ * (a₂ * b₂)) := by
      have h1 : (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by
        calc (a₁ * a₂) * (b₁ * b₂)
          _ = a₁ * (a₂ * (b₁ * b₂)) := Int.mul_assoc _ _ _
          _ = a₁ * ((a₂ * b₁) * b₂) := by rw [← Int.mul_assoc a₂]
          _ = a₁ * ((b₁ * a₂) * b₂) := by rw [Int.mul_comm a₂ b₁]
          _ = a₁ * (b₁ * (a₂ * b₂)) := by rw [Int.mul_assoc b₁]
          _ = (a₁ * b₁) * (a₂ * b₂) := (Int.mul_assoc _ _ _).symm
      rw [h1]
      calc (c₁ * c₂) * ((a₁ * b₁) * (a₂ * b₂))
        _ = c₁ * (c₂ * ((a₁ * b₁) * (a₂ * b₂))) := Int.mul_assoc _ _ _
        _ = c₁ * ((c₂ * (a₁ * b₁)) * (a₂ * b₂)) := by rw [← Int.mul_assoc c₂]
        _ = c₁ * (((a₁ * b₁) * c₂) * (a₂ * b₂)) := by rw [Int.mul_comm c₂]
        _ = c₁ * ((a₁ * b₁) * (c₂ * (a₂ * b₂))) := by rw [Int.mul_assoc (a₁ * b₁)]
        _ = (c₁ * (a₁ * b₁)) * (c₂ * (a₂ * b₂)) := (Int.mul_assoc _ _ _).symm
    omega

theorem diagEval_mul (xs ys : TensorList) :
    diagEval (mul xs ys) = diagEval xs * diagEval ys := by
  induction xs with
  | nil => simp [mul, diagEval, Int.zero_mul]
  | cons x rest ih =>
    simp only [mul, diagEval_append, mul_term_sum, diagEval, ih, Int.add_mul]

private theorem int_mul_cancel_left {c x y : Int} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have hdiff : c * (x - y) = 0 := by
    have hs : x - y = x + -y := by omega
    rw [hs, Int.mul_add, Int.mul_neg, h]; omega
  rcases int_mul_eq_zero_or hdiff with h0 | h0
  · exact absurd h0 hc
  · omega

private theorem coeffAt_map_mulTerm (x : Int × Int × Int) (ys : TensorList) (a b : Int) :
    coeffAt (ys.map (mulTerm x)) a b =
      if h : a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ x.2.1 ∣ a ∧ x.2.2 ∣ b then
        x.1 * coeffAt ys (Classical.choose h.2.2.2.2.1) (Classical.choose h.2.2.2.2.2)
      else 0 := by
  classical
  induction ys with
  | nil =>
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ x.2.1 ∣ a ∧ x.2.2 ∣ b
    · rw [dif_pos h]; simp [coeffAt, Int.mul_zero]
    · rw [dif_neg h]; rfl
  | cons y rest ih =>
    simp only [List.map, coeffAt, mulTerm, ih]
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ x.2.1 ∣ a ∧ x.2.2 ∣ b
    · rw [dif_pos h, dif_pos h, Int.mul_add]
      congr 1
      let q1 := Classical.choose h.2.2.2.2.1
      let q2 := Classical.choose h.2.2.2.2.2
      have hq1 : a = x.2.1 * q1 := Classical.choose_spec h.2.2.2.2.1
      have hq2 : b = x.2.2 * q2 := Classical.choose_spec h.2.2.2.2.2
      have ha := h.1; have hb := h.2.1; have hx1 := h.2.2.1; have hx2 := h.2.2.2.1
      have hq1nz : q1 ≠ 0 := by intro hz; rw [hz, Int.mul_zero] at hq1; exact ha hq1
      have hq2nz : q2 ≠ 0 := by intro hz; rw [hz, Int.mul_zero] at hq2; exact hb hq2
      by_cases hy : y.2.1 = q1 ∧ y.2.2 = q2
      · have hc1 : a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 * y.2.1 = a ∧ x.2.2 * y.2.2 = b :=
          ⟨ha, hb, by rw [hy.1, ← hq1], by rw [hy.2, ← hq2]⟩
        have hc2 : q1 ≠ 0 ∧ q2 ≠ 0 ∧ y.2.1 = q1 ∧ y.2.2 = q2 := ⟨hq1nz, hq2nz, hy.1, hy.2⟩
        rw [if_pos hc1, if_pos hc2]
      · have hnc1 : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 * y.2.1 = a ∧ x.2.2 * y.2.2 = b) := by
          rintro ⟨_, _, hu, hv⟩
          exact hy ⟨int_mul_cancel_left hx1 (hu.trans hq1), int_mul_cancel_left hx2 (hv.trans hq2)⟩
        have hnc2 : ¬ (q1 ≠ 0 ∧ q2 ≠ 0 ∧ y.2.1 = q1 ∧ y.2.2 = q2) := by
          rintro ⟨_, _, hu, hv⟩; exact hy ⟨hu, hv⟩
        rw [if_neg hnc1, if_neg hnc2, Int.mul_zero]
    · rw [dif_neg h, dif_neg h]
      have hnot : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 * y.2.1 = a ∧ x.2.2 * y.2.2 = b) := by
        rintro ⟨ha, hb, hu, hv⟩
        apply h
        refine ⟨ha, hb, ?_, ?_, ⟨y.2.1, hu.symm⟩, ⟨y.2.2, hv.symm⟩⟩
        · intro hx1; rw [hx1, Int.zero_mul] at hu; exact ha hu.symm
        · intro hx2; rw [hx2, Int.zero_mul] at hv; exact hb hv.symm
      rw [if_neg hnot, Int.zero_add]

def equiv (xs ys : TensorList) : Prop := ∀ a b : Int, coeffAt xs a b = coeffAt ys a b

theorem equiv_congr_add {xs₁ xs₂ ys₁ ys₂ : TensorList}
    (hx : equiv xs₁ xs₂) (hy : equiv ys₁ ys₂) : equiv (xs₁ ++ ys₁) (xs₂ ++ ys₂) := by
  intro a b
  rw [coeffAt_append, coeffAt_append, hx a b, hy a b]

theorem equiv_congr_mul_left {xs₁ xs₂ : TensorList} (ys : TensorList)
    (hx : equiv xs₁ xs₂) : equiv (mul xs₁ ys) (mul xs₂ ys) := by
  classical
  have hsingle : ∀ (y : Int × Int × Int) (zs : TensorList) (a b : Int),
      coeffAt (mul zs [y]) a b =
        if h : a ≠ 0 ∧ b ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 ∧ y.2.1 ∣ a ∧ y.2.2 ∣ b then
          coeffAt zs (Classical.choose h.2.2.2.2.1) (Classical.choose h.2.2.2.2.2) * y.1
        else 0 := by
    intro y zs a b
    induction zs with
    | nil =>
      by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 ∧ y.2.1 ∣ a ∧ y.2.2 ∣ b
      · rw [dif_pos h]; simp [mul, coeffAt, Int.zero_mul]
      · rw [dif_neg h]; rfl
    | cons z rest ih =>
      simp only [mul, List.map, List.nil_append, List.cons_append, coeffAt, mulTerm, ih]
      by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 ∧ y.2.1 ∣ a ∧ y.2.2 ∣ b
      · rw [dif_pos h, dif_pos h, Int.add_mul]
        congr 1
        let q1 := Classical.choose h.2.2.2.2.1
        let q2 := Classical.choose h.2.2.2.2.2
        have hq1 : a = y.2.1 * q1 := Classical.choose_spec h.2.2.2.2.1
        have hq2 : b = y.2.2 * q2 := Classical.choose_spec h.2.2.2.2.2
        have ha := h.1; have hb := h.2.1; have hy1 := h.2.2.1; have hy2 := h.2.2.2.1
        have hq1nz : q1 ≠ 0 := by intro hz; rw [hz, Int.mul_zero] at hq1; exact ha hq1
        have hq2nz : q2 ≠ 0 := by intro hz; rw [hz, Int.mul_zero] at hq2; exact hb hq2
        by_cases hz : z.2.1 = q1 ∧ z.2.2 = q2
        · have hc1 : a ≠ 0 ∧ b ≠ 0 ∧ z.2.1 * y.2.1 = a ∧ z.2.2 * y.2.2 = b :=
            ⟨ha, hb, by rw [hz.1, Int.mul_comm, ← hq1], by rw [hz.2, Int.mul_comm, ← hq2]⟩
          have hc2 : q1 ≠ 0 ∧ q2 ≠ 0 ∧ z.2.1 = q1 ∧ z.2.2 = q2 := ⟨hq1nz, hq2nz, hz.1, hz.2⟩
          rw [if_pos hc1, if_pos hc2]
        · have hnc1 : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ z.2.1 * y.2.1 = a ∧ z.2.2 * y.2.2 = b) := by
            rintro ⟨_, _, hu, hv⟩
            exact hz ⟨int_mul_cancel_left hy1 ((Int.mul_comm y.2.1 z.2.1).trans (hu.trans hq1)),
                      int_mul_cancel_left hy2 ((Int.mul_comm y.2.2 z.2.2).trans (hv.trans hq2))⟩
          have hnc2 : ¬ (q1 ≠ 0 ∧ q2 ≠ 0 ∧ z.2.1 = q1 ∧ z.2.2 = q2) := by
            rintro ⟨_, _, hu, hv⟩; exact hz ⟨hu, hv⟩
          rw [if_neg hnc1, if_neg hnc2, Int.zero_mul]
      · rw [dif_neg h, dif_neg h]
        have hnot : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ z.2.1 * y.2.1 = a ∧ z.2.2 * y.2.2 = b) := by
          rintro ⟨ha, hb, hu, hv⟩
          apply h
          refine ⟨ha, hb, ?_, ?_, ⟨z.2.1, hu.symm.trans (Int.mul_comm z.2.1 y.2.1)⟩,
                              ⟨z.2.2, hv.symm.trans (Int.mul_comm z.2.2 y.2.2)⟩⟩
          · intro hy1; rw [hy1, Int.mul_zero] at hu; exact ha hu.symm
          · intro hy2; rw [hy2, Int.mul_zero] at hv; exact hb hv.symm
        rw [if_neg hnot, Int.zero_add]
  have hmul_append : ∀ (zs us vs : TensorList),
      equiv (mul zs (us ++ vs)) (mul zs us ++ mul zs vs) := by
    intro zs us vs a b
    induction zs with
    | nil => simp [mul, coeffAt]
    | cons z rest ih =>
      simp only [mul, List.map_append, coeffAt_append]
      rw [coeffAt_append (mul rest us) (mul rest vs) a b] at ih
      omega
  induction ys with
  | nil =>
    intro a b
    have hnil : ∀ zs, mul zs [] = [] := by
      intro zs; induction zs with | nil => rfl | cons z r ih => simp [mul, ih]
    rw [hnil xs₁, hnil xs₂]
  | cons y rest ih =>
    have h1 := hmul_append xs₁ [y] rest
    have h2 := hmul_append xs₂ [y] rest
    intro a b
    have hs₁ := hsingle y xs₁ a b
    have hs₂ := hsingle y xs₂ a b
    have hhy : coeffAt (mul xs₁ [y]) a b = coeffAt (mul xs₂ [y]) a b := by
      rw [hs₁, hs₂]
      by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 ∧ y.2.1 ∣ a ∧ y.2.2 ∣ b
      · rw [dif_pos h, dif_pos h, hx]
      · rw [dif_neg h, dif_neg h]
    have ha1 := h1 a b
    have ha2 := h2 a b
    have hcons : [y] ++ rest = y :: rest := rfl
    rw [hcons] at ha1 ha2
    rw [ha1, ha2, coeffAt_append, coeffAt_append, hhy, ih a b]

theorem equiv_congr_mul_right (xs : TensorList) {ys₁ ys₂ : TensorList}
    (hy : equiv ys₁ ys₂) : equiv (mul xs ys₁) (mul xs ys₂) := by
  induction xs with
  | nil => intro a b; rfl
  | cons x rest ih =>
    intro a b
    simp only [mul, coeffAt_append, coeffAt_map_mulTerm, ih a b]
    congr 1
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ x.2.1 ∣ a ∧ x.2.2 ∣ b
    · rw [dif_pos h, dif_pos h, hy]
    · rw [dif_neg h, dif_neg h]

def maxCoord : TensorList → Nat
  | [] => 1
  | (_, a, b) :: rest => Nat.max (Nat.max (a.natAbs + 1) (b.natAbs + 1)) (maxCoord rest)

def sumSigned : Nat → (Int → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumSigned k f + f ((k + 1 : Nat) : Int) + f (-((k + 1 : Nat) : Int))

private theorem sumSigned_zero_fn (B : Nat) : sumSigned B (fun _ => 0) = 0 := by
  induction B with | zero => rfl | succ k ih => simp [sumSigned, ih]

private theorem sumSigned_add (B : Nat) (f g : Int → Int) :
    sumSigned B (fun a => f a + g a) = sumSigned B f + sumSigned B g := by
  induction B with | zero => rfl | succ k ih => simp [sumSigned, ih]; omega

private theorem sumSigned_delta_zero (k : Nat) (u val : Int)
    (hlt : ∀ a : Int, a.natAbs ≤ k → a ≠ u) :
    sumSigned k (fun a => if a = u then val else 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    dsimp only [sumSigned]
    have hm1 : ¬ (((m + 1 : Nat) : Int) = u) := hlt _ (by omega)
    have hm2 : ¬ (-((m + 1 : Nat) : Int) = u) := hlt _ (by omega)
    have ih0 := ihm (fun a ha => hlt a (by omega))
    rw [ih0, if_neg hm1, if_neg hm2]
    omega

private theorem sumSigned_delta (B : Nat) (u val : Int) (hu : u ≠ 0) (hle : u.natAbs ≤ B) :
    sumSigned B (fun a => if a = u then val else 0) = val := by
  induction B with
  | zero => exfalso; omega
  | succ k ih =>
    dsimp only [sumSigned]
    by_cases h1 : ((k + 1 : Nat) : Int) = u
    · have hlt : ∀ a : Int, a.natAbs ≤ k → a ≠ u := by intro a ha heq; rw [heq] at ha; omega
      have hzero := sumSigned_delta_zero k u val hlt
      have h2 : ¬ (-((k + 1 : Nat) : Int) = u) := by omega
      rw [hzero, if_pos h1, if_neg h2]
      omega
    · by_cases h2 : -((k + 1 : Nat) : Int) = u
      · have hlt : ∀ a : Int, a.natAbs ≤ k → a ≠ u := by intro a ha heq; rw [heq] at ha; omega
        have hzero := sumSigned_delta_zero k u val hlt
        rw [hzero, if_neg h1, if_pos h2]
        omega
      · have hk : u.natAbs ≤ k := by omega
        rw [ih hk, if_neg h1, if_neg h2]
        omega

def boxSum (B : Nat) (xs : TensorList) : Int :=
  sumSigned B fun a => sumSigned B fun b => (coeffAt xs a b) * (a * b)

private theorem boxSum_append (B : Nat) (xs ys : TensorList) :
    boxSum B (xs ++ ys) = boxSum B xs + boxSum B ys := by
  simp only [boxSum]
  have h1 : ∀ a, sumSigned B (fun b => coeffAt (xs ++ ys) a b * (a * b)) =
      sumSigned B (fun b => coeffAt xs a b * (a * b)) +
      sumSigned B (fun b => coeffAt ys a b * (a * b)) := by
    intro a
    rw [← sumSigned_add]
    congr 1; funext b
    rw [coeffAt_append, Int.add_mul]
  have h2 : (fun a => sumSigned B (fun b => coeffAt (xs ++ ys) a b * (a * b))) =
      (fun a => sumSigned B (fun b => coeffAt xs a b * (a * b)) +
                sumSigned B (fun b => coeffAt ys a b * (a * b))) := funext h1
  rw [h2, sumSigned_add]

private theorem boxSum_eq_diagEval (B : Nat) (xs : TensorList) (hB : maxCoord xs ≤ B) :
    boxSum B xs = diagEval xs := by
  induction xs with
  | nil =>
    simp only [boxSum, coeffAt, Int.zero_mul, diagEval]
    have hi : (fun _ : Int => sumSigned B (fun _ : Int => (0 : Int))) = fun _ : Int => 0 :=
      funext fun _ => sumSigned_zero_fn B
    rw [hi, sumSigned_zero_fn]
  | cons t rest ih =>
    rcases t with ⟨c, u, v⟩
    have hcons : (c, u, v) :: rest = [(c, u, v)] ++ rest := rfl
    have hB1 : u.natAbs + 1 ≤ B :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hB)
    have hB2 : v.natAbs + 1 ≤ B :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hB)
    have hBr : maxCoord rest ≤ B :=
      Nat.le_trans (Nat.le_max_right _ _) hB
    rw [hcons, boxSum_append, ih hBr, diagEval_append]
    congr 1
    simp only [boxSum, coeffAt, diagEval, Int.add_zero]
    by_cases huv : u ≠ 0 ∧ v ≠ 0
    · have hu : u ≠ 0 := huv.1
      have hv : v ≠ 0 := huv.2
      have hinner : ∀ a, sumSigned B (fun b =>
          (if a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b then c else 0) * (a * b)) =
          if a = u then c * (u * v) else 0 := by
        intro a
        by_cases hau : a = u
        · rw [if_pos hau, hau]
          have hfn : (fun b => (if u ≠ 0 ∧ b ≠ 0 ∧ u = u ∧ v = b then c else 0) * (u * b)) =
              (fun b => if b = v then c * (u * v) else 0) := by
            funext b
            by_cases hbv : b = v
            · simp [hu, hv, hbv]
            · have hc : ¬ (u ≠ 0 ∧ b ≠ 0 ∧ u = u ∧ v = b) := fun h => hbv h.2.2.2.symm
              rw [if_neg hc, if_neg hbv, Int.zero_mul]
          rw [hfn, sumSigned_delta B v (c * (u * v)) hv (by omega)]
        · rw [if_neg hau]
          have hfn : (fun b => (if a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b then c else 0) * (a * b)) =
              fun _ => 0 := by
            funext b
            have hc : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b) := fun h => hau h.2.2.1.symm
            rw [if_neg hc, Int.zero_mul]
          rw [hfn, sumSigned_zero_fn]
      have hfun : (fun a => sumSigned B fun b =>
          (if a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b then c else 0) * (a * b)) =
          fun a => if a = u then c * (u * v) else 0 := funext hinner
      rw [hfun, sumSigned_delta B u (c * (u * v)) hu (by omega)]
    · have hzero : (fun a => sumSigned B fun b =>
          (if a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b then c else 0) * (a * b)) = fun _ => 0 := by
        funext a
        have hinner : (fun b => (if a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b then c else 0) * (a * b)) =
            fun _ => 0 := by
          funext b
          have hc : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ u = a ∧ v = b) := by
            rintro ⟨ha, hb, rfl, rfl⟩; exact huv ⟨ha, hb⟩
          rw [if_neg hc, Int.zero_mul]
        rw [hinner, sumSigned_zero_fn]
      rw [hzero, sumSigned_zero_fn]
      by_cases hu0 : u = 0
      · rw [hu0, Int.zero_mul, Int.mul_zero]
      · have hv0 : v = 0 := by
          by_cases hv : v = 0
          · exact hv
          · exact absurd ⟨hu0, hv⟩ huv
        rw [hv0, Int.mul_zero, Int.mul_zero]

theorem diagEval_congr {xs ys : TensorList} (h : equiv xs ys) :
    diagEval xs = diagEval ys := by
  let B := Nat.max (maxCoord xs) (maxCoord ys)
  have h1 := boxSum_eq_diagEval B xs (Nat.le_max_left _ _)
  have h2 := boxSum_eq_diagEval B ys (Nat.le_max_right _ _)
  have hbox : boxSum B xs = boxSum B ys := by
    simp only [boxSum]
    congr 1; funext a; congr 1; funext b; rw [h a b]
  rw [← h1, hbox, h2]

end TensorList

def tensorSetoid : Setoid TensorList where
  r := TensorList.equiv
  iseqv := ⟨fun _ _ _ => rfl, fun h a b => (h a b).symm, fun h1 h2 a b => (h1 a b).trans (h2 a b)⟩

/-- Ring Tensor Product `ℤ ⊗_{𝔽₁} ℤ := ℤ[ℤ^• ∧ ℤ^•]` with canonical diagonal projection onto `ℤ`. -/
def ZRingTensorF1 : Type := Quotient tensorSetoid

namespace ZRingTensorF1

def zero : ZRingTensorF1 := Quotient.mk tensorSetoid []
def one  : ZRingTensorF1 := Quotient.mk tensorSetoid [(1, 1, 1)]
def pure (a b : Int) : ZRingTensorF1 := Quotient.mk tensorSetoid [(1, a, b)]

def add (x y : ZRingTensorF1) : ZRingTensorF1 :=
  Quotient.liftOn₂ x y (fun xs ys => Quotient.mk tensorSetoid (xs ++ ys))
    (fun _ _ _ _ hx hy => Quotient.sound (TensorList.equiv_congr_add hx hy))

def mul (x y : ZRingTensorF1) : ZRingTensorF1 :=
  Quotient.liftOn₂ x y (fun xs ys => Quotient.mk tensorSetoid (TensorList.mul xs ys))
    (fun _ b₁ a₂ _ ha hb =>
      Quotient.sound (fun u v =>
        (TensorList.equiv_congr_mul_left b₁ ha u v).trans
        (TensorList.equiv_congr_mul_right a₂ hb u v)))

def diagRingHom (x : ZRingTensorF1) : Int :=
  Quotient.liftOn x TensorList.diagEval (fun _ _ h => TensorList.diagEval_congr h)

theorem pure_mul (a₁ b₁ a₂ b₂ : Int) :
    mul (pure a₁ b₁) (pure a₂ b₂) = pure (a₁ * a₂) (b₁ * b₂) := by
  apply Quotient.sound; intro a b; simp [TensorList.mul, TensorList.mulTerm, TensorList.coeffAt]

theorem add_comm (x y : ZRingTensorF1) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  apply Quotient.sound; intro a b
  rw [TensorList.coeffAt_append, TensorList.coeffAt_append]; omega

theorem add_assoc (x y z : ZRingTensorF1) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  refine Quotient.inductionOn z (fun zs => ?_)
  apply Quotient.sound; intro a b
  simp only [TensorList.coeffAt_append]; omega

theorem diagRingHom_add (x y : ZRingTensorF1) :
    diagRingHom (add x y) = diagRingHom x + diagRingHom y := by
  refine Quotient.inductionOn₂ x y (fun xs ys => TensorList.diagEval_append xs ys)

theorem diagRingHom_mul (x y : ZRingTensorF1) :
    diagRingHom (mul x y) = diagRingHom x * diagRingHom y := by
  refine Quotient.inductionOn₂ x y (fun xs ys => TensorList.diagEval_mul xs ys)

theorem diagRingHom_surjective (n : Int) : diagRingHom (pure n 1) = n := by
  change TensorList.diagEval [(1, n, 1)] = n
  simp [TensorList.diagEval, Int.mul_one, Int.one_mul]

/-- Non-collapse in `ℤ ⊗_{𝔽₁} ℤ` and nontrivial diagonal kernel `2 ⊗ 1 ≠ 1 ⊗ 2`
    both mapping to `2` under `ℤ ⊗_{𝔽₁} ℤ ↠ ℤ`. -/
theorem non_collapse_ring :
    pure 2 1 ≠ pure 1 2 ∧ diagRingHom (pure 2 1) = diagRingHom (pure 1 2) := by
  refine ⟨?_, rfl⟩
  intro h
  have h21 := (Quotient.exact h) 2 1
  have hne : TensorList.coeffAt [(1, 2, 1)] 2 1 ≠ TensorList.coeffAt [(1, 1, 2)] 2 1 := by decide
  exact hne h21

end ZRingTensorF1


/-! ## 4. Arithmetic Surface `Spec(ℤ) ×_{Spec(𝔽₁)} Spec(ℤ)`, Monoid-Prime Duality & Plasma Shtuka Lifts -/

/-- Points of the arithmetic surface `Spec(ℤ) ×_{Spec(𝔽₁)} Spec(ℤ)`. -/
abbrev ArithSurfacePoint := SpecZPoint × SpecZPoint

def ArithSurfacePoint.proj1 : ArithSurfacePoint → SpecZPoint := Prod.fst
def ArithSurfacePoint.proj2 : ArithSurfacePoint → SpecZPoint := Prod.snd
def ArithSurfacePoint.diag  : SpecZPoint → ArithSurfacePoint := fun x => (x, x)
def ArithSurfacePoint.swap  : ArithSurfacePoint → ArithSurfacePoint := fun (x, y) => (y, x)

theorem arithSurface_universal {T : Type} (f₁ f₂ : T → SpecZPoint) :
    ∃ g : T → ArithSurfacePoint,
      ((fun t => (g t).proj1) = f₁ ∧ (fun t => (g t).proj2) = f₂) ∧
      (∀ h : T → ArithSurfacePoint, (fun t => (h t).proj1) = f₁ → (fun t => (h t).proj2) = f₂ → h = g) := by
  refine ⟨fun t => (f₁ t, f₂ t), ⟨rfl, rfl⟩, fun h h1 h2 => ?_⟩
  funext t
  exact Prod.ext (congrFun h1 t) (congrFun h2 t)

theorem diag_sections (x : SpecZPoint) :
    (ArithSurfacePoint.diag x).proj1 = x ∧ (ArithSurfacePoint.diag x).proj2 = x :=
  ⟨rfl, rfl⟩

/-- Prime ideal of a pointed monoid (`Spec_mon`). -/
structure PrimeIdealZMon where
  mem      : Int → Prop
  zero_mem : mem 0
  one_nmem : ¬ mem 1
  ideal    : ∀ a b, mem a → mem (a * b)
  prime    : ∀ a b, mem (a * b) → mem a ∨ mem b

structure PrimeIdealTensor where
  mem      : ZMonTensorF1 → Prop
  zero_mem : mem .zero
  one_nmem : ¬ mem ZMonTensorF1.one
  ideal    : ∀ x y, mem x → mem (ZMonTensorF1.mul x y)
  prime    : ∀ x y, mem (ZMonTensorF1.mul x y) → mem x ∨ mem y

def pullbackPrimeIdeal (P : PrimeIdealTensor) : PrimeIdealZMon × PrimeIdealZMon :=
  ({ mem := fun a => P.mem (ZMonTensorF1.inl.toFun a)
     zero_mem := by simpa [ZMonTensorF1.inl.map_zero] using P.zero_mem
     one_nmem := by simpa [ZMonTensorF1.inl.map_one] using P.one_nmem
     ideal := fun a b ha => by
       have hm := ZMonTensorF1.inl.map_mul a b
       change P.mem (ZMonTensorF1.inl.toFun (a * b))
       rw [hm]; exact P.ideal _ _ ha
     prime := fun a b hab => by
       have hm := ZMonTensorF1.inl.map_mul a b
       change P.mem (ZMonTensorF1.inl.toFun (a * b)) at hab
       rw [hm] at hab
       exact P.prime _ _ hab },
   { mem := fun b => P.mem (ZMonTensorF1.inr.toFun b)
     zero_mem := by simpa [ZMonTensorF1.inr.map_zero] using P.zero_mem
     one_nmem := by simpa [ZMonTensorF1.inr.map_one] using P.one_nmem
     ideal := fun a b ha => by
       have hm := ZMonTensorF1.inr.map_mul a b
       change P.mem (ZMonTensorF1.inr.toFun (a * b))
       rw [hm]; exact P.ideal _ _ ha
     prime := fun a b hab => by
       have hm := ZMonTensorF1.inr.map_mul a b
       change P.mem (ZMonTensorF1.inr.toFun (a * b)) at hab
       rw [hm] at hab
       exact P.prime _ _ hab })

def pushforwardPrimeIdeal (pair : PrimeIdealZMon × PrimeIdealZMon) : PrimeIdealTensor where
  mem x := match x with
    | .zero => True
    | .pair a b _ _ => pair.1.mem a ∨ pair.2.mem b
  zero_mem := trivial
  one_nmem := by
    rintro (h1 | h2)
    · exact pair.1.one_nmem h1
    · exact pair.2.one_nmem h2
  ideal x y hx := by
    cases x with
    | zero => simp [ZMonTensorF1.mul]
    | pair a₁ b₁ _ _ =>
      cases y with
      | zero => simp [ZMonTensorF1.mul]
      | pair a₂ b₂ _ _ =>
        cases hx with
        | inl ha => exact Or.inl (pair.1.ideal a₁ a₂ ha)
        | inr hb => exact Or.inr (pair.2.ideal b₁ b₂ hb)
  prime x y hxy := by
    cases x with
    | zero => exact Or.inl trivial
    | pair a₁ b₁ ha₁ hb₁ =>
      cases y with
      | zero => exact Or.inr trivial
      | pair a₂ b₂ ha₂ hb₂ =>
        cases hxy with
        | inl ha =>
          cases pair.1.prime a₁ a₂ ha with
          | inl h => exact Or.inl (Or.inl h)
          | inr h => exact Or.inr (Or.inl h)
        | inr hb =>
          cases pair.2.prime b₁ b₂ hb with
          | inl h => exact Or.inl (Or.inr h)
          | inr h => exact Or.inr (Or.inr h)

/-- **Algebraic-Geometric Duality**:
    `Spec_mon(ℤ ⊗_{𝔽₁} ℤ) ≅ Spec_mon(ℤ) × Spec_mon(ℤ)` pointwise on membership predicates. -/
theorem spec_tensor_surface_duality (P : PrimeIdealTensor) (pair : PrimeIdealZMon × PrimeIdealZMon) :
    (∀ x : ZMonTensorF1, (pushforwardPrimeIdeal (pullbackPrimeIdeal P)).mem x ↔ P.mem x) ∧
    (∀ a : Int, (pullbackPrimeIdeal (pushforwardPrimeIdeal pair)).1.mem a ↔ pair.1.mem a) ∧
    (∀ b : Int, (pullbackPrimeIdeal (pushforwardPrimeIdeal pair)).2.mem b ↔ pair.2.mem b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x with
    | zero => exact ⟨fun _ => P.zero_mem, fun _ => trivial⟩
    | pair a b ha hb =>
      have hsplit : ZMonTensorF1.pair a b ha hb =
          ZMonTensorF1.mul (ZMonTensorF1.inl.toFun a) (ZMonTensorF1.inr.toFun b) := by
        simp [ZMonTensorF1.inl, ZMonTensorF1.inr, ZMonTensorF1.smashMk, ha, hb,
              ZMonTensorF1.mul, Int.mul_one, Int.one_mul]
      constructor
      · rintro (hl | hr)
        · rw [hsplit]; exact P.ideal _ _ hl
        · rw [hsplit, ZMonTensorF1.mul_comm_self]; exact P.ideal _ _ hr
      · intro hp; rw [hsplit] at hp; exact P.prime _ _ hp
  · intro a
    by_cases ha : a = 0
    · subst ha
      dsimp [pullbackPrimeIdeal, pushforwardPrimeIdeal, ZMonTensorF1.inl, ZMonTensorF1.smashMk]
      exact ⟨fun _ => pair.1.zero_mem, fun _ => trivial⟩
    · dsimp [pullbackPrimeIdeal, pushforwardPrimeIdeal, ZMonTensorF1.inl, ZMonTensorF1.smashMk]
      rw [dif_pos ⟨ha, by decide⟩]
      exact ⟨fun h => match h with | Or.inl h1 => h1 | Or.inr h2 => absurd h2 pair.2.one_nmem, Or.inl⟩
  · intro b
    by_cases hb : b = 0
    · subst hb
      dsimp [pullbackPrimeIdeal, pushforwardPrimeIdeal, ZMonTensorF1.inr, ZMonTensorF1.smashMk]
      exact ⟨fun _ => pair.2.zero_mem, fun _ => trivial⟩
    · dsimp [pullbackPrimeIdeal, pushforwardPrimeIdeal, ZMonTensorF1.inr, ZMonTensorF1.smashMk]
      rw [dif_pos ⟨by decide, hb⟩]
      exact ⟨fun h => match h with | Or.inl h1 => absurd h1 pair.1.one_nmem | Or.inr h2 => h2, Or.inr⟩

/-- Embedding `Spec(ℤ) → Spec_mon(ℤ)` of ring prime ideals into monoid prime ideals. -/
def SpecZPoint.toPrimeIdealZMon (x : SpecZPoint) : PrimeIdealZMon where
  mem n := x.memIdeal n
  zero_mem := x.memIdeal_zero
  one_nmem := x.memIdeal_one_false
  ideal a b ha := (x.memIdeal_mul_iff).mpr (Or.inl ha)
  prime a b hab := (x.memIdeal_mul_iff).mp hab

/-- Plasma Shtuka lift of a surface point `(x, y)` evaluating an integer `n` into `Powerset 2`:
    bit `0` tracks non-vanishing at leg `x` (`D_x`), bit `1` tracks non-vanishing at leg `y` (`D_y`). -/
noncomputable def surfaceWireEval (s : ArithSurfacePoint) (n : Int) : Powerset 2 :=
  fun i => match i.val with
    | 0 => match krasnerReduction s.1 n with | .zero => false | .one => true
    | _ => match krasnerReduction s.2 n with | .zero => false | .one => true

/-- Diagonal surface fibers have equal Belnap wire legs (`bit 0 = bit 1`). -/
theorem diag_surfaceWire_symmetric (x : SpecZPoint) (n : Int) :
    surfaceWireEval (ArithSurfacePoint.diag x) n ⟨0, by decide⟩ =
    surfaceWireEval (ArithSurfacePoint.diag x) n ⟨1, by decide⟩ := by
  rfl

/-- Surface Kan Horn Filling: any horn on the Belnap plasma surface admits a coherent filler. -/
theorem surface_kan_horn_filling (k : Nat) (j : Fin (k + 3)) (horn : Horn (Powerset 2) k j) :
    ∃ (filler : NerveSimplex (Powerset 2) (k + 2)),
      ∀ (fidx : Fin (k + 3)) (hf : fidx ≠ j), NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling 2 k j horn


/-! ## 5. Compactified Arithmetic Curve `\overline{Spec(ℤ)} ⟶ Spec(𝔽₁)` & Arakelov Product Formula -/

/-- Points of `\overline{Spec(ℤ)}`: all finite points `Spec(ℤ)` together with the Archimedean place `∞`. -/
inductive CompactSpecZPoint
  | finite (x : SpecZPoint)
  | archimedean

def compactSpecZOverF1 : CompactSpecZPoint → SpecF1Point := fun _ => ()

/-- Constructive `p`-adic valuation `v_p(n)` (`2 ≤ p`, `0 < n`). -/
def vpAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n =>
    if p < 2 ∨ n = 0 then 0
    else if n % p = 0 then 1 + vpAux fuel p (n / p)
    else 0

def vp (p n : Nat) : Nat := vpAux n p n

private theorem nat_pow_pos (p e : Nat) (hp : 0 < p) : 0 < p ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hp

private theorem nat_pow_dvd_of_le (p a b : Nat) (h : a ≤ b) : p ^ a ∣ p ^ b := by
  have hsum : b = a + (b - a) := by omega
  rw [hsum, Nat.pow_add]
  exact ⟨p ^ (b - a), rfl⟩

private theorem vpAux_spec (fuel p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) (hf : n ≤ fuel) :
    p ^ vpAux fuel p n ∣ n ∧ ¬ (p ^ (vpAux fuel p n + 1) ∣ n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    have hnot : ¬ (p < 2 ∨ n = 0) := by omega
    dsimp [vpAux]
    rw [if_neg hnot]
    by_cases hmod : n % p = 0
    · rw [if_pos hmod]
      have hppos : 0 < p := by omega
      have hdm : p * (n / p) + 0 = n := by
        have h := Nat.div_add_mod n p; rw [hmod] at h; exact h
      have hmul : p * (n / p) = n := by rw [Nat.add_zero] at hdm; exact hdm
      have hqpos : 0 < n / p := nat_pos_of_mul_eq hn hmul
      have hqlt : n / p < n :=
        nat_half_lt hqpos (Nat.le_trans (Nat.mul_le_mul_right (n / p) hp) (by rw [hmul]; exact Nat.le_refl n))
      have hqle : n / p ≤ fuel := nat_lt_succ_le hqlt hf
      have ihq := ih (n / p) hqpos hqle
      refine ⟨?_, ?_⟩
      · rcases ihq.1 with ⟨k, hk⟩
        have hstep : p ^ (1 + vpAux fuel p (n / p)) * k = n := by
          have heq : 1 + vpAux fuel p (n / p) = vpAux fuel p (n / p) + 1 := by omega
          calc p ^ (1 + vpAux fuel p (n / p)) * k
            _ = (p ^ vpAux fuel p (n / p) * p) * k := by rw [heq, Nat.pow_succ]
            _ = (p * p ^ vpAux fuel p (n / p)) * k := by rw [Nat.mul_comm (p ^ vpAux fuel p (n / p)) p]
            _ = p * (p ^ vpAux fuel p (n / p) * k) := Nat.mul_assoc p _ k
            _ = p * (n / p)                        := by rw [← hk]
            _ = n                                  := hmul
        exact ⟨k, hstep.symm⟩
      · rintro ⟨k, hk⟩
        apply ihq.2
        refine ⟨k, ?_⟩
        have hexp : 1 + vpAux fuel p (n / p) + 1 = (vpAux fuel p (n / p) + 1) + 1 := by omega
        have hk' : p * (n / p) = p * (p ^ (vpAux fuel p (n / p) + 1) * k) := by
          calc p * (n / p) = n := hmul
            _ = p ^ (1 + vpAux fuel p (n / p) + 1) * k := hk
            _ = (p ^ (vpAux fuel p (n / p) + 1) * p) * k := by rw [hexp, Nat.pow_succ]
            _ = p * (p ^ (vpAux fuel p (n / p) + 1) * k) := by rw [Nat.mul_comm (p ^ _) p, Nat.mul_assoc]
        exact nat_mul_cancel_left hppos hk'
    · rw [if_neg hmod]
      refine ⟨⟨n, (Nat.one_mul n).symm⟩, ?_⟩
      intro hd
      have hppos : 0 < p := by omega
      have h1 : p ^ (0 + 1) = p := by simp
      rw [h1] at hd
      exact hmod ((dvd_mod_zero hppos).mp hd)

theorem vp_spec {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ vp p n ∣ n ∧ ¬ (p ^ (vp p n + 1) ∣ n) :=
  vpAux_spec n p n hp hn (Nat.le_refl n)

theorem vp_eq_zero_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hnd : ¬ (p ∣ n)) :
    vp p n = 0 := by
  have hs := vp_spec hp hn
  cases he : vp p n with
  | zero => rfl
  | succ k =>
    exfalso
    apply hnd
    have hle : 1 ≤ k + 1 := by omega
    have hpow := nat_pow_dvd_of_le p 1 (k + 1) hle
    have hp1 : p ^ 1 = p := by simp
    rw [hp1] at hpow
    rcases hpow with ⟨c₁, hc₁⟩
    have hd := hs.1
    rw [he] at hd
    rcases hd with ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, by rw [hc₂, hc₁, Nat.mul_assoc]⟩

theorem vp_prime_self {p : Nat} (hp : IsPrime p) : vp p p = 1 := by
  have hp2 := hp.1
  have hs := vp_spec (n := p) hp2 (by omega)
  have h1 : p ^ 1 ∣ p := by simp
  have h2 : ¬ (p ^ 2 ∣ p) := by
    intro hd
    have hle := dvd_le_pos (by omega : 0 < p) hd
    have hsq : p * p = p ^ 2 := by simp [Nat.pow_succ]
    have hge : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    rw [Nat.two_mul] at hge
    rw [← hsq] at hle
    omega
  by_cases h0 : vp p p = 0
  · exfalso; have := hs.2; rw [h0] at this; exact this h1
  · by_cases hge : 2 ≤ vp p p
    · exfalso
      have hd := nat_pow_dvd_of_le p 2 (vp p p) hge
      rcases hd with ⟨c₁, hc₁⟩
      rcases hs.1 with ⟨c₂, hc₂⟩
      have hpeq : p = p ^ 2 * (c₁ * c₂) :=
        (hc₂.trans (congrArg (· * c₂) hc₁)).trans (Nat.mul_assoc (p ^ 2) c₁ c₂)
      exact h2 ⟨c₁ * c₂, hpeq⟩
    · omega

/-- **Additivity of `p`-adic valuation**: `v_p(m * n) = v_p(m) + v_p(n)`. -/
theorem vp_mul {p m n : Nat} (hp : IsPrime p) (hm : 0 < m) (hn : 0 < n) :
    vp p (m * n) = vp p m + vp p n := by
  have hp2 := hp.1
  have hppos : 0 < p := by omega
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have sm := vp_spec hp2 hm
  have sn := vp_spec hp2 hn
  have smn := vp_spec hp2 hmn
  rcases sm.1 with ⟨m', hm'⟩
  rcases sn.1 with ⟨n', hn'⟩
  have hnm' : ¬ (p ∣ m') := by
    rintro ⟨k, hk⟩
    apply sm.2
    refine ⟨k, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, ← hk, ← hm']
  have hnn' : ¬ (p ∣ n') := by
    rintro ⟨k, hk⟩
    apply sn.2
    refine ⟨k, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, ← hk, ← hn']
  have hmn_eq : m * n = (p ^ vp p m * m') * (p ^ vp p n * n') :=
    (congrArg (· * n) hm').trans (congrArg ((p ^ vp p m * m') * ·) hn')
  have hprod : m * n = p ^ (vp p m + vp p n) * (m' * n') := by
    calc m * n = (p ^ vp p m * m') * (p ^ vp p n * n') := hmn_eq
      _ = p ^ vp p m * (m' * (p ^ vp p n * n')) := Nat.mul_assoc _ _ _
      _ = p ^ vp p m * ((m' * p ^ vp p n) * n') := by rw [← Nat.mul_assoc m']
      _ = p ^ vp p m * ((p ^ vp p n * m') * n') := by rw [Nat.mul_comm m' (p ^ vp p n)]
      _ = p ^ vp p m * (p ^ vp p n * (m' * n')) := by rw [Nat.mul_assoc (p ^ vp p n)]
      _ = (p ^ vp p m * p ^ vp p n) * (m' * n') := (Nat.mul_assoc _ _ _).symm
      _ = p ^ (vp p m + vp p n) * (m' * n') := by rw [Nat.pow_add]
  have hd_sum : p ^ (vp p m + vp p n) ∣ m * n := ⟨m' * n', hprod⟩
  have hge : vp p m + vp p n ≤ vp p (m * n) := by
    by_cases hlt : vp p (m * n) < vp p m + vp p n
    · exfalso
      have hd := nat_pow_dvd_of_le p (vp p (m * n) + 1) (vp p m + vp p n) hlt
      rcases hd with ⟨c₁, hc₁⟩
      rcases hd_sum with ⟨c₂, hc₂⟩
      have hbad : m * n = p ^ (vp p (m * n) + 1) * (c₁ * c₂) := by
        calc m * n = p ^ (vp p m + vp p n) * c₂ := hc₂
          _ = (p ^ (vp p (m * n) + 1) * c₁) * c₂ := by rw [hc₁]
          _ = p ^ (vp p (m * n) + 1) * (c₁ * c₂) := Nat.mul_assoc _ _ _
      exact smn.2 ⟨c₁ * c₂, hbad⟩
    · omega
  have hle : vp p (m * n) ≤ vp p m + vp p n := by
    by_cases hgt : vp p m + vp p n < vp p (m * n)
    · exfalso
      have hd := nat_pow_dvd_of_le p (vp p m + vp p n + 1) (vp p (m * n)) hgt
      rcases hd with ⟨c₁, hc₁⟩
      rcases smn.1 with ⟨c₂, hc₂⟩
      have hdiv : p ^ (vp p m + vp p n + 1) ∣ m * n := by
        refine ⟨c₁ * c₂, ?_⟩
        calc m * n = p ^ vp p (m * n) * c₂ := hc₂
          _ = (p ^ (vp p m + vp p n + 1) * c₁) * c₂ := by rw [hc₁]
          _ = p ^ (vp p m + vp p n + 1) * (c₁ * c₂) := Nat.mul_assoc _ _ _
      rcases hdiv with ⟨k, hk⟩
      rw [hprod, Nat.pow_succ, Nat.mul_assoc] at hk
      have hpowpos := nat_pow_pos p (vp p m + vp p n) hppos
      have hmn' : m' * n' = p * k := nat_mul_cancel_left hpowpos hk
      have hdvd_mn : p ∣ m' * n' := ⟨k, hmn'⟩
      cases prime_dvd_mul hp hdvd_mn with
      | inl h => exact hnm' h
      | inr h => exact hnn' h
    · omega
  omega

/-- Decidable primality & minimal prime divisor. -/
def hasDivisorFrom (n : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | d, fuel + 1 =>
    if n ≤ d then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

def isPrimeB (p : Nat) : Bool := decide (2 ≤ p) && !(hasDivisorFrom p 2 p)

private theorem hasDivisorFrom_iff (n d fuel : Nat) (hd : 1 ≤ d) :
    hasDivisorFrom n d fuel = true ↔ ∃ k, d ≤ k ∧ k < d + fuel ∧ k < n ∧ n % k = 0 := by
  induction fuel generalizing d with
  | zero =>
    simp [hasDivisorFrom]
    intro k h1 h2; omega
  | succ fuel ih =>
    dsimp [hasDivisorFrom]
    by_cases hle : n ≤ d
    · rw [if_pos hle]
      constructor
      · intro h; cases h
      · rintro ⟨k, hk1, _, hk3, _⟩; omega
    · rw [if_neg hle]
      by_cases hm : n % d == 0
      · rw [if_pos hm]
        have hm0 : n % d = 0 := beq_iff_eq.mp hm
        exact ⟨fun _ => ⟨d, Nat.le_refl d, by omega, by omega, hm0⟩, fun _ => rfl⟩
      · rw [if_neg hm]
        rw [ih (d + 1) (by omega)]
        have hm0 : n % d ≠ 0 := by intro he; rw [he] at hm; exact absurd rfl hm
        constructor
        · rintro ⟨k, hk1, hk2, hk3, hkm⟩
          exact ⟨k, by omega, by omega, hk3, hkm⟩
        · rintro ⟨k, hk1, hk2, hk3, hkm⟩
          by_cases hkd : k = d
          · rw [hkd] at hkm; exact absurd hkm hm0
          · exact ⟨k, by omega, by omega, hk3, hkm⟩

theorem isPrimeB_iff (p : Nat) : isPrimeB p = true ↔ IsPrime p := by
  dsimp [isPrimeB]
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hp2b, hno⟩
    have hp2 : 2 ≤ p := of_decide_eq_true hp2b
    refine ⟨hp2, fun d hd => ?_⟩
    have hdle : d ≤ p := dvd_le_pos (by omega) hd
    by_cases hd0 : d = 0
    · rw [hd0] at hd; rcases hd with ⟨k, hk⟩; simp at hk; omega
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdp : d = p
        · exact Or.inr hdp
        · exfalso
          have hmod : p % d = 0 := (dvd_mod_zero (by omega)).mp hd
          have htr : hasDivisorFrom p 2 p = true :=
            (hasDivisorFrom_iff p 2 p (by omega)).mpr ⟨d, by omega, by omega, by omega, hmod⟩
          rw [htr] at hno; exact Bool.noConfusion hno
  · rintro ⟨hp2, hpdiv⟩
    refine ⟨decide_eq_true hp2, ?_⟩
    cases hb : hasDivisorFrom p 2 p with
    | false => rfl
    | true =>
      exfalso
      rcases (hasDivisorFrom_iff p 2 p (by omega)).mp hb with ⟨k, hk1, _, hk3, hkmod⟩
      have hdvd : k ∣ p := (dvd_mod_zero (by omega)).mpr hkmod
      cases hpdiv k hdvd with | inl h1 => omega | inr hp' => omega

def minDivFrom (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | d, fuel + 1 =>
    if n ≤ d then n
    else if n % d == 0 then d
    else minDivFrom n (d + 1) fuel

def minDiv (n : Nat) : Nat := minDivFrom n 2 n

private theorem minDivFrom_spec (n d fuel : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hcov : n ≤ d + fuel) (hmin : ∀ k, 2 ≤ k → k < d → n % k ≠ 0) :
    2 ≤ minDivFrom n d fuel ∧ minDivFrom n d fuel ≤ n ∧ minDivFrom n d fuel ∣ n ∧
    ∀ k, 2 ≤ k → k < minDivFrom n d fuel → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero =>
    dsimp [minDivFrom]
    refine ⟨hn, Nat.le_refl n, ⟨1, (Nat.mul_one n).symm⟩, fun k hk1 hk2 => hmin k hk1 (by omega)⟩
  | succ fuel ih =>
    dsimp [minDivFrom]
    by_cases hle : n ≤ d
    · rw [if_pos hle]
      refine ⟨hn, Nat.le_refl n, ⟨1, (Nat.mul_one n).symm⟩, fun k hk1 hk2 => hmin k hk1 (by omega)⟩
    · rw [if_neg hle]
      by_cases hm : n % d == 0
      · rw [if_pos hm]
        have hm0 : n % d = 0 := beq_iff_eq.mp hm
        exact ⟨hd, by omega, (dvd_mod_zero (by omega)).mpr hm0, hmin⟩
      · rw [if_neg hm]
        have hm0 : n % d ≠ 0 := by intro he; rw [he] at hm; exact absurd rfl hm
        refine ih (d + 1) (by omega) (by omega) (fun k hk1 hk2 => ?_)
        by_cases hkd : k = d
        · rw [hkd]; exact hm0
        · exact hmin k hk1 (by omega)

theorem minDiv_prime {n : Nat} (hn : 2 ≤ n) :
    IsPrime (minDiv n) ∧ minDiv n ≤ n ∧ minDiv n ∣ n := by
  have hs := minDivFrom_spec n 2 n hn (by omega) (by omega) (fun k hk1 hk2 => by omega)
  change 2 ≤ minDiv n ∧ minDiv n ≤ n ∧ minDiv n ∣ n ∧ ∀ k, 2 ≤ k → k < minDiv n → n % k ≠ 0 at hs
  refine ⟨⟨hs.1, fun d hd => ?_⟩, hs.2.1, hs.2.2.1⟩
  have hdle : d ≤ minDiv n := dvd_le_pos (by have := hs.1; omega) hd
  by_cases hd0 : d = 0
  · rw [hd0] at hd; rcases hd with ⟨k, hk⟩; simp at hk; have := hs.1; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdm : d = minDiv n
      · exact Or.inr hdm
      · exfalso
        have hdn : d ∣ n := by
          rcases hd with ⟨k₁, hk₁⟩
          rcases hs.2.2.1 with ⟨k₂, hk₂⟩
          exact ⟨k₁ * k₂, by rw [hk₂, hk₁, Nat.mul_assoc]⟩
        exact hs.2.2.2 d (by omega) (by omega) ((dvd_mod_zero (by omega)).mp hdn)

/-- Product of prime powers `∏_{p ≤ k, p prime} p^{v_p(n)}` over `Spec(ℤ)`. -/
def prodPrimesUpTo : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n =>
    prodPrimesUpTo k n * (if isPrimeB (k + 1) then (k + 1) ^ vp (k + 1) n else 1)

private theorem prodPrimesUpTo_lt_prime (p m r : Nat) (hp : IsPrime p) (hm : 0 < m) (hr : r < p) :
    prodPrimesUpTo r (p * m) = prodPrimesUpTo r m := by
  have hppos : 0 < p := by have := hp.1; omega
  induction r with
  | zero => rfl
  | succ r ihr =>
    dsimp [prodPrimesUpTo]
    rw [ihr (by omega)]
    congr 1
    by_cases hrb : isPrimeB (r + 1) = true
    · rw [if_pos hrb, if_pos hrb]
      have hrp : IsPrime (r + 1) := (isPrimeB_iff (r + 1)).mp hrb
      have hrne : r + 1 ≠ p := by omega
      have hv0 : vp (r + 1) p = 0 := by
        apply vp_eq_zero_of_not_dvd hrp.1 hppos
        intro hd
        cases hp.2 (r + 1) hd with
        | inl h1 => have := hrp.1; omega
        | inr hp' => exact hrne hp'
      rw [vp_mul hrp hppos hm, hv0, Nat.zero_add]
    · rw [if_neg hrb, if_neg hrb]

private theorem prodPrimesUpTo_mul_prime (k p m : Nat) (hp : IsPrime p) (hpk : p ≤ k) (hm : 0 < m) :
    prodPrimesUpTo k (p * m) = p * prodPrimesUpTo k m := by
  have hppos : 0 < p := by have := hp.1; omega
  induction k with
  | zero => have := hp.1; omega
  | succ k ih =>
    dsimp [prodPrimesUpTo]
    by_cases hkp : k + 1 = p
    · have hpb : isPrimeB (k + 1) = true := (isPrimeB_iff (k + 1)).mpr (by rw [hkp]; exact hp)
      have hpb_p : isPrimeB p = true := (isPrimeB_iff p).mpr hp
      rw [if_pos hpb, hkp, if_pos hpb_p]
      have hvp : vp p (p * m) = 1 + vp p m := by
        rw [vp_mul hp hppos hm, vp_prime_self hp]
      have hpow : p ^ vp p (p * m) = p * p ^ vp p m := by
        have heq : 1 + vp p m = vp p m + 1 := by omega
        rw [hvp, heq, Nat.pow_succ, Nat.mul_comm (p ^ _) p]
      have hrest := prodPrimesUpTo_lt_prime p m k hp hm (by omega)
      rw [hrest, hpow]
      calc (prodPrimesUpTo k m) * (p * p ^ vp p m)
        _ = (prodPrimesUpTo k m * p) * p ^ vp p m := (Nat.mul_assoc _ _ _).symm
        _ = (p * prodPrimesUpTo k m) * p ^ vp p m := by rw [Nat.mul_comm (prodPrimesUpTo k m) p]
        _ = p * (prodPrimesUpTo k m * p ^ vp p m) := Nat.mul_assoc _ _ _
    · have hkple : p ≤ k := by omega
      rw [ih hkple]
      by_cases hkb : isPrimeB (k + 1) = true
      · rw [if_pos hkb, if_pos hkb]
        have hkp' : IsPrime (k + 1) := (isPrimeB_iff (k + 1)).mp hkb
        have hv0 : vp (k + 1) p = 0 := by
          apply vp_eq_zero_of_not_dvd hkp'.1 hppos
          intro hd
          cases hp.2 (k + 1) hd with
          | inl h1 => have := hkp'.1; omega
          | inr hp' => exact hkp hp'
        rw [vp_mul hkp' hppos hm, hv0, Nat.zero_add, Nat.mul_assoc]
      · rw [if_neg hkb, if_neg hkb, Nat.mul_one, Nat.mul_one]

private theorem prodPrimesUpTo_trim (k m : Nat) (hm : 0 < m) (hmk : m ≤ k) :
    prodPrimesUpTo k m = prodPrimesUpTo m m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hmeq : m = k + 1
    · rw [hmeq]
    · have hle : m ≤ k := by omega
      dsimp [prodPrimesUpTo]
      rw [ih hle]
      by_cases hkb : isPrimeB (k + 1) = true
      · rw [if_pos hkb]
        have hkp := (isPrimeB_iff (k + 1)).mp hkb
        have hnd : ¬ (k + 1 ∣ m) := fun hd => by have := dvd_le_pos hm hd; omega
        rw [vp_eq_zero_of_not_dvd hkp.1 hm hnd, Nat.pow_zero, Nat.mul_one]
      · rw [if_neg hkb, Nat.mul_one]

/-- **Fundamental Theorem / Finite Place Product** on `Spec(ℤ)`:
    every positive integer equals the product of its prime-power fibers. -/
theorem prodPrimesUpTo_eq (n : Nat) (hn : 0 < n) : prodPrimesUpTo n n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · rw [hn1]; rfl
    · have hn2 : 2 ≤ n := by omega
      have hmd := minDiv_prime hn2
      let p := minDiv n
      have hp : IsPrime p := hmd.1
      have hple : p ≤ n := hmd.2.1
      have hdvd : p ∣ n := hmd.2.2
      have hppos : 0 < p := by have := hp.1; omega
      have hmod : n % p = 0 := (dvd_mod_zero hppos).mp hdvd
      have hmul : p * (n / p) = n := by
        have h := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at h; exact h
      have hmpos : 0 < n / p := nat_pos_of_mul_eq hn hmul
      have h2q : 2 * (n / p) ≤ n := by
        calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp.1
          _ = n := hmul
      have hmlt : n / p < n := nat_half_lt hmpos h2q
      have hq_le_n : n / p ≤ n := Nat.le_of_lt hmlt
      calc prodPrimesUpTo n n
        _ = prodPrimesUpTo n (p * (n / p))     := congrArg (prodPrimesUpTo n) hmul.symm
        _ = p * prodPrimesUpTo n (n / p)       := prodPrimesUpTo_mul_prime n p (n / p) hp hple hmpos
        _ = p * prodPrimesUpTo (n / p) (n / p) := congrArg (p * ·) (prodPrimesUpTo_trim n (n / p) hmpos hq_le_n)
        _ = p * (n / p)                        := congrArg (p * ·) (ih (n / p) hmlt hmpos)
        _ = n                                  := hmul

/-- **Arakelov Product Formula on `\overline{Spec(ℤ)} ⟶ Spec(𝔽₁)`**:
    For every nonzero integer `a : ℤ`, its Archimedean absolute value `|a|_∞ = a.natAbs`
    balances the product of all `p`-adic prime norms over `Spec(ℤ)`.
    For any nonzero rational `a / b ∈ ℚ^×`, the total Arakelov degree over `\overline{Spec(ℤ)}` is `0`. -/
theorem arakelov_product_formula_int (a : Int) (ha : a ≠ 0) :
    prodPrimesUpTo a.natAbs a.natAbs = a.natAbs :=
  prodPrimesUpTo_eq a.natAbs (by omega)

theorem arakelov_product_formula_rat (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    let M := Nat.max a.natAbs b.natAbs
    prodPrimesUpTo M a.natAbs * b.natAbs = prodPrimesUpTo M b.natAbs * a.natAbs := by
  dsimp only
  have ha_pos : 0 < a.natAbs := by omega
  have hb_pos : 0 < b.natAbs := by omega
  rw [prodPrimesUpTo_trim (Nat.max a.natAbs b.natAbs) a.natAbs ha_pos (Nat.le_max_left _ _),
      prodPrimesUpTo_trim (Nat.max a.natAbs b.natAbs) b.natAbs hb_pos (Nat.le_max_right _ _),
      prodPrimesUpTo_eq a.natAbs ha_pos,
      prodPrimesUpTo_eq b.natAbs hb_pos]
  exact Nat.mul_comm a.natAbs b.natAbs

/-- **Adelic Plasma Tensor Decomposition of an Integer over `\overline{Spec(ℤ)} / 𝔽₁`**:
    Assembles the Archimedean sign plasma `𝕊`, Archimedean norm `|n|_∞`,
    multiplicative monoid tensor lift `n ⊗ 1` in `ℤ ⊗_{𝔽₁} ℤ`, local Krasner stalk `κ_p`,
    and exact Arakelov balance over `\overline{Spec(ℤ)}`. -/
structure AdelicPlasmaNumber where
  value      : Int
  nonzero    : value ≠ 0
  archSign   : SignHyper
  archNorm   : Nat
  monTensor  : ZMonTensorF1
  ringTensor : ZRingTensorF1
  signExact  : archSign = SignHyper.signOfInt value
  normExact  : archNorm = value.natAbs
  arakelov   : prodPrimesUpTo archNorm archNorm = archNorm
  ringLift   : ZRingTensorF1.diagRingHom ringTensor = value

def composeAdelicPlasma (n : Int) (hn : n ≠ 0) : AdelicPlasmaNumber where
  value      := n
  nonzero    := hn
  archSign   := SignHyper.signOfInt n
  archNorm   := n.natAbs
  monTensor  := ZMonTensorF1.inl.toFun n
  ringTensor := ZRingTensorF1.pure n 1
  signExact  := rfl
  normExact  := rfl
  arakelov   := arakelov_product_formula_int n hn
  ringLift   := ZRingTensorF1.diagRingHom_surjective n

/-- Multiplicative composition of adelic plasma-tensor numbers over `\overline{Spec(ℤ)} / Spec(𝔽₁)`:
    Archimedean signs multiply in `PlasmaAlgebra SignHyper`, valuations add (`v_p(mn) = v_p(m) + v_p(n)`),
    bilinear dual multiplies in `ℤ ⊗_{𝔽₁} ℤ`, and local Krasner fibers multiply in `PlasmaAlgebra Krasner`. -/
theorem adelic_plasma_multiplicative (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (x : SpecZPoint) :
    let Pa := composeAdelicPlasma a ha
    let Pb := composeAdelicPlasma b hb
    let Pab := composeAdelicPlasma (a * b) (int_mul_nz ha hb)
    Pab.archSign = SignHyper.mul Pa.archSign Pb.archSign ∧
    Pab.archNorm = Pa.archNorm * Pb.archNorm ∧
    Pab.monTensor = ZMonTensorF1.mul Pa.monTensor Pb.monTensor ∧
    Pab.ringTensor = ZRingTensorF1.mul Pa.ringTensor Pb.ringTensor ∧
    krasnerReduction x (a * b) = krasnerMul (krasnerReduction x a) (krasnerReduction x b) ∧
    (∀ p : Nat, IsPrime p → vp p (a * b).natAbs = vp p a.natAbs + vp p b.natAbs) := by
  refine ⟨(SignHyper.signOfInt_hom a b).1, Int.natAbs_mul a b, ?_, ?_,
          (krasnerReduction_hom x a b).2.2.1, ?_⟩
  · dsimp only [composeAdelicPlasma]
    exact ZMonTensorF1.inl.map_mul a b
  · dsimp only [composeAdelicPlasma]
    rw [ZRingTensorF1.pure_mul, Int.one_mul]
  · intro p hp
    rw [Int.natAbs_mul]
    exact vp_mul hp (by omega) (by omega)

#print axioms int_mul_nz
#print axioms int_mul_eq_zero_or
#print axioms natCast_mul_eq
#print axioms nat_pos_of_mul_eq
#print axioms Mon0Hom
#print axioms F1_initial
#print axioms nat_half_lt
#print axioms nat_lt_succ_le
#print axioms dvd_mod_zero
#print axioms dvd_le_pos
#print axioms nat_mul_cancel_left
#print axioms euclid_aux
#print axioms prime_dvd_mul
#print axioms prime_int_dvd_mul
#print axioms SpecZPoint
#print axioms zariskiOpen_zero
#print axioms zariskiOpen_one
#print axioms zariskiOpen_mul
#print axioms specF1_terminal
#print axioms krasnerReduction_hom
#print axioms arithSurface_universal
#print axioms diag_sections
#print axioms spec_tensor_surface_duality
#print axioms diag_surfaceWire_symmetric
#print axioms surface_kan_horn_filling
#print axioms nat_pow_pos
#print axioms nat_pow_dvd_of_le
#print axioms vpAux_spec
#print axioms vp_spec
#print axioms vp_eq_zero_of_not_dvd
#print axioms vp_prime_self
#print axioms vp_mul
#print axioms hasDivisorFrom_iff
#print axioms isPrimeB_iff
#print axioms minDivFrom_spec
#print axioms minDiv_prime
#print axioms prodPrimesUpTo_lt_prime
#print axioms prodPrimesUpTo_mul_prime
#print axioms prodPrimesUpTo_trim
#print axioms prodPrimesUpTo_eq
#print axioms arakelov_product_formula_int
#print axioms arakelov_product_formula_rat
#print axioms adelic_plasma_multiplicative

end Imscribing.SpecZOverF1