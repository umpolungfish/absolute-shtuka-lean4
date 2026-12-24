/-!
# Numbers as Composed of Plasma Tensors
Pure Lean 4 (`Init`-only) formalization of:
1. Gaussian integers `ℤ[i]`, checkerboard moat parity, and matrix embedding `Φ : ℤ[i] → M₂(ℤ)`
2. Graded plasma tensors (`GradedMat`) over `ℤ[i]`: vacuum, rank-1 unit cell, direct sum (`⊕` ↔ `+`),
   Kronecker tensor product (`⊗` ↔ `*`), trace additivity/multiplicativity, and Kronecker-prime irreducibility
3. Artin braid group `B₃`, integer winding record, reduced Burau `SL₂(ℤ)` irreducibility,
   and `4×4` / `8×8` Yang–Baxter `R`-matrix chirality & non-Abelianity
4. Exact Weyl–Heisenberg bridge commutator `[X, P] = iℏ` on `ℤ[i][t]`
5. Rank-cycled plasma numbers (`PlasmaCycleState`, `PlasmaNumber`), Frobenius split/fuse `μ ∘ δ = id`
   with bulk-boundary distortion theorem, `SIXTEEN_3` trilattice gating, and all 12 CLINK invariants
-/

namespace NumbersAsPlasmaTensors

/-! ## 1. Integer Algebra & Gaussian Integers `ℤ[i]` -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hsq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg]; omega
    rw [hsq]
    exact Int.mul_nonneg hn hn

private theorem int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 1 ≤ x * x := by
  if hp : 1 ≤ x then
    have hk : x = (x - 1) + 1 := by omega
    have hsq : x * x = (x - 1) * (x - 1) + (x - 1) + (x - 1) + 1 := by
      rw [hk, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have hnn := int_sq_nonneg (x - 1)
    omega
  else
    have hneg : 1 ≤ -x := by omega
    have hk : -x = (-x - 1) + 1 := by omega
    have hsq0 : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg]; omega
    have hsq : (-x) * (-x) = (-x - 1) * (-x - 1) + (-x - 1) + (-x - 1) + 1 := by
      rw [hk, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have hnn := int_sq_nonneg (-x - 1)
    omega

private theorem int_sub_sq (x y : Int) :
    (x - y) * (x - y) = x * x + y * y - x * y - x * y := by
  have hsub : x - y = x + -y := by omega
  rw [hsub, Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_neg]
  have hnn : -(-(y * y)) = y * y := by omega
  have hyx : y * x = x * y := Int.mul_comm y x
  rw [hnn, hyx]
  omega

private theorem int_add_sq (x y : Int) :
    (x + y) * (x + y) = x * x + y * y + x * y + x * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

private theorem int_add_add_expand (x y u v : Int) :
    (x + y) * (u + v) = x * u + x * v + y * u + y * v := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

private theorem int_sub_mul_sub (x y u v : Int) :
    (x - y) * (u - v) = x * u - x * v - y * u + y * v := by
  have h1 : x - y = x + -y := by omega
  have h2 : u - v = u + -v := by omega
  rw [h1, h2, Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_neg]
  omega

private theorem mul4_mid (a b c d : Int) : (a * c) * (b * d) = (a * d) * (b * c) :=
  calc (a * c) * (b * d)
    _ = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
    _ = a * (c * (d * b)) := by rw [Int.mul_comm b d]
    _ = a * ((c * d) * b) := by rw [← Int.mul_assoc c d b]
    _ = a * ((d * c) * b) := by rw [Int.mul_comm c d]
    _ = a * (d * (c * b)) := by rw [Int.mul_assoc d c b]
    _ = a * (d * (b * c)) := by rw [Int.mul_comm c b]
    _ = (a * d) * (b * c) := (Int.mul_assoc a d (b * c)).symm

private theorem mul4_pair (a b c d : Int) : (a * c) * (b * d) = (a * b) * (c * d) :=
  calc (a * c) * (b * d)
    _ = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
    _ = a * ((c * b) * d) := by rw [← Int.mul_assoc c b d]
    _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
    _ = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
    _ = (a * b) * (c * d) := (Int.mul_assoc a b (c * d)).symm

private theorem int_sq_mod2 (a : Int) : (a * a) % 2 = a % 2 := by
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  cases hr with
  | inl h0 =>
    have ha : a = 2 * (a / 2) := by omega
    have hsq : a * a = 2 * ((a / 2) * (2 * (a / 2))) :=
      calc a * a = (2 * (a / 2)) * (2 * (a / 2)) := by rw [ha]
        _ = 2 * ((a / 2) * (2 * (a / 2))) := Int.mul_assoc 2 (a / 2) (2 * (a / 2))
    rw [hsq]; omega
  | inr h1 =>
    have ha : a = 2 * (a / 2) + 1 := by omega
    have hsq : a * a = 2 * ((a / 2) * (2 * (a / 2))) + 2 * (a / 2) + (2 * (a / 2) + 1) :=
      calc a * a = (2 * (a / 2) + 1) * (2 * (a / 2) + 1) := by rw [ha]
        _ = (2 * (a / 2)) * (2 * (a / 2) + 1) + 1 * (2 * (a / 2) + 1) := Int.add_mul _ _ _
        _ = ((2 * (a / 2)) * (2 * (a / 2)) + (2 * (a / 2)) * 1) + (2 * (a / 2) + 1) := by
          rw [Int.mul_add, Int.one_mul]
        _ = 2 * ((a / 2) * (2 * (a / 2))) + 2 * (a / 2) + (2 * (a / 2) + 1) := by
          rw [Int.mul_assoc, Int.mul_one]
    rw [hsq]; omega

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GaussInt) : GaussInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def normSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

/-- Checkerboard `ℤ₂` parity on `ℤ[i]`. -/
def moatParity (z : GaussInt) : Bool := (z.re + z.im) % 2 != 0

theorem add_zero (z : GaussInt) : add z zero = z := by
  cases z; simp [add, zero]

theorem add_comm (z w : GaussInt) : add z w = add w z := by
  cases z; cases w; simp only [add]; exact congrArg₂ mk (by omega) (by omega)

theorem add_assoc (a b c : GaussInt) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add]; exact congrArg₂ mk (by omega) (by omega)

theorem mul_zero (z : GaussInt) : mul z zero = zero := by
  cases z; simp [mul, zero]

theorem zero_mul (z : GaussInt) : mul zero z = zero := by
  cases z; simp [mul, zero]

theorem one_mul (z : GaussInt) : mul one z = z := by
  cases z; simp [mul, one]

theorem mul_one (z : GaussInt) : mul z one = z := by
  cases z; simp [mul, one]

theorem mul_add (a b c : GaussInt) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c
  simp only [mul, add]
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  exact congrArg₂ mk (by omega) (by omega)

theorem add_mul (a b c : GaussInt) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, add]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  exact congrArg₂ mk (by omega) (by omega)

theorem normSq_mul (z w : GaussInt) : normSq (mul z w) = normSq z * normSq w := by
  simp only [normSq, mul]
  rw [int_sub_sq, int_add_sq]
  rw [mul4_pair z.re z.re w.re w.re, mul4_pair z.im z.im w.im w.im,
      mul4_pair z.re z.re w.im w.im, mul4_pair z.im z.im w.re w.re,
      mul4_mid z.re z.im w.re w.im]
  rw [int_add_add_expand (z.re * z.re) (z.im * z.im) (w.re * w.re) (w.im * w.im)]
  omega

theorem normSq_pos_of_ne_zero (z : GaussInt) (hz : z ≠ zero) : 1 ≤ normSq z := by
  cases z with
  | mk a b =>
    simp only [normSq]
    if ha : a = 0 then
      have hb : b ≠ 0 := by
        intro hb0
        apply hz
        simp [ha, hb0, zero]
      have h1 := int_sq_nonneg a
      have h2 := int_sq_pos_of_ne_zero b hb
      omega
    else
      have h1 := int_sq_pos_of_ne_zero a ha
      have h2 := int_sq_nonneg b
      omega

/-- `MOAT_PARITY`: `ℤ₂(x) ∧ ¬(x = -x)` for every nonzero Gaussian integer. -/
theorem gauss_ne_neg (z : GaussInt) (hz : z ≠ zero) : z ≠ neg z := by
  intro h
  apply hz
  cases z with
  | mk a b =>
    have ha : a = -a := congrArg re h
    have hb : b = -b := congrArg im h
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0, zero]

theorem odd_normSq_imp_moatParity (z : GaussInt) (hodd : z.normSq % 2 = 1) :
    z.moatParity = true := by
  simp only [normSq] at hodd
  have h1 := int_sq_mod2 z.re
  have h2 := int_sq_mod2 z.im
  have hp : (z.re + z.im) % 2 = 1 := by omega
  simp only [moatParity, hp, bne_iff_ne, ne_eq]
  decide

/-- **Gaussian Moat Parity Theorem**: any two odd-norm Gaussian integers lie on the same
    checkerboard parity class, so `‖z₁ - z₂‖²` is even and cannot equal `1`. -/
theorem gaussian_moat_no_unit_step (z₁ z₂ : GaussInt)
    (h1 : z₁.normSq % 2 = 1) (h2 : z₂.normSq % 2 = 1) :
    (sub z₁ z₂).normSq % 2 = 0 ∧ (sub z₁ z₂).normSq ≠ 1 := by
  have p1 := odd_normSq_imp_moatParity z₁ h1
  have p2 := odd_normSq_imp_moatParity z₂ h2
  simp only [moatParity, bne_iff_ne, ne_eq] at p1 p2
  have ho1 : (z₁.re + z₁.im) % 2 = 1 := by omega
  have ho2 : (z₂.re + z₂.im) % 2 = 1 := by omega
  have hd1 := int_sq_mod2 (z₁.re - z₂.re)
  have hd2 := int_sq_mod2 (z₁.im - z₂.im)
  simp only [normSq, sub]
  have hev : ((z₁.re - z₂.re) * (z₁.re - z₂.re) + (z₁.im - z₂.im) * (z₁.im - z₂.im)) % 2 = 0 := by
    omega
  exact ⟨hev, by omega⟩

/-- The diagonal bridge step `Δ = 1 + i` (`‖Δ‖² = 2`) bridges same-parity sites without parity flip. -/
theorem diagonal_bridge_preserves_parity (z : GaussInt) :
    let Δ : GaussInt := ⟨1, 1⟩
    Δ.normSq = 2 ∧ (add z Δ).moatParity = z.moatParity := by
  refine ⟨rfl, ?_⟩
  simp only [add, moatParity]
  have hmod : (z.re + 1 + (z.im + 1)) % 2 = (z.re + z.im) % 2 := by omega
  rw [hmod]

end GaussInt


/-! ## 2. Graded Plasma Tensor Algebra: Arithmetic as Tensor Composition -/

/-- A square plasma tensor of rank/dimension `dim` over `ℤ[i]`. -/
structure GradedMat where
  dim   : Nat
  entry : Nat → Nat → GaussInt
  bound : ∀ i j, dim ≤ i ∨ dim ≤ j → entry i j = GaussInt.zero

namespace GradedMat

theorem ext {A B : GradedMat} (hd : A.dim = B.dim)
    (he : ∀ i j, A.entry i j = B.entry i j) : A = B := by
  cases A with
  | mk d1 e1 b1 =>
    cases B with
    | mk d2 e2 b2 =>
      cases hd
      have hfun : e1 = e2 := funext fun i => funext fun j => he i j
      cases hfun
      rfl

/-- `⊢` Unranked plasma vacuum (`dim = 0`). -/
def vacuum : GradedMat where
  dim   := 0
  entry := fun _ _ => GaussInt.zero
  bound := fun _ _ _ => rfl

/-- Elementary unit plasma cell (`dim = 1`, entry `1`). -/
def unitCell : GradedMat where
  dim   := 1
  entry := fun i j => if i = 0 then if j = 0 then GaussInt.one else GaussInt.zero else GaussInt.zero
  bound := by
    intro i j h
    cases h with
    | inl hi => have hnot : ¬ (i = 0) := by omega; simp [hnot]
    | inr hj =>
      have hnot : ¬ (j = 0) := by omega
      by_cases hi0 : i = 0
      · simp [hi0, hnot]
      · simp [hi0]

/-- Plasma direct sum `A ⊕ B` (realizes numerical addition). -/
def directSum (A B : GradedMat) : GradedMat where
  dim := A.dim + B.dim
  entry i j :=
    if hi : i < A.dim then
      if hj : j < A.dim then A.entry i j else GaussInt.zero
    else
      if hi2 : i < A.dim + B.dim then
        if hj1 : j < A.dim then GaussInt.zero
        else if hj2 : j < A.dim + B.dim then B.entry (i - A.dim) (j - A.dim)
        else GaussInt.zero
      else GaussInt.zero
  bound := by
    intro i j h
    cases h with
    | inl hi =>
      have h1 : ¬ (i < A.dim) := by omega
      have h2 : ¬ (i < A.dim + B.dim) := by omega
      rw [dif_neg h1, dif_neg h2]
    | inr hj =>
      have h1 : ¬ (j < A.dim) := by omega
      have h2 : ¬ (j < A.dim + B.dim) := by omega
      by_cases hi : i < A.dim
      · rw [dif_pos hi, dif_neg h1]
      · by_cases hi2 : i < A.dim + B.dim
        · rw [dif_neg hi, dif_pos hi2, dif_neg h1, dif_neg h2]
        · rw [dif_neg hi, dif_neg hi2]

/-- Plasma Kronecker tensor product `A ⊗ B` (realizes numerical multiplication). -/
def kron (A B : GradedMat) : GradedMat where
  dim := A.dim * B.dim
  entry i j :=
    if hi : i < A.dim * B.dim then
      if hj : j < A.dim * B.dim then
        if hb : 0 < B.dim then
          GaussInt.mul (A.entry (i / B.dim) (j / B.dim)) (B.entry (i % B.dim) (j % B.dim))
        else GaussInt.zero
      else GaussInt.zero
    else GaussInt.zero
  bound := by
    intro i j h
    cases h with
    | inl hi =>
      have h1 : ¬ (i < A.dim * B.dim) := by omega
      rw [dif_neg h1]
    | inr hj =>
      have h1 : ¬ (j < A.dim * B.dim) := by omega
      by_cases hi : i < A.dim * B.dim
      · rw [dif_pos hi, dif_neg h1]
      · rw [dif_neg hi]

/-- Recursive composition of natural numbers as rank-ordered direct sums of unit plasma cells. -/
def ofNat : Nat → GradedMat
  | 0 => vacuum
  | n + 1 => directSum (ofNat n) unitCell

def sumRange : Nat → (Nat → GaussInt) → GaussInt
  | 0, _ => GaussInt.zero
  | n + 1, f => GaussInt.add (sumRange n f) (f n)

private theorem sumRange_zero (f : Nat → GaussInt) : sumRange 0 f = GaussInt.zero := rfl
private theorem sumRange_succ (n : Nat) (f : Nat → GaussInt) :
    sumRange (n + 1) f = GaussInt.add (sumRange n f) (f n) := rfl

private theorem sumRange_congr (n : Nat) {f g : Nat → GaussInt}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),
        h n (Nat.lt_succ_self n)]

private theorem sumRange_add (m k : Nat) (f : Nat → GaussInt) :
    sumRange (m + k) f = GaussInt.add (sumRange m f) (sumRange k (fun j => f (m + j))) := by
  induction k with
  | zero => rw [Nat.add_zero, sumRange_zero, GaussInt.add_zero]
  | succ k ih =>
    have hassoc : m + (k + 1) = (m + k) + 1 := by omega
    rw [hassoc, sumRange_succ, ih, sumRange_succ, GaussInt.add_assoc]

private theorem sumRange_mul_left (c : GaussInt) (k : Nat) (f : Nat → GaussInt) :
    sumRange k (fun j => GaussInt.mul c (f j)) = GaussInt.mul c (sumRange k f) := by
  induction k with
  | zero => rw [sumRange_zero, sumRange_zero, GaussInt.mul_zero]
  | succ k ih => rw [sumRange_succ, sumRange_succ, ih, GaussInt.mul_add]

def trace (A : GradedMat) : GaussInt := sumRange A.dim (fun i => A.entry i i)

/-- **Trace Additivity**: `tr(A ⊕ B) = tr(A) + tr(B)`. -/
theorem trace_directSum (A B : GradedMat) :
    trace (directSum A B) = GaussInt.add (trace A) (trace B) := by
  simp only [trace, directSum]
  have hgen : ∀ k, k ≤ B.dim →
      sumRange (A.dim + k) (fun i =>
        if hi : i < A.dim then
          if hj : i < A.dim then A.entry i i else GaussInt.zero
        else
          if hi2 : i < A.dim + B.dim then
            if hj1 : i < A.dim then GaussInt.zero
            else if hj2 : i < A.dim + B.dim then B.entry (i - A.dim) (i - A.dim)
            else GaussInt.zero
          else GaussInt.zero) =
      GaussInt.add (sumRange A.dim (fun i => A.entry i i)) (sumRange k (fun i => B.entry i i)) := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.add_zero, sumRange_zero, GaussInt.add_zero]
      apply sumRange_congr
      intro i hi
      rw [dif_pos hi, dif_pos hi]
    | succ k ih =>
      have hk' : k ≤ B.dim := Nat.le_of_succ_le hk
      have hassoc : A.dim + (k + 1) = (A.dim + k) + 1 := by omega
      rw [hassoc, sumRange_succ, ih hk', sumRange_succ, GaussInt.add_assoc]
      have hnot : ¬ (A.dim + k < A.dim) := by omega
      have hlt  : A.dim + k < A.dim + B.dim := by omega
      have hsub : A.dim + k - A.dim = k := by omega
      rw [dif_neg hnot, dif_pos hlt, dif_neg hnot, dif_pos hlt, hsub]
  exact hgen B.dim (Nat.le_refl B.dim)

private theorem div_mod_mul_add (q d j : Nat) (hj : j < d) :
    (q * d + j) / d = q ∧ (q * d + j) % d = j := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  let q' := (q * d + j) / d
  let r' := (q * d + j) % d
  have hdm : d * q' + r' = q * d + j := Nat.div_add_mod (q * d + j) d
  have hr : r' < d := Nat.mod_lt (q * d + j) hd
  have hq1 : ¬ (q' < q) := by
    intro hlt
    have h2 : d * (q' + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    have h3 : d * q' + d = d * (q' + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have h4 : d * q = q * d := Nat.mul_comm d q
    omega
  have hq2 : ¬ (q < q') := by
    intro hlt
    have h2 : d * (q + 1) ≤ d * q' := Nat.mul_le_mul_left d hlt
    have h3 : d * q + d = d * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have h4 : d * q = q * d := Nat.mul_comm d q
    omega
  have hqeq : q' = q := by omega
  have hreq : r' = j := by
    have h4 : d * q = q * d := Nat.mul_comm d q
    rw [hqeq] at hdm
    omega
  exact ⟨hqeq, hreq⟩

private theorem div_lt_of_lt_mul {i m n : Nat} (hi : i < m * n) : i / n < m := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at hi
    | succ k => exact Nat.zero_lt_succ k
  have hdm : n * (i / n) + i % n = i := Nat.div_add_mod i n
  by_cases hm : m ≤ i / n
  · have hmul : n * m ≤ n * (i / n) := Nat.mul_le_mul_left n hm
    have hc : n * m = m * n := Nat.mul_comm n m
    omega
  · omega

/-- **Trace Multiplicativity**: `tr(A ⊗ B) = tr(A) * tr(B)`. -/
theorem trace_kron (A B : GradedMat) :
    trace (kron A B) = GaussInt.mul (trace A) (trace B) := by
  simp only [trace, kron]
  cases hb0 : B.dim with
  | zero =>
    simp only [hb0, Nat.mul_zero, sumRange_zero, GaussInt.mul_zero]
  | succ b =>
    have hbpos : 0 < B.dim := by rw [hb0]; exact Nat.zero_lt_succ b
    have hgen : ∀ k, k ≤ A.dim →
        sumRange (k * B.dim) (fun i =>
          if hi : i < A.dim * B.dim then
            if hj : i < A.dim * B.dim then
              if hb : 0 < B.dim then
                GaussInt.mul (A.entry (i / B.dim) (i / B.dim)) (B.entry (i % B.dim) (i % B.dim))
              else GaussInt.zero
            else GaussInt.zero
          else GaussInt.zero) =
        GaussInt.mul (sumRange k (fun i => A.entry i i)) (sumRange B.dim (fun j => B.entry j j)) := by
      intro k hk
      induction k with
      | zero => simp [Nat.zero_mul, sumRange_zero, GaussInt.zero_mul]
      | succ k ih =>
        have hk' : k ≤ A.dim := Nat.le_of_succ_le hk
        have hstep : (k + 1) * B.dim = k * B.dim + B.dim := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hstep, sumRange_add (k * B.dim) B.dim, ih hk', sumRange_succ, GaussInt.add_mul]
        congr 1
        have htail :
            sumRange B.dim (fun j =>
              if hi : k * B.dim + j < A.dim * B.dim then
                if hj : k * B.dim + j < A.dim * B.dim then
                  if hb : 0 < B.dim then
                    GaussInt.mul (A.entry ((k * B.dim + j) / B.dim) ((k * B.dim + j) / B.dim))
                                 (B.entry ((k * B.dim + j) % B.dim) ((k * B.dim + j) % B.dim))
                  else GaussInt.zero
                else GaussInt.zero
              else GaussInt.zero) =
            sumRange B.dim (fun j => GaussInt.mul (A.entry k k) (B.entry j j)) := by
          apply sumRange_congr
          intro j hj
          have hmul : (k + 1) * B.dim ≤ A.dim * B.dim := Nat.mul_le_mul_right B.dim hk
          have hlt : k * B.dim + j < A.dim * B.dim := by
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          have hdm := div_mod_mul_add k B.dim j hj
          rw [dif_pos hlt, dif_pos hlt, dif_pos hbpos, hdm.1, hdm.2]
        rw [htail, sumRange_mul_left]
    exact hgen A.dim (Nat.le_refl A.dim)

theorem ofNat_dim (n : Nat) : (ofNat n).dim = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, directSum, ih]

theorem ofNat_entry (n i j : Nat) :
    (ofNat n).entry i j =
      if i < n then if j < n then if i = j then GaussInt.one else GaussInt.zero
        else GaussInt.zero else GaussInt.zero := by
  induction n generalizing i j with
  | zero => simp [ofNat, vacuum]
  | succ n ih =>
    simp only [ofNat, directSum, ofNat_dim, ih]
    by_cases hi : i < n
    · by_cases hj : j < n
      · have hi1 : i < n + 1 := by omega
        have hj1 : j < n + 1 := by omega
        rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj, dif_pos hi1, dif_pos hj1]
      · have hi1 : i < n + 1 := by omega
        rw [dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj, dif_pos hi1]
        by_cases hj1 : j < n + 1
        · rw [dif_pos hj1]
          have hne : ¬ (i = j) := by omega
          rw [if_neg hne]
        · rw [dif_neg hj1]
    · by_cases hi1 : i < n + 1
      · have hieq : i = n := by omega
        by_cases hj : j < n
        · have hj1 : j < n + 1 := by omega
          have hne : ¬ (i = j) := by omega
          rw [dif_neg hi, dif_pos hi1, dif_pos hj, dif_pos hi1, dif_pos hj1, if_neg hne]
        · by_cases hj1 : j < n + 1
          · have hjeq : j = n := by omega
            have hij : i = j := by omega
            rw [dif_neg hi, dif_pos hi1, dif_neg hj, dif_pos hj1, dif_pos hi1, dif_pos hj1, if_pos hij]
            simp [unitCell, hieq, hjeq]
          · rw [dif_neg hi, dif_pos hi1, dif_neg hj, dif_neg hj1, dif_pos hi1, dif_neg hj1]
      · rw [dif_neg hi, dif_neg hi1, dif_neg hi1]

theorem ofNat_trace (n : Nat) : trace (ofNat n) = ⟨(n : Int), 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ofNat, trace_directSum, ih]
    have htr : trace unitCell = GaussInt.one := rfl
    rw [htr]
    simp [GaussInt.add, GaussInt.one]
    omega

/-- **Addition of natural numbers IS direct sum of plasma tensors**: `ofNat m ⊕ ofNat n = ofNat (m + n)`. -/
theorem ofNat_directSum (m n : Nat) :
    directSum (ofNat m) (ofNat n) = ofNat (m + n) := by
  apply ext
  · simp [directSum, ofNat_dim]
  · intro i j
    simp only [directSum, ofNat_dim, ofNat_entry]
    by_cases hi : i < m
    · by_cases hj : j < m
      · have hi2 : i < m + n := by omega
        have hj2 : j < m + n := by omega
        rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj, dif_pos hi2, dif_pos hj2]
      · have hi2 : i < m + n := by omega
        rw [dif_pos hi, dif_neg hj, dif_pos hi2]
        by_cases hj2 : j < m + n
        · have hne : ¬ (i = j) := by omega
          rw [dif_pos hj2, if_neg hne]
        · rw [dif_neg hj2]
    · by_cases hi2 : i < m + n
      · by_cases hj : j < m
        · have hj2 : j < m + n := by omega
          have hne : ¬ (i = j) := by omega
          rw [dif_neg hi, dif_pos hi2, dif_pos hj, dif_pos hi2, dif_pos hj2, if_neg hne]
        · by_cases hj2 : j < m + n
          · have him : i - m < n := by omega
            have hjm : j - m < n := by omega
            rw [dif_neg hi, dif_pos hi2, dif_neg hj, dif_pos hj2,
                dif_pos him, dif_pos hjm, dif_pos hi2, dif_pos hj2]
            by_cases hij : i = j
            · have hsub : i - m = j - m := by omega
              rw [if_pos hsub, if_pos hij]
            · have hsub : ¬ (i - m = j - m) := by omega
              rw [if_neg hsub, if_neg hij]
          · rw [dif_neg hi, dif_pos hi2, dif_neg hj, dif_neg hj2, dif_pos hi2, dif_neg hj2]
      · rw [dif_neg hi, dif_neg hi2, dif_neg hi2]

/-- **Multiplication of natural numbers IS Kronecker tensor product**: `ofNat m ⊗ ofNat n = ofNat (m * n)`. -/
theorem ofNat_kron (m n : Nat) :
    kron (ofNat m) (ofNat n) = ofNat (m * n) := by
  apply ext
  · simp [kron, ofNat_dim]
  · intro i j
    simp only [kron, ofNat_dim, ofNat_entry]
    by_cases hi : i < m * n
    · by_cases hj : j < m * n
      · have hn : 0 < n := by
          cases n with | zero => simp at hi | succ _ => exact Nat.zero_lt_succ _
        have hid : i / n < m := div_lt_of_lt_mul hi
        have hjd : j / n < m := div_lt_of_lt_mul hj
        have him : i % n < n := Nat.mod_lt i hn
        have hjm : j % n < n := Nat.mod_lt j hn
        rw [dif_pos hi, dif_pos hj, dif_pos hn,
            dif_pos hid, dif_pos hjd, dif_pos him, dif_pos hjm, dif_pos hi, dif_pos hj]
        by_cases hij : i = j
        · rw [hij, if_pos rfl, if_pos rfl, if_pos rfl, GaussInt.one_mul]
        · rw [if_neg hij]
          by_cases hd : i / n = j / n
          · have hm : ¬ (i % n = j % n) := by
              intro heq
              apply hij
              have h1 := Nat.div_add_mod i n
              have h2 := Nat.div_add_mod j n
              rw [← h1, ← h2, hd, heq]
            rw [if_pos hd, if_neg hm, GaussInt.mul_zero]
          · rw [if_neg hd, GaussInt.zero_mul]
      · rw [dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj]
    · rw [dif_neg hi, dif_neg hi]

/-- Prime numbers correspond to Kronecker-irreducible plasma tensors (`dim ≥ 2`). -/
def IsKronPrime (A : GradedMat) : Prop :=
  2 ≤ A.dim ∧ ∀ B C : GradedMat, A = kron B C → B.dim < 2 ∨ C.dim < 2

theorem two_is_kron_prime : IsKronPrime (ofNat 2) := by
  refine ⟨by simp [ofNat_dim], ?_⟩
  intro B C heq
  have hdim : 2 = B.dim * C.dim := by
    have hd := congrArg GradedMat.dim heq
    simp [ofNat_dim, kron] at hd
    exact hd
  by_cases hb : B.dim < 2
  · exact Or.inl hb
  · by_cases hc : C.dim < 2
    · exact Or.inr hc
    · have hge : 4 ≤ B.dim * C.dim := by
        have h1 : 2 ≤ B.dim := by omega
        have h2 : 2 ≤ C.dim := by omega
        calc 4 = 2 * 2 := rfl
          _ ≤ B.dim * 2 := Nat.mul_le_mul_right 2 h1
          _ ≤ B.dim * C.dim := Nat.mul_le_mul_left B.dim h2
      omega

end GradedMat


/-! ## 3. Bulk-Boundary Entanglement, `SL₂(ℤ)` Braids, Yang–Baxter `R`-Matrix & Heisenberg Bridge -/

structure Mat2 where
  a00 : Int; a01 : Int; a10 : Int; a11 : Int
  deriving DecidableEq, Repr

namespace Mat2

def id  : Mat2 := ⟨1, 0, 0, 1⟩
def add (A B : Mat2) : Mat2 := ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩
def mul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }
def det (A : Mat2) : Int := A.a00 * A.a11 - A.a01 * A.a10
def outer (u v : Fin 2 → Int) : Mat2 :=
  ⟨u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1⟩

theorem id_mul (A : Mat2) : mul id A = A := by cases A; simp [id, mul]

theorem mul_assoc (A B C : Mat2) : mul (mul A B) C = mul A (mul B C) := by
  cases A; cases B; cases C
  simp only [mul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  refine congrArg₄ Mat2.mk ?_ ?_ ?_ ?_ <;> omega

theorem det_mul (A B : Mat2) : (mul A B).det = A.det * B.det := by
  cases A with
  | mk a00 a01 a10 a11 =>
    cases B with
    | mk b00 b01 b10 b11 =>
      simp only [det, mul]
      rw [int_add_add_expand, int_add_add_expand, int_sub_mul_sub]
      rw [mul4_pair a00 a10 b00 b01, mul4_pair a00 a11 b00 b11,
          mul4_pair a01 a10 b10 b01, mul4_pair a01 a11 b10 b11,
          mul4_pair a00 a10 b01 b00, mul4_pair a00 a11 b01 b10,
          mul4_pair a01 a10 b11 b00, mul4_pair a01 a11 b11 b10]
      rw [Int.mul_comm b01 b00, Int.mul_comm b11 b10,
          Int.mul_comm b10 b01, Int.mul_comm b11 b00]
      omega

theorem det_outer (u v : Fin 2 → Int) : (outer u v).det = 0 := by
  simp only [det, outer]
  rw [mul4_mid (u 0) (u 1) (v 0) (v 1)]
  omega

/-- `LosslessBulkBoundary`: any `Mat2` with `det ≠ 0` is irreducible (`T ≠ u ⊗ v`). -/
theorem irreducible_of_det_ne_zero (T : Mat2) (h : T.det ≠ 0) :
    ∀ u v : Fin 2 → Int, T ≠ outer u v := by
  intro u v heq
  apply h
  rw [heq]
  exact det_outer u v

end Mat2

/-- Ring homomorphism `Φ : ℤ[i] → M₂(ℤ)` realizing Gaussian norm as `det`. -/
def GaussInt.toMat2 (z : GaussInt) : Mat2 := ⟨z.re, -z.im, z.im, z.re⟩

theorem GaussInt.toMat2_add (z w : GaussInt) :
    (GaussInt.add z w).toMat2 = Mat2.add z.toMat2 w.toMat2 := by
  cases z; cases w; simp only [add, toMat2, Mat2.add]
  refine congrArg₄ Mat2.mk rfl (by omega) rfl rfl

theorem GaussInt.toMat2_mul (z w : GaussInt) :
    (GaussInt.mul z w).toMat2 = Mat2.mul z.toMat2 w.toMat2 := by
  cases z; cases w; simp only [mul, toMat2, Mat2.mul, Int.neg_mul, Int.mul_neg]
  refine congrArg₄ Mat2.mk (by omega) (by omega) (by omega) (by omega)

theorem GaussInt.toMat2_det (z : GaussInt) : z.toMat2.det = z.normSq := by
  cases z; simp only [toMat2, Mat2.det, normSq, Int.neg_mul]; omega

theorem GaussInt.toMat2_irreducible (z : GaussInt) (hz : z ≠ GaussInt.zero) :
    ∀ u v : Fin 2 → Int, z.toMat2 ≠ Mat2.outer u v :=
  Mat2.irreducible_of_det_ne_zero z.toMat2 (by
    rw [toMat2_det]
    have hp := normSq_pos_of_ne_zero z hz
    omega)

/-- Artin braid group `B₃` generators and integer winding homomorphism. -/
inductive BraidGen | s1 | s1_inv | s2 | s2_inv deriving DecidableEq, Repr
abbrev BraidWord := List BraidGen

def BraidGen.inv : BraidGen → BraidGen
  | .s1 => .s1_inv | .s1_inv => .s1 | .s2 => .s2_inv | .s2_inv => .s2

def BraidWord.winding : BraidWord → Int
  | [] => 0
  | .s1 :: ws => 1 + winding ws
  | .s2 :: ws => 1 + winding ws
  | .s1_inv :: ws => -1 + winding ws
  | .s2_inv :: ws => -1 + winding ws

theorem BraidWord.winding_append (u v : BraidWord) :
    (u ++ v).winding = u.winding + v.winding := by
  induction u with
  | nil => simp [winding]
  | cons g gs ih => cases g <;> simp [winding, ih] <;> omega

def repeatGen : Nat → BraidGen → BraidWord
  | 0, _ => []
  | k + 1, g => g :: repeatGen k g

def BraidWord.ofInt : Int → BraidWord
  | Int.ofNat k   => repeatGen k .s1
  | Int.negSucc k => repeatGen (k + 1) .s1_inv

private theorem winding_repeat_s1 (k : Nat) : (repeatGen k .s1).winding = (k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeatGen, BraidWord.winding, ih]; omega

private theorem winding_repeat_s1_inv (k : Nat) :
    (repeatGen k .s1_inv).winding = -(k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeatGen, BraidWord.winding, ih]; omega

theorem BraidWord.winding_ofInt (n : Int) : (BraidWord.ofInt n).winding = n := by
  cases n with
  | ofNat k => exact winding_repeat_s1 k
  | negSucc k => simp only [ofInt, winding_repeat_s1_inv]; omega

/-- Reduced Burau representation `ρ : B₃ → SL₂(ℤ)`. -/
def burauGen : BraidGen → Mat2
  | .s1 => ⟨1, 1, 0, 1⟩ | .s1_inv => ⟨1, -1, 0, 1⟩
  | .s2 => ⟨1, 0, -1, 1⟩ | .s2_inv => ⟨1, 0, 1, 1⟩

def burauRep : BraidWord → Mat2
  | [] => Mat2.id
  | g :: gs => Mat2.mul (burauGen g) (burauRep gs)

theorem burauRep_append (u v : BraidWord) :
    burauRep (u ++ v) = Mat2.mul (burauRep u) (burauRep v) := by
  induction u with
  | nil => simp [burauRep, Mat2.id_mul]
  | cons g gs ih => simp only [List.cons_append, burauRep, ih, Mat2.mul_assoc]

theorem burau_det_one (w : BraidWord) : (burauRep w).det = 1 := by
  induction w with
  | nil => rfl
  | cons g gs ih => simp only [burauRep, Mat2.det_mul, ih]; cases g <;> rfl

theorem burau_irreducible (w : BraidWord) :
    ∀ u v : Fin 2 → Int, burauRep w ≠ Mat2.outer u v :=
  Mat2.irreducible_of_det_ne_zero (burauRep w) (by rw [burau_det_one w]; omega)

theorem burau_braid_relation :
    burauRep [.s1, .s2, .s1] = burauRep [.s2, .s1, .s2] := by rfl

theorem burau_nonabelian :
    burauRep [.s1, .s2] ≠ burauRep [.s2, .s1] := by decide

private theorem burau_repeat_s1 (k : Nat) :
    burauRep (repeatGen k .s1) = ⟨1, (k : Int), 0, 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatGen, burauRep, burauGen, ih, Mat2.mul]
    refine congrArg₄ Mat2.mk (by omega) (by omega) (by omega) (by omega)

private theorem burau_repeat_s1_inv (k : Nat) :
    burauRep (repeatGen k .s1_inv) = ⟨1, -(k : Int), 0, 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatGen, burauRep, burauGen, ih, Mat2.mul]
    refine congrArg₄ Mat2.mk (by omega) (by omega) (by omega) (by omega)

theorem burau_ofInt (n : Int) : burauRep (BraidWord.ofInt n) = ⟨1, n, 0, 1⟩ := by
  cases n with
  | ofNat k => exact burau_repeat_s1 k
  | negSucc k =>
    simp only [BraidWord.ofInt, burau_repeat_s1_inv]
    refine congrArg₄ Mat2.mk rfl (by omega) rfl rfl

theorem number_addition_via_burau (n m : Int) :
    Mat2.mul (burauRep (BraidWord.ofInt n)) (burauRep (BraidWord.ofInt m)) =
      burauRep (BraidWord.ofInt (n + m)) := by
  rw [burau_ofInt n, burau_ofInt m, burau_ofInt (n + m)]
  simp only [Mat2.mul]
  refine congrArg₄ Mat2.mk (by omega) (by omega) (by omega) (by omega)

/-- `4 × 4` and `8 × 8` Bell/Ising Yang–Baxter `R`-matrix (`BRAID_TRANSCENDENCE`). -/
structure Vec2 (α : Type) where v0 : α; v1 : α deriving DecidableEq, Repr
structure Vec4 (α : Type) where v0 : α; v1 : α; v2 : α; v3 : α deriving DecidableEq, Repr
structure Vec8 (α : Type) where
  v0 : α; v1 : α; v2 : α; v3 : α; v4 : α; v5 : α; v6 : α; v7 : α
  deriving DecidableEq, Repr

abbrev Mat4 := Vec4 (Vec4 Int)
abbrev Mat8 := Vec8 (Vec8 Int)

def Mat4.transpose (A : Mat4) : Mat4 :=
  ⟨⟨A.v0.v0, A.v1.v0, A.v2.v0, A.v3.v0⟩,
   ⟨A.v0.v1, A.v1.v1, A.v2.v1, A.v3.v1⟩,
   ⟨A.v0.v2, A.v1.v2, A.v2.v2, A.v3.v2⟩,
   ⟨A.v0.v3, A.v1.v3, A.v2.v3, A.v3.v3⟩⟩

def dot8 (u v : Vec8 Int) : Int :=
  u.v0*v.v0 + u.v1*v.v1 + u.v2*v.v2 + u.v3*v.v3 +
  u.v4*v.v4 + u.v5*v.v5 + u.v6*v.v6 + u.v7*v.v7

def Mat8.cols (B : Mat8) : Vec8 (Vec8 Int) :=
  ⟨⟨B.v0.v0, B.v1.v0, B.v2.v0, B.v3.v0, B.v4.v0, B.v5.v0, B.v6.v0, B.v7.v0⟩,
   ⟨B.v0.v1, B.v1.v1, B.v2.v1, B.v3.v1, B.v4.v1, B.v5.v1, B.v6.v1, B.v7.v1⟩,
   ⟨B.v0.v2, B.v1.v2, B.v2.v2, B.v3.v2, B.v4.v2, B.v5.v2, B.v6.v2, B.v7.v2⟩,
   ⟨B.v0.v3, B.v1.v3, B.v2.v3, B.v3.v3, B.v4.v3, B.v5.v3, B.v6.v3, B.v7.v3⟩,
   ⟨B.v0.v4, B.v1.v4, B.v2.v4, B.v3.v4, B.v4.v4, B.v5.v4, B.v6.v4, B.v7.v4⟩,
   ⟨B.v0.v5, B.v1.v5, B.v2.v5, B.v3.v5, B.v4.v5, B.v5.v5, B.v6.v5, B.v7.v5⟩,
   ⟨B.v0.v6, B.v1.v6, B.v2.v6, B.v3.v6, B.v4.v6, B.v5.v6, B.v6.v6, B.v7.v6⟩,
   ⟨B.v0.v7, B.v1.v7, B.v2.v7, B.v3.v7, B.v4.v7, B.v5.v7, B.v6.v7, B.v7.v7⟩⟩

def Mat8.mul (A B : Mat8) : Mat8 :=
  let C := B.cols
  let mulRow (r : Vec8 Int) : Vec8 Int :=
    ⟨dot8 r C.v0, dot8 r C.v1, dot8 r C.v2, dot8 r C.v3,
     dot8 r C.v4, dot8 r C.v5, dot8 r C.v6, dot8 r C.v7⟩
  ⟨mulRow A.v0, mulRow A.v1, mulRow A.v2, mulRow A.v3,
   mulRow A.v4, mulRow A.v5, mulRow A.v6, mulRow A.v7⟩

def kronRow42 (a : Vec4 Int) (b : Vec2 Int) : Vec8 Int :=
  ⟨a.v0*b.v0, a.v0*b.v1, a.v1*b.v0, a.v1*b.v1, a.v2*b.v0, a.v2*b.v1, a.v3*b.v0, a.v3*b.v1⟩

def kron42 (A : Mat4) (B : Vec2 (Vec2 Int)) : Mat8 :=
  ⟨kronRow42 A.v0 B.v0, kronRow42 A.v0 B.v1, kronRow42 A.v1 B.v0, kronRow42 A.v1 B.v1,
   kronRow42 A.v2 B.v0, kronRow42 A.v2 B.v1, kronRow42 A.v3 B.v0, kronRow42 A.v3 B.v1⟩

def kronRow24 (a : Vec2 Int) (b : Vec4 Int) : Vec8 Int :=
  ⟨a.v0*b.v0, a.v0*b.v1, a.v0*b.v2, a.v0*b.v3, a.v1*b.v0, a.v1*b.v1, a.v1*b.v2, a.v1*b.v3⟩

def kron24 (A : Vec2 (Vec2 Int)) (B : Mat4) : Mat8 :=
  ⟨kronRow24 A.v0 B.v0, kronRow24 A.v0 B.v1, kronRow24 A.v0 B.v2, kronRow24 A.v0 B.v3,
   kronRow24 A.v1 B.v0, kronRow24 A.v1 B.v1, kronRow24 A.v1 B.v2, kronRow24 A.v1 B.v3⟩

def I2_vec : Vec2 (Vec2 Int) := ⟨⟨1, 0⟩, ⟨0, 1⟩⟩

def R_mat : Mat4 :=
  ⟨⟨1, 0, 0, 1⟩, ⟨0, 1, -1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨-1, 0, 0, 1⟩⟩

def R12 : Mat8 := kron42 R_mat I2_vec
def R23 : Mat8 := kron24 I2_vec R_mat

theorem R_mat_ne_zero : R_mat ≠ ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩ := by decide
theorem R_mat_chiral  : R_mat ≠ R_mat.transpose := by decide
theorem R_yang_baxter :
    Mat8.mul (Mat8.mul R12 R23) R12 = Mat8.mul (Mat8.mul R23 R12) R23 := by rfl
theorem R_nonabelian :
    Mat8.mul R12 R23 ≠ Mat8.mul R23 R12 := by decide

/-- Exact Weyl–Heisenberg Bridge Commutator `[X, P] = iℏ` over `ℤ[i][t]`. -/
def FinSupp (f : Nat → GaussInt) : Prop :=
  ∃ d : Nat, ∀ k : Nat, d ≤ k → f k = GaussInt.zero

structure GaussPoly where
  coeff   : Nat → GaussInt
  finSupp : FinSupp coeff

namespace GaussPoly

theorem ext_coeff {f g : GaussPoly} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  cases f with
  | mk cf hf =>
    cases g with
    | mk cg hg =>
      have hfun : cf = cg := funext h
      cases hfun
      rfl

def zero : GaussPoly := { coeff := fun _ => GaussInt.zero, finSupp := ⟨0, fun _ _ => rfl⟩ }
def const (c : GaussInt) : GaussPoly :=
  { coeff := fun k => match k with | 0 => c | _ + 1 => GaussInt.zero
    finSupp := ⟨1, fun k hk => by cases k with | zero => omega | succ _ => rfl⟩ }

def sub (f g : GaussPoly) : GaussPoly :=
  { coeff := fun k => GaussInt.sub (f.coeff k) (g.coeff k)
    finSupp := by
      cases f.finSupp with
      | mk d1 hd1 =>
        cases g.finSupp with
        | mk d2 hd2 =>
          refine ⟨Nat.max d1 d2, fun k hk => ?_⟩
          rw [hd1 k (Nat.le_trans (Nat.le_max_left d1 d2) hk),
              hd2 k (Nat.le_trans (Nat.le_max_right d1 d2) hk)]
          rfl }

def scale (c : GaussInt) (f : GaussPoly) : GaussPoly :=
  { coeff := fun k => GaussInt.mul c (f.coeff k)
    finSupp := by
      cases f.finSupp with
      | mk d hd => refine ⟨d, fun k hk => ?_⟩; rw [hd k hk]; simp [GaussInt.mul, GaussInt.zero] }

def X_op (f : GaussPoly) : GaussPoly :=
  { coeff := fun k => match k with | 0 => GaussInt.zero | m + 1 => f.coeff m
    finSupp := by
      cases f.finSupp with
      | mk d hd =>
        refine ⟨d + 1, fun k hk => ?_⟩
        cases k with | zero => rfl | succ m => exact hd m (by omega) }

def P_op (ℏ : Int) (f : GaussPoly) : GaussPoly :=
  { coeff := fun k => GaussInt.mul ⟨0, -ℏ * ((k : Int) + 1)⟩ (f.coeff (k + 1))
    finSupp := by
      cases f.finSupp with
      | mk d hd =>
        refine ⟨d, fun k hk => ?_⟩
        rw [hd (k + 1) (by omega)]
        simp [GaussInt.mul, GaussInt.zero] }

def comm (A B : GaussPoly → GaussPoly) (f : GaussPoly) : GaussPoly := sub (A (B f)) (B (A f))

theorem comm_X_P (ℏ : Int) (f : GaussPoly) :
    comm X_op (P_op ℏ) f = scale ⟨0, ℏ⟩ f := by
  apply ext_coeff
  intro k
  cases k with
  | zero =>
    simp only [comm, sub, X_op, P_op, scale, GaussInt.sub, GaussInt.mul, GaussInt.zero]
    have h1 : (-ℏ * ((0 : Nat) + 1 : Int)) = -ℏ := by omega
    rw [h1]
    have hre : 0 - (0 * (f.coeff 0).re - -ℏ * (f.coeff 0).im) =
               0 * (f.coeff 0).re - ℏ * (f.coeff 0).im := by rw [Int.neg_mul]; omega
    have him : 0 - (0 * (f.coeff 0).im + -ℏ * (f.coeff 0).re) =
               0 * (f.coeff 0).im + ℏ * (f.coeff 0).re := by rw [Int.neg_mul]; omega
    exact congrArg₂ GaussInt.mk hre him
  | succ m =>
    simp only [comm, sub, X_op, P_op, scale, GaussInt.sub, GaussInt.mul]
    have hm : (((m + 1 : Nat) : Int) + 1) = ((m : Int) + 1) + 1 := by omega
    rw [hm, Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
    have hre :
        (0 * (f.coeff (m + 1)).re - (-ℏ * ((m : Int) + 1)) * (f.coeff (m + 1)).im) -
        (0 * (f.coeff (m + 1)).re - ((-ℏ * ((m : Int) + 1)) * (f.coeff (m + 1)).im + -(ℏ * (f.coeff (m + 1)).im))) =
        0 * (f.coeff (m + 1)).re - ℏ * (f.coeff (m + 1)).im := by omega
    have him :
        (0 * (f.coeff (m + 1)).im + (-ℏ * ((m : Int) + 1)) * (f.coeff (m + 1)).re) -
        (0 * (f.coeff (m + 1)).im + ((-ℏ * ((m : Int) + 1)) * (f.coeff (m + 1)).re + -(ℏ * (f.coeff (m + 1)).re))) =
        0 * (f.coeff (m + 1)).im + ℏ * (f.coeff (m + 1)).re := by omega
    exact congrArg₂ GaussInt.mk hre him

theorem comm_X_P_nontrivial (ℏ : Int) (hℏ : ℏ ≠ 0) :
    comm X_op (P_op ℏ) (const GaussInt.one) ≠ zero := by
  intro h
  have hc := congrArg (fun p => (p.coeff 0).im) h
  rw [comm_X_P] at hc
  simp only [scale, const, zero, GaussInt.mul, GaussInt.one, GaussInt.zero] at hc
  omega

end GaussPoly


/-! ## 4. `SIXTEEN_3` Re-entrant Trilattice & Kinetic Gating -/

structure Sixteen3 where
  hasT : Bool; hasF : Bool; hast : Bool; hasf : Bool
  deriving DecidableEq, Repr

namespace Sixteen3

def voidVal  : Sixteen3 := ⟨false, false, false, false⟩
def trueVal  : Sixteen3 := ⟨true,  false, false, false⟩
def falseVal : Sixteen3 := ⟨false, true,  false, false⟩
def bothVal  : Sixteen3 := ⟨true,  true,  false, false⟩
def tfVal    : Sixteen3 := ⟨false, false, true,  true⟩
def totalVal : Sixteen3 := ⟨true,  true,  true,  true⟩

def le_i (a b : Sixteen3) : Prop :=
  (a.hasT = true → b.hasT = true) ∧ (a.hasF = true → b.hasF = true) ∧
  (a.hast = true → b.hast = true) ∧ (a.hasf = true → b.hasf = true)

def le_t (a b : Sixteen3) : Prop :=
  (a.hasT = true → b.hasT = true) ∧ (b.hasF = true → a.hasF = true) ∧
  (a.hast = true → b.hast = true) ∧ (b.hasf = true → a.hasf = true)

def le_f (a b : Sixteen3) : Prop :=
  (b.hasT = true → a.hasT = true) ∧ (a.hasF = true → b.hasF = true) ∧
  (a.hast = true → b.hast = true) ∧ (b.hasf = true → a.hasf = true)

def join_i (a b : Sixteen3) : Sixteen3 :=
  ⟨a.hasT || b.hasT, a.hasF || b.hasF, a.hast || b.hast, a.hasf || b.hasf⟩

def Inc (x : Sixteen3) : Sixteen3 := join_i x trueVal

def arrow (a b : Sixteen3) : Sixteen3 :=
  ⟨a.hasF || b.hasT, a.hasT && b.hasF, a.hasf || b.hast, a.hast && b.hasf⟩

def delta2 (x : Sixteen3) : Sixteen3 × Sixteen3 :=
  (⟨x.hasT, false, x.hast, false⟩, ⟨false, x.hasF, false, x.hasf⟩)

def mu2 (p : Sixteen3 × Sixteen3) : Sixteen3 := join_i p.1 p.2

def walkCanonical : Nat → Sixteen3
  | 0 => voidVal | 1 => trueVal | 2 => bothVal
  | 3 => ⟨true, true, true, false⟩ | _ => totalVal

theorem trilattice_system_axioms :
    (Inc voidVal ≠ voidVal) ∧
    (Inc (arrow trueVal falseVal) ≠ Inc (arrow falseVal trueVal)) ∧
    (∀ x : Sixteen3, Inc (Inc x) = Inc x) ∧
    (Inc totalVal = totalVal) ∧
    (bothVal.hasT = true ∧ bothVal.hasF = true ∧ ¬ le_t bothVal falseVal) ∧
    (le_i voidVal falseVal ∧ ¬ le_t voidVal falseVal) ∧
    (le_t falseVal trueVal ∧ ¬ le_f falseVal trueVal) := by
  decide

theorem frobenius_sixteen3 (x : Sixteen3) : mu2 (delta2 x) = x := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem walk_monotone (n : Nat) : le_i (walkCanonical n) (walkCanonical (n + 1)) := by
  cases n with
  | zero => decide
  | succ n => cases n with
    | zero => decide
    | succ n => cases n with
      | zero => decide
      | succ n => cases n with
        | zero => decide
        | succ _ => exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩

theorem walk_converges (n : Nat) (hn : 4 ≤ n) : walkCanonical n = totalVal := by
  cases n with | zero => omega | succ n => cases n with
    | zero => omega | succ n => cases n with
      | zero => omega | succ n => cases n with
        | zero => omega | succ _ => rfl

end Sixteen3


/-! ## 5. Rank-Cycled Plasma Numbers & Frobenius Moat-Bridge Synthesis -/

inductive ArmKind | moat | bridge deriving DecidableEq, Repr

/-- Moat arm: parity-obstructed Gaussian sector + local cycle rank phase. -/
structure MoatArm where
  base      : Nat
  baseGeTwo : 2 ≤ base
  cycleRank : Nat
  rankLt    : cycleRank < base
  moatCoord : GaussInt
  moatCount : Nat

/-- Bridge arm: Heisenberg coupling `ℏ`, mesoscale bridge count, and `B₃` winding braid. -/
structure BridgeArm where
  hbar        : Int
  bridgeCount : Nat
  braid       : BraidWord
  scale       : Nat

/-- Full Plasma-Tensor Composition of a Number:
    - `bulkTensor` realizes natural/trace magnitude via `⊕` and `⊗`
    - `moat` & `bridge` carry the cyclic rank-phase and winding-protected quotient
    - `gateState` lives in `SIXTEEN_3` (paraconsistent donor-acceptor polarity without explosion). -/
structure PlasmaNumber where
  bulkTensor  : GradedMat
  moat        : MoatArm
  bridge      : BridgeArm
  gateState   : Sixteen3
  asymStoich  : moat.moatCount ≠ bridge.bridgeCount
  nonzeroHbar : bridge.hbar ≠ 0
  posScale    : 0 < bridge.scale

structure SplitPlasmaNumber where
  bulkTensor  : GradedMat
  moat        : MoatArm
  bridge      : BridgeArm
  gateState   : Sixteen3
  asymStoich  : moat.moatCount ≠ bridge.bridgeCount
  nonzeroHbar : bridge.hbar ≠ 0
  posScale    : 0 < bridge.scale

namespace PlasmaNumber

def winding (X : PlasmaNumber) : Int := X.bridge.braid.winding

/-- Positional / Euclidean value reconstituted from integer winding and cycle rank:
    `val(X) = winding(X) * B + cycleRank(X)`. -/
def cycleValue (X : PlasmaNumber) : Int :=
  X.winding * (X.moat.base : Int) + (X.moat.cycleRank : Int)

def bulkBoundary (X : PlasmaNumber) : Mat2 := burauRep X.bridge.braid

/-- `⊢` Vacuum plasma number (`val = 0`, `dim = 0`, `winding = 0`, `gate = ∅`). -/
def vacuum (B : Nat) (hB : 2 ≤ B) : PlasmaNumber where
  bulkTensor  := GradedMat.vacuum
  moat        := { base := B, baseGeTwo := hB, cycleRank := 0, rankLt := by omega,
                   moatCoord := ⟨1, 0⟩, moatCount := 3 }
  bridge      := { hbar := 1, bridgeCount := 5, braid := [], scale := 1 }
  gateState   := Sixteen3.voidVal
  asymStoich  := by decide
  nonzeroHbar := by decide
  posScale    := by decide

/-- `≻` Rank Ascent through the closed cycle, triggering `≺` Threshold Reset & `⊡` Winding Deposit. -/
def stepAscent (X : PlasmaNumber) : PlasmaNumber :=
  if h : X.moat.cycleRank + 1 < X.moat.base then
    { bulkTensor  := GradedMat.directSum X.bulkTensor GradedMat.unitCell
      moat        := { X.moat with cycleRank := X.moat.cycleRank + 1 }
      bridge      := { X.bridge with scale := X.bridge.scale + 1 }
      gateState   := Sixteen3.join_i X.gateState Sixteen3.trueVal
      asymStoich  := X.asymStoich
      nonzeroHbar := X.nonzeroHbar
      posScale    := Nat.succ_pos _ }
  else
    { bulkTensor  := GradedMat.directSum X.bulkTensor GradedMat.unitCell
      moat        := { X.moat with cycleRank := 0, rankLt := by omega }
      bridge      := { X.bridge with braid := X.bridge.braid ++ [.s1], scale := X.bridge.scale + 1 }
      gateState   := Sixteen3.join_i X.gateState Sixteen3.bothVal
      asymStoich  := X.asymStoich
      nonzeroHbar := X.nonzeroHbar
      posScale    := Nat.succ_pos _ }

/-- **Rank-Cycle Increment Theorem**: rank ascent (`≻`) + threshold reset (`≺`) + winding deposit (`⊡`)
    increases `cycleValue` by exactly `+1` AND `dim(bulkTensor)` by `+1`. -/
theorem stepAscent_value (X : PlasmaNumber) :
    (stepAscent X).cycleValue = X.cycleValue + 1 ∧
    (stepAscent X).bulkTensor.dim = X.bulkTensor.dim + 1 := by
  simp only [stepAscent]
  by_cases h : X.moat.cycleRank + 1 < X.moat.base
  · rw [dif_pos h]
    simp only [cycleValue, winding, GradedMat.directSum, GradedMat.unitCell]
    refine ⟨?_, rfl⟩
    omega
  · rw [dif_neg h]
    simp only [cycleValue, winding, GradedMat.directSum, GradedMat.unitCell]
    have hwrap : X.moat.cycleRank + 1 = X.moat.base := by
      have hlt := X.moat.rankLt
      omega
    have hw : (X.bridge.braid ++ [.s1]).winding = X.bridge.braid.winding + 1 := by
      rw [BraidWord.winding_append]; rfl
    rw [hw, Int.add_mul, Int.one_mul]
    refine ⟨?_, rfl⟩
    omega

def iterateAscent (B : Nat) (hB : 2 ≤ B) : Nat → PlasmaNumber
  | 0 => vacuum B hB
  | n + 1 => stepAscent (iterateAscent B hB n)

/-- Every natural number `n : ℕ` is composed constructively from the vacuum via `n` rank ascents,
    yielding `cycleValue = n`, `bulkTensor.dim = n`, and `trace(bulkTensor) = n`. -/
theorem iterateAscent_realizes_nat (B : Nat) (hB : 2 ≤ B) (n : Nat) :
    (iterateAscent B hB n).cycleValue = (n : Int) ∧
    (iterateAscent B hB n).bulkTensor = GradedMat.ofNat n ∧
    GradedMat.trace (iterateAscent B hB n).bulkTensor = ⟨(n : Int), 0⟩ := by
  induction n with
  | zero =>
    simp [iterateAscent, vacuum, cycleValue, winding, GradedMat.ofNat, GradedMat.trace]
    rfl
  | succ n ih =>
    have hstep := stepAscent_value (iterateAscent B hB n)
    have hval : (iterateAscent B hB (n + 1)).cycleValue = ((n + 1 : Nat) : Int) := by
      simp only [iterateAscent, hstep.1, ih.1]; omega
    have hmat : (iterateAscent B hB (n + 1)).bulkTensor = GradedMat.ofNat (n + 1) := by
      simp only [iterateAscent, stepAscent]
      by_cases h : (iterateAscent B hB n).moat.cycleRank + 1 < (iterateAscent B hB n).moat.base
      · rw [dif_pos h]; simp [GradedMat.ofNat, ih.2.1]
      · rw [dif_neg h]; simp [GradedMat.ofNat, ih.2.1]
    have htr : GradedMat.trace (iterateAscent B hB (n + 1)).bulkTensor = ⟨((n + 1 : Nat) : Int), 0⟩ := by
      rw [hmat, GradedMat.ofNat_trace]
    exact ⟨hval, hmat, htr⟩

/-- Signed integer plasma number `ofInt n` realized via `B₃` winding `n` and `SL₂(ℤ)` bulk tensor. -/
def ofInt (n : Int) (B : Nat) (hB : 2 ≤ B) : PlasmaNumber where
  bulkTensor  := GradedMat.ofNat n.natAbs
  moat        := { base := B, baseGeTwo := hB, cycleRank := 0, rankLt := by omega,
                   moatCoord := ⟨n, 1⟩, moatCount := 3 }
  bridge      := { hbar := 1, bridgeCount := 5, braid := BraidWord.ofInt n, scale := n.natAbs + 1 }
  gateState   := Sixteen3.totalVal
  asymStoich  := by decide
  nonzeroHbar := by decide
  posScale    := Nat.succ_pos _

theorem ofInt_winding (n : Int) (B : Nat) (hB : 2 ≤ B) :
    (ofInt n B hB).winding = n :=
  BraidWord.winding_ofInt n

theorem ofInt_cycleValue (n : Int) (B : Nat) (hB : 2 ≤ B) :
    (ofInt n B hB).cycleValue = n * (B : Int) := by
  simp [cycleValue, ofInt_winding, ofInt]

/-- `∈` Frobenius split `δ` and `∋` fuse `μ` at criticality (`μ ∘ δ = id`, `ΔS = 0`). -/
def splitPlasma (X : PlasmaNumber) : SplitPlasmaNumber :=
  { bulkTensor := X.bulkTensor, moat := X.moat, bridge := X.bridge, gateState := X.gateState,
    asymStoich := X.asymStoich, nonzeroHbar := X.nonzeroHbar, posScale := X.posScale }

def fusePlasma (S : SplitPlasmaNumber) : PlasmaNumber :=
  { bulkTensor := S.bulkTensor, moat := S.moat, bridge := S.bridge, gateState := S.gateState,
    asymStoich := S.asymStoich, nonzeroHbar := S.nonzeroHbar, posScale := S.posScale }

theorem frobenius_reconstitution (X : PlasmaNumber) :
    fusePlasma (splitPlasma X) = X := by
  cases X; rfl

theorem frobenius_preserves_invariants (X : PlasmaNumber) :
    (fusePlasma (splitPlasma X)).winding = X.winding ∧
    (fusePlasma (splitPlasma X)).cycleValue = X.cycleValue ∧
    (fusePlasma (splitPlasma X)).bulkTensor = X.bulkTensor := by
  rw [frobenius_reconstitution]
  exact ⟨rfl, rfl, rfl⟩

/-- Lossless bulk-boundary distortion theorem: exiting either partner (`moatOnly` or `bridgeOnly`)
    strictly loses distinguishability between distinct numbers. -/
theorem partner_exit_distorts :
    (∃ X Y : PlasmaNumber, X.cycleValue ≠ Y.cycleValue ∧ X.moat.moatCount = Y.moat.moatCount ∧
      X.bridge.hbar = Y.bridge.hbar) ∧
    (∃ X Y : PlasmaNumber, X.cycleValue ≠ Y.cycleValue ∧ X.moat.cycleRank = Y.moat.cycleRank) := by
  refine ⟨⟨ofInt 0 2 (by decide), ofInt 1 2 (by decide), by decide, rfl, rfl⟩,
          ⟨ofInt 0 2 (by decide), ofInt 1 2 (by decide), by decide, rfl⟩⟩

/-! ### Kinetic Gate (`⊤` vs `⊥`), Chiral Depth (`TEMPD2`), and All 12 CLINK Invariants -/

structure KineticGate where
  frozen        : Bool
  tauRatio      : Nat
  externalDrive : Bool
  rearranged    : Bool
  deriving DecidableEq, Repr

def driveGate (kg : KineticGate) : KineticGate :=
  if kg.frozen && kg.tauRatio > 1 && !kg.externalDrive then { kg with rearranged := false }
  else if kg.externalDrive then { kg with rearranged := true, frozen := false }
  else kg

structure NestedRankObj where
  id     : Nat
  rank   : Nat
  parent : Option Nat
  deriving DecidableEq, Repr

def chiralMem (a b : NestedRankObj) : Prop := a.parent = some b.id ∧ a.rank < b.rank
def causalSeq (f g : Nat) : Bool := g == f + 1
def corrLength (t : Nat) : Nat := t + 1

/-- Master Theorem: numbers composed of plasma tensors satisfy all 12 CLINK invariants
    of `numbers_as_composed_of_plasma_tensors` (`⟨𐑼𐑶𐑾𐑬𐑐𐑧𐑔𐑠⊙𐑖𐑳𐑟⟩`) together with
    multiplicative/additive tensor arithmetic (`⊕` and `⊗`). -/
theorem plasma_numbers_complete_theorem (n m : Nat) (k : Int) (B : Nat) (hB : 2 ≤ B) :
    let X := ofInt k B hB
    -- A. Tensor Arithmetic: Addition = Direct Sum, Multiplication = Kronecker Product
    (GradedMat.directSum (GradedMat.ofNat n) (GradedMat.ofNat m) = GradedMat.ofNat (n + m)) ∧
    (GradedMat.kron (GradedMat.ofNat n) (GradedMat.ofNat m) = GradedMat.ofNat (n * m)) ∧
    (GradedMat.trace (GradedMat.ofNat n) = ⟨(n : Int), 0⟩) ∧
    (GradedMat.IsKronPrime (GradedMat.ofNat 2)) ∧
    -- 1. ⊢ (𐑼) Unbounded rank-ascent realization of all ℕ
    ((iterateAscent B hB n).cycleValue = (n : Int)) ∧
    -- 2. ⊣ (𐑶) Irreducible bulk-boundary coupling (`det = 1`, `≠ u ⊗ v`)
    (∀ u v : Fin 2 → Int, X.bulkBoundary ≠ Mat2.outer u v) ∧
    -- 3. ≻ (𐑾, LR_DUAL) Non-commutative directed braid tensor composition
    (burauRep [.s1, .s2] ≠ burauRep [.s2, .s1]) ∧
    -- 4. ≺ (𐑬, MOAT_PARITY) Checkerboard ℤ₂ moat parity blocking unit-step prime crossings
    (∀ z₁ z₂ : GaussInt, z₁ ≠ GaussInt.zero → z₁ ≠ GaussInt.neg z₁) ∧
    (∀ z₁ z₂ : GaussInt, z₁.normSq % 2 = 1 → z₂.normSq % 2 = 1 →
      (GaussInt.sub z₁ z₂).normSq ≠ 1) ∧
    -- 5. ⋈ (𐑐, BRIDGE_COMM) Exact Weyl–Heisenberg commutator `[X, P] = iℏ`
    (∀ f : GaussPoly, GaussPoly.comm GaussPoly.X_op (GaussPoly.P_op X.bridge.hbar) f =
      GaussPoly.scale ⟨0, X.bridge.hbar⟩ f) ∧
    -- 6. ⊤ (𐑧) High-barrier kinetic gate (frozen spontaneously, open under external driving)
    ((driveGate { frozen := true, tauRatio := 10, externalDrive := false, rearranged := false }).rearranged = false ∧
     (driveGate { frozen := true, tauRatio := 10, externalDrive := true,  rearranged := false }).rearranged = true) ∧
    -- 7. ∈ (𐑔, BRIDGE_EXIST) Mesoscale bridge arm existence (`scale > 0`)
    (0 < X.bridge.scale) ∧
    -- 8. ∋ (𐑠, SEQAX) Strictly directed sequential partner grammar
    (∀ f : Nat, causalSeq f (f + 1) = true ∧ causalSeq (f + 1) f = false) ∧
    -- 9. ⊙ (⊙, PHI_C) Divergent correlation length & lossless Frobenius `μ ∘ δ = id`
    ((∀ M : Nat, ∃ t : Nat, M ≤ corrLength t) ∧ fusePlasma (splitPlasma X) = X) ∧
    -- 10. ⊥ (𐑖, TEMPD2) Persistent chiral depth `≥ 2` (`y ∈ x ∧ z ∈ y ∧ ¬(z ∈ x) ∧ rank(z) < rank(y)`)
    (∃ x y z : NestedRankObj, chiralMem y x ∧ chiralMem z y ∧ ¬ chiralMem z x ∧ z.rank < y.rank) ∧
    -- 11. ⊞ (𐑳, MOAT_BRIDGE_TYPE) Distinct arm types & asymmetric stoichiometry
    (ArmKind.moat ≠ ArmKind.bridge ∧ X.moat.moatCount ≠ X.bridge.bridgeCount) ∧
    -- 12. ⊡ (𐑟, BRAID_TRANSCENDENCE) Yang–Baxter R-matrix + chirality + integer winding `k`
    (Mat8.mul (Mat8.mul R12 R23) R12 = Mat8.mul (Mat8.mul R23 R12) R23 ∧
     Mat8.mul R12 R23 ≠ Mat8.mul R23 R12 ∧
     R_mat ≠ R_mat.transpose ∧
     X.winding = k) := by
  refine ⟨GradedMat.ofNat_directSum n m,
          GradedMat.ofNat_kron n m,
          GradedMat.ofNat_trace n,
          GradedMat.two_is_kron_prime,
          (iterateAscent_realizes_nat B hB n).1,
          burau_irreducible (BraidWord.ofInt k),
          burau_nonabelian,
          fun z₁ _ hz => GaussInt.gauss_ne_neg z₁ hz,
          fun z₁ z₂ h1 h2 => (GaussInt.gaussian_moat_no_unit_step z₁ z₂ h1 h2).2,
          fun f => GaussPoly.comm_X_P _ f,
          ⟨rfl, rfl⟩,
          (ofInt k B hB).posScale,
          fun f => ⟨by simp [causalSeq], by simp [causalSeq]; omega⟩,
          ⟨fun M => ⟨M, by simp [corrLength]; omega⟩, frobenius_reconstitution _⟩,
          ⟨⟨0, 2, none⟩, ⟨1, 1, some 0⟩, ⟨2, 0, some 1⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩,
            fun h => by cases h.1, by decide⟩,
          ⟨by decide, (ofInt k B hB).asymStoich⟩,
          R_yang_baxter,
          R_nonabelian,
          R_mat_chiral,
          ofInt_winding k B hB⟩

end PlasmaNumber
end NumbersAsPlasmaTensors