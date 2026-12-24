import Imscribing.Millennium.BSD_EDS
import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff

open Polynomial
open scoped nonZeroDivisors

namespace Imscribing.Millennium.BSDEDS.Ward

variable {R S : Type*} [CommRing R] [CommRing S] (W : ℤ → R)
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)

/-- Descending permutation for four integers, obtained by sorting their negatives. -/
noncomputable def sortDescInt (x : Fin 4 → ℤ) : Equiv.Perm (Fin 4) :=
  Tuple.sort (fun i => -x i)

lemma antitone_sortDescInt (x : Fin 4 → ℤ) : Antitone (x ∘ sortDescInt x) := by
  have h := Tuple.monotone_sort (fun i => -x i)
  have hn := h.neg
  simpa [sortDescInt, Function.comp_def] using hn

/-- The elliptic atom `Wₐ(a, b)` that defines an elliptic net. Note that this is defined in terms of
truncated integer division, and hence should only be used when `a` and `b` have the same parity. -/
def atom (a b : ℤ) : R :=
  W ((a + b).tdiv 2) * W ((a - b).tdiv 2)

@[simp]
lemma atom_same (a : ℤ) : atom W a a = W a * W 0 := by
  rw [atom, ← two_mul, Int.mul_tdiv_cancel_left _ two_ne_zero, sub_self, Int.zero_tdiv]

variable {W} in
@[simp]
lemma neg_atom (neg : W.Odd) (a b : ℤ) : -atom W a b = atom W b a := by
  rw [atom, atom, add_comm, ← neg_sub a, Int.neg_tdiv, neg, mul_neg]

variable {W} in
lemma atom_mul_atom (neg : W.Odd) (a b c d : ℤ) :
    atom W a b * atom W c d = atom W b a * atom W d c := by
  rw [← neg_atom neg a b, ← neg_atom neg c d, neg_mul_neg]

variable {W} in
@[simp]
lemma atom_neg_left (neg : W.Odd) (a b : ℤ) : atom W (-a) b = atom W a b := by
  rw [atom, atom, neg_add_eq_sub, ← neg_sub a, ← neg_add', Int.neg_tdiv, neg, Int.neg_tdiv, neg,
    neg_mul_neg, mul_comm]

@[simp]
lemma atom_neg_right (a b : ℤ) : atom W a (-b) = atom W a b := by
  simp_rw [atom, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

variable {W} in
@[simp]
lemma atom_abs_left (neg : W.Odd) (a b : ℤ) : atom W |a| b = atom W a b := by
  rcases abs_choice a with h | h <;> simp only [h, atom_neg_left neg]

@[simp]
lemma atom_abs_right (a b : ℤ) : atom W a |b| = atom W a b := by
  rcases abs_choice b with h | h <;> simp only [h, atom_neg_right]

lemma atom_even (a b : ℤ) : atom W (2 * a) (2 * b) = W (a + b) * W (a - b) := by
  simp_rw [atom, ← mul_add, ← mul_sub, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma atom_odd (a b : ℤ) : atom W (2 * a + 1) (2 * b + 1) = W (a + b + 1) * W (a - b) := by
  simp_rw [atom, add_add_add_comm _ (1 : ℤ), ← two_mul, ← mul_add, add_sub_add_comm, sub_self,
    add_zero, ← mul_sub, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma map_atom (a b : ℤ) : f (atom W a b) = atom (f ∘ W) a b := by
  simp_rw [atom, map_mul, Function.comp]

/-- The elliptic relator `ERₐ(a, b, c, d)` obtained by a change of variables in `ER(p, q, r, s)`
(see `IsEllipticNet.rel_eq` and `IsEllipticNet.atomRel_eq`). Note that this is defined in terms of
elliptic atoms, and hence should only be used when `a`, `b`, `c`, and `d` have the same parity. -/
def atomRel (a b c d : ℤ) : R :=
  atom W a b * atom W c d - atom W a c * atom W b d + atom W a d * atom W b c

@[simp]
lemma atomRel_same₁₂ (a b c : ℤ) : atomRel W a a b c = W a * W 0 * atom W b c := by
  grind only [atomRel, atom_same]

variable {W} in
@[simp]
lemma atomRel_same₁₃ (neg : W.Odd) (a b c : ℤ) : atomRel W a b a c = W a * W 0 * atom W c b := by
  grind only [atomRel, atom_same, neg_atom]

variable {W} in
@[simp]
lemma atomRel_same₁₄ (neg : W.Odd) (a b c : ℤ) : atomRel W a b c a = W a * W 0 * atom W b c := by
  grind only [atomRel, atom_same, neg_atom]

@[simp]
lemma atomRel_same₂₃ (a b c : ℤ) : atomRel W a b b c = W b * W 0 * atom W a c := by
  grind only [atomRel, atom_same, neg_atom]

variable {W} in
@[simp]
lemma atomRel_same₂₄ (neg : W.Odd) (a b c : ℤ) : atomRel W a b c b = W b * W 0 * atom W c a := by
  grind only [atomRel, atom_same, neg_atom]

@[simp]
lemma atomRel_same₃₄ (a b c : ℤ) : atomRel W a b c c = W c * W 0 * atom W a b := by
  grind only [atomRel, atom_same]

variable {W} in
lemma neg_atomRel₁₂ (neg : W.Odd) (a b c d : ℤ) : -atomRel W a b c d = atomRel W b a c d := by
  grind only [atomRel, neg_atom]

variable {W} in
lemma neg_atomRel₂₃ (neg : W.Odd) (a b c d : ℤ) : -atomRel W a b c d = atomRel W a c b d := by
  grind only [atomRel, neg_atom]

variable {W} in
lemma neg_atomRel₃₄ (neg : W.Odd) (a b c d : ℤ) : -atomRel W a b c d = atomRel W a b d c := by
  grind only [atomRel, neg_atom]

variable {W} in
@[simp]
lemma atomRel_neg₁ (neg : W.Odd) (a b c d : ℤ) : atomRel W (-a) b c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_left neg]

variable {W} in
@[simp]
lemma atomRel_neg₂ (neg : W.Odd) (a b c d : ℤ) : atomRel W a (-b) c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_left neg, atom_neg_right]

variable {W} in
@[simp]
lemma atomRel_neg₃ (neg : W.Odd) (a b c d : ℤ) : atomRel W a b (-c) d = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_left neg, atom_neg_right]

@[simp]
lemma atomRel_neg₄ (a b c d : ℤ) : atomRel W a b c (-d) = atomRel W a b c d := by
  simp_rw [atomRel, atom_neg_right]

variable {W} in
lemma atomRel_neg (neg : W.Odd) (a b c d : ℤ) :
    atomRel W (-a) (-b) (-c) (-d) = atomRel W a b c d := by
  rw [atomRel_neg₁ neg, atomRel_neg₂ neg, atomRel_neg₃ neg, atomRel_neg₄]

variable {W} in
@[simp]
lemma atomRel_abs₁ (neg : W.Odd) (a b c d : ℤ) : atomRel W |a| b c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_left neg]

variable {W} in
@[simp]
lemma atomRel_abs₂ (neg : W.Odd) (a b c d : ℤ) : atomRel W a |b| c d = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_left neg, atom_abs_right]

variable {W} in
@[simp]
lemma atomRel_abs₃ (neg : W.Odd) (a b c d : ℤ) : atomRel W a b |c| d = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_left neg, atom_abs_right]

@[simp]
lemma atomRel_abs₄ (a b c d : ℤ) : atomRel W a b c |d| = atomRel W a b c d := by
  simp_rw [atomRel, atom_abs_right]

variable {W} in
lemma atomRel_abs (neg : W.Odd) (a b c d : ℤ) : atomRel W |a| |b| |c| |d| = atomRel W a b c d := by
  rw [atomRel_abs₁ neg, atomRel_abs₂ neg, atomRel_abs₃ neg, atomRel_abs₄]

lemma atomRel_avg_sub {a b c d : ℤ} (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) :
    atomRel W ((a + b + c + d) / 2 - d) ((a + b + c + d) / 2 - c) ((a + b + c + d) / 2 - b)
      ((a + b + c + d) / 2 - a) = atomRel W a b c d := by
  simp_rw [add_assoc <| a + b, atomRel, atom, sub_add_sub_comm, ← two_mul]
  repeat rw [Int.mul_ediv_cancel'] <;> grind

/-- The even elliptic relator `ERₐ(2 * m + 2, 2 * m - 2, 2, 0)` for all `m ∈ ℤ`. -/
lemma atomRel_even (m : ℤ) : atomRel W (2 * m + 2) (2 * m - 2) 2 0 = W (2 * m) * W 2 * W 1 ^ 2 -
    W (m - 1) ^ 2 * W m * W (m + 2) + W (m - 2) * W m * W (m + 1) ^ 2 := by
  grind only [atomRel, atom]

/-- The odd elliptic relator `ERₐ(2 * m + 2, 2 * m, 2, 0)` for all `m ∈ ℤ`. -/
lemma atomRel_odd (m : ℤ) : atomRel W (2 * m + 2) (2 * m) 2 0 =
    W (2 * m + 1) * W 1 ^ 3 - W (m + 2) * W m ^ 3 + W (m - 1) * W (m + 1) ^ 3 := by
  grind only [atomRel, atom]

lemma atom_mul_atomRel (a b c d e f : ℤ) {u v w x y z : R} (h : u + v + w + x + y + z = 0) :
    (u + v) * atom W a b * atomRel W c d e f - (u + w) * atom W a c * atomRel W b d e f +
    (u + x) * atom W a d * atomRel W b c e f - (u + y) * atom W a e * atomRel W b c d f +
    (u + z) * atom W a f * atomRel W b c d e + (v + w) * atom W b c * atomRel W a d e f -
    (v + x) * atom W b d * atomRel W a c e f + (v + y) * atom W b e * atomRel W a c d f -
    (v + z) * atom W b f * atomRel W a c d e + (w + x) * atom W c d * atomRel W a b e f -
    (w + y) * atom W c e * atomRel W a b d f + (w + z) * atom W c f * atomRel W a b d e +
    (x + y) * atom W d e * atomRel W a b c f - (x + z) * atom W d f * atomRel W a b c e +
    (y + z) * atom W e f * atomRel W a b c d = 0 := by
  simp only [atomRel]
  grind only

variable {W} in
lemma atomRel_perm (odd : W.Odd) (σ : Equiv.Perm <| Fin 4) (a b c d : ℤ) :
    σ.sign • atomRel W (![a, b, c, d] <| σ 0) (![a, b, c, d] <| σ 1) (![a, b, c, d] <| σ 2)
      (![a, b, c, d] <| σ 3) = atomRel W a b c d := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ x y _ _ => fin_cases x <;> fin_cases y <;> simp [Equiv.swap_apply_def] <;>
      grind only [neg_atomRel₁₂, neg_atomRel₂₃, neg_atomRel₃₄, smul_neg]

variable {W} in

lemma atomRel_of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, atomRel W (2 * m + 2) (2 * m - 2) 2 0 = 0)
    (odd : ∀ m : ℤ, atomRel W (2 * m + 2) (2 * m) 2 0 = 0) {a b c d : ℤ}
    (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) : atomRel W a b c d = 0 := by
  wlog _ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d generalizing a b c d with h
  · exact atomRel_abs neg .. ▸ h (parity.map _ <| by grind) <| by simp
  wlog _ : d ≤ c ∧ c ≤ b ∧ b ≤ a generalizing a b c d with h
  · rw [← atomRel_perm neg (sortDescInt ![a, b, c, d]) a b c d, smul_eq_zero_iff_eq]
    refine h (parity.perm (Equiv.Perm.ofFn_comp_perm _ ![a, b, c, d]).symm .symm) ?_ ?_
    · split_ands <;> apply (fun i ↦ by fin_cases i <;> simp <;> omega : 0 ≤ ![a, b, c, d])
    · split_ands <;> exact antitone_sortDescInt _ <| by decide
  wlog _ : d < c ∧ c < b ∧ b < a
  · rcases (by omega : a = b ∨ b = c ∨ c = d) with rfl | rfl | rfl <;>
      simp [pow_mem two 3 |>.right (W 0) <| by grind only [atomRel_same₂₃, atom, odd 1]]
  replace parity : a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2 := by grind
  induction hn : 4 * a + b + c + d using @Int.strongRec 0 generalizing a b c d with
  | lt => omega
  | ge _ _ ih =>
    replace ih (a b c d : ℤ) := (@ih (4 * a + b + c + d) · a b c d)
    wlog _ : c = a % 2 + 2
    · have ha : atom W (a % 2 + 2) (a % 2) ∈ R⁰ := by grind only [atom, mul_mem]
      exact ha.left _ <| by grind (splitImp := true) [atom_same, atomRel_same₃₄,
        atomRel.eq_def W a b c, @atom_mul_atomRel R _ W a b c (max d <| a % 2 + 2)
          (min d <| a % 2 + 2) (a % 2) 0 0 0 (-1) 0 1 <| by norm_num1, = (ih)]
    wlog _ : a = b + 2
    · grind (splitImp := true) (splitIndPred := true) [=_ atomRel_neg₄, @atomRel_avg_sub R _ W a b c d <| by grind, = (ih)]
    grind [odd (b / 2), atomRel_neg₄ W a b c d, atomRel_avg_sub W (by simp) |>.trans (even (a / 2))]


/-- The elliptic relator `ER(p, q, r, s)`. -/
def rel (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r - W (p + r + s) * W (p - r) * W (q + s) * W q +
    W (q + r + s) * W (q - r) * W (p + s) * W p

lemma rel_eq (p q r s : ℤ) : rel W p q r s = atomRel W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [rel, atomRel, atom, add_add_add_comm _ s, add_assoc _ s, ← two_mul, ← mul_add,
    add_sub_add_comm, add_sub_assoc, sub_self, add_zero, ← mul_sub,
    Int.mul_tdiv_cancel_left _ two_ne_zero, mul_comm <| _ * W p, mul_assoc]

lemma atomRel_two_mul (a b c d : ℤ) :
    atomRel W (2 * a) (2 * b) (2 * c) (2 * d) = rel W (a - d) (b - d) (c - d) (2 * d) := by
  simp_rw [rel_eq, mul_sub, sub_add_cancel]

lemma atomRel_eq {a b c d : ℤ} (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) :
    atomRel W a b c d = rel W ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d := by
  grind [rel_eq]

variable {W} in
@[simp]
lemma rel_neg (neg : W.Odd) (p q r s : ℤ) : rel W (-p) (-q) (-r) (-s) = rel W p q r s := by
  simp_rw [rel_eq, mul_neg, ← neg_add, atomRel_neg neg]

/-- The even elliptic relator `ER(m + 1, m - 1, 1, 0)`. -/
lemma rel_even (m : ℤ) : rel W (m + 1) (m - 1) 1 0 = W (2 * m) * W 2 * W 1 ^ 2 -
    W (m - 1) ^ 2 * W m * W (m + 2) + W (m - 2) * W m * W (m + 1) ^ 2 := by
  grind only [rel]

/-- The odd elliptic relator `ER(m + 1, m, 1, 0)`. -/
lemma rel_odd (m : ℤ) : rel W (m + 1) m 1 0 =
    W (2 * m + 1) * W 1 ^ 3 - W (m + 2) * W m ^ 3 + W (m - 1) * W (m + 1) ^ 3 := by
  grind only [rel]

lemma map_rel (p q r s : ℤ) : f (rel W p q r s) = rel (f ∘ W) p q r s := by
  simp_rw [rel, map_add, map_sub, map_mul, Function.comp]

/-- An elliptic net. -/
def IsEllipticNetWard : Prop :=
  ∀ p q r s : ℤ, rel W p q r s = 0

namespace IsEllipticNetWard

variable {W}

lemma isEllipticSequence : IsEllipticNetWard W →
    (∀ p q r : ℤ, rel W p q r 0 = 0) := fun h p q r => h p q r 0

protected lemma smul (h : IsEllipticNetWard W) (x : R) : IsEllipticNetWard (x • W) :=
  fun p q r s ↦ by grind [rel, h p q r s, Pi.smul_apply, smul_eq_mul]

protected lemma comp (h : IsEllipticNetWard W) (f : F) : IsEllipticNetWard (f ∘ W) :=
  fun _ _ _ _ ↦ by rw [← map_rel, h, map_zero]

theorem of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, rel W (m + 1) (m - 1) 1 0 = 0) (odd : ∀ m : ℤ, rel W (m + 1) m 1 0 = 0) :
    IsEllipticNetWard W := fun _ _ _ _ ↦ by
  simp_rw [rel_eq] at *
  apply atomRel_of_even_odd <;> grind

end IsEllipticNetWard

lemma atomRel_of_even_odd_cond1 {a b c d : ℤ}
    (hrel : -(atom W a b * atomRel W c (2 + a % 2) (a % 2) d) +
      atom W a c * atomRel W b (2 + a % 2) (a % 2) d +
      atom W a (a % 2) * atomRel W b c (2 + a % 2) d -
      atom W a d * atomRel W b c (2 + a % 2) (a % 2) -
      atom W b (2 + a % 2) * atomRel W a c (a % 2) d +
      atom W c (2 + a % 2) * atomRel W a b (a % 2) d +
      atom W (2 + a % 2) (a % 2) * atomRel W a b c d -
      atom W (2 + a % 2) d * atomRel W a b c (a % 2) = 0)
    (h1 : atomRel W c (2 + a % 2) (a % 2) d = 0)
    (h2 : atomRel W b (2 + a % 2) (a % 2) d = 0)
    (h3 : atomRel W b c (2 + a % 2) d = 0)
    (h4 : atomRel W b c (2 + a % 2) (a % 2) = 0)
    (h5 : atomRel W a c (a % 2) d = 0)
    (h6 : atomRel W a b (a % 2) d = 0)
    (h7 : atomRel W a b c (a % 2) = 0) :
    atom W (a % 2 + 2) (a % 2) * atomRel W a b c d = 0 := by
  grind only



section NormEDSWard

variable {b c d : R}

lemma normEDS_atomRel_even (m : ℤ) :
    atomRel (normEDS b c d) (2 * m + 2) (2 * m - 2) 2 0 = 0 := by
  simp [atomRel_even, normEDS_even]

lemma normEDS_atomRel_odd (m : ℤ) :
    atomRel (normEDS b c d) (2 * m + 2) (2 * m) 2 0 = 0 := by
  simp [atomRel_odd, normEDS_odd]

lemma normEDS_rel_even (m : ℤ) : rel (normEDS b c d) (m + 1) (m - 1) 1 0 = 0 := by
  simp [rel_even, normEDS_even]

lemma normEDS_rel_odd (m : ℤ) : rel (normEDS b c d) (m + 1) m 1 0 = 0 := by
  simp [rel_odd, normEDS_odd]

end NormEDSWard


section XMem

lemma X_mem_nonZeroDivisors : (X : R[X]) ∈ R[X]⁰ := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro p hp
    apply mul_X_pow_eq_zero (n := 1)
    simpa [X_mul] using hp
  · intro p hp
    apply mul_X_pow_eq_zero (n := 1)
    simpa using hp

end XMem


section NormEDSIsEllipticNetWard

open Polynomial in
/-- The canonical normalised EDS is an elliptic net. -/
theorem normEDS_isEllipticNetWard {b c d : R} : IsEllipticNetWard (normEDS b c d) := by
  suffices h : IsEllipticNetWard (_root_.normEDS (X : R[X]) (C c) (C d)) by
    convert h.comp (evalRingHom b)
    simp_rw [Function.comp_def, map_normEDS, coe_evalRingHom, eval_X, eval_C]
  apply IsEllipticNetWard.of_even_odd (normEDS_neg X _ _) (by simp)
    (by simpa using (X_mem_nonZeroDivisors (R := R)))
    normEDS_rel_even normEDS_rel_odd

end NormEDSIsEllipticNetWard


section EDSIdentityWard

variable {b c d : R}

theorem normEDS_isEllipticSequence (p q r : ℤ) :
    rel (normEDS b c d) p q r 0 = 0 :=
  normEDS_isEllipticNetWard p q r 0

theorem edsIdentity_normEDS (m n : ℤ) :
    EDSIdentity b c d m n := by
  have h := normEDS_isEllipticNetWard (b := b) (c := c) (d := d) m n 1 0
  simp only [rel, add_zero, sub_zero, normEDS_one, one_mul, mul_one, one_pow] at h
  unfold EDSIdentity
  linear_combination h

end EDSIdentityWard

end Imscribing.Millennium.BSDEDS.Ward
