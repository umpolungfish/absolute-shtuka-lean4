import Imscribing.Millennium.BSD_DivisionEval

open Polynomial

namespace Imscribing.Millennium.BSDEDS

variable {R : Type*} [CommRing R] (b c d : R)

/-- The elliptic divisibility sequence identity (Ward) for `normEDS`:
    `W_{m+n} W_{m-n} = W_{m+1} W_{m-1} W_n² − W_{n+1} W_{n-1} W_m²`. -/
def EDSIdentity (m n : ℤ) : Prop :=
  normEDS b c d (m + n) * normEDS b c d (m - n) =
    normEDS b c d (m + 1) * normEDS b c d (m - 1) * (normEDS b c d n) ^ 2 -
      normEDS b c d (n + 1) * normEDS b c d (n - 1) * (normEDS b c d m) ^ 2

lemma eds_zero_right (m : ℤ) : EDSIdentity b c d m 0 := by
  unfold EDSIdentity
  have h2 : normEDS b c d (-1 : ℤ) = -1 := by
    rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, normEDS_neg, normEDS_one]
  simp only [add_zero, sub_zero, zero_add, zero_sub, normEDS_zero, normEDS_one, h2]
  ring

lemma eds_zero_left (n : ℤ) : EDSIdentity b c d 0 n := by
  unfold EDSIdentity
  have h1 : normEDS b c d (-n) = -normEDS b c d n := normEDS_neg b c d n
  have h2 : normEDS b c d (-1 : ℤ) = -1 := by
    rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, normEDS_neg, normEDS_one]
  simp only [zero_add, zero_sub, normEDS_zero, normEDS_one, h1, h2]
  ring

lemma eds_one_left (n : ℤ) : EDSIdentity b c d 1 n := by
  unfold EDSIdentity
  have h1 : normEDS b c d (1 - n) = -normEDS b c d (n - 1) := by
    rw [show (1 - n) = -(n - 1) by ring, normEDS_neg]
  simp only [show ((1 : ℤ) - 1) = 0 by norm_num, normEDS_zero, normEDS_one, h1,
    show (1 + n) = n + 1 by ring]
  ring

lemma eds_one_right (m : ℤ) : EDSIdentity b c d m 1 := by
  unfold EDSIdentity
  simp

/-- Smallest nontrivial instance `m = 4, n = 2`, from `normEDS_even` at `m = 3`. -/
lemma eds_four_two : EDSIdentity b c d 4 2 := by
  have hE3 := normEDS_even b c d 3
  norm_num at hE3
  unfold EDSIdentity
  norm_num
  linear_combination hE3

lemma eds_neg_left (m n : ℤ) :
    EDSIdentity b c d (-m) n ↔ EDSIdentity b c d m n := by
  constructor <;> intro h <;> unfold EDSIdentity at h ⊢ <;>
    simp only [show (-m + n) = -(m - n) by ring, show (-m - n) = -(m + n) by ring,
      show (-m + 1) = -(m - 1) by ring, show (-m - 1) = -(m + 1) by ring,
      normEDS_neg] at h ⊢ <;>
    linear_combination h

lemma eds_neg_right (m n : ℤ) :
    EDSIdentity b c d m (-n) ↔ EDSIdentity b c d m n := by
  constructor <;> intro h <;> unfold EDSIdentity at h ⊢ <;>
    simp only [show (m + -n) = m - n by ring, show (m - -n) = m + n by ring,
      show (-n + 1) = -(n - 1) by ring, show (-n - 1) = -(n + 1) by ring,
      normEDS_neg] at h ⊢ <;>
    linear_combination h

lemma eds_swap (m n : ℤ) :
    EDSIdentity b c d n m ↔ EDSIdentity b c d m n := by
  constructor <;> intro h <;> unfold EDSIdentity at h ⊢ <;>
    simp only [show (n - m) = -(m - n) by ring, show (n + m) = m + n by ring,
      normEDS_neg] at h ⊢ <;>
    linear_combination -h

theorem edsIdentity_all_of_nat
    (h : ∀ m n : ℕ, EDSIdentity b c d (m : ℤ) (n : ℤ)) (m n : ℤ) :
    EDSIdentity b c d m n := by
  have key : ∀ z : ℤ, z = (z.natAbs : ℤ) ∨ z = -((z.natAbs : ℤ)) := by
    intro z
    by_cases hz : 0 ≤ z
    · left
      exact (Int.natAbs_of_nonneg hz).symm
    · right
      have h1 := Int.natAbs_of_nonneg (show 0 ≤ -z by omega)
      rw [Int.natAbs_neg] at h1
      omega
  rcases key m with hm | hm <;> rcases key n with hn | hn <;> rw [hm, hn]
  · exact h _ _
  · exact (eds_neg_right b c d _ _).mpr (h _ _)
  · exact (eds_neg_left b c d _ _).mpr (h _ _)
  · exact (eds_neg_left b c d _ _).mpr ((eds_neg_right b c d _ _).mpr (h _ _))

end Imscribing.Millennium.BSDEDS
