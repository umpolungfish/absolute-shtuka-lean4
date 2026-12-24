import Imscribing.Millennium.BSD_DualFrameClosure
import Imscribing.Millennium.BSD_W11a1_KernelCount
import Imscribing.Millennium.BSD_OddTorsion

/-!
# W11a1 Hasse bound from the Frobenius kernel-card identity

The kernel-counting axiom `W11a1_kernelCount` is reduced here to the single
explicit identity

  `Nat.card ker(mΦ + n) = p*m^2 + t_p*m*n + n^2`   (`¬ p ∣ n`),

for `Φ = frobPoint` on the mod-`p` fiber of `11a1` over the algebraic
closure.  Given that identity at a prime `p ≠ 11`:

* `W11a1_hasse_t_of_kerCard` gives `t_p^2 ≤ 4p` (by
  `BSDDualFrameClosure.hasse_of_frob_kernel_card`);
* `W11a1_kernelCount_of_kerCard` gives `W11a1_kernelCount` at `p`, using
  `t_p^2 ≠ 4p` for prime `p`.

The case `(m, n) = (1, -1)` of the identity is proved in the repo
(`frobLinearCombo_one_neg_one_ker_card`); the general case is the
degree formula `deg(mΦ + n) = p*m^2 + t_p*m*n + n^2` for the Frobenius
endomorphism, i.e. the Tate-module determinant identity.  No Tate-module
or Weil-pairing API exists in Mathlib at the time of writing, so that
identity is carried as the explicit hypothesis `hcard` below; everything
downstream of it is axiom-free.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open scoped Classical

open Imscribing.Millennium.BSDDualFrameClosure

/-- Good reduction of `11a1` over the algebraic closure of `𝔽_p`, `p ≠ 11`:
    the discriminant `-11` remains nonzero. -/
theorem W11a1_baseChange_isElliptic (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11) :
    ((W11a1_int.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic := by
  have h1 : ((-11 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (CharP.intCast_eq_zero_iff (ZMod p) p (-11)).mp h
    have h2 : p ∣ 11 := by
      have h3 : (p : ℤ) ∣ (11 : ℤ) := dvd_neg.mp hdvd
      exact_mod_cast h3
    have h4 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num)).mp h2
    exact hp11 h4
  have h2 : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((-11 : ℤ) : ZMod p) ≠ 0 :=
    fun h => h1 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (by simpa using h))
  have hp0 : ((W11a1_int.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, W11a1_int_Δ] using h2
  exact ⟨isUnit_iff_ne_zero.mpr hp0⟩

/-- No natural square equals `4p` for prime `p`. -/
theorem nat_sq_ne_four_mul_prime {p : ℕ} (hp : p.Prime) (s : ℕ) :
    s * s ≠ 4 * p := by
  intro h
  have heven : Even (s * s) := by rw [h]; exact ⟨2 * p, by ring⟩
  have hs_even : Even s := by
    rcases (Nat.even_mul.mp heven) with h1 | h1
    · exact h1
    · exact h1
  obtain ⟨r, hr⟩ := hs_even
  have hrp : r * r = p := by
    have h2 : (2 * r) * (2 * r) = 4 * p := by
      have : s = 2 * r := by omega
      rw [this] at h
      exact h
    have h3 : (2 * r) * (2 * r) = 4 * (r * r) := by ring
    omega
  have hdvd : p ∣ r := by
    have h4 : p ∣ r ^ 2 := by rw [pow_two]; exact hrp.symm ▸ dvd_refl p
    exact hp.dvd_of_dvd_pow h4
  obtain ⟨q, hq⟩ := hdvd
  rw [hq] at hrp
  have h6 : p * (q * q) = 1 := by
    apply Nat.mul_left_cancel hp.pos
    show p * (p * (q * q)) = p * 1
    linear_combination hrp
  have h8 : p ∣ 1 := ⟨q * q, h6.symm⟩
  exact hp.ne_one (Nat.dvd_one.mp h8)

/-- No integer square equals `4p` for prime `p`. -/
theorem int_sq_ne_four_mul_prime {p : ℕ} (hp : p.Prime) (t : ℤ) :
    t * t ≠ 4 * (p : ℤ) := by
  intro h
  have h2 : t.natAbs * t.natAbs = 4 * p := by
    have h3 := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h3
  exact nat_sq_ne_four_mul_prime hp t.natAbs h2

/-- Hasse bound for `11a1` at `p ≠ 11` from the Frobenius kernel-card
    identity at `p`. -/
theorem W11a1_hasse_t_of_kerCard (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11)
    (hcard : ∀ m n : ℤ, ¬ (p : ℤ) ∣ n →
      ((Nat.card (@frobLinearCombo W11a1_int p _
        (W11a1_baseChange_isElliptic p hp11) m n).ker : ℕ) : ℤ) =
        (p : ℤ) * m ^ 2 + (frobeniusTraceAtPrime W11a1_int p) * m * n + n ^ 2) :
    ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
  haveI := W11a1_baseChange_isElliptic p hp11
  exact hasse_of_frob_kernel_card W11a1_int p hcard

/-- Kernel counting at `p ≠ 11` from the Frobenius kernel-card identity
    at `p`: the Hasse bound is strict since `t_p^2 = 4p` is impossible
    for prime `p`, so the degree form is positive definite. -/
theorem W11a1_kernelCount_of_kerCard (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11)
    (hcard : ∀ m n : ℤ, ¬ (p : ℤ) ∣ n →
      ((Nat.card (@frobLinearCombo W11a1_int p _
        (W11a1_baseChange_isElliptic p hp11) m n).ker : ℕ) : ℤ) =
        (p : ℤ) * m ^ 2 + (frobeniusTraceAtPrime W11a1_int p) * m * n + n ^ 2)
    (α : QuadElt) (hα : α ≠ (0, 0)) :
    1 ≤ quadNorm (frobeniusTraceAtPrime W11a1_int p) ((p : ℤ)) α := by
  have hle_real := W11a1_hasse_t_of_kerCard p hp11 hcard
  have hle : (frobeniusTraceAtPrime W11a1_int p) * (frobeniusTraceAtPrime W11a1_int p)
      ≤ 4 * (p : ℤ) := by
    have h2 := hle_real
    rw [pow_two] at h2
    exact_mod_cast h2
  have hne := int_sq_ne_four_mul_prime (Fact.out : p.Prime)
    (frobeniusTraceAtPrime W11a1_int p)
  have hlt : (frobeniusTraceAtPrime W11a1_int p) * (frobeniusTraceAtPrime W11a1_int p)
      < 4 * (p : ℤ) := lt_of_le_of_ne hle hne
  exact quadNorm_pos_of_disc_neg (by exact_mod_cast (Fact.out : p.Prime).pos) hlt α hα

/-- The kernel-card identity at `(m, n) = (1, -1)`, from
    `frobLinearCombo_one_neg_one_ker_card`. -/
theorem W11a1_kerCard_one_neg_one (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11) :
    ((Nat.card (@frobLinearCombo W11a1_int p _
      (W11a1_baseChange_isElliptic p hp11) (1 : ℤ) (-1 : ℤ)).ker : ℕ) : ℤ) =
      (p : ℤ) * (1 : ℤ) ^ 2 + (frobeniusTraceAtPrime W11a1_int p) * (1 : ℤ) * (-1 : ℤ)
        + (-1 : ℤ) ^ 2 := by
  haveI := W11a1_baseChange_isElliptic p hp11
  exact frobLinearCombo_one_neg_one_ker_card W11a1_int p

/-- Eichler-Shimura for `11a1` with `W11a1_kernelCount` replaced by the
    Frobenius kernel-card identity at every good prime.  No axioms beyond
    the three displayed inputs. -/
theorem W11a1_eichler_shimura_of_congruence_and_kerCard
    (h_cong : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      (c11 p : ZMod p) = (frobeniusTraceAtPrime W11a1_int p : ZMod p))
    (h_a : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      ((c11 p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ))
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11), ∀ m n : ℤ, ¬ (p : ℤ) ∣ n →
      ((Nat.card (@frobLinearCombo W11a1_int p _
        (W11a1_baseChange_isElliptic p hp11) m n).ker : ℕ) : ℤ) =
        (p : ℤ) * m ^ 2 + (frobeniusTraceAtPrime W11a1_int p) * m * n + n ^ 2) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n :=
  W11a1_eichler_shimura_of_congruence_and_hasse h_cong h_a
    (fun p _ hp11 => W11a1_hasse_t_of_kerCard p hp11 (hcard p hp11))

/-- The kernel-card identity at `m = 0`, `n = ±ℓ`, from `#E[ℓ] = ℓ²`:
    `ker(±ℓ • id) = E[ℓ]`.  This discharges `hcard` at `(0, ±ℓ)` for every
    prime `ℓ ≠ p` (via `card_three_torsion_baseChange` at `ℓ = 3` and
    `BSDOddTorsion.card_ell_torsion_baseChange` at `ℓ ≥ 5`). -/
theorem frobLinearCombo_zero_ker_card_of_card_torsion (M : WeierstrassCurve ℤ) (p : ℕ)
    [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    {l : ℕ} (hl : 0 < l)
    (hE : Nat.card {P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point // (l : ℕ) • P = 0} = l ^ 2)
    {n : ℤ} (hn : n = (l : ℤ) ∨ n = -(l : ℤ)) :
    ((Nat.card (frobLinearCombo M p 0 n).ker : ℕ) : ℤ) =
      (p : ℤ) * (0 : ℤ) ^ 2 + (frobeniusTraceAtPrime M p) * (0 : ℤ) * n + n ^ 2 := by
  have hlin : frobLinearCombo M p 0 n = n • AddMonoidHom.id _ := by
    ext P
    simp [frobLinearCombo]
  have hker : ∀ P : ((M.map (Int.castRingHom (ZMod p))).baseChange
        (AlgebraicClosure (ZMod p))).toAffine.Point,
      P ∈ (n • AddMonoidHom.id _).ker ↔ (l : ℕ) • P = 0 := by
    intro P
    rw [AddMonoidHom.mem_ker]
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
    rcases hn with rfl | rfl
    · exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    · constructor
      · intro h
        have h2 : ((l : ℕ) : ℤ) • P = 0 := by
          rw [← neg_eq_zero]
          simpa using h
        exact_mod_cast h2
      · intro h
        have h2 : ((l : ℕ) : ℤ) • P = 0 := by exact_mod_cast h
        simp [h2]
  have e : (frobLinearCombo M p 0 n).ker ≃
      {P : ((M.map (Int.castRingHom (ZMod p))).baseChange
        (AlgebraicClosure (ZMod p))).toAffine.Point // (l : ℕ) • P = 0} :=
    { toFun := fun x => ⟨x.1, (hker x.1).mp (by
        obtain ⟨P, hP⟩ := x
        have hx0 : (frobLinearCombo M p 0 n) P = 0 := AddMonoidHom.mem_ker.mp hP
        rw [hlin] at hx0
        exact AddMonoidHom.mem_ker.mpr hx0)⟩
      invFun := fun x => ⟨x.1, by rw [hlin]; exact (hker x.1).mpr x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [Nat.card_congr e, hE]
  rcases hn with rfl | rfl <;> simp

/-- The kernel-card identity for `11a1` at `(0, ±3)` (`p ≠ 2, 3, 11`). -/
theorem W11a1_kerCard_zero_three (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) {n : ℤ} (hn : n = (3 : ℤ) ∨ n = -(3 : ℤ)) :
    ((Nat.card (@frobLinearCombo W11a1_int p _
      (W11a1_baseChange_isElliptic p hp11) 0 n).ker : ℕ) : ℤ) =
      (p : ℤ) * (0 : ℤ) ^ 2 + (frobeniusTraceAtPrime W11a1_int p) * (0 : ℤ) * n + n ^ 2 := by
  haveI := W11a1_baseChange_isElliptic p hp11
  apply frobLinearCombo_zero_ker_card_of_card_torsion W11a1_int p (l := 3) (by norm_num) _ hn
  have h := Imscribing.Millennium.BSDThreeTorsion.card_three_torsion_baseChange
    W11a1_int p hp2 hp3
  norm_num at h ⊢
  exact h

/-- The kernel-card identity for `11a1` at `(0, ±ell)` for prime `ell ≥ 5`
    (`p ≠ 2, 3, 11, ell`). -/
theorem W11a1_kerCard_zero_ell (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) {ell : ℕ} (hell5 : 5 ≤ ell) (hellprime : ell.Prime)
    (hpell : p ≠ ell) {n : ℤ} (hn : n = (ell : ℤ) ∨ n = -(ell : ℤ)) :
    ((Nat.card (@frobLinearCombo W11a1_int p _
      (W11a1_baseChange_isElliptic p hp11) 0 n).ker : ℕ) : ℤ) =
      (p : ℤ) * (0 : ℤ) ^ 2 + (frobeniusTraceAtPrime W11a1_int p) * (0 : ℤ) * n + n ^ 2 := by
  haveI := W11a1_baseChange_isElliptic p hp11
  apply frobLinearCombo_zero_ker_card_of_card_torsion W11a1_int p (l := ell) (by omega) _ hn
  exact Imscribing.Millennium.BSDOddTorsion.card_ell_torsion_baseChange
    W11a1_int p hp2 hp3 hell5 hellprime hpell

end Imscribing.Millennium.TrilatticeBSD
