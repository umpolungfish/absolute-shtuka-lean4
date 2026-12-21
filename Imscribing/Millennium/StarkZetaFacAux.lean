module
public import Mathlib
public import Imscribing.Millennium.StarkClassNumberField
public import Imscribing.Millennium.StarkIdealCountCore
public import Imscribing.Millennium.StarkIdealCountKD
public import Imscribing.Millennium.SIC_D2048_StarkCharacter

@[expose] public section

open NumberField Polynomial RingOfIntegers
open scoped ArithmeticFunction.zeta
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkIdealCountCore
open Imscribing.Millennium.StarkIdealCountKD
open Imscribing.Millennium.StarkCharacterD2048

noncomputable section
namespace Imscribing.Millennium.StarkZetaFacAux

/-- The Kronecker character (con / .) as a function. -/
def chiF (d : ℕ) : ℤ := jacobiSym (d : ℤ) con

theorem chiF_mul (m n : ℕ) : chiF (m * n) = chiF m * chiF n := by
  unfold chiF
  rw [show ((m * n : ℕ) : ℤ) = ((m : ℤ) * (n : ℤ)) from by push_cast; ring]
  rw [jacobiSym.mul_left]

theorem chiF_zero : chiF 0 = 0 := by
  unfold chiF
  rw [Nat.cast_zero, jacobiSym.zero_left (by norm_num [con])]

theorem chiF_one : chiF 1 = 1 := by
  unfold chiF
  rw [Nat.cast_one, jacobiSym.one_left]

theorem chiF_pow (p x : ℕ) : chiF (p ^ x) = (chiF p) ^ x := by
  induction x with
  | zero => simp [chiF_one]
  | succ x ih =>
    rw [pow_succ, pow_succ, chiF_mul, ih]

/-- χ packaged as an ArithmeticFunction. -/
def chiAF : ArithmeticFunction ℤ := ⟨chiF, chiF_zero⟩

theorem chiAF_mult : chiAF.IsMultiplicative := by
  refine ⟨chiF_one, ?_⟩
  intro m n _
  exact chiF_mul m n

theorem chiAF_apply (n : ℕ) : chiAF n = chiF n := rfl

/-- The ideal count, zeroed at 0 to fit the multiplicative-function convention. -/
def cntAF : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else (idealCnt F n : ℤ), rfl⟩

theorem cntAF_apply (n : ℕ) :
    cntAF n = if n = 0 then 0 else (idealCnt F n : ℤ) := rfl

theorem cntAF_mult : cntAF.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · rw [cntAF_apply, if_neg (by norm_num : ¬ (1 : ℕ) = 0), idealCnt_one, Nat.cast_one]
  · intro m n hm hn hcop
    rw [cntAF_apply, if_neg (mul_ne_zero hm hn), cntAF_apply, if_neg hm, cntAF_apply,
      if_neg hn, idealCnt_mul m n hcop, Nat.cast_mul]

theorem cntAF_apply_pos {n : ℕ} (hn : 0 < n) : cntAF n = (idealCnt F n : ℤ) := by
  rw [cntAF_apply, if_neg (ne_of_gt hn)]

theorem chiZeta_apply {n : ℕ} :
    (chiAF * (↑ζ : ArithmeticFunction ℤ)) n = ∑ d ∈ n.divisors, chiF d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  rfl

/-- Prime-power reduction: given the prime-power counts, the full divisor formula holds. -/
theorem idealCnt_eq_sum_chi (hPP : ∀ p : ℕ, p.Prime → ∀ i : ℕ,
    (idealCnt F (p ^ i) : ℤ) = ∑ x ∈ Finset.range (i + 1), (chiF p) ^ x) :
    ∀ n : ℕ, 0 < n → (idealCnt F n : ℤ) = ∑ d ∈ n.divisors, chiF d := by
  have hmultχ : chiAF.IsMultiplicative := chiAF_mult
  have hmultζ : ((↑ζ : ArithmeticFunction ℤ)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hmult : (chiAF * (↑ζ : ArithmeticFunction ℤ)).IsMultiplicative := hmultχ.mul hmultζ
  have hmultc : cntAF.IsMultiplicative := cntAF_mult
  have hPP' : ∀ p i : ℕ, p.Prime →
      (chiAF * (↑ζ : ArithmeticFunction ℤ)) (p ^ i) = cntAF (p ^ i) := by
    intro p i hp
    have hz := chiZeta_apply (n := p ^ i)
    rw [hz, Nat.sum_divisors_prime_pow hp]
    have hfe : ∀ x ∈ Finset.range (i + 1), chiF (p ^ x) = (chiF p) ^ x := fun x _ =>
      chiF_pow p x
    rw [Finset.sum_congr rfl hfe, ← hPP p hp i, cntAF_apply,
      if_neg (pow_ne_zero i hp.ne_zero)]
  intro n hn
  have hEq := (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (chiAF * (↑ζ : ArithmeticFunction ℤ)) hmult cntAF hmultc).2 (fun p i hp => hPP' p i hp)
  rw [← cntAF_apply_pos hn, ← hEq]
  exact chiZeta_apply

/-- For an odd prime `p` dividing the discriminant (ramified case), the count of
    ideals of norm `p ^ i` is `1`, matching `sum (chiF p)^x` with `chiF p = 0`. -/
theorem idealCnt_pow_ramified {p : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hdvd : p ∣ con) (i : ℕ) :
    (idealCnt F (p ^ i) : ℤ) = ∑ x ∈ Finset.range (i + 1), (chiF p) ^ x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpodd
    norm_num at hpodd
  have hpz : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.two_le)
  have h4nz : ((4 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h2d : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2d) hp.two_le)
  set t : ZMod p := ((2 : ℕ) : ZMod p)⁻¹ with htdef
  have h2t : ((2 : ℕ) : ZMod p) * t = 1 := by
    rw [htdef]
    exact mul_inv_cancel₀ hpz
  have hcon0 : ((con : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff con p).mpr hdvd
  have h4c : ((4 : ℕ) : ZMod p) * ((1047551 : ℤ) : ZMod p) = -1 := by
    have h419 : ((4190205 : ℕ) : ZMod p)
        = ((4 : ℕ) : ZMod p) * ((1047551 : ℤ) : ZMod p) + 1 := by norm_num
    have h0 : ((4190205 : ℕ) : ZMod p) = 0 := by
      rw [show ((4190205 : ℕ) : ZMod p) = ((con : ℕ) : ZMod p) from by norm_num [con]]
      exact hcon0
    exact eq_neg_of_add_eq_zero_left (by rw [← h419, h0])
  have htc : t * t = -((1047551 : ℤ) : ZMod p) := by
    have e1 : ((4 : ℕ) : ZMod p) * (t * t) = 1 := by
      rw [show ((4 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p) from by norm_num]
      rw [mul_mul_mul_comm, h2t]
      rw [mul_one]
    have e2 : ((4 : ℕ) : ZMod p) * (-((1047551 : ℤ) : ZMod p)) = 1 := by
      rw [mul_neg, h4c, neg_neg]
    exact mul_left_cancel₀ h4nz (e1.trans e2.symm)
  have hchi : chiF p = 0 := by
    unfold chiF
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro hgc
    have hdvdg : p ∣ (p : ℤ).gcd con := Nat.dvd_gcd (dvd_refl p) hdvd
    rw [hgc] at hdvdg
    exact absurd (Nat.dvd_one.mp hdvdg) (ne_of_gt hp.one_lt)
  have hzero : ∀ j : ℕ, ∑ x ∈ Finset.range (j + 1), ((0 : ℤ) ^ (x : ℕ)) = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      simp [ih]
  have hkey : (X - C t) ^ 2 = X ^ 2 - (((2 : ℕ) : ZMod p) * t) • X + C (t * t) := by
    rw [Nat.cast_two, two_mul, add_smul, pow_two, sub_mul, mul_sub X X (C t),
      mul_sub (C t) X (C t), sub_sub_eq_add_sub, mul_comm X (C t), C_mul',
      ← Polynomial.C_mul]
    ring
  have hpoly : (X - C t) ^ 2 = map (Int.castRingHom (ZMod p)) minPolyOmega := by
    rw [hkey, h2t, htc, map_neg]
    simp only [minPolyOmega, one_smul, Int.coe_castRingHom, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    ring
  have hirr : Irreducible (X - C t) := Polynomial.irreducible_X_sub_C t
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) minPolyOmega) = Multiset.replicate 2 (X - C t) := by
    rw [← hpoly]
    rw [hirr.normalizedFactors_pow 2]
    rw [(Polynomial.monic_X_sub_C t).normalize_eq_self]
  have hmem : (X - C t) ∈ RingOfIntegers.monicFactorsMod omegaO p := by
    have hR' : (X - C t) ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := by
      rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_replicate]
      exact ⟨by norm_num, rfl⟩
    exact hR'
  have hs : ∀ R ∈ RingOfIntegers.monicFactorsMod omegaO p, R = X - C t := by
    intro R hR
    have hR' : R ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := hR
    rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_replicate] at hR'
    exact hR'.2
  have hres' : ((idealCnt F (p ^ i) : ℕ) : ℤ) = 1 := by
    rw [show ((idealCnt F (p ^ i) : ℕ) : ℤ)
          = ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = p ^ i} : ℕ) : ℤ) from rfl,
      idealCnt_pow_single (K := F) hp omegaO exponent_omegaO_eq_one hmem hs i,
      Polynomial.natDegree_X_sub_C]
    simp
  rw [hchi, hzero i]
  exact hres'

/-- Sum of `(-1) ^ x` over `range (i + 1)`. -/
theorem sum_neg_one_pow_eq (i : ℕ) :
    ∑ x ∈ Finset.range (i + 1), ((-1 : ℤ) ^ x) = if 2 ∣ i then 1 else 0 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hdvd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr h
      have hnot : ¬ 2 ∣ (n + 1) := by
        intro hd
        rw [Nat.dvd_iff_mod_eq_zero] at hd
        omega
      have hpow : (-1 : ℤ) ^ n = 1 := by
        have hk : 2 * (n / 2) = n := by
          have := Nat.div_add_mod n 2
          omega
        obtain ⟨k, hk2⟩ : ∃ k, n = 2 * k := ⟨n / 2, hk.symm⟩
        subst hk2
        rw [pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
      rw [if_pos hdvd, if_neg hnot, pow_succ, hpow]
      norm_num
    · have hdvd : 2 ∣ (n + 1) := by
        have hn2 : (n + 1) % 2 = 0 := by omega
        exact Nat.dvd_iff_mod_eq_zero.mpr hn2
      have hnot : ¬ 2 ∣ n := fun hd => by
        rw [Nat.dvd_iff_mod_eq_zero] at hd
        omega
      have hpow : (-1 : ℤ) ^ n = -1 := by
        have hk : 2 * (n / 2) + 1 = n := by
          have := Nat.div_add_mod n 2
          omega
        obtain ⟨k, hk2⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, hk.symm⟩
        subst hk2
        rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, pow_one]
        norm_num
      rw [if_neg hnot, if_pos hdvd, pow_succ, hpow]
      norm_num

/-- Over a field, a degree-2 polynomial with no roots is irreducible. -/
theorem irreducible_of_natDegree_eq_two_no_roots {F : Type*} [Field F] (f : F[X])
    (hf : f.natDegree = 2) (hroot : ∀ x : F, f.eval x ≠ 0) : Irreducible f := by
  have hne : f ≠ 0 := by
    intro h
    rw [h] at hf
    simp at hf
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [Polynomial.isUnit_iff_degree_eq_zero] at hu
    have hd : f.degree = (f.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hne
    rw [hf] at hd
    rw [hd] at hu
    norm_num at hu
  · by_contra hcon
    push_neg at hcon
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_mul] at hab
      rw [hab] at hf
      simp at hf
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [mul_zero] at hab
      rw [hab] at hf
      simp at hf
    have hda := Polynomial.natDegree_mul ha0 hb0
    have hua : 1 ≤ a.natDegree := by
      rcases Nat.eq_zero_or_pos a.natDegree with h | h
      · have hdeg : a.degree = (a.natDegree : WithBot ℕ) :=
          Polynomial.degree_eq_natDegree ha0
        rw [h] at hdeg
        exact absurd (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg) hcon.1
      · exact h
    have hub : 1 ≤ b.natDegree := by
      rcases Nat.eq_zero_or_pos b.natDegree with h | h
      · have hdeg : b.degree = (b.natDegree : WithBot ℕ) :=
          Polynomial.degree_eq_natDegree hb0
        rw [h] at hdeg
        exact absurd (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg) hcon.2
      · exact h
    have h2 : a.natDegree + b.natDegree = 2 := by
      rw [← hda, ← hab, hf]
    have hda1 : a.natDegree = 1 := by omega
    have hdb1 : b.natDegree = 1 := by omega
    obtain ⟨a', b', hbform⟩ :=
      Polynomial.exists_eq_X_add_C_of_natDegree_le_one (hdb1.le)
    have ha'ne : a' ≠ 0 := by
      intro h
      rw [h] at hbform
      rw [hbform] at hdb1
      simp at hdb1
    have hrootb : eval (a'⁻¹ * (-b')) b = 0 := by
      rw [hbform]
      simp [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      field_simp
      ring
    have hrootf : eval (a'⁻¹ * (-b')) f = 0 := by
      rw [hab, Polynomial.eval_mul, hrootb, mul_zero]
    exact hroot _ hrootf

/-- The quadratic character at 2: since `con ≡ 5 (mod 8)`, `chiF 2 = -1`. -/
theorem chiF_two_eq_neg_one : chiF 2 = -1 := by
  unfold chiF
  rw [Nat.cast_ofNat, jacobiSym.at_two (by norm_num : Odd con),
    ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num [con]

/-- For p = 2 (inert, since con ≡ 5 mod 8): count of ideals of norm `2 ^ i`. -/
theorem idealCnt_pow_two_inert (i : ℕ) :
    (idealCnt F (2 ^ i) : ℤ) = ∑ x ∈ Finset.range (i + 1), (chiF 2) ^ x := by
  have hchi : chiF 2 = -1 := chiF_two_eq_neg_one
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  have hnegX : -(X : Polynomial (ZMod 2)) = X := by
    ext i
    rw [Polynomial.coeff_neg, Polynomial.coeff_X]
    by_cases h1 : i = 1
    · subst h1
      simp [hneg1]
    · simp [h1]
  have h2m : map (Int.castRingHom (ZMod 2)) minPolyOmega = X ^ 2 + X + C 1 := by
    simp only [minPolyOmega, Int.coe_castRingHom, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X]
    have hc : ((1047551 : ℤ) : ZMod 2) = -1 := by decide
    rw [sub_eq_add_neg, sub_eq_add_neg, hnegX, hc, map_neg, neg_neg]
  have hnd : (X ^ 2 + X + C 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    have h1 : (X ^ 2 + X : Polynomial (ZMod 2)).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (show (X : Polynomial (ZMod 2)).natDegree < (X ^ 2).natDegree from by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; norm_num),
        Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (show (C 1 : Polynomial (ZMod 2)).natDegree < (X ^ 2 + X).natDegree from by
        simp [Polynomial.natDegree_C, h1])]
    exact h1
  have hnoro : ∀ r : ZMod 2, eval r (X ^ 2 + X + C 1) ≠ 0 := by
    intro r
    have hval : r = ((r.val : ℕ) : ZMod 2) :=
      ((ZMod.natCast_val r).trans (ZMod.cast_id 2 r)).symm
    rcases Nat.eq_zero_or_pos r.val with h | h
    · rw [hval, h]
      simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    · have h1 : r.val = 1 := by have := ZMod.val_lt r; omega
      rw [hval, h1]
      simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      decide
  have hirr : Irreducible (X ^ 2 + X + C 1 : Polynomial (ZMod 2)) :=
    irreducible_of_natDegree_eq_two_no_roots _ hnd hnoro
  have hmonic : (X ^ 2 + X + C 1 : Polynomial (ZMod 2)).Monic := by
    rw [add_assoc]
    exact Polynomial.monic_X_pow_add (by rw [Polynomial.degree_X_add_C]; norm_num)
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 2)) minPolyOmega) =
      Multiset.replicate 1 (X ^ 2 + X + C 1 : Polynomial (ZMod 2)) := by
    rw [h2m, ← pow_one (X ^ 2 + X + C 1 : Polynomial (ZMod 2)),
      hirr.normalizedFactors_pow 1, hmonic.normalize_eq_self, pow_one]
  have hmem : (X ^ 2 + X + C 1 : Polynomial (ZMod 2)) ∈
      RingOfIntegers.monicFactorsMod omegaO 2 := by
    have hR' : (X ^ 2 + X + C 1 : Polynomial (ZMod 2)) ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod 2)) (minpoly ℤ omegaO))).toFinset := by
      rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_replicate]
      exact ⟨by norm_num, rfl⟩
    exact hR'
  have hs : ∀ R ∈ RingOfIntegers.monicFactorsMod omegaO 2,
      R = (X ^ 2 + X + C 1 : Polynomial (ZMod 2)) := by
    intro R hR
    have hR' : R ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod 2)) (minpoly ℤ omegaO))).toFinset := hR
    rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_replicate] at hR'
    exact hR'.2
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [hchi, show ((idealCnt F (2 ^ i) : ℕ) : ℤ)
        = ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 2 ^ i} : ℕ) : ℤ) from rfl,
    idealCnt_pow_single (K := F) (by norm_num : (2 : ℕ).Prime) omegaO
      exponent_omegaO_eq_one hmem hs i, hnd]
  rw [sum_neg_one_pow_eq i]
  simp

/-- For an odd prime `p` with `chiF p = -1` (inert): count of ideals of norm `p ^ i`
    is `1` if `2 ∣ i`, else `0`. -/
theorem idealCnt_pow_inert {p : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hchi : chiF p = -1) (i : ℕ) :
    (idealCnt F (p ^ i) : ℤ) = ∑ x ∈ Finset.range (i + 1), (chiF p) ^ x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hflip : jacobiSym ((con : ℕ) : ℤ) p = chiF p := by
    unfold chiF
    rw [jacobiSym.quadratic_reciprocity_one_mod_four
      (by norm_num [con] : con % 4 = 1) (Nat.odd_iff.mpr hpodd)]
  have hns : ¬ IsSquare (((con : ℕ) : ℤ) : ZMod p) :=
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp (hflip ▸ hchi)
  have hnoro : ∀ r : ZMod p,
      eval r (X ^ 2 - X - C ((1047551 : ℤ) : ZMod p)) ≠ 0 := by
    intro r hr
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    have hu : r ^ 2 - r = ((1047551 : ℤ) : ZMod p) := sub_eq_zero.mp hr
    apply hns
    refine ⟨2 * r - 1, ?_⟩
    have hsq : (2 * r - 1) * (2 * r - 1) = 4 * (r ^ 2 - r) + 1 := by ring
    rw [hsq, hu]
    push_cast
    norm_num [con]
  have hmap : map (Int.castRingHom (ZMod p)) minPolyOmega
      = X ^ 2 - X - C ((1047551 : ℤ) : ZMod p) := by
    simp only [minPolyOmega, Int.coe_castRingHom, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  have hnd : (map (Int.castRingHom (ZMod p)) minPolyOmega).natDegree = 2 := by
    rw [hmap]
    have hq : natDegree (-X - C ((1047551 : ℤ) : ZMod p)) < 2 := by
      have h1 : natDegree (-X - C ((1047551 : ℤ) : ZMod p))
          = natDegree (X + C ((1047551 : ℤ) : ZMod p)) := by
        rw [← neg_add', Polynomial.natDegree_neg]
      have h2 := Polynomial.natDegree_add_le (X : (ZMod p)[X])
        (C ((1047551 : ℤ) : ZMod p))
      simp only [Polynomial.natDegree_X, Polynomial.natDegree_C] at h2
      rw [h1]
      omega
    have hX2 : natDegree (X ^ 2 : (ZMod p)[X]) = 2 := Polynomial.natDegree_X_pow 2
    have hlt : natDegree (-X - C ((1047551 : ℤ) : ZMod p))
        < natDegree (X ^ 2 : (ZMod p)[X]) := by
      rw [hX2]
      exact hq
    rw [show (X ^ 2 - X - C ((1047551 : ℤ) : ZMod p) : (ZMod p)[X])
        = X ^ 2 + (-X - C ((1047551 : ℤ) : ZMod p)) from by ring]
    exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hX2
  have hnoro' : ∀ r : ZMod p,
      eval r (map (Int.castRingHom (ZMod p)) minPolyOmega) ≠ 0 := by
    intro r hr
    rw [hmap] at hr
    exact hnoro r hr
  have hirr : Irreducible (map (Int.castRingHom (ZMod p)) minPolyOmega) :=
    irreducible_of_natDegree_eq_two_no_roots _ hnd hnoro'
  have hmonic' : (map (Int.castRingHom (ZMod p)) minPolyOmega).Monic :=
    minPolyOmega_monic.map (Int.castRingHom (ZMod p))
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) minPolyOmega) =
      Multiset.replicate 1 (map (Int.castRingHom (ZMod p)) minPolyOmega) := by
    rw [← pow_one (map (Int.castRingHom (ZMod p)) minPolyOmega),
      hirr.normalizedFactors_pow 1, hmonic'.normalize_eq_self, pow_one]
  have hmem : (map (Int.castRingHom (ZMod p)) minPolyOmega) ∈
      RingOfIntegers.monicFactorsMod omegaO p := by
    have hR' : (map (Int.castRingHom (ZMod p)) minPolyOmega) ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := by
      rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_replicate]
      exact ⟨by norm_num, rfl⟩
    exact hR'
  have hs : ∀ R ∈ RingOfIntegers.monicFactorsMod omegaO p,
      R = (map (Int.castRingHom (ZMod p)) minPolyOmega) := by
    intro R hR
    have hR' : R ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := hR
    rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_replicate] at hR'
    exact hR'.2
  rw [hchi, show ((idealCnt F (p ^ i) : ℕ) : ℤ)
        = ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = p ^ i} : ℕ) : ℤ) from rfl,
    idealCnt_pow_single (K := F) hp omegaO exponent_omegaO_eq_one hmem hs i, hnd]
  rw [sum_neg_one_pow_eq i]
  simp

/-- For an odd prime `p` with `chiF p = 1` (split): count of ideals of norm `p ^ i`
is `i + 1`. -/
theorem idealCnt_pow_split {p : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hchi : chiF p = 1) (i : ℕ) :
    (idealCnt F (p ^ i) : ℤ) = ∑ x ∈ Finset.range (i + 1), (chiF p) ^ x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpodd
    norm_num at hpodd
  have hpz : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.two_le)
  have h4nz : ((4 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h2d : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2d) hp.two_le)
  have hflip : jacobiSym ((con : ℕ) : ℤ) p = chiF p := by
    unfold chiF
    rw [jacobiSym.quadratic_reciprocity_one_mod_four
      (by norm_num [con] : con % 4 = 1) (Nat.odd_iff.mpr hpodd)]
  have hsqr : IsSquare (((con : ℕ) : ℤ) : ZMod p) :=
    ZMod.isSquare_of_jacobiSym_eq_one (hflip ▸ hchi)
  obtain ⟨s0, hs0⟩ := hsqr
  set t : ZMod p := ((2 : ℕ) : ZMod p)⁻¹ with htdef
  have h2t : ((2 : ℕ) : ZMod p) * t = 1 := by
    rw [htdef]
    exact mul_inv_cancel₀ hpz
  have h4t : t * t * ((4 : ℕ) : ZMod p) = 1 := by
    rw [mul_comm (t * t) ((4 : ℕ) : ZMod p),
      show ((4 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p) from by norm_num]
    rw [mul_mul_mul_comm, h2t]
    rw [mul_one]
  set r : ZMod p := (1 + s0) * t with hrdef
  set s : ZMod p := (1 - s0) * t with hsdef
  have hrs : r + s = 1 := by
    rw [hrdef, hsdef, add_mul]
    have e : 1 * t + s0 * t + (1 - s0) * t = t + t := by ring
    rw [e, ← two_mul, ← Nat.cast_two, h2t]
  have hcon4 : ((4190205 : ℕ) : ZMod p)
      = ((4 : ℕ) : ZMod p) * ((1047551 : ℤ) : ZMod p) + 1 := by norm_num
  have hsub : 1 - (((con : ℕ) : ℤ) : ZMod p)
      = -(((4 : ℕ) : ZMod p) * ((1047551 : ℤ) : ZMod p)) := by
    have h1 : (((con : ℕ) : ℤ) : ZMod p) = ((4190205 : ℕ) : ZMod p) := by norm_num [con]
    rw [h1, hcon4]
    ring
  have hrs' : r * s = -((1047551 : ℤ) : ZMod p) := by
    rw [hrdef, hsdef]
    have e1 : (1 + s0) * t * ((1 - s0) * t) = (1 - s0 * s0) * (t * t) := by ring
    rw [e1, ← hs0]
    have hmul : (1 - (((con : ℕ) : ℤ) : ZMod p)) * (t * t) * ((4 : ℕ) : ZMod p)
        = -((1047551 : ℤ) : ZMod p) * ((4 : ℕ) : ZMod p) := by
      rw [mul_assoc, h4t, mul_one, hsub, neg_mul]
      ring
    exact mul_right_cancel₀ h4nz hmul
  have hrsn : r ≠ s := by
    intro h
    have h0 : r - s = 0 := by rw [h, sub_self]
    rw [hrdef, hsdef] at h0
    have e1 : (1 + s0) * t - (1 - s0) * t = s0 * (((2 : ℕ) : ZMod p) * t) := by ring
    rw [e1, h2t, mul_one] at h0
    rw [h0, mul_zero] at hs0
    have hdvd : p ∣ con := by
      have h0' : ((con : ℕ) : ZMod p) = 0 := by
        rw [← Int.cast_natCast]
        exact hs0
      exact (ZMod.natCast_eq_zero_iff con p).mp h0'
    have hchi0 : chiF p = 0 := by
      unfold chiF
      rw [jacobiSym.eq_zero_iff]
      exact ⟨by norm_num [con], by
        intro hgc
        have hdvdg : p ∣ (p : ℤ).gcd con := Nat.dvd_gcd (dvd_refl p) hdvd
        rw [hgc] at hdvdg
        exact absurd (Nat.dvd_one.mp hdvdg) (ne_of_gt hp.one_lt)⟩
    rw [hchi0] at hchi
    norm_num at hchi
  have hQ12 : (X - C r : (ZMod p)[X]) ≠ X - C s := by
    intro h
    have h2 : C r = C s := by
      calc C r = X - (X - C r) := by ring
        _ = X - (X - C s) := by rw [h]
        _ = C s := by ring
    exact hrsn (Polynomial.C_inj.mp h2)
  have hkey : (X - C r) * (X - C s) = X ^ 2 - (C r + C s) * X + C r * C s := by
    rw [mul_sub, sub_mul, sub_mul, sub_sub_eq_add_sub]
    ring
  have hmap : map (Int.castRingHom (ZMod p)) minPolyOmega
      = X ^ 2 - X - C ((1047551 : ℤ) : ZMod p) := by
    simp only [minPolyOmega, Int.coe_castRingHom, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  have hCX : (C r + C s : (ZMod p)[X]) = 1 := by
    rw [← Polynomial.C_add, hrs, Polynomial.C_1]
  have hCprod : (C r * C s : (ZMod p)[X]) = -C ((1047551 : ℤ) : ZMod p) := by
    rw [← Polynomial.C_mul, hrs', map_neg]
  have hpoly : (X - C r) * (X - C s) = map (Int.castRingHom (ZMod p)) minPolyOmega := by
    rw [hkey, hCX, one_mul, hCprod, hmap]
    ring
  have h1' : map (Int.castRingHom (ZMod p)) minPolyOmega = (X - C r) * (X - C s) := by
    rw [hpoly]
  have hm1 : (X - C r : (ZMod p)[X]).Monic := Polynomial.monic_X_sub_C r
  have hm2 : (X - C s : (ZMod p)[X]).Monic := Polynomial.monic_X_sub_C s
  have hnz1 : (X - C r : (ZMod p)[X]) ≠ 0 := hm1.ne_zero
  have hnz2 : (X - C s : (ZMod p)[X]) ≠ 0 := hm2.ne_zero
  have hi1 : Irreducible (X - C r : (ZMod p)[X]) := Polynomial.irreducible_X_sub_C r
  have hi2 : Irreducible (X - C s : (ZMod p)[X]) := Polynomial.irreducible_X_sub_C s
  have hd1 : natDegree (X - C r : (ZMod p)[X]) = 1 := Polynomial.natDegree_X_sub_C r
  have hd2 : natDegree (X - C s : (ZMod p)[X]) = 1 := Polynomial.natDegree_X_sub_C s
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) minPolyOmega) = {X - C r} + {X - C s} := by
    rw [h1', UniqueFactorizationMonoid.normalizedFactors_mul hnz1 hnz2,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hi1,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hi2,
      hm1.normalize_eq_self, hm2.normalize_eq_self]
  have hQ1mem : (X - C r : (ZMod p)[X]) ∈ RingOfIntegers.monicFactorsMod omegaO p := by
    have hR' : (X - C r : (ZMod p)[X]) ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := by
      rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_add]
      exact Or.inl (Multiset.mem_singleton.mpr rfl)
    exact hR'
  have hQ2mem : (X - C s : (ZMod p)[X]) ∈ RingOfIntegers.monicFactorsMod omegaO p := by
    have hR' : (X - C s : (ZMod p)[X]) ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := by
      rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_add]
      exact Or.inr (Multiset.mem_singleton.mpr rfl)
    exact hR'
  have hsplit : ∀ R ∈ RingOfIntegers.monicFactorsMod omegaO p,
      R = (X - C r : (ZMod p)[X]) ∨ R = (X - C s : (ZMod p)[X]) := by
    intro R hR
    have hR' : R ∈
        (UniqueFactorizationMonoid.normalizedFactors
          (map (Int.castRingHom (ZMod p)) (minpoly ℤ omegaO))).toFinset := hR
    rw [minpoly_omegaO, hnf, Multiset.mem_toFinset, Multiset.mem_add] at hR'
    rcases hR' with h | h
    · exact Or.inl (Multiset.mem_singleton.mp h)
    · exact Or.inr (Multiset.mem_singleton.mp h)
  rw [show ((idealCnt F (p ^ i) : ℕ) : ℤ)
        = ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = p ^ i} : ℕ) : ℤ) from rfl,
    idealCnt_pow_double (K := F) hp omegaO exponent_omegaO_eq_one hQ1mem hQ2mem hQ12
      hsplit hd1 hd2 i, hchi]
  simp

/-- The prime-power counts across all cases: p = 2, odd ramified, odd inert, odd split. -/
theorem idealCnt_pow_char (p : ℕ) (hp : p.Prime) (i : ℕ) :
    (idealCnt F (p ^ i) : ℤ) = ∑ x ∈ Finset.range (i + 1), (chiF p) ^ x := by
  rcases hp.eq_two_or_odd with rfl | hpodd
  · exact idealCnt_pow_two_inert i
  · haveI : Fact p.Prime := ⟨hp⟩
    by_cases hdvd : p ∣ con
    · exact idealCnt_pow_ramified hp hpodd hdvd i
    · have hc : Nat.Coprime p con := hp.coprime_iff_not_dvd.mpr hdvd
      have hgc1 : (p : ℤ).gcd con = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
        exact hc
      rcases jacobiSym.eq_one_or_neg_one hgc1 with hchi | hchi
      · exact idealCnt_pow_split hp hpodd hchi i
      · exact idealCnt_pow_inert hp hpodd hchi i

/-- The divisor formula, unconditional. -/
theorem idealCnt_divisors {n : ℕ} (hn : 0 < n) :
    (idealCnt F n : ℤ) = ∑ d ∈ n.divisors, chiF d :=
  idealCnt_eq_sum_chi idealCnt_pow_char n hn

end Imscribing.Millennium.StarkZetaFacAux

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiAF_apply
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiAF_mult
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiF_mul
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiF_one
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiF_pow
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiF_two_eq_neg_one
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiF_zero
#print axioms Imscribing.Millennium.StarkZetaFacAux.chiZeta_apply
#print axioms Imscribing.Millennium.StarkZetaFacAux.cntAF_apply
#print axioms Imscribing.Millennium.StarkZetaFacAux.cntAF_apply_pos
#print axioms Imscribing.Millennium.StarkZetaFacAux.cntAF_mult
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_divisors
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_eq_sum_chi
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_pow_char
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_pow_inert
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_pow_ramified
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_pow_split
#print axioms Imscribing.Millennium.StarkZetaFacAux.idealCnt_pow_two_inert
#print axioms Imscribing.Millennium.StarkZetaFacAux.irreducible_of_natDegree_eq_two_no_roots
#print axioms Imscribing.Millennium.StarkZetaFacAux.sum_neg_one_pow_eq
