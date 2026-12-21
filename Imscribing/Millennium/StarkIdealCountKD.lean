module
public import Mathlib
public import Imscribing.Millennium.StarkClassNumberField
public import Imscribing.Millennium.SIC_D2048_StarkCharacter

@[expose] public section

open NumberField Polynomial RingOfIntegers
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkCharacterD2048

namespace Imscribing.Millennium.StarkIdealCountKD

theorem coe_aeval_omegaO (p : Polynomial ℤ) :
    (algebraMap (𝓞 F) F) (aeval omegaO p) = aeval omegaF p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, IsScalarTower.algebraMap_eq ℤ (𝓞 F) F]
  exact Polynomial.hom_eval₂ p (algebraMap ℤ (𝓞 F)) (algebraMap (𝓞 F) F) omegaO

theorem omegaO_isIntegral : IsIntegral ℤ omegaO :=
  ⟨minPolyOmega, minPolyOmega_monic, by
    have h := coe_aeval_omegaO minPolyOmega
    rw [minPolyOmega_eval] at h
    exact RingOfIntegers.coe_injective h⟩

theorem aeval_omegaO_minPolyOmega : aeval omegaO minPolyOmega = 0 := by
  have h := coe_aeval_omegaO minPolyOmega
  rw [minPolyOmega_eval] at h
  exact RingOfIntegers.coe_injective h

theorem omegaF_ne_algebraMap (q : ℚ) : omegaF ≠ algebraMap ℚ F q := by
  intro h
  have h0 : basisOmega.repr omegaF (0 : Fin 2) = basisOmega.repr (algebraMap ℚ F q) (0 : Fin 2) := by rw [h]
  rw [basisOmega_repr_omega_zero, basisOmega_repr_rat_zero] at h0
  have h1 : basisOmega.repr omegaF (1 : Fin 2) = basisOmega.repr (algebraMap ℚ F q) (1 : Fin 2) := by rw [h]
  rw [basisOmega_repr_omega_one, basisOmega_repr_rat_one] at h1
  norm_num at h1


theorem minPolyOmega_natDegree : minPolyOmega.natDegree = 2 := by
  unfold minPolyOmega
  rw [sub_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_add_C]
    exact Nat.lt_succ_self 1

theorem minpoly_omegaF : minpoly ℤ omegaF = minPolyOmega := by
  have hint := omegaF_isIntegral
  have hdvd : minpoly ℤ omegaF ∣ minPolyOmega :=
    minpoly.isIntegrallyClosed_dvd hint minPolyOmega_eval
  have hne : minPolyOmega ≠ 0 := by
    intro h
    have hm := minPolyOmega_monic
    rw [h] at hm
    simp at hm
  have hmonic : (minpoly ℤ omegaF).Monic := minpoly.monic hint
  have hdeg : (minpoly ℤ omegaF).natDegree = 2 := by
    have h1 : 0 < (minpoly ℤ omegaF).natDegree := minpoly.natDegree_pos hint
    have hle : (minpoly ℤ omegaF).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd hdvd hne).trans minPolyOmega_natDegree.le
    rcases Nat.lt_or_ge (minpoly ℤ omegaF).natDegree 2 with hlt | hge
    · exfalso
      have h1' : (minpoly ℤ omegaF).natDegree = 1 := by omega
      have hdeg1 : degree (minpoly ℤ omegaF) = ((1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), h1']
      have hshape0 : minpoly ℤ omegaF =
          C (minpoly ℤ omegaF).leadingCoeff * X + C ((minpoly ℤ omegaF).coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
      rw [hmonic.leadingCoeff, C_1, one_mul] at hshape0
      have hval : aeval omegaF (minpoly ℤ omegaF) = 0 := minpoly.aeval ℤ omegaF
      rw [hshape0, map_add, aeval_X, aeval_C] at hval
      have hval' : (algebraMap ℤ F) ((minpoly ℤ omegaF).coeff 0) =
          (algebraMap ℚ F) (((minpoly ℤ omegaF).coeff 0 : ℤ) : ℚ) := by
        rw [IsScalarTower.algebraMap_apply ℤ ℚ F]
        simp
      rw [hval'] at hval
      have key : omegaF = (algebraMap ℚ F) (-(((minpoly ℤ omegaF).coeff 0 : ℤ) : ℚ)) := by
        rw [map_neg, eq_neg_iff_add_eq_zero]
        exact hval
      exact omegaF_ne_algebraMap _ key
    · omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic minPolyOmega_monic hdvd
    (by rw [hdeg]; exact minPolyOmega_natDegree.le)).symm

theorem minpoly_omegaO : minpoly ℤ omegaO = minPolyOmega := by
  have hd1 : minpoly ℤ omegaO ∣ minPolyOmega :=
    minpoly.isIntegrallyClosed_dvd omegaO_isIntegral aeval_omegaO_minPolyOmega
  have hd2 : minPolyOmega ∣ minpoly ℤ omegaO := by
    have hval : aeval omegaF (minpoly ℤ omegaO) = 0 := by
      have h := congrArg (algebraMap (𝓞 F) F) (minpoly.aeval ℤ omegaO)
      rw [map_zero] at h
      exact (coe_aeval_omegaO _).symm.trans h
    rw [← minpoly_omegaF]
    exact minpoly.isIntegrallyClosed_dvd omegaF_isIntegral hval
  have hmonic : (minpoly ℤ omegaO).Monic := minpoly.monic omegaO_isIntegral
  exact Polynomial.eq_of_monic_of_associated hmonic minPolyOmega_monic
    (associated_of_dvd_dvd hd1 hd2)

theorem adjoin_omegaO_eq_top : Algebra.adjoin ℤ {omegaO} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, hab⟩ := exists_omegaCoords x
  have hxe : x = algebraMap ℤ (𝓞 F) a + algebraMap ℤ (𝓞 F) b * omegaO := by
    refine RingOfIntegers.coe_injective ?_
    have h1 : (algebraMap (𝓞 F) F) x = omegaCoords a b := hab
    rw [h1, omegaCoords, map_add, map_mul, IsScalarTower.algebraMap_apply ℤ (𝓞 F) F]
    rfl
  rw [hxe]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b)
      (Algebra.subset_adjoin (Set.mem_singleton omegaO)))

theorem exponent_omegaO_eq_one : RingOfIntegers.exponent omegaO = 1 :=
  RingOfIntegers.exponent_eq_one_iff.2 adjoin_omegaO_eq_top

open NumberField Polynomial RingOfIntegers Ideal
open scoped NumberField
open Imscribing.Millennium.StarkClassNumberField

section Count

variable (K : Type*) [Field K] [NumberField K]

/-- A prime ideal whose norm divides a power of the rational prime `p`
contains `(p : 𝓞 K)`. -/
theorem mem_prime_of_absNorm_dvd {p : ℕ} (hp : p.Prime) {k : ℕ}
    (Q : Ideal (𝓞 K)) (hQ : Q.IsPrime) (hd : Ideal.absNorm Q ∣ p ^ k) :
    (algebraMap ℤ (𝓞 K) p) ∈ Q := by
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    rw [Nat.pow_zero] at hd
    have h2 : Q = (⊤ : Ideal (𝓞 K)) := Ideal.absNorm_eq_one_iff.mp (Nat.dvd_one.mp hd)
    rw [h2]
    simp
  · obtain ⟨c, hc⟩ := hd
    have key : ((p : ℕ) : 𝓞 K) ^ k ∈ Q := by
      have e1 : ((p : ℕ) : 𝓞 K) ^ k = ((p ^ k : ℕ) : 𝓞 K) := (Nat.cast_pow _ _).symm
      rw [e1, hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem Q)
    have key' : (algebraMap ℤ (𝓞 K) p) ^ k ∈ Q := by
      rw [show (algebraMap ℤ (𝓞 K) p) = ((p : ℕ) : 𝓞 K) from
        map_natCast (algebraMap ℤ (𝓞 K)) p]
      exact key
    exact hQ.mem_of_pow_mem k key'

/-- A prime ideal containing `(p : 𝓞 K)` lies over `span {p}`. -/
theorem liesOver_of_mem {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 K)) (hQ : Q.IsPrime)
    (hm : (algebraMap ℤ (𝓞 K) p) ∈ Q) : Q.LiesOver (Ideal.span {(↑p : ℤ)}) := by
  have h2 : (Ideal.comap (algebraMap ℤ (𝓞 K)) Q).IsPrime := hQ.comap _
  have hmem : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) Q := Ideal.mem_comap.mpr hm
  rcases Ideal.isPrime_int_iff.mp h2 with hbot | ⟨q, hqp, hqeq⟩
  · exfalso
    rw [hbot] at hmem
    have hz : (p : ℤ) = 0 := (Submodule.mem_bot ℤ).mp hmem
    exact hp.ne_zero (by exact_mod_cast hz)
  · rw [hqeq, Ideal.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hq' : q ∣ p := by
      refine ⟨a.natAbs, ?_⟩
      have h2 : Int.natAbs ((p : ℕ) : ℤ) = Int.natAbs (((q : ℕ) : ℤ) * a) := by rw [ha]
      simp only [Int.natAbs_natCast, Int.natAbs_mul] at h2
      rw [h2, Nat.mul_comm]
    rcases hp.eq_one_or_self_of_dvd q hq' with h1 | h1
    · exact absurd h1 hqp.ne_one
    · rw [h1] at hqeq
      exact ⟨hqeq.symm⟩

/-- In the ideal monoid of a domain, associated ideals are equal. -/
theorem eq_of_associated_ideal {I J : Ideal (𝓞 K)} (h : Associated I J) : I = J := by
  obtain ⟨u, hu⟩ := h
  have hu1 : (u : Ideal (𝓞 K)) = ⊤ := by
    have h2 : (u : Ideal (𝓞 K)) * ((u⁻¹ : (Ideal (𝓞 K))ˣ) : Ideal (𝓞 K)) = 1 := by
      simp
    rw [Ideal.one_eq_top] at h2
    have hle : (u : Ideal (𝓞 K)) * ((u⁻¹ : (Ideal (𝓞 K))ˣ) : Ideal (𝓞 K)) ≤
        (u : Ideal (𝓞 K)) := Ideal.mul_le_left
    rw [h2] at hle
    exact top_le_iff.mp hle
  rw [hu1, Ideal.mul_top] at hu
  exact hu

theorem isPrime_of_mem_normalizedFactors {I Q : Ideal (𝓞 K)} (hne : I ≠ ⊥)
    (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors I) : Q.IsPrime :=
  (Ideal.mem_normalizedFactors_iff hne).mp hQ |>.1

/-- Every normalized factor of an ideal of norm `p ^ k` contains `(p : 𝓞 K)`. -/
theorem mem_prime_of_mem_normalizedFactors {p : ℕ} (hp : p.Prime) {k : ℕ}
    (I : Ideal (𝓞 K)) (hne : I ≠ ⊥) (hI : Ideal.absNorm I = p ^ k)
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    (algebraMap ℤ (𝓞 K) p) ∈ Q := by
  have hQdvd : Q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
  obtain ⟨J, hJ⟩ := hQdvd
  have hnorm : Ideal.absNorm Q ∣ p ^ k := by
    have h1 := congrArg Ideal.absNorm hJ
    rw [map_mul] at h1
    have h2 : Ideal.absNorm Q ∣ Ideal.absNorm I := ⟨Ideal.absNorm J, h1⟩
    rw [hI] at h2
    exact h2
  exact mem_prime_of_absNorm_dvd K hp Q (isPrime_of_mem_normalizedFactors K hne hQ) hnorm

/-- Classification lemma: if `P` is the unique prime over `p` with inertia degree
`f`, every ideal of norm `p ^ k` (k > 0) is a power of `P`. -/
theorem eq_pow_of_absNorm_eq_pow {p : ℕ} (hp : p.Prime)
    {f : ℕ} (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hmem : (algebraMap ℤ (𝓞 K) p) ∈ P)
    (hf : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) P = f)
    (huniq : ∀ Q : Ideal (𝓞 K), Q.IsPrime → (algebraMap ℤ (𝓞 K) p) ∈ Q → Q = P)
    {k : ℕ} (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = p ^ k) (hk : 0 < k) :
    ∃ c : ℕ, I = P ^ c ∧ f * c = k := by
  have hIne : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hI
    have hk0 : 0 < p ^ k := Nat.pow_pos hp.pos
    omega
  have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
    eq_of_associated_ideal K (UniqueFactorizationMonoid.prod_normalizedFactors hIne)
  have hAbsP : Ideal.absNorm P = p ^ f := by
    haveI hPover : P.LiesOver (Ideal.span {(↑p : ℤ)}) := liesOver_of_mem K hp P hP hmem
    have h1 := Ideal.absNorm_eq_pow_inertiaDeg' P hp
    rw [hf] at h1
    exact h1
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.pow_zero] at hAbsP
      exact absurd (Ideal.absNorm_eq_one_iff.mp hAbsP) hP.ne_top
    · exact h
  have hAll : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P := by
    intro Q hQ
    exact huniq Q (isPrime_of_mem_normalizedFactors K hIne hQ)
      (mem_prime_of_mem_normalizedFactors K hp I hIne hI hQ)
  have hnfeq : UniqueFactorizationMonoid.normalizedFactors I =
      Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card P :=
    Multiset.eq_replicate_of_mem hAll
  have hAbsI : Ideal.absNorm I =
      p ^ (f * (UniqueFactorizationMonoid.normalizedFactors I).card) := by
    have h1 : Ideal.absNorm I =
        (Multiset.map Ideal.absNorm
          (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
      rw [← map_multiset_prod, hprod]
    rw [h1, hnfeq, Multiset.map_replicate, Multiset.prod_replicate, hAbsP, pow_mul,
      Multiset.card_replicate]
  have hfc : f * (UniqueFactorizationMonoid.normalizedFactors I).card = k := by
    refine Nat.pow_right_injective (by have := hp.two_le; omega) ?_
    exact hAbsI.symm.trans hI
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors I).card, ?_, hfc⟩
  calc I = (UniqueFactorizationMonoid.normalizedFactors I).prod := hprod.symm
    _ = P ^ (UniqueFactorizationMonoid.normalizedFactors I).card := by
        rw [hnfeq, Multiset.prod_replicate, Multiset.card_replicate]

/-- Count for a single prime of inertia degree `f` over `p`:
the count of ideals of norm `p ^ k` is `1` if `f ∣ k`, else `0`. -/
theorem idealCnt_pow_unique {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hmem : (algebraMap ℤ (𝓞 K) p) ∈ P)
    (hf : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) P = f)
    (huniq : ∀ Q : Ideal (𝓞 K), Q.IsPrime → (algebraMap ℤ (𝓞 K) p) ∈ Q → Q = P)
    (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} = if f ∣ k then 1 else 0 := by
  have hAbsP : Ideal.absNorm P = p ^ f := by
    haveI hPover : P.LiesOver (Ideal.span {(↑p : ℤ)}) := liesOver_of_mem K hp P hP hmem
    have h1 := Ideal.absNorm_eq_pow_inertiaDeg' P hp
    rw [hf] at h1
    exact h1
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.pow_zero] at hAbsP
      exact absurd (Ideal.absNorm_eq_one_iff.mp hAbsP) hP.ne_top
    · exact h
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    rw [if_pos (Nat.dvd_zero f)]
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨(⊤ : Ideal (𝓞 K)), ?_⟩, fun y => ?_⟩
    · rw [Nat.pow_zero]
      exact Ideal.absNorm_eq_one_iff.mpr rfl
    · have hy : y.1 = (⊤ : Ideal (𝓞 K)) :=
        Ideal.absNorm_eq_one_iff.mp (by rw [y.2, Nat.pow_zero])
      exact Subtype.ext hy
  rcases Classical.em (f ∣ k) with hfk | hfk
  · obtain ⟨c, hc0⟩ := hfk
    rw [if_pos ⟨c, hc0⟩]
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨P ^ c, ?_⟩, fun Ival => ?_⟩
    · rw [map_pow, hAbsP, ← pow_mul, hc0]
    · obtain ⟨c', hcI, hfc'⟩ :=
        eq_pow_of_absNorm_eq_pow K hp P hP hmem hf huniq Ival.1 Ival.2 (by omega)
      have hcc : c' = c := by
        refine Nat.eq_of_mul_eq_mul_left hfpos ?_
        rw [hfc', hc0]
      refine Subtype.ext ?_
      rw [hcI, hcc]
  · rw [if_neg hfk]
    refine Nat.card_eq_zero.mpr (Or.inl (show IsEmpty
      {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} from ⟨fun Ival => ?_⟩))
    obtain ⟨c, hcI, hfc⟩ := eq_pow_of_absNorm_eq_pow K hp P hP hmem hf huniq Ival.1 Ival.2 hk
    exact hfk ⟨c, hfc.symm⟩

/-- Count for two distinct primes `A`, `B` of inertia degree `1` over `p`:
`k + 1` ideals of norm `p ^ k`. -/
theorem idealCnt_pow_two_primes {p : ℕ} (hp : p.Prime)
    (A B : Ideal (𝓞 K)) (hA : A.IsPrime) (hB : B.IsPrime)
    (hAmem : (algebraMap ℤ (𝓞 K) p) ∈ A) (hBmem : (algebraMap ℤ (𝓞 K) p) ∈ B)
    (hAB : A ≠ B)
    (hfA : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) A = 1)
    (hfB : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) B = 1)
    (huniq : ∀ Q : Ideal (𝓞 K), Q.IsPrime → (algebraMap ℤ (𝓞 K) p) ∈ Q → Q = A ∨ Q = B)
    (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} = k + 1 := by
  classical
  have hAbsA : Ideal.absNorm A = p := by
    haveI hAover : A.LiesOver (Ideal.span {(↑p : ℤ)}) := liesOver_of_mem K hp A hA hAmem
    have h1 := Ideal.absNorm_eq_pow_inertiaDeg' A hp
    rw [hfA, pow_one] at h1
    exact h1
  have hAbsB : Ideal.absNorm B = p := by
    haveI hBover : B.LiesOver (Ideal.span {(↑p : ℤ)}) := liesOver_of_mem K hp B hB hBmem
    have h1 := Ideal.absNorm_eq_pow_inertiaDeg' B hp
    rw [hfB, pow_one] at h1
    exact h1
  have hAne : A ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hAbsA
    have h2 : (0:ℕ) < p := hp.pos
    omega
  have hBne : B ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hAbsB
    have h2 : (0:ℕ) < p := hp.pos
    omega
  have hAirr : Irreducible A := ((Ideal.prime_iff_isPrime hAne).mpr hA).irreducible
  have hBirr : Irreducible B := ((Ideal.prime_iff_isPrime hBne).mpr hB).irreducible
  have hAanz : ∀ a : ℕ, A ^ a ≠ ⊥ := by
    intro a h
    have h1 : Ideal.absNorm (A ^ a) = p ^ a := by rw [map_pow, hAbsA]
    rw [h, Ideal.absNorm_bot] at h1
    have h2 : 0 < p ^ a := Nat.pow_pos hp.pos
    omega
  have hBanz : ∀ b : ℕ, B ^ b ≠ ⊥ := by
    intro b h
    have h1 : Ideal.absNorm (B ^ b) = p ^ b := by rw [map_pow, hAbsB]
    rw [h, Ideal.absNorm_bot] at h1
    have h2 : 0 < p ^ b := Nat.pow_pos hp.pos
    omega
  have hNorm : ∀ a b : ℕ, Ideal.absNorm (A ^ a * B ^ b) = p ^ (a + b) := by
    intro a b
    rw [map_mul, map_pow, map_pow, hAbsA, hAbsB, ← pow_add]
  have hnf : ∀ a b : ℕ, UniqueFactorizationMonoid.normalizedFactors (A ^ a * B ^ b) =
      Multiset.replicate a A + Multiset.replicate b B := by
    intro a b
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (hAanz a) (hBanz b),
      hAirr.normalizedFactors_pow, hBirr.normalizedFactors_pow,
      normalize_eq A, normalize_eq B]
  have key : ∀ (I : Ideal (𝓞 K)), Ideal.absNorm I = p ^ k → 0 < k →
      ∃ m : ℕ, m ≤ k ∧ I = A ^ m * B ^ (k - m) := by
    intro I hI hk
    have hIne : I ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at hI
      have h2 : 0 < p ^ k := Nat.pow_pos hp.pos
      omega
    have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
      eq_of_associated_ideal K (UniqueFactorizationMonoid.prod_normalizedFactors hIne)
    have hAll : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = A ∨ Q = B := by
      intro Q hQ
      exact huniq Q (isPrime_of_mem_normalizedFactors K hIne hQ)
        (mem_prime_of_mem_normalizedFactors K hp I hIne hI hQ)
    set m := Multiset.count A (UniqueFactorizationMonoid.normalizedFactors I) with hm
    set n := Multiset.count B (UniqueFactorizationMonoid.normalizedFactors I) with hn
    have hnfeq : UniqueFactorizationMonoid.normalizedFactors I =
        Multiset.replicate m A + Multiset.replicate n B := by
      refine Multiset.ext.mpr fun X => ?_
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      rcases eq_or_ne X A with rfl | hXA
      · rcases eq_or_ne X B with rfl | hXB
        · exact absurd rfl hAB
        · rw [← hm, if_pos rfl, if_neg (Ne.symm hXB), add_zero]
      · rcases eq_or_ne X B with rfl | hXB
        · rw [← hn, if_neg (Ne.symm hXA), if_pos rfl, zero_add]
        · have h0 : Multiset.count X
              (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
            refine Multiset.count_eq_zero.mpr fun hmem => ?_
            rcases hAll X hmem with h1 | h1
            · exact hXA h1
            · exact hXB h1
          rw [h0, if_neg (Ne.symm hXA), if_neg (Ne.symm hXB), add_zero]
    have hAbsI : Ideal.absNorm I = p ^ (m + n) := by
      have h1 : Ideal.absNorm I =
          (Multiset.map Ideal.absNorm
            (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
        rw [← map_multiset_prod, hprod]
      rw [h1, hnfeq, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.map_replicate, Multiset.prod_replicate, Multiset.prod_replicate,
        hAbsA, hAbsB, ← pow_add]
    have hmk : m + n = k := by
      have h2 : p ^ (m + n) = p ^ k := by rw [← hAbsI, hI]
      exact Nat.pow_right_injective (Nat.Prime.two_le hp) h2
    refine ⟨m, by omega, ?_⟩
    have hnk : n = k - m := by omega
    have hI2 : I = A ^ m * B ^ n := by
      rw [← hprod, hnfeq, Multiset.prod_add, Multiset.prod_replicate,
        Multiset.prod_replicate]
    rw [hI2, hnk]
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨(⊤ : Ideal (𝓞 K)), ?_⟩, fun y => ?_⟩
    · rw [Nat.pow_zero]
      exact Ideal.absNorm_eq_one_iff.mpr rfl
    · have hy : y.1 = (⊤ : Ideal (𝓞 K)) :=
        Ideal.absNorm_eq_one_iff.mp (by rw [y.2, Nat.pow_zero])
      exact Subtype.ext hy
  · have hcnt : ∀ (a : ℕ), Multiset.count A
        (UniqueFactorizationMonoid.normalizedFactors (A ^ a * B ^ (k - a))) = a := by
      intro a
      rw [hnf, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate]
      simp [Ne.symm hAB]
    have heq : {a : ℕ // a ≤ k} ≃ Fin (k + 1) := {
      toFun := fun a => ⟨a.1, Nat.lt_succ_of_le a.2⟩
      invFun := fun f => ⟨f.1, Nat.lt_succ_iff.mp f.2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun f => by obtain ⟨f, hf⟩ := f; simp }
    refine Eq.trans ?_ (Eq.trans (Nat.card_congr heq) (Nat.card_fin (k + 1)))
    refine Nat.card_congr (Equiv.ofBijective
      (fun Ival : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} =>
        ⟨Multiset.count A (UniqueFactorizationMonoid.normalizedFactors Ival.1), ?_⟩) ⟨?_, ?_⟩)
    · obtain ⟨m, hm, hI1⟩ := key Ival.1 Ival.2 hk
      rw [hI1, hcnt m]
      exact hm
    · intro Ival Ival' h
      obtain ⟨m, hm1, hI1⟩ := key Ival.1 Ival.2 hk
      obtain ⟨m', hm1', hI1'⟩ := key Ival'.1 Ival'.2 hk
      have c1 : Multiset.count A (UniqueFactorizationMonoid.normalizedFactors Ival.1) = m := by
        rw [hI1, hcnt m]
      have c2 : Multiset.count A (UniqueFactorizationMonoid.normalizedFactors Ival'.1) = m' := by
        rw [hI1', hcnt m']
      have hm_eq : m = m' := by
        rw [← c1, ← c2]
        exact congrArg Subtype.val h
      refine Subtype.ext ?_
      rw [hI1, hI1', hm_eq]
    · rintro ⟨a, ha⟩
      refine ⟨⟨A ^ a * B ^ (k - a), ?_⟩, ?_⟩
      · rw [hNorm, Nat.add_sub_cancel' ha]
      · simp only [hcnt a]
end Count
section KD

variable {K : Type*} [Field K] [NumberField K]

/-- Kummer-Dedekind bridge: if the factorization of `minpoly ℤ θ` modulo `p`
into monic irreducibles consists of the single factor `Q`, then the number of
ideals of norm `p ^ k` is `if natDegree Q ∣ k then 1 else 0`. -/
theorem idealCnt_pow_single {p : ℕ} [Fact (Nat.Prime p)] (hp : p.Prime) (θ : 𝓞 K)
    (hexp : RingOfIntegers.exponent θ = 1)
    {Q : (ZMod p)[X]} (hQmem : Q ∈ RingOfIntegers.monicFactorsMod θ p)
    (hsingle : ∀ R ∈ RingOfIntegers.monicFactorsMod θ p, R = Q)
    (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = (p : ℕ) ^ k} =
      if natDegree Q ∣ k then 1 else 0 := by
  have hexp' : ¬ p ∣ RingOfIntegers.exponent θ := by
    rw [hexp]
    intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h2 := hp.one_lt
    omega
  have hP : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ :
      Ideal (𝓞 K)).IsPrime :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ |>.prop.1
  haveI hPover : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
    ⟨Q, hQmem⟩ : Ideal (𝓞 K)).LiesOver (Ideal.span {(↑p : ℤ)}) :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ |>.prop.2
  have hPmem : (algebraMap ℤ (𝓞 K) p) ∈
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ :
        Ideal (𝓞 K)) := by
    have h1 := hPover.over
    rw [Ideal.under_def] at h1
    rw [← Ideal.mem_comap, ← h1]
    exact Ideal.mem_span_singleton_self (↑p : ℤ)
  have hfP : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ :
        Ideal (𝓞 K)) = natDegree Q := by

    rw [Ideal.inertiaDeg'_eq_inertiaDeg]
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hexp' hQmem
  have huniq : ∀ Q' : Ideal (𝓞 K), Q'.IsPrime → (algebraMap ℤ (𝓞 K) p) ∈ Q' →
      Q' = ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ :
        Ideal (𝓞 K)) := by
    intro Q' hQ' hQ'mem
    have hQ'over : Q'.LiesOver (Ideal.span {(↑p : ℤ)}) := liesOver_of_mem K hp Q' hQ' hQ'mem
    have hmem2 : Q' ∈ Ideal.primesOver (Ideal.span {(↑p : ℤ)}) (𝓞 K) := ⟨hQ', hQ'over⟩
    have hval : (((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp')
      ⟨Q', hmem2⟩ : (ZMod p)[X])) ∈ RingOfIntegers.monicFactorsMod θ p :=
      Finset.coe_mem _
    have h1 : (((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp')
      ⟨Q', hmem2⟩ : (ZMod p)[X])) = Q := hsingle _ hval
    have hEq : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp')
        ⟨Q', hmem2⟩ = (⟨Q, hQmem⟩ : RingOfIntegers.monicFactorsMod θ p) := Subtype.ext h1
    have h3 : (⟨Q', hmem2⟩ : Ideal.primesOver (Ideal.span {(↑p : ℤ)}) (𝓞 K)) =
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
          (⟨Q, hQmem⟩ : RingOfIntegers.monicFactorsMod θ p) :=
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm_apply_apply
        ⟨Q', hmem2⟩).symm.trans (congrArg
          (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm hEq)
    exact congrArg Subtype.val h3
  rw [idealCnt_pow_unique K hp
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q, hQmem⟩ :
      Ideal (𝓞 K)) hP hPmem hfP huniq k]
/-- Kummer-Dedekind bridge: if the factorization of `minpoly ℤ θ` modulo `p`
into monic irreducibles consists of exactly two distinct linear factors
`Q1`, `Q2`, then the number of ideals of norm `p ^ k` is `k + 1`. -/
theorem idealCnt_pow_double {p : ℕ} [Fact (Nat.Prime p)] (hp : p.Prime) (θ : 𝓞 K)
    (hexp : RingOfIntegers.exponent θ = 1)
    {Q1 Q2 : (ZMod p)[X]}
    (hQ1mem : Q1 ∈ RingOfIntegers.monicFactorsMod θ p)
    (hQ2mem : Q2 ∈ RingOfIntegers.monicFactorsMod θ p)
    (hQ12 : Q1 ≠ Q2)
    (hsplit : ∀ R ∈ RingOfIntegers.monicFactorsMod θ p, R = Q1 ∨ R = Q2)
    (hd1 : natDegree Q1 = 1) (hd2 : natDegree Q2 = 1)
    (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = (p : ℕ) ^ k} = k + 1 := by
  have hexp' : ¬ p ∣ RingOfIntegers.exponent θ := by
    rw [hexp]
    intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h2 := hp.one_lt
    omega
  have hA : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
      ⟨Q1, hQ1mem⟩ : Ideal (𝓞 K)).IsPrime :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q1, hQ1mem⟩ |>.prop.1
  have hB : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
      ⟨Q2, hQ2mem⟩ : Ideal (𝓞 K)).IsPrime :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q2, hQ2mem⟩ |>.prop.1
  haveI hAover : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
      ⟨Q1, hQ1mem⟩ : Ideal (𝓞 K)).LiesOver (Ideal.span {(↑p : ℤ)}) :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q1, hQ1mem⟩ |>.prop.2
  haveI hBover : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
      ⟨Q2, hQ2mem⟩ : Ideal (𝓞 K)).LiesOver (Ideal.span {(↑p : ℤ)}) :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q2, hQ2mem⟩ |>.prop.2
  have hAmem : (algebraMap ℤ (𝓞 K) p) ∈
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q1, hQ1mem⟩ :
        Ideal (𝓞 K)) := by
    have h1 := hAover.over
    rw [Ideal.under_def] at h1
    rw [← Ideal.mem_comap, ← h1]
    exact Ideal.mem_span_singleton_self (↑p : ℤ)
  have hBmem : (algebraMap ℤ (𝓞 K) p) ∈
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q2, hQ2mem⟩ :
        Ideal (𝓞 K)) := by
    have h1 := hBover.over
    rw [Ideal.under_def] at h1
    rw [← Ideal.mem_comap, ← h1]
    exact Ideal.mem_span_singleton_self (↑p : ℤ)
  have hfA : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q1, hQ1mem⟩ :
        Ideal (𝓞 K)) = 1 := by

    rw [Ideal.inertiaDeg'_eq_inertiaDeg]
    have h1 := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hexp' hQ1mem
    rw [h1, hd1]
  have hfB : Ideal.inertiaDeg' (Ideal.span {(↑p : ℤ)}) ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q2, hQ2mem⟩ :
        Ideal (𝓞 K)) = 1 := by

    rw [Ideal.inertiaDeg'_eq_inertiaDeg]
    have h1 := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hexp' hQ2mem
    rw [h1, hd2]
  have hinj : ∀ x y : RingOfIntegers.monicFactorsMod θ p,
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm x : Ideal (𝓞 K)) =
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm y : Ideal (𝓞 K)) →
      x = y := by
    intro x y hxy
    exact (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm.injective
      (Subtype.ext hxy)
  have hAB : ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
      ⟨Q1, hQ1mem⟩ : Ideal (𝓞 K)) ≠
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
      ⟨Q2, hQ2mem⟩ : Ideal (𝓞 K)) := by
    intro h
    apply hQ12
    exact congrArg Subtype.val (hinj _ _ h)
  have huniq : ∀ Q' : Ideal (𝓞 K), Q'.IsPrime → (algebraMap ℤ (𝓞 K) p) ∈ Q' →
      Q' = ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
              ⟨Q1, hQ1mem⟩ : Ideal (𝓞 K)) ∨
        Q' = ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
              ⟨Q2, hQ2mem⟩ : Ideal (𝓞 K)) := by
    intro Q' hQ' hQ'mem
    have hQ'over : Q'.LiesOver (Ideal.span {(↑p : ℤ)}) := liesOver_of_mem K hp Q' hQ' hQ'mem
    have hmem2 : Q' ∈ Ideal.primesOver (Ideal.span {(↑p : ℤ)}) (𝓞 K) := ⟨hQ', hQ'over⟩
    have hval : (((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp')
      ⟨Q', hmem2⟩ : (ZMod p)[X])) ∈ RingOfIntegers.monicFactorsMod θ p :=
      Finset.coe_mem _
    rcases hsplit _ hval with h1 | h1
    · left
      have hEq : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp')
          ⟨Q', hmem2⟩ = (⟨Q1, hQ1mem⟩ : RingOfIntegers.monicFactorsMod θ p) :=
        Subtype.ext h1
      have h3 : (⟨Q', hmem2⟩ : Ideal.primesOver (Ideal.span {(↑p : ℤ)}) (𝓞 K)) =
          (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
            (⟨Q1, hQ1mem⟩ : RingOfIntegers.monicFactorsMod θ p) :=
        ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm_apply_apply
          ⟨Q', hmem2⟩).symm.trans (congrArg
            (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm hEq)
      exact congrArg Subtype.val h3
    · right
      have hEq : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp')
          ⟨Q', hmem2⟩ = (⟨Q2, hQ2mem⟩ : RingOfIntegers.monicFactorsMod θ p) :=
        Subtype.ext h1
      have h3 : (⟨Q', hmem2⟩ : Ideal.primesOver (Ideal.span {(↑p : ℤ)}) (𝓞 K)) =
          (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm
            (⟨Q2, hQ2mem⟩ : RingOfIntegers.monicFactorsMod θ p) :=
        ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm_apply_apply
          ⟨Q', hmem2⟩).symm.trans (congrArg
            (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm hEq)
      exact congrArg Subtype.val h3
  rw [idealCnt_pow_two_primes K hp
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q1, hQ1mem⟩ :
      Ideal (𝓞 K))
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp').symm ⟨Q2, hQ2mem⟩ :
      Ideal (𝓞 K)) hA hB hAmem hBmem hAB hfA hfB huniq k]

end KD

end Imscribing.Millennium.StarkIdealCountKD

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkIdealCountKD.adjoin_omegaO_eq_top
#print axioms Imscribing.Millennium.StarkIdealCountKD.aeval_omegaO_minPolyOmega
#print axioms Imscribing.Millennium.StarkIdealCountKD.coe_aeval_omegaO
#print axioms Imscribing.Millennium.StarkIdealCountKD.eq_of_associated_ideal
#print axioms Imscribing.Millennium.StarkIdealCountKD.eq_pow_of_absNorm_eq_pow
#print axioms Imscribing.Millennium.StarkIdealCountKD.exponent_omegaO_eq_one
#print axioms Imscribing.Millennium.StarkIdealCountKD.idealCnt_pow_double
#print axioms Imscribing.Millennium.StarkIdealCountKD.idealCnt_pow_single
#print axioms Imscribing.Millennium.StarkIdealCountKD.idealCnt_pow_two_primes
#print axioms Imscribing.Millennium.StarkIdealCountKD.idealCnt_pow_unique
#print axioms Imscribing.Millennium.StarkIdealCountKD.isPrime_of_mem_normalizedFactors
#print axioms Imscribing.Millennium.StarkIdealCountKD.liesOver_of_mem
#print axioms Imscribing.Millennium.StarkIdealCountKD.mem_prime_of_absNorm_dvd
#print axioms Imscribing.Millennium.StarkIdealCountKD.mem_prime_of_mem_normalizedFactors
#print axioms Imscribing.Millennium.StarkIdealCountKD.minPolyOmega_natDegree
#print axioms Imscribing.Millennium.StarkIdealCountKD.minpoly_omegaF
#print axioms Imscribing.Millennium.StarkIdealCountKD.minpoly_omegaO
#print axioms Imscribing.Millennium.StarkIdealCountKD.omegaF_ne_algebraMap
#print axioms Imscribing.Millennium.StarkIdealCountKD.omegaO_isIntegral
