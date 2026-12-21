module
public import Mathlib
public import Imscribing.Millennium.StarkClassNumberField
public import Imscribing.Millennium.SIC_D2048_StarkCharacter

@[expose] public section

/-!
# Ideal counting core for the Stark zeta factorization

Counting function `idealCnt K n = #{I : Ideal (𝓞 K) | absNorm I = n}` and its
multiplicativity.  Prime-power counts for `F = ℚ(√4190205)` via Kummer-Dedekind.
-/

open scoped NumberField nonZeroDivisors
open NumberField

noncomputable section

namespace Imscribing.Millennium.StarkIdealCountCore

variable (K : Type*) [Field K] [NumberField K]

/-- The ideal-counting function of a number field. -/
def idealCnt (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem finrankOK : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K :=
  NumberField.RingOfIntegers.rank K

theorem cardChooseBasisK :
    Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 K), finrankOK]

theorem norm_algebraMap_int (m : ℤ) :
    Algebra.norm ℤ (algebraMap ℤ (𝓞 K) m) = m ^ Module.finrank ℚ K := by
  rw [Algebra.norm_algebraMap_of_basis (NumberField.RingOfIntegers.basis K) m, cardChooseBasisK]

/-- The absolute norm of the principal ideal `(m)` is `|m|^r`. -/
theorem absNorm_span_int (m : ℤ) :
    Ideal.absNorm (Ideal.span {algebraMap ℤ (𝓞 K) m}) = m.natAbs ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton, norm_algebraMap_int]
  rw [Int.natAbs_pow]

/-- Nat helper: `a ∣ m`, `b ∣ n`, `a * b = m * n`, `(m,n) = 1` imply `a = m`. -/
theorem eq_of_dvd_mul (a m b n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ham : a ∣ m) (hbn : b ∣ n) (hab : a * b = m * n) (hcop : Nat.Coprime m n) :
    a = m := by
  obtain ⟨m', rfl⟩ := ham
  obtain ⟨n', rfl⟩ := hbn
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      simp at hm
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp at hn
    · exact h
  have key : b = m' * (b * n') := by
    refine Nat.eq_of_mul_eq_mul_left ha0 ?_
    calc a * b = a * m' * (b * n') := hab
      _ = a * (m' * (b * n')) := by rw [mul_assoc]
  have key2 : 1 = m' * n' := by
    refine Nat.eq_of_mul_eq_mul_left hb0 ?_
    rw [mul_one, ← mul_assoc, mul_comm b m', mul_assoc]
    exact key
  have hm'1 : m' = 1 := Nat.dvd_one.mp ⟨n', key2⟩
  subst hm'1
  omega

omit [NumberField K] in
/-- bridge: algebraMap of a nat cast equals the nat cast. -/
theorem algebraMap_natCast_eq (k : ℕ) :
    algebraMap ℤ (𝓞 K) ((k : ℕ) : ℤ) = ((k : ℕ) : 𝓞 K) :=
  map_natCast (algebraMap ℤ (𝓞 K)) k

end Imscribing.Millennium.StarkIdealCountCore

namespace Imscribing.Millennium.StarkIdealCountCore

variable {K} [Field K] [NumberField K]

theorem idealCnt_zero : idealCnt K 0 = 1 := by
  have hsub : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0}, I = ⟨⊥, by simp⟩ := by
    rintro ⟨I, hI⟩
    have hI' : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hI
    exact Subtype.ext hI'
  rw [idealCnt]
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨⊥, by simp⟩, fun I => hsub I⟩

theorem idealCnt_one : idealCnt K 1 = 1 := by
  have hsub : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = 1}, I = ⟨⊤, by simp⟩ := by
    rintro ⟨I, hI⟩
    have hle : Ideal.span {(Ideal.absNorm I : 𝓞 K)} ≤ I := Ideal.span_singleton_absNorm_le I
    rw [hI, Nat.cast_one, Ideal.span_singleton_one] at hle
    exact Subtype.ext (le_antisymm le_top hle)
  rw [idealCnt]
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨⊤, by simp⟩, fun I => hsub I⟩

theorem absNorm_span_nat (k : ℕ) :
    Ideal.absNorm (Ideal.span {algebraMap ℤ (𝓞 K) (k : ℤ)}) = k ^ Module.finrank ℚ K := by
  rw [absNorm_span_int]
  simp

/-- `gcd (m*n) (m^r) = m` for coprime `m n` and `r > 0`. -/
theorem gcd_mul_pow (m n r : ℕ) (hcop : Nat.Coprime m n) (hr : 0 < r) :
    Nat.gcd (m * n) (m ^ r) = m := by
  rcases Nat.eq_zero_or_pos m with hm0 | hmp
  · subst hm0
    have hn1 : n = 1 := by simpa using hcop
    subst hn1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [Nat.zero_mul, pow_succ' (0:ℕ) k, Nat.zero_mul]
    rfl
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hcop' : Nat.Coprime n (m ^ r0) := (Nat.Coprime.symm hcop).pow_right r0
  have hrdvd : m ∣ Nat.gcd (m * n) (m ^ (r0 + 1)) :=
    Nat.dvd_gcd (Nat.dvd_mul_right m n) ⟨m ^ r0, by rw [pow_succ, mul_comm]⟩
  obtain ⟨d, hd⟩ := hrdvd
  have hd1 : d ∣ n := by
    obtain ⟨e, he⟩ := Nat.gcd_dvd_left (m * n) (m ^ (r0 + 1))
    rw [hd] at he
    have hme : m * n = m * (d * e) := by rw [he]; ring
    exact ⟨e, Nat.eq_of_mul_eq_mul_left hmp hme⟩
  have hd2 : d ∣ m ^ r0 := by
    obtain ⟨e, he⟩ := Nat.gcd_dvd_right (m * n) (m ^ (r0 + 1))
    rw [hd, pow_succ] at he
    have hme : m ^ r0 * m = d * e * m := by rw [he]; ring
    exact ⟨e, Nat.eq_of_mul_eq_mul_right hmp hme⟩
  have hd3 : d ∣ 1 := by
    have hdd : d ∣ Nat.gcd n (m ^ r0) := Nat.dvd_gcd hd1 hd2
    rw [hcop'] at hdd
    exact hdd
  have hd4 : d = 1 := Nat.dvd_one.mp hd3
  rw [hd, hd4, mul_one]

end Imscribing.Millennium.StarkIdealCountCore

namespace Imscribing.Millennium.StarkIdealCountCore

variable {K} [Field K] [NumberField K]

set_option maxHeartbeats 2000000 in
theorem idealCnt_mul (m n : ℕ) (hcop : Nat.Coprime m n) :
    idealCnt K (m * n) = idealCnt K m * idealCnt K n := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    rw [Nat.zero_mul, idealCnt_zero, idealCnt_one]
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have hm1 : m = 1 := by simpa using hcop
    subst hm1
    rw [Nat.one_mul, idealCnt_one, idealCnt_zero]
  set r := Module.finrank ℚ K with hrdef
  have hr : 0 < r := by
    rw [hrdef]
    exact Module.finrank_pos
  set A : Ideal (𝓞 K) := Ideal.span {algebraMap ℤ (𝓞 K) (m : ℤ)} with hAdef
  set B : Ideal (𝓞 K) := Ideal.span {algebraMap ℤ (𝓞 K) (n : ℤ)} with hBdef
  have hAnorm : Ideal.absNorm A = m ^ r := absNorm_span_nat m
  have hBnorm : Ideal.absNorm B = n ^ r := absNorm_span_nat n
  have hABcop : IsCoprime A B := by
    rw [hAdef, hBdef, Ideal.isCoprime_span_singleton_iff]
    exact IsCoprime.map (Nat.Coprime.isCoprime hcop) (algebraMap ℤ (𝓞 K))
  have hABtop : A ⊔ B = ⊤ := hABcop.sup_eq
  have hABmul : A * B = Ideal.span {algebraMap ℤ (𝓞 K) ((m * n : ℕ) : ℤ)} := by
    rw [hAdef, hBdef, Ideal.span_singleton_mul_span_singleton]
    congr 1
    push_cast
    ring_nf
  have hABle : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = m * n → A * B ≤ I := by
    intro I hI
    rw [hABmul, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hmem := Ideal.absNorm_mem I
    rw [hI, ← algebraMap_natCast_eq] at hmem
    exact hmem
  have hA_le : ∀ J : Ideal (𝓞 K), Ideal.absNorm J = m → A ≤ J := by
    intro J hJ
    have h2 := Ideal.span_singleton_absNorm_le J
    rw [hJ, ← algebraMap_natCast_eq, ← hAdef] at h2
    exact h2
  have hB_le : ∀ J : Ideal (𝓞 K), Ideal.absNorm J = n → B ≤ J := by
    intro J hJ
    have h2 := Ideal.span_singleton_absNorm_le J
    rw [hJ, ← algebraMap_natCast_eq, ← hBdef] at h2
    exact h2
  have hbez := hABcop.exists
  have hrec : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = m * n → I = (I ⊔ A) * (I ⊔ B) := by
    intro I hI
    have hle1 : (I ⊔ A) * (I ⊔ B) ≤ I := by
      rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hy
      rw [add_mul, mul_add, mul_add]
      exact add_mem (add_mem (Ideal.mul_mem_right u' I hu) (Ideal.mul_mem_right v' I hu))
        (add_mem (Ideal.mul_mem_left I v hu') (hABle I hI (Ideal.mul_mem_mul hv hv')))
    have hcopAB : IsCoprime (I ⊔ A) (I ⊔ B) := by
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
      obtain ⟨a, ha, b, hb, hab⟩ := hbez
      rw [← hab]
      exact add_mem (Submodule.mem_sup_left ((le_sup_right : A ≤ I ⊔ A) ha))
        (Submodule.mem_sup_right ((le_sup_right : B ≤ I ⊔ B) hb))
    have hle2 : I ≤ (I ⊔ A) * (I ⊔ B) := by
      have h1 : I ≤ (I ⊔ A) ⊓ (I ⊔ B) := le_inf le_sup_left le_sup_left
      rwa [(Ideal.mul_eq_inf_of_isCoprime hcopAB).symm] at h1
    exact le_antisymm hle2 hle1
  have hstep : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = m * n →
      Ideal.absNorm (I ⊔ A) = m ∧ Ideal.absNorm (I ⊔ B) = n := by
    intro I hI
    have h2 : Ideal.absNorm (I ⊔ A) ∣ m * n := by
      have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_left : I ≤ I ⊔ A)
      rwa [hI] at this
    have h1 : Ideal.absNorm (I ⊔ A) ∣ m ^ r := by
      have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_right : A ≤ I ⊔ A)
      rwa [hAnorm] at this
    have h3 : Ideal.absNorm (I ⊔ A) ∣ m := by
      have hd : Ideal.absNorm (I ⊔ A) ∣ Nat.gcd (m * n) (m ^ r) := Nat.dvd_gcd h2 h1
      rwa [gcd_mul_pow m n r hcop hr] at hd
    have h2' : Ideal.absNorm (I ⊔ B) ∣ m * n := by
      have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_left : I ≤ I ⊔ B)
      rwa [hI] at this
    have h1' : Ideal.absNorm (I ⊔ B) ∣ n ^ r := by
      have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_right : B ≤ I ⊔ B)
      rwa [hBnorm] at this
    have h4 : Ideal.absNorm (I ⊔ B) ∣ n := by
      have hd : Ideal.absNorm (I ⊔ B) ∣ Nat.gcd (m * n) (n ^ r) := Nat.dvd_gcd h2' h1'
      rw [Nat.mul_comm m n] at hd
      rwa [gcd_mul_pow n m r (Nat.Coprime.symm hcop) hr] at hd
    have hprod : Ideal.absNorm (I ⊔ A) * Ideal.absNorm (I ⊔ B) = m * n := by
      have h1c := congrArg (fun J : Ideal (𝓞 K) => Ideal.absNorm J) (hrec I hI)
      rw [map_mul Ideal.absNorm] at h1c
      rw [← h1c, hI]
    have hprod' : Ideal.absNorm (I ⊔ B) * Ideal.absNorm (I ⊔ A) = n * m := by
      rw [Nat.mul_comm (Ideal.absNorm (I ⊔ B)) (Ideal.absNorm (I ⊔ A)), Nat.mul_comm n m]
      exact hprod
    exact ⟨eq_of_dvd_mul _ m _ n hm hn h3 h4 hprod hcop,
      eq_of_dvd_mul _ n _ m hn hm h4 h3 hprod' (Nat.Coprime.symm hcop)⟩
  rw [idealCnt, idealCnt, idealCnt]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun Ival : {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =>
      ((⟨Ival.1 ⊔ A, (hstep Ival.1 Ival.2).1⟩,
       ⟨Ival.1 ⊔ B, (hstep Ival.1 Ival.2).2⟩) :
        {J₁ : Ideal (𝓞 K) // Ideal.absNorm J₁ = m} ×
          {J₂ : Ideal (𝓞 K) // Ideal.absNorm J₂ = n})) ?_)).trans (Nat.card_prod _ _)
  constructor
  · intro Ival Ival' h
    have h1 : Ival.1 ⊔ A = Ival'.1 ⊔ A := congrArg Subtype.val (congrArg Prod.fst h)
    have h2 : Ival.1 ⊔ B = Ival'.1 ⊔ B := congrArg Subtype.val (congrArg Prod.snd h)
    exact Subtype.ext (by rw [hrec Ival.1 Ival.2, h1, h2, ← hrec Ival'.1 Ival'.2])
  · intro p
    obtain ⟨⟨J₁, hJ₁⟩, ⟨J₂, hJ₂⟩⟩ := p
    have hnorm : Ideal.absNorm (J₁ * J₂) = m * n := by
      rw [map_mul Ideal.absNorm J₁ J₂, hJ₁, hJ₂]
    refine ⟨⟨J₁ * J₂, hnorm⟩, ?_⟩
    have hsupL : (J₁ * J₂) ⊔ A = J₁ := by
      refine le_antisymm (sup_le Ideal.mul_le_left (hA_le J₁ hJ₁)) ?_
      intro x hx
      obtain ⟨a, ha, b, hb, hab⟩ := hbez
      have e1 : x = x * a + x * b := by
        have h2 : x * (a + b) = x * a + x * b := mul_add x a b
        rw [hab, mul_one] at h2
        exact h2
      rw [e1]
      refine add_mem (Submodule.mem_sup_right (Ideal.mul_mem_left _ x ha)) ?_
      refine Submodule.mem_sup_left ?_
      have hJB : J₁ * B ≤ J₁ * J₂ :=
        Ideal.mul_le.mpr fun r hrs s hsb => Ideal.mul_mem_mul hrs (hB_le J₂ hJ₂ hsb)
      exact hJB (Ideal.mul_mem_mul hx hb)
    have hsupR : (J₁ * J₂) ⊔ B = J₂ := by
      refine le_antisymm (sup_le Ideal.mul_le_right (hB_le J₂ hJ₂)) ?_
      intro x hx
      obtain ⟨a, ha, b, hb, hab⟩ := hbez
      have e1 : x = x * a + x * b := by
        have h2 : x * (a + b) = x * a + x * b := mul_add x a b
        rw [hab, mul_one] at h2
        exact h2
      rw [e1]
      refine add_mem ?_ (Submodule.mem_sup_right (Ideal.mul_mem_left B x hb))
      · refine Submodule.mem_sup_left ?_
        have hJA : J₂ * A ≤ J₂ * J₁ := Ideal.mul_le.mpr fun r hrs s hsa =>
          Ideal.mul_mem_mul hrs (hA_le J₁ hJ₁ hsa)
        have hJAJ : J₂ * A ≤ J₁ * J₂ := by
          rw [Ideal.mul_comm J₁ J₂]
          exact hJA
        exact hJAJ (Ideal.mul_mem_mul hx ha)
    exact Prod.ext (Subtype.ext hsupL) (Subtype.ext hsupR)

end Imscribing.Millennium.StarkIdealCountCore

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkIdealCountCore.absNorm_span_int
#print axioms Imscribing.Millennium.StarkIdealCountCore.absNorm_span_nat
#print axioms Imscribing.Millennium.StarkIdealCountCore.algebraMap_natCast_eq
#print axioms Imscribing.Millennium.StarkIdealCountCore.cardChooseBasisK
#print axioms Imscribing.Millennium.StarkIdealCountCore.eq_of_dvd_mul
#print axioms Imscribing.Millennium.StarkIdealCountCore.finrankOK
#print axioms Imscribing.Millennium.StarkIdealCountCore.gcd_mul_pow
#print axioms Imscribing.Millennium.StarkIdealCountCore.idealCnt_mul
#print axioms Imscribing.Millennium.StarkIdealCountCore.idealCnt_one
#print axioms Imscribing.Millennium.StarkIdealCountCore.idealCnt_zero
#print axioms Imscribing.Millennium.StarkIdealCountCore.norm_algebraMap_int
