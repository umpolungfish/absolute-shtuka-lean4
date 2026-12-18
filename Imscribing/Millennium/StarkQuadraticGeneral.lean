module
import Mathlib
import Imscribing.Millennium.LFuncDerivZero

/-!
# StarkQuadraticGeneral — the quadratic Stark rung at general level

The rung-1 core (`LFuncDerivZero.lfunction_deriv_zero_eq`) holds for every
level `N`. This module carries the quadratic character `(· | D)` of a general
odd level `D` through the same machinery, with nothing pinned to a fixed
conductor:

* `quadChar` / `quadChar'` : the Kronecker symbol `(x | D)` as a function and
  as a bundled `MulChar (ZMod D) ℂ`, with multiplicativity and the zero law;
* `quadChar_neg_one` : evenness at `D ≡ 1 (mod 4)`;
* `exists_jacobi_neg_one` : quadratic nonresidues exist modulo every odd prime.

Everything is proved under the paraconsistent kernel; no classical appeal.
-/

noncomputable section

namespace Imscribing.Millennium.StarkQuadraticGeneral

open Complex Real ZMod AddChar DirichletCharacter

variable (D : ℕ) [NeZero D]

/-! ## The Kronecker character at general level -/

/-- The Kronecker symbol `(x | D)` on the canonical representative. -/
def quadChar (x : ZMod D) : ℂ :=
  ((jacobiSym (x.val : ℤ) D : ℤ) : ℂ)

theorem quadChar_mul (a b : ZMod D) :
    quadChar D (a * b) = quadChar D a * quadChar D b := by
  have hval : (((a * b : ZMod D).val : ℕ) : ℤ) = ((a.val : ℤ) * (b.val : ℤ)) % D := by
    rw [ZMod.val_mul]
    rfl
  simp only [quadChar]
  rw [hval, ← jacobiSym.mod_left]
  rw [jacobiSym.mul_left]
  norm_num

theorem quadChar_eq_zero_iff (x : ZMod D) : quadChar D x = 0 ↔ ¬IsUnit x := by
  have hxcast : (↑x.val : ZMod D) = x :=
    (ZMod.natCast_val x).trans (ZMod.cast_id _ x)
  constructor
  · intro h hu
    have hu' : IsUnit (↑x.val : ZMod D) := by rw [hxcast]; exact hu
    have hcop : x.val.Coprime D := (ZMod.isUnit_iff_coprime _ _).mp hu'
    rw [Nat.coprime_iff_gcd_eq_one] at hcop
    simp only [quadChar, Int.cast_eq_zero] at h
    rw [jacobiSym.eq_zero_iff_not_coprime] at h
    exact absurd hcop h
  · intro hu
    have hcop : ¬x.val.Coprime D :=
      fun hc => hu (by rw [← hxcast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc)
    rw [Nat.coprime_iff_gcd_eq_one] at hcop
    simp only [quadChar, Int.cast_eq_zero]
    rw [jacobiSym.eq_zero_iff_not_coprime]
    exact hcop

/-- `(1 | D) = 1` at every nonzero level. -/
theorem quadChar_one : quadChar D 1 = 1 := by
  by_cases hD1 : D = 1
  · subst hD1
    simp only [quadChar]
    rw [ZMod.val_one_eq_one_mod]
    norm_num
  · have hD2 : 1 < D := by
      have := NeZero.pos D
      omega
    have hval : ((1 : ZMod D).val : ℕ) = 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_eq_of_lt hD2
    have h1 : jacobiSym ((1 : ℕ) : ℤ) D = 1 := jacobiSym.one_left D
    simp only [quadChar, hval, h1]
    norm_num

/-- The bundled multiplicative form of the Kronecker character. -/
def quadChar' : MulChar (ZMod D) ℂ where
  toFun := quadChar D
  map_one' := quadChar_one D
  map_mul' := quadChar_mul D
  map_nonunit' := fun a ha => (quadChar_eq_zero_iff D a).mpr ha

theorem quadChar_apply (x : ZMod D) : quadChar' D x = quadChar D x := rfl

/-! ## Evenness at `D ≡ 1 (mod 4)` -/

/-- At odd `D` with `D ≡ 1 (mod 4)`, the Kronecker character is even:
`(-x | D) = (x | D)`, since `(-1 | D) = χ₄ D = 1`. -/
theorem quadChar_neg_one (hDodd : Odd D) (hD4 : D % 4 = 1) (x : ZMod D) :
    quadChar D (-x) = quadChar D x := by
  have hxlt : (x.val : ℕ) < D := ZMod.val_lt x
  have hnegval : (((-x : ZMod D).val : ℕ) : ℤ) % (D : ℤ) = (-(x.val : ℤ)) % (D : ℤ) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · haveI : NeZero x := ⟨hx0⟩
      have hv : (-x : ZMod D).val = D - x.val := ZMod.val_neg_of_ne_zero x
      have hle : (x.val : ℕ) ≤ D := Nat.le_of_lt hxlt
      rw [hv, Int.natCast_sub hle]
      rw [show ((D : ℤ) - (x.val : ℤ)) = (-(x.val : ℤ)) + (1 : ℤ) * (D : ℤ) from by ring]
      rw [Int.add_mul_emod_self_right]
  have hstep : jacobiSym (((-x : ZMod D).val : ℕ) : ℤ) D
      = jacobiSym (-(x.val : ℤ)) D :=
    jacobiSym.mod_left' hnegval
  simp only [quadChar, hstep]
  rw [jacobiSym.neg (x.val : ℤ) hDodd]
  have hχ : χ₄ D = 1 := by
    have hodd : D % 2 = 1 := by
      obtain ⟨k, hk⟩ := hDodd
      omega
    rw [χ₄_nat_eq_if_mod_four D]
    simp [hodd, hD4]
  rw [hχ, one_mul]

/-! ## Quadratic nonresidues modulo an odd prime -/

/-- Quadratic nonresidues exist modulo every odd prime: a finite field of odd
characteristic is not square-saturated, and a nonsquare carries Jacobi
symbol `-1`. -/
theorem exists_jacobi_neg_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ w : ZMod p, jacobiSym (w.val : ℤ) p = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) = p := ringChar_zmod_n p
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [hchar]
    omega)
  exact ⟨a, by
    rw [nonsquare_iff_jacobiSym_eq_neg_one]
    have hacast : ((a.val : ℤ) : ZMod p) = a := by simp
    rw [hacast]
    exact ha⟩

/-! ## The Chinese-remainder nonresidue class at squarefree conductors -/

/-- **Chinese-remainder nonresidue class.** For a squarefree odd `D` with `2 ≤ D`
and a prime factor `p ∣ D`, there is a residue class `z`, coprime to `D`,
carrying Jacobi symbol `-1` at `D`, and congruent to `1` modulo every divisor
of `D / p`. This is the unit on which the Kronecker character takes value
`-1`, simultaneously at level `D` and at every lower level dividing `D / p`,
which is what discharges both nontriviality and primitivity. -/
theorem exists_unit_jacobi_neg_one {D : ℕ} [NeZero D] (hsq : Squarefree D)
    (hodd : Odd D) (p : ℕ) (hp : p.Prime) (hpD : p ∣ D) :
    ∃ z : ℕ, Nat.Coprime z D ∧ jacobiSym (z : ℤ) D = -1 ∧
      ∀ d, d ∣ D / p → (z : ZMod d) = 1 := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    obtain ⟨k, hk⟩ := hodd
    have hmod : D % 2 = 0 := Nat.mod_eq_zero_of_dvd hpD
    omega
  haveI : NeZero p := ⟨by have := hp.two_le; omega⟩
  have hmD : D = p * (D / p) := by
    rw [mul_comm, Nat.div_mul_cancel hpD]
  have hcop : Nat.Coprime p (D / p) := by
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hp2
    obtain ⟨k, hk⟩ := hp2
    have hu := hsq p ⟨k, by rw [hmD, hk, mul_assoc]⟩
    exact hp.one_lt.ne (isUnit_iff_eq_one.mp hu).symm
  obtain ⟨w, hw⟩ := exists_jacobi_neg_one p hp hp2
  have hwlt : w.val < p := ZMod.val_lt w
  have hw0 : w.val ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hw
    have hz : jacobiSym (0 : ℤ) p = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      have hg : (0 : ℤ).gcd p = p := by
        simp
      rw [hg]
      exact_mod_cast hp.ne_one
    rw [hw] at hz
    norm_num at hz
  have hwcop : w.val.Coprime p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hd
    have hle : p ≤ w.val := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨z, hzp, hzm⟩ : ∃ z : ℕ, z ≡ w.val [MOD p] ∧ z ≡ 1 [MOD D / p] :=
    ⟨Nat.chineseRemainder hcop w.val 1, (Nat.chineseRemainder hcop w.val 1).property.1,
      (Nat.chineseRemainder hcop w.val 1).property.2⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hmD, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_⟩
    · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm,
        Nat.ModEq.gcd_eq hzp]
      exact hwcop
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hzm]
      exact Nat.gcd_one_left (D / p)
  · haveI : NeZero (D / p) := ⟨fun h0 => by
      rw [h0, mul_zero] at hmD
      exact NeZero.ne D hmD⟩
    rw [hmD, jacobiSym.mul_right (z : ℤ) p (D / p)]
    have hzp' : (z : ℤ) % (p : ℤ) = (w.val : ℤ) % (p : ℤ) := by exact_mod_cast hzp
    have hzm' : (z : ℤ) % ((D / p : ℕ) : ℤ) = (1 : ℤ) % ((D / p : ℕ) : ℤ) := by
      exact_mod_cast hzm
    rw [jacobiSym.mod_left' hzp', jacobiSym.mod_left' hzm', hw,
      jacobiSym.one_left (D / p), mul_one]
  · intro d hd
    rw [← Nat.cast_one (R := ZMod d)]
    exact (ZMod.natCast_eq_natCast_iff z 1 d).mpr (Nat.ModEq.of_dvd hd hzm)

/-! ## Nontriviality and primitivity at squarefree conductors -/

/-- At squarefree odd `D ≥ 2` the Kronecker character is not the trivial
character: the Chinese-remainder nonresidue class is a unit carrying `-1`. -/
theorem quadChar'_ne_one (hsq : Squarefree D) (hodd : Odd D) (h2 : 2 ≤ D) :
    quadChar' D ≠ 1 := by
  obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd (by linarith)
  obtain ⟨z, hcop, hJ, -⟩ := exists_unit_jacobi_neg_one hsq hodd p hp hpD
  have hu : IsUnit ((z : ZMod D)) := (ZMod.isUnit_iff_coprime z D).mpr hcop
  have hval : quadChar' D ((z : ZMod D)) = -1 := by
    rw [quadChar_apply]
    simp only [quadChar, ZMod.val_natCast]
    push_cast
    rw [← jacobiSym.mod_left]
    exact_mod_cast hJ
  intro h1
  have h2' : quadChar' D ((z : ZMod D)) = 1 := by
    rw [h1]
    exact MulChar.one_apply hu
  rw [h2'] at hval
  norm_num at hval

/-- At squarefree odd `D ≥ 2` the Kronecker character has full conductor `D`. -/
theorem quadChar'_isPrimitive (hsq : Squarefree D) (hodd : Odd D) :
    IsPrimitive (quadChar' D) := by
  have hprop : ∀ d : ℕ, d ∣ D → d < D → ¬ FactorsThrough (quadChar' D) d := by
    intro d hd hlt hfac
    have hd0 : d ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := hd
      rw [h0, zero_mul] at hk
      exact NeZero.ne D hk
    have hDD : D = d * (D / d) := by rw [mul_comm, Nat.div_mul_cancel hd]
    have hdd1 : D / d ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hDD
      omega
    have hddpos : 0 < D / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos D) hd) (by omega)
    have hdd2 : 1 < D / d := by omega
    obtain ⟨q, hq, hqdd⟩ := Nat.exists_prime_and_dvd hdd1
    have hq0 : 0 < q := hq.pos
    have hqD : q ∣ D := hqdd.trans (Nat.div_dvd_of_dvd hd)
    have hqd : ¬ q ∣ d := by
      intro hqq
      obtain ⟨k, hk⟩ := hqq
      obtain ⟨j, hj⟩ := hqdd
      have hu2 := hsq q ⟨k * j, by rw [hDD, hj, hk]; ring⟩
      exact hq.one_lt.ne' (isUnit_iff_eq_one.mp hu2)
    have hdq : d ∣ D / q := by
      obtain ⟨j, hj⟩ := hqdd
      have hDq : D / q = d * j := by
        have hDD2 : D = q * (d * j) := by rw [hDD, hj]; ring
        rw [hDD2]
        exact Nat.mul_div_cancel_left (d * j) hq0
      rw [hDq]
      exact Nat.dvd_mul_right d j
    obtain ⟨z, hcop, hJ, hcong⟩ := exists_unit_jacobi_neg_one hsq hodd q hq hqD
    set u : (ZMod D)ˣ := ZMod.unitOfCoprime z hcop with hudef
    have hu : (u : ZMod D) = ((z : ZMod D)) := ZMod.coe_unitOfCoprime z hcop
    have hker : ZMod.unitsMap hd u = 1 := by
      rw [Units.ext_iff, Units.val_one, ZMod.unitsMap_def, Units.coe_map, hu]
      have hcast : ZMod.castHom hd (ZMod d) ((z : ℕ) : ZMod D) = ((z : ℕ) : ZMod d) := by
        simp
      exact hcast.trans (hcong d hdq)
    have hval : quadChar' D u = 1 := by
      have h2 := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hfac hker
      rw [MonoidHom.mem_ker] at h2
      have h4 := MulChar.coe_toUnitHom (quadChar' D) u
      rw [h2] at h4
      simpa using h4.symm
    have hchi : quadChar' D u = -1 := by
      rw [quadChar_apply]
      simp only [quadChar, hu, ZMod.val_natCast]
      push_cast
      rw [← jacobiSym.mod_left]
      exact_mod_cast hJ
    rw [hchi] at hval
    norm_num at hval
  by_contra hnp
  have hcd : DirichletCharacter.conductor (quadChar' D) ∣ D :=
    DirichletCharacter.conductor_dvd_level (quadChar' D)
  have hle : DirichletCharacter.conductor (quadChar' D) ≤ D :=
    Nat.le_of_dvd (NeZero.pos D) hcd
  have hne : DirichletCharacter.conductor (quadChar' D) ≠ D := fun h =>
    hnp ((DirichletCharacter.isPrimitive_def (quadChar' D)).mpr h)
  exact hprop _ hcd (by omega)
    (DirichletCharacter.factorsThrough_conductor (quadChar' D))

/-- At squarefree odd `D ≥ 2` the Kronecker character sums to zero over the
level: it is nontrivial, and nontrivial multiplicative characters annihilate
their group sum. This is the vanishing hypothesis of the rung-1 core. -/
theorem quadChar'_sum_zero (hsq : Squarefree D) (hodd : Odd D) (h2 : 2 ≤ D) :
    ∑ x : ZMod D, quadChar' D x = 0 :=
  MulChar.sum_eq_zero_of_ne_one (quadChar'_ne_one D hsq hodd h2)

/-! ## The Gauss sum of the Kronecker character -/

/-- The values of the Kronecker character are `0, ±1`: it is a quadratic
character in the sense of `MulChar.IsQuadratic`. -/
theorem quadChar'_isQuadratic : MulChar.IsQuadratic (quadChar' D) := by
  intro x
  by_cases hcop : (x.val : ℤ).gcd D = 1
  · rw [quadChar_apply]
    simp only [quadChar]
    rcases jacobiSym.eq_one_or_neg_one hcop with h | h
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  · rw [quadChar_apply]
    simp only [quadChar]
    exact Or.inl (by exact_mod_cast (jacobiSym.eq_zero_iff_not_coprime.mpr hcop))

/-- The Kronecker character equals its pointwise inverse. -/
theorem quadChar'_inv : (quadChar' D)⁻¹ = quadChar' D :=
  MulChar.ext' (fun x => by
    rw [MulChar.inv_apply_eq_inv' (quadChar' D) x]
    rcases quadChar'_isQuadratic D x with h | h | h
    · simp [h]
    · simp [h]
    · simp [h])

/-- **Fourier reindex at `D ≡ 1 (mod 4)`:** the discrete Fourier transform of
the Kronecker character is the Gauss sum at the standard additive character,
times the character itself. This is the general form of the reindex that the
fixed-conductor module pinned at `D = 2048`. -/
theorem quadChar'_dft (hsq : Squarefree D) (hodd : Odd D) (h2 : 2 ≤ D)
    (hD4 : D % 4 = 1) :
    𝓕 (quadChar' D : ZMod D → ℂ) =
      (gaussSum (quadChar' D) (stdAddChar (N := D))) • (quadChar' D : ZMod D → ℂ) := by
  have hprim : IsPrimitive (quadChar' D) := quadChar'_isPrimitive D hsq hodd
  funext k
  rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hprim k,
    quadChar'_inv D, Pi.smul_apply, smul_eq_mul]
  show quadChar D (-k) * gaussSum (quadChar' D) (stdAddChar (N := D)) =
      gaussSum (quadChar' D) (stdAddChar (N := D)) * quadChar D k
  rw [quadChar_neg_one D hodd hD4 k]
  exact mul_comm _ _

set_option maxHeartbeats 800000 in
/-- **`τ² = D`:** the square of the Gauss sum of the Kronecker character at the
standard additive character is the level `D`. Route: the Fourier reindex gives
`𝓕 Φ = τ • Φ`; applying the transform twice and using `𝓕 (𝓕 Φ) = D • Φ(-·)`
yields `τ • (τ • Φ) = D • Φ(-·)`, and evaluating at the unit `1` (where the
Kronecker character takes the value `1`) gives `τ² = D`. -/
theorem quadChar'_gaussSum_sq (hsq : Squarefree D) (hodd : Odd D) (h2 : 2 ≤ D)
    (hD4 : D % 4 = 1) :
    gaussSum (quadChar' D) (stdAddChar (N := D)) ^ 2 = (D : ℂ) := by
  have hdft : 𝓕 (quadChar' D : ZMod D → ℂ) =
      (gaussSum (quadChar' D) (stdAddChar (N := D))) • (quadChar' D : ZMod D → ℂ) :=
    quadChar'_dft D hsq hodd h2 hD4
  have hstep : 𝓕 (𝓕 (quadChar' D : ZMod D → ℂ)) =
      (gaussSum (quadChar' D) (stdAddChar (N := D))) •
        ((gaussSum (quadChar' D) (stdAddChar (N := D))) • (quadChar' D : ZMod D → ℂ)) := by
    rw [hdft, _root_.map_smul, hdft]
  rw [ZMod.dft_dft] at hstep
  have hcoef := congrFun hstep 1
  simp only [Pi.smul_apply, smul_eq_mul, quadChar_apply, quadChar_one D,
    quadChar_neg_one D hodd hD4 1, mul_one] at hcoef
  rw [pow_two]
  exact hcoef.symm

set_option maxHeartbeats 800000 in
/-- **Sign selection:** a Gauss sum with positive real part is the positive
square root of the level. -/
theorem quadChar'_gaussSum_eq_sqrt (hsq : Squarefree D) (hodd : Odd D) (h2 : 2 ≤ D)
    (hD4 : D % 4 = 1)
    (hsign : 0 < (gaussSum (quadChar' D) (stdAddChar (N := D))).re) :
    gaussSum (quadChar' D) (stdAddChar (N := D)) = ((Real.sqrt D : ℝ) : ℂ) := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hsqr : ((Real.sqrt D : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
    rw [← Complex.ofReal_pow, sq_sqrt hD0.le]
    exact Complex.ofReal_natCast D
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp
    ((quadChar'_gaussSum_sq D hsq hodd h2 hD4).trans hsqr.symm) with h | h
  · exact h
  · exfalso
    rw [h] at hsign
    simp at hsign
    linarith [Real.sqrt_pos.mpr hD0]

/-- Linearity of the `ZMod` L-function in the level function. -/
theorem LFunction_smul {N : ℕ} [NeZero N] (G : ℂ) (Φ : ZMod N → ℂ) (s : ℂ) :
    ZMod.LFunction (G • Φ) s = G * ZMod.LFunction Φ s := by
  simp only [ZMod.LFunction, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  ring

/-! ## The general quadratic Stark rung -/

/-- **The general quadratic Stark rung:** for every squarefree `D ≡ 1 (mod 4)`
with `D ≥ 2`, subject only to the Gauss-sign input `0 < Re τ(χ_D)`,
`2 · L′(0, χ_D) = √D · L(1, χ_D)`. Nothing is pinned to a fixed conductor:
`D` is universally quantified, the character laws, primitivity, the Fourier
reindex and `τ² = D` are proved, and the sign enters exactly as in the
fixed-`D` brick. -/
theorem kronecker_lfunction_deriv_zero (hsq : Squarefree D) (hodd : Odd D)
    (h2 : 2 ≤ D) (hD4 : D % 4 = 1)
    (hsign : 0 < (gaussSum (quadChar' D) (stdAddChar (N := D))).re) :
    2 * deriv (ZMod.LFunction (quadChar D)) 0 =
      ((Real.sqrt D : ℝ) : ℂ) * ZMod.LFunction (quadChar D) 1 := by
  have hco : (quadChar' D : ZMod D → ℂ) = quadChar D := by
    funext x; exact quadChar_apply D x
  have hΦeven : Function.Even (quadChar' D : ZMod D → ℂ) :=
    fun x => quadChar_neg_one D hodd hD4 x
  have hΦ0 : (quadChar' D : ZMod D → ℂ) 0 = 0 := by
    show quadChar D 0 = 0
    simp only [quadChar, ZMod.val_zero]
    exact_mod_cast jacobiSym.zero_left (by omega)
  have hΦsum : ∑ j : ZMod D, (quadChar' D : ZMod D → ℂ) j = 0 :=
    quadChar'_sum_zero D hsq hodd h2
  have hrung := LFuncDerivZero.lfunction_deriv_zero_eq hΦeven hΦ0 hΦsum
  have hdft : 𝓕 (quadChar' D : ZMod D → ℂ) =
      (gaussSum (quadChar' D) (stdAddChar (N := D))) • (quadChar' D : ZMod D → ℂ) :=
    quadChar'_dft D hsq hodd h2 hD4
  have hG := quadChar'_gaussSum_eq_sqrt D hsq hodd h2 hD4 hsign
  rw [← hco, hrung, hdft, LFunction_smul, hG]

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.LFunction_smul
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.exists_jacobi_neg_one
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.exists_unit_jacobi_neg_one
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.kronecker_lfunction_deriv_zero
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_dft
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_gaussSum_eq_sqrt
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_gaussSum_sq
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_inv
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_isPrimitive
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_isQuadratic
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_ne_one
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar'_sum_zero
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar_apply
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar_eq_zero_iff
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar_mul
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar_neg_one
#print axioms Imscribing.Millennium.StarkQuadraticGeneral.quadChar_one
