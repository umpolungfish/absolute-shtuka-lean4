import Imscribing.Millennium.BSD_Universal_Components
import Imscribing.Millennium.BSD_VariableChange

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

private lemma pow_dvd_pow_nat {a b : ℕ} (h : a ∣ b) (n : ℕ) : a ^ n ∣ b ^ n := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k ^ n, by rw [mul_pow]⟩

private lemma nat_pow_dvd_of_int_pow_dvd {p e : ℕ} {z : ℤ} (h : (p : ℤ) ^ e ∣ z) :
    p ^ e ∣ z.natAbs := by
  rcases h with ⟨k, hk⟩
  exact ⟨k.natAbs, by
    have h1 := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h1⟩

private lemma nat_dvd_of_int_dvd {p : ℕ} {z : ℤ} (h : (p : ℤ) ∣ z) : p ∣ z.natAbs := by
  simpa using nat_pow_dvd_of_int_pow_dvd (e := 1) (by simpa using h)

theorem integral_den_cube_eq_sq
    (M : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (M.map (Int.castRingHom ℚ)).toAffine.Nonsingular x y) :
    x.den ^ 3 = y.den ^ 2 := by
  have heq : y ^ 2 + (M.a₁ : ℚ) * x * y + (M.a₃ : ℚ) * y =
      x ^ 3 + (M.a₂ : ℚ) * x ^ 2 + (M.a₄ : ℚ) * x + (M.a₆ : ℚ) := by
    have h := ((M.map (Int.castRingHom ℚ)).toAffine.nonsingular_iff x y).mp hns
    exact ((M.map (Int.castRingHom ℚ)).toAffine.equation_iff x y).mp h.1
  let a := x.num; let b := x.den; let u := y.num; let v := y.den
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  let Px : ℤ := a ^ 3 + M.a₂ * a ^ 2 * (b : ℤ) + M.a₄ * a * (b : ℤ) ^ 2 + M.a₆ * (b : ℤ) ^ 3
  let Qxy : ℤ := M.a₁ * a * (b : ℤ) ^ 2 * u * v + M.a₃ * (b : ℤ) ^ 3 * u * v
  have hZ : (b : ℤ) ^ 3 * u ^ 2 + Qxy = (v : ℤ) ^ 2 * Px := by
    apply Int.cast_injective (α := ℚ)
    dsimp only [Px, Qxy]
    push_cast
    rw [(Rat.num_div_den x).symm, (Rat.num_div_den y).symm] at heq
    calc
      (b : ℚ) ^ 3 * (u : ℚ) ^ 2 + ((M.a₁ : ℚ) * (a : ℚ) * (b : ℚ) ^ 2 * (u : ℚ) * (v : ℚ) +
          (M.a₃ : ℚ) * (b : ℚ) ^ 3 * (u : ℚ) * (v : ℚ))
          = (((u : ℚ) / (v : ℚ)) ^ 2 + (M.a₁ : ℚ) * ((a : ℚ) / (b : ℚ)) * ((u : ℚ) / (v : ℚ)) +
              (M.a₃ : ℚ) * ((u : ℚ) / (v : ℚ))) * (b : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
            field_simp [hb_ne, hv_ne]; ring
      _ = (((a : ℚ) / (b : ℚ)) ^ 3 + (M.a₂ : ℚ) * ((a : ℚ) / (b : ℚ)) ^ 2 +
              (M.a₄ : ℚ) * ((a : ℚ) / (b : ℚ)) + (M.a₆ : ℚ)) * (b : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
            rw [heq]
      _ = (v : ℚ) ^ 2 * ((a : ℚ) ^ 3 + (M.a₂ : ℚ) * (a : ℚ) ^ 2 * (b : ℚ) +
              (M.a₄ : ℚ) * (a : ℚ) * (b : ℚ) ^ 2 + (M.a₆ : ℚ) * (b : ℚ) ^ 3) := by
            field_simp [hb_ne, hv_ne]
  refine Nat.eq_of_factorization_eq (pow_ne_zero 3 x.den_nz) (pow_ne_zero 2 y.den_nz) fun p => ?_
  by_cases hp : p.Prime
  · let k := b.factorization p; let m := v.factorization p
    have hk1 : p ^ k ∣ b := Nat.ordProj_dvd b p
    have hk2 : ¬ p ^ (k + 1) ∣ b := Nat.pow_succ_factorization_not_dvd x.den_nz hp
    have hm1 : p ^ m ∣ v := Nat.ordProj_dvd v p
    have hm2 : ¬ p ^ (m + 1) ∣ v := Nat.pow_succ_factorization_not_dvd y.den_nz hp
    have not_dvd_a : p ∣ b → ¬ p ∣ a.natAbs := fun hpb hpa =>
      hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have not_dvd_u : p ∣ v → ¬ p ∣ u.natAbs := fun hpv hpu =>
      hp.not_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
    have not_dvd_Px : p ∣ b → ¬ (p : ℤ) ∣ Px := by
      intro hpb hpPx
      have hpbZ : (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
      rcases hpbZ with ⟨t, ht⟩
      have hrest : (p : ℤ) ∣ M.a₂ * a ^ 2 * (b : ℤ) + M.a₄ * a * (b : ℤ) ^ 2 + M.a₆ * (b : ℤ) ^ 3 :=
        ⟨M.a₂ * a ^ 2 * t + M.a₄ * a * (p : ℤ) * t ^ 2 + M.a₆ * (p : ℤ) ^ 2 * t ^ 3, by rw [ht]; ring⟩
      obtain ⟨r1, hr1⟩ := hpPx; obtain ⟨r2, hr2⟩ := hrest
      have ha3 : (p : ℤ) ∣ a ^ 3 := ⟨r1 - r2, by dsimp only [Px] at hr1; linarith⟩
      exact not_dvd_a hpb (hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using nat_dvd_of_int_dvd ha3))
    have hCross : ∀ e : ℕ, e ≤ 2 * k + m → (p : ℤ) ^ e ∣ Qxy := by
      intro e he
      have h2km : p ^ (2 * k + m) ∣ b ^ 2 * v := by
        rw [pow_add, mul_comm 2 k, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_nat hk1 2) hm1
      have h3km : p ^ (3 * k + m) ∣ b ^ 3 * v := by
        rw [pow_add, mul_comm 3 k, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_nat hk1 3) hm1
      have hZ1 : (p : ℤ) ^ e ∣ (b : ℤ) ^ 2 * (v : ℤ) := by
        exact_mod_cast dvd_trans (Nat.pow_dvd_pow p he) h2km
      have hZ2 : (p : ℤ) ^ e ∣ (b : ℤ) ^ 3 * (v : ℤ) := by
        exact_mod_cast dvd_trans (Nat.pow_dvd_pow p (by omega)) h3km
      rcases hZ1 with ⟨t1, ht1⟩; rcases hZ2 with ⟨t2, ht2⟩
      exact ⟨M.a₁ * a * u * t1 + M.a₃ * u * t2, by
        dsimp only [Qxy]; linear_combination ht1 * (M.a₁ * a * u) + ht2 * (M.a₃ * u)⟩
    have hk_pos_of_m : 0 < m → 0 < k := by
      intro hm_pos; by_contra hk0
      have hpb_not : ¬ p ∣ b := by
        have hk_zero : k = 0 := by omega
        rw [hk_zero, zero_add, pow_one] at hk2; exact hk2
      have hpv : p ∣ v := dvd_trans (dvd_pow_self p hm_pos.ne') hm1
      have hpvZ : (p : ℤ) ∣ (v : ℤ) := by exact_mod_cast hpv
      have hR : (p : ℤ) ∣ (v : ℤ) ^ 2 * Px := dvd_mul_of_dvd_left (dvd_pow hpvZ (by decide)) Px
      rw [← hZ] at hR; obtain ⟨r1, hr1⟩ := hR
      rcases hpvZ with ⟨t, ht⟩
      have h23 : (p : ℤ) ∣ Qxy :=
        ⟨M.a₁ * a * (b : ℤ) ^ 2 * u * t + M.a₃ * (b : ℤ) ^ 3 * u * t, by dsimp only [Qxy]; rw [ht]; ring⟩
      obtain ⟨r2, hr2⟩ := h23
      have hpdL0 : (p : ℤ) ∣ (b : ℤ) ^ 3 * u ^ 2 := ⟨r1 - r2, by linarith⟩
      have hdivN : p ∣ b ^ 3 * u.natAbs ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using nat_dvd_of_int_dvd hpdL0
      rcases hp.dvd_mul.mp hdivN with hpb3 | hpu2
      · exact hpb_not (hp.dvd_of_dvd_pow hpb3)
      · exact not_dvd_u hpv (hp.dvd_of_dvd_pow hpu2)
    have hm_pos_of_k : 0 < k → 0 < m := by
      intro hk_pos; by_contra hm0
      have hpv_not : ¬ p ∣ v := by
        have hm_zero : m = 0 := by omega
        rw [hm_zero, zero_add, pow_one] at hm2; exact hm2
      have hpb : p ∣ b := dvd_trans (dvd_pow_self p hk_pos.ne') hk1
      have hpbZ : (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
      rcases hpbZ with ⟨t, ht⟩
      have hdivR : (p : ℤ) ∣ (v : ℤ) ^ 2 * Px := by
        rw [← hZ]
        refine ⟨(p : ℤ) ^ 2 * t ^ 3 * u ^ 2 + M.a₁ * a * (p : ℤ) * t ^ 2 * u * v +
            M.a₃ * (p : ℤ) ^ 2 * t ^ 3 * u * v, ?_⟩
        dsimp only [Qxy]; rw [ht]; ring
      have hdivN : p ∣ v ^ 2 * Px.natAbs := by
        simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using nat_dvd_of_int_dvd hdivR
      rcases hp.dvd_mul.mp hdivN with hpv2 | hpPoly
      · exact hpv_not (hp.dvd_of_dvd_pow hpv2)
      · exact not_dvd_Px hpb (Int.ofNat_dvd_left.mpr hpPoly)
    have hkm : 3 * k = 2 * m := by
      rcases lt_trichotomy (3 * k) (2 * m) with hlt | heq | hgt
      · have hm_pos : 0 < m := by omega
        have hk_pos : 0 < k := hk_pos_of_m hm_pos
        obtain ⟨b₀, hb₀⟩ := hk1
        have hpb₀ : ¬ p ∣ b₀ := fun h => hk2 (by rw [hb₀, pow_succ]; exact mul_dvd_mul_left (p ^ k) h)
        have hpv_le : p ^ (3 * k + 1) ∣ p ^ (2 * m) := Nat.pow_dvd_pow p (by omega)
        have hpv_pow : (p : ℤ) ^ (3 * k + 1) ∣ (v : ℤ) ^ 2 := by
          exact_mod_cast dvd_trans hpv_le
            (by simpa [← pow_mul, mul_comm m 2] using pow_dvd_pow_nat hm1 2)
        have hR : (p : ℤ) ^ (3 * k + 1) ∣ (v : ℤ) ^ 2 * Px := dvd_mul_of_dvd_left hpv_pow Px
        rw [← hZ] at hR; obtain ⟨r1, hr1⟩ := hR; obtain ⟨r2, hr2⟩ := hCross (3 * k + 1) (by omega)
        have hpdL : (p : ℤ) ^ (3 * k + 1) ∣ (b : ℤ) ^ 3 * u ^ 2 := ⟨r1 - r2, by linarith⟩
        have hb3 : b ^ 3 = p ^ (3 * k) * b₀ ^ 3 := by rw [hb₀, mul_pow, ← pow_mul, mul_comm k 3]
        have hNatL := nat_pow_dvd_of_int_pow_dvd hpdL
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hNatL
        rw [hb3, mul_assoc, pow_succ] at hNatL
        rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hNatL) with h1 | h2
        · exact False.elim (hpb₀ (hp.dvd_of_dvd_pow h1))
        · exact False.elim (not_dvd_u (dvd_trans (dvd_pow_self p hm_pos.ne') hm1) (hp.dvd_of_dvd_pow h2))
      · exact heq
      · have hk_pos : 0 < k := by omega
        have hm_pos : 0 < m := hm_pos_of_k hk_pos
        obtain ⟨v₀, hv₀⟩ := hm1
        have hpv₀ : ¬ p ∣ v₀ := fun h => hm2 (by rw [hv₀, pow_succ]; exact mul_dvd_mul_left (p ^ m) h)
        have hpb_le : p ^ (2 * m + 1) ∣ p ^ (3 * k) := Nat.pow_dvd_pow p (by omega)
        have hpb_pow : (p : ℤ) ^ (2 * m + 1) ∣ (b : ℤ) ^ 3 := by
          exact_mod_cast dvd_trans hpb_le
            (by simpa [← pow_mul, mul_comm k 3] using pow_dvd_pow_nat hk1 3)
        have hpdR : (p : ℤ) ^ (2 * m + 1) ∣ (v : ℤ) ^ 2 * Px := by
          rw [← hZ]; exact dvd_add (dvd_mul_of_dvd_left hpb_pow (u ^ 2)) (hCross (2 * m + 1) (by omega))
        have hv2 : v ^ 2 = p ^ (2 * m) * v₀ ^ 2 := by rw [hv₀, mul_pow, ← pow_mul, mul_comm m 2]
        have hNatR := nat_pow_dvd_of_int_pow_dvd hpdR
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hNatR
        rw [hv2, mul_assoc, pow_succ] at hNatR
        rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hNatR) with h1 | h2
        · exact False.elim (hpv₀ (hp.dvd_of_dvd_pow h1))
        · exact False.elim (not_dvd_Px (dvd_trans (dvd_pow_self p hk_pos.ne') hk1) (Int.ofNat_dvd_left.mpr h2))
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hkm
  · have hb0 : (b ^ 3).factorization p = 0 := by
      by_contra hne
      exact hp (Nat.mem_primeFactors.mp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)).1
    have hv0 : (v ^ 2).factorization p = 0 := by
      by_contra hne
      exact hp (Nat.mem_primeFactors.mp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)).1
    exact hb0.trans hv0.symm


theorem den_eq_sq_and_cube_of_cube_eq_sq {b v : ℕ}
    (hb : 0 < b) (hv : 0 < v) (h : b ^ 3 = v ^ 2) :
    ∃ d : ℕ, 0 < d ∧ b = d ^ 2 ∧ v = d ^ 3 := by
  have hfac_le : b.factorization ≤ v.factorization := by
    intro p
    have hp := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hp
    omega
  have hdvd : b ∣ v := (Nat.factorization_le_iff_dvd hb.ne' hv.ne').mp hfac_le
  rcases hdvd with ⟨d, hd⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    subst h0; simp at hd; omega
  have hb_eq : b = d ^ 2 := by
    have h1 : b ^ 2 * b = b ^ 2 * d ^ 2 := by
      calc
        b ^ 2 * b = b ^ 3 := by ring
        _ = v ^ 2 := h
        _ = (b * d) ^ 2 := by rw [hd]
        _ = b ^ 2 * d ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hb 2) h1
  refine ⟨d, hd_pos, hb_eq, ?_⟩
  rw [hd, hb_eq]
  ring

theorem integral_point_den_sq_cube
    (M : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (M.map (Int.castRingHom ℚ)).toAffine.Nonsingular x y) :
    ∃ d : ℕ, 0 < d ∧ x.den = d ^ 2 ∧ y.den = d ^ 3 :=
  den_eq_sq_and_cube_of_cube_eq_sq x.pos y.pos (integral_den_cube_eq_sq M hns)

private lemma rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have h := (Rat.num_div_den q).symm
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [eq_div_iff hd] at h
  exact h

private lemma clear_shortNF_denoms (a₄ a₆ : ℚ) :
    let W₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, a₄, a₆⟩
    let d : ℕ := a₄.den * a₆.den
    have hd : (d : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos a₄.pos a₆.pos).ne'
    let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hd)⁻¹, 0, 0, 0⟩
    let A : ℤ := a₄.num * (a₄.den : ℤ) ^ 3 * (a₆.den : ℤ) ^ 4
    let B : ℤ := a₆.num * (a₄.den : ℤ) ^ 6 * (a₆.den : ℤ) ^ 5
    C₂ • W₁ = (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) := by
  intro W₁ d hd C₂ A B
  have h4 := rat_mul_den_eq_num a₄
  have h6 := rat_mul_den_eq_num a₆
  ext
  · rw [WeierstrassCurve.variableChange_a₁]; simp [C₂, W₁]
  · rw [WeierstrassCurve.variableChange_a₂]; simp [C₂, W₁]
  · rw [WeierstrassCurve.variableChange_a₃]; simp [C₂, W₁]
  · rw [WeierstrassCurve.variableChange_a₄]
    simp only [W₁, C₂, WeierstrassCurve.map_a₄, Int.coe_castRingHom, inv_inv, Units.val_mk0,
      mul_zero, add_zero, sub_zero]
    rw [show (0 : ℚ) ^ 2 = 0 by norm_num, mul_zero, add_zero]
    dsimp only [d, A]
    push_cast
    calc
      ((a₄.den : ℚ) * (a₆.den : ℚ)) ^ 4 * a₄
          = (a₄ * (a₄.den : ℚ)) * (a₄.den : ℚ) ^ 3 * (a₆.den : ℚ) ^ 4 := by ring
      _ = (a₄.num : ℚ) * (a₄.den : ℚ) ^ 3 * (a₆.den : ℚ) ^ 4 := by rw [h4]
  · rw [WeierstrassCurve.variableChange_a₆]
    simp only [W₁, C₂, WeierstrassCurve.map_a₆, Int.coe_castRingHom, inv_inv, Units.val_mk0,
      mul_zero, add_zero, sub_zero]
    rw [show a₆ + 0 * a₄ + 0 ^ 3 - 0 ^ 2 = a₆ by ring]
    dsimp only [d, B]
    push_cast
    calc
      ((a₄.den : ℚ) * (a₆.den : ℚ)) ^ 6 * a₆
          = (a₆ * (a₆.den : ℚ)) * (a₄.den : ℚ) ^ 6 * (a₆.den : ℚ) ^ 5 := by ring
      _ = (a₆.num : ℚ) * (a₄.den : ℚ) ^ 6 * (a₆.den : ℚ) ^ 5 := by rw [h6]

theorem shortIntegralModel_exists (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (A B : ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      let M : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
      C • W = M.map (Int.castRingHom ℚ) ∧
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      (M.map (Int.castRingHom ℚ)).IsElliptic := by
  let C₁ : WeierstrassCurve.VariableChange ℚ := W.toShortNF
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have hShort : W₁.IsShortNF := W.toShortNF_spec
  have hW₁_eq : W₁ = ⟨0, 0, 0, W₁.a₄, W₁.a₆⟩ := by
    ext
    · exact hShort.a₁
    · exact hShort.a₂
    · exact hShort.a₃
    · rfl
    · rfl
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos W₁.a₄.pos W₁.a₆.pos).ne'
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hd)⁻¹, 0, 0, 0⟩
  let A : ℤ := W₁.a₄.num * (W₁.a₄.den : ℤ) ^ 3 * (W₁.a₆.den : ℤ) ^ 4
  let B : ℤ := W₁.a₆.num * (W₁.a₄.den : ℤ) ^ 6 * (W₁.a₆.den : ℤ) ^ 5
  let M : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
  have hEq : (C₂ * C₁) • W = M.map (Int.castRingHom ℚ) := by
    rw [mul_smul]
    change C₂ • W₁ = M.map (Int.castRingHom ℚ)
    conv_lhs => rw [hW₁_eq]
    exact clear_shortNF_denoms W₁.a₄ W₁.a₆
  have hΔW : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  have hΔM : (M.map (Int.castRingHom ℚ)).Δ ≠ 0 := by
    rw [← hEq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (C₂ * C₁).u⁻¹.ne_zero) hΔW
  have hEll : (M.map (Int.castRingHom ℚ)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔM⟩
  have hDisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    apply hΔM
    have hΔformula : (M.map (Int.castRingHom ℚ)).Δ =
        -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [M, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆, Int.coe_castRingHom, Int.cast_zero]
      ring
    rw [hΔformula]
    have h0Q : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast h0
    rw [h0Q, mul_zero]
  exact ⟨A, B, C₂ * C₁, hEq, hDisc, hEll⟩

/-! ## Section 2: `G ⧸ G²` & the 2-Descent Map on Short Integral Models -/

private def sqPowHom (G : Type*) [CommGroup G] : G →* G where
  toFun u := u ^ 2
  map_one' := one_pow 2
  map_mul' a b := mul_pow a b 2

private def sqSubgroup (G : Type*) [CommGroup G] : Subgroup G :=
  (sqPowHom G).range

private abbrev ModSq (G : Type*) [CommGroup G] : Type _ :=
  G ⧸ sqSubgroup G

private lemma modSq_sq_eq_one {G : Type*} [CommGroup G] (z : ModSq G) : z ^ 2 = 1 := by
  refine Quotient.inductionOn z fun u => ?_
  change (QuotientGroup.mk u : ModSq G) ^ 2 = 1
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨u, rfl⟩

private lemma modSq_mul_self {G : Type*} [CommGroup G] (z : ModSq G) : z * z = 1 := by
  rw [← sq]
  exact modSq_sq_eq_one z

private lemma modSq_inv_eq_self {G : Type*} [CommGroup G] (z : ModSq G) : z⁻¹ = z :=
  inv_eq_of_mul_eq_one_right (modSq_mul_self z)

private noncomputable def toModSq {L : Type*} [Field L] (x : L) (hx : x ≠ 0) : ModSq Lˣ :=
  QuotientGroup.mk (Units.mk0 x hx)

private lemma toModSq_mul {L : Type*} [Field L] {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    toModSq x hx * toModSq y hy = toModSq (x * y) (mul_ne_zero hx hy) := by
  dsimp [toModSq]
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext
  rfl

private lemma toModSq_sq {L : Type*} [Field L] {t : L} (ht : t ≠ 0) :
    toModSq (t ^ 2) (pow_ne_zero 2 ht) = 1 := by
  dsimp [toModSq]
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 t ht, Units.ext rfl⟩

private lemma toModSq_eq_one_iff {L : Type*} [Field L] {x : L} (hx : x ≠ 0) :
    toModSq x hx = 1 ↔ ∃ w : L, w ^ 2 = x := by
  constructor
  · intro h
    rw [toModSq, QuotientGroup.eq_one_iff] at h
    rcases h with ⟨w, hw⟩
    exact ⟨(w : L), by simpa [sqPowHom] using congrArg Units.val hw⟩
  · rintro ⟨w, rfl⟩
    have hw : w ≠ 0 := fun h0 => hx (by rw [h0]; norm_num)
    exact toModSq_sq hw

private lemma toModSq_eq_of_mul_sq {L : Type*} [Field L] {x y t : L}
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (h : x * y = t ^ 2) :
    toModSq x hx = toModSq y hy := by
  have h1 : toModSq x hx * toModSq y hy = 1 := by
    rw [toModSq_mul hx hy]
    simp_rw [h]
    exact toModSq_sq ht
  calc
    toModSq x hx = toModSq x hx * (toModSq y hy * toModSq y hy) := by
      rw [modSq_mul_self, mul_one]
    _ = (toModSq x hx * toModSq y hy) * toModSq y hy := by rw [mul_assoc]
    _ = toModSq y hy := by rw [h1, one_mul]

private lemma toModSq_eq_mul_of_prod_sq {L : Type*} [Field L] {x y z t : L}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (h : x * y * z = t ^ 2) :
    toModSq z hz = toModSq x hx * toModSq y hy := by
  rw [toModSq_mul hx hy]
  exact (toModSq_eq_of_mul_sq (mul_ne_zero hx hy) hz ht h).symm

private lemma deriv_ne_zero_of_root {L : Type*} [Field L] [CharZero L]
    {A B : ℤ} (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {e : L}
    (he : e ^ 3 + (A : L) * e + (B : L) = 0) :
    3 * e ^ 2 + (A : L) ≠ 0 := by
  intro h0
  have hid : (6 * (A : L) * e ^ 2 - 9 * (B : L) * e + 4 * (A : L) ^ 2) * (3 * e ^ 2 + (A : L)) +
      (-18 * (A : L) * e + 27 * (B : L)) * (e ^ 3 + (A : L) * e + (B : L)) =
      ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) := by
    push_cast
    ring
  rw [h0, he, mul_zero, mul_zero, add_zero] at hid
  exact hD (Int.cast_injective (α := L) (by simpa using hid.symm))

private lemma shortCurve_baseChange_eq {L : Type*} [CommRing L] (A B : ℤ) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L) = ⟨0, 0, 0, (A : L), (B : L)⟩ := by
  ext <;> simp [WeierstrassCurve.baseChange, eq_intCast]

private lemma shortCurve_baseChange_a₁ {L : Type*} [CommRing L] (A B : ℤ) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).a₁ = 0 := by
  simp [WeierstrassCurve.baseChange]

private lemma shortCurve_baseChange_a₂ {L : Type*} [CommRing L] (A B : ℤ) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).a₂ = 0 := by
  simp [WeierstrassCurve.baseChange]

private lemma shortCurve_baseChange_a₃ {L : Type*} [CommRing L] (A B : ℤ) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).a₃ = 0 := by
  simp [WeierstrassCurve.baseChange]

private lemma shortCurve_baseChange_a₄ {L : Type*} [CommRing L] (A B : ℤ) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).a₄ = (A : L) := by
  simp [WeierstrassCurve.baseChange, eq_intCast]

private lemma shortCurve_baseChange_a₆ {L : Type*} [CommRing L] (A B : ℤ) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).a₆ = (B : L) := by
  simp [WeierstrassCurve.baseChange, eq_intCast]

private lemma shortCurve_isElliptic {L : Type*} [Field L] [CharZero L]
    {A B : ℤ} (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).IsElliptic := by
  rw [shortCurve_baseChange_eq]
  have hΔ : (⟨0, 0, 0, (A : L), (B : L)⟩ : WeierstrassCurve L).Δ =
      -16 * (4 * (A : L) ^ 3 + 27 * (B : L) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [hΔ]
  have hD' : (4 * (A : L) ^ 3 + 27 * (B : L) ^ 2) ≠ 0 := by
    intro h0
    exact hD (Int.cast_injective (α := L) (by push_cast; exact h0))
  exact mul_ne_zero (by norm_num) hD'

private noncomputable def phiRoot {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0) :
    ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Point → ModSq Lˣ
  | .zero => 1
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ =>
      if hx : x = e then
        toModSq (3 * e ^ 2 + (A : L)) (deriv_ne_zero_of_root hD he)
      else
        toModSq (x - e) (sub_ne_zero.mpr hx)

private lemma phiRoot_zero {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0) :
    phiRoot A B hD e he 0 = 1 := rfl

private lemma phiRoot_neg {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0)
    (P : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Point) :
    phiRoot A B hD e he (-P) = phiRoot A B hD e he P := by
  cases P with
  | zero => rfl
  | some h =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      rfl

private lemma chord_cubic_identity {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0)
    {x₁ y₁ x₂ y₂ : L}
    (h₁ : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Equation x₁ y₁)
    (h₂ : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧
      y₁ = ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.negY x₂ y₂)) :
    let E := (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L
    let lam := E.toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := E.toAffine.addX x₁ x₂ lam
    (x₁ - e) * (x₂ - e) * (x₃ - e) = (lam * (e - x₁) + y₁) ^ 2 := by
  intro E lam x₃
  have ha1 : E.a₁ = 0 := shortCurve_baseChange_a₁ A B
  have ha2 : E.a₂ = 0 := shortCurve_baseChange_a₂ A B
  have ha3 : E.a₃ = 0 := shortCurve_baseChange_a₃ A B
  have ha4 : E.a₄ = (A : L) := shortCurve_baseChange_a₄ A B
  have ha6 : E.a₆ = (B : L) := shortCurve_baseChange_a₆ A B
  have hy1_sq : y₁ ^ 2 = x₁ ^ 3 + (A : L) * x₁ + (B : L) := by
    have h := (E.toAffine.equation_iff x₁ y₁).mp h₁
    dsimp only [WeierstrassCurve.toAffine] at h
    rw [ha1, ha2, ha3, ha4, ha6] at h
    linear_combination h
  have hy2_sq : y₂ ^ 2 = x₂ ^ 3 + (A : L) * x₂ + (B : L) := by
    have h := (E.toAffine.equation_iff x₂ y₂).mp h₂
    dsimp only [WeierstrassCurve.toAffine] at h
    rw [ha1, ha2, ha3, ha4, ha6] at h
    linear_combination h
  have hB : (B : L) = -(e ^ 3 + (A : L) * e) := by linear_combination he
  by_cases hx12 : x₁ = x₂
  · subst hx12
    have hy_neg : y₁ ≠ E.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy_neg
    subst hy12
    have hlam : lam = (3 * x₁ ^ 2 + (A : L)) / (2 * y₁) := by
      dsimp only [lam]
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
      unfold WeierstrassCurve.Affine.negY
      dsimp only [WeierstrassCurve.toAffine]
      rw [ha1, ha2, ha3, ha4]
      ring_nf
    have hx3 : x₃ = lam ^ 2 - 2 * x₁ := by
      dsimp only [x₃]
      unfold WeierstrassCurve.Affine.addX
      dsimp only [WeierstrassCurve.toAffine]
      rw [ha1, ha2]
      ring
    have hy_ne : 2 * y₁ ≠ 0 := by
      intro h0
      apply hy_neg
      unfold WeierstrassCurve.Affine.negY
      dsimp only [WeierstrassCurve.toAffine]
      rw [ha1, ha3]
      calc
        y₁ = y₁ - 2 * y₁ := by rw [h0, sub_zero]
        _ = -y₁ - 0 * x₁ - 0 := by ring
    have hy1_ne : y₁ ≠ 0 := fun h0 => hy_ne (by rw [h0, mul_zero])
    have hid_num :
        (x₁ - e) * (x₁ - e) * ((3 * x₁ ^ 2 + (A : L)) ^ 2 - (2 * x₁ + e) * (2 * y₁) ^ 2) =
          ((3 * x₁ ^ 2 + (A : L)) * (e - x₁) + 2 * y₁ ^ 2) ^ 2 := by
      rw [mul_pow, hy1_sq, hB]
      ring
    have hdiv_eq : ((3 * x₁ ^ 2 + (A : L)) / (2 * y₁)) ^ 2 - 2 * x₁ - e =
        ((3 * x₁ ^ 2 + (A : L)) ^ 2 - (2 * x₁ + e) * (2 * y₁) ^ 2) / (2 * y₁) ^ 2 := by
      have h2y_sq_ne : (2 * y₁) ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne
      rw [div_pow]
      field_simp [hy1_ne]
      ring
    have hrhs_div : ((3 * x₁ ^ 2 + (A : L)) / (2 * y₁) * (e - x₁) + y₁) ^ 2 =
        ((3 * x₁ ^ 2 + (A : L)) * (e - x₁) + 2 * y₁ ^ 2) ^ 2 / (2 * y₁) ^ 2 := by
      have h1 : (3 * x₁ ^ 2 + (A : L)) / (2 * y₁) * (e - x₁) + y₁ =
          ((3 * x₁ ^ 2 + (A : L)) * (e - x₁) + 2 * y₁ ^ 2) / (2 * y₁) := by
        field_simp [hy_ne, hy1_ne]
      rw [h1, div_pow]
    have hlhs : (x₁ - e) * (x₁ - e) * (((3 * x₁ ^ 2 + (A : L)) / (2 * y₁)) ^ 2 - 2 * x₁ - e) =
        ((x₁ - e) * (x₁ - e) * ((3 * x₁ ^ 2 + (A : L)) ^ 2 - (2 * x₁ + e) * (2 * y₁) ^ 2)) / (2 * y₁) ^ 2 := by
      rw [hdiv_eq]
      ring
    rw [hx3, hlam, hlhs, hid_num, ← hrhs_div]
  · have hlam : lam = (y₁ - y₂) / (x₁ - x₂) := by
      dsimp only [lam]
      exact WeierstrassCurve.Affine.slope_of_X_ne hx12
    have hx3 : x₃ = lam ^ 2 - x₁ - x₂ := by
      dsimp only [x₃]
      unfold WeierstrassCurve.Affine.addX
      dsimp only [WeierstrassCurve.toAffine]
      rw [ha1, ha2]
      ring
    have hdx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
    let N₁ : L := (y₁ - y₂) ^ 2 - (x₁ + x₂ + e) * (x₁ - x₂) ^ 2
    let N₂ : L := (y₁ - y₂) * (e - x₁) + y₁ * (x₁ - x₂)
    have hid_num : (x₁ - e) * (x₂ - e) * N₁ = N₂ ^ 2 := by
      dsimp only [N₁, N₂]
      linear_combination
        (x₂ - e) * (x₁ - x₂) * hy1_sq -
        (x₁ - e) * (x₁ - x₂) * hy2_sq -
        (x₁ - x₂) ^ 2 * hB
    rw [hx3, hlam]
    calc
      (x₁ - e) * (x₂ - e) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - e)
          = ((x₁ - e) * (x₂ - e) * N₁) / (x₁ - x₂) ^ 2 := by
            dsimp only [N₁]
            field_simp [hdx_ne]
            ring
      _ = N₂ ^ 2 / (x₁ - x₂) ^ 2 := by rw [hid_num]
      _ = ((y₁ - y₂) / (x₁ - x₂) * (e - x₁) + y₁) ^ 2 := by
            dsimp only [N₂]
            field_simp [hdx_ne]

private lemma torsion_cubic_identity {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0)
    {x₂ y₂ : L}
    (h₂ : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Equation x₂ y₂)
    (hx₂ : x₂ ≠ e) :
    let E := (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L
    let lam := E.toAffine.slope e x₂ 0 y₂
    let x₃ := E.toAffine.addX e x₂ lam
    3 * e ^ 2 + (A : L) = (x₂ - e) * (x₃ - e) := by
  intro E lam x₃
  have ha1 : E.a₁ = 0 := shortCurve_baseChange_a₁ A B
  have ha2 : E.a₂ = 0 := shortCurve_baseChange_a₂ A B
  have ha3 : E.a₃ = 0 := shortCurve_baseChange_a₃ A B
  have ha4 : E.a₄ = (A : L) := shortCurve_baseChange_a₄ A B
  have ha6 : E.a₆ = (B : L) := shortCurve_baseChange_a₆ A B
  have hy2_sq : y₂ ^ 2 = x₂ ^ 3 + (A : L) * x₂ + (B : L) := by
    have h := (E.toAffine.equation_iff x₂ y₂).mp h₂
    dsimp only [WeierstrassCurve.toAffine] at h
    rw [ha1, ha2, ha3, ha4, ha6] at h
    linear_combination h
  have hB : (B : L) = -(e ^ 3 + (A : L) * e) := by linear_combination he
  have hlam : lam = (0 - y₂) / (e - x₂) := by
    dsimp only [lam]
    exact WeierstrassCurve.Affine.slope_of_X_ne hx₂.symm
  have hx3 : x₃ = lam ^ 2 - e - x₂ := by
    dsimp only [x₃]
    unfold WeierstrassCurve.Affine.addX
    dsimp only [WeierstrassCurve.toAffine]
    rw [ha1, ha2]
    ring
  have hne : e - x₂ ≠ 0 := sub_ne_zero.mpr hx₂.symm
  have hid_num : (3 * e ^ 2 + (A : L)) * (e - x₂) ^ 2 =
      (x₂ - e) * (y₂ ^ 2 - (2 * e + x₂) * (e - x₂) ^ 2) := by
    rw [hy2_sq, hB]
    ring
  have hfrac : (x₂ - e) * (((0 - y₂) / (e - x₂)) ^ 2 - e - x₂ - e) =
      ((x₂ - e) * (y₂ ^ 2 - (2 * e + x₂) * (e - x₂) ^ 2)) / (e - x₂) ^ 2 := by
    field_simp [hne]
    ring
  have h3e : 3 * e ^ 2 + (A : L) =
      ((3 * e ^ 2 + (A : L)) * (e - x₂) ^ 2) / (e - x₂) ^ 2 := by
    field_simp [hne]
  rw [hx3, hlam, hfrac, h3e, hid_num]

private lemma phiRoot_add_torsion {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0)
    {y₁ x₂ y₂ : L}
    (h₁ : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Nonsingular e y₁)
    (h₂ : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Nonsingular x₂ y₂)
    (hx₂ : x₂ ≠ e) :
    let E := (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L
    phiRoot A B hD e he (WeierstrassCurve.Affine.Point.some h₁ + .some h₂) =
      phiRoot A B hD e he (.some h₁) * phiRoot A B hD e he (.some h₂) := by
  let E := (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L
  have ha1 : E.a₁ = 0 := shortCurve_baseChange_a₁ A B
  have ha2 : E.a₂ = 0 := shortCurve_baseChange_a₂ A B
  have ha3 : E.a₃ = 0 := shortCurve_baseChange_a₃ A B
  have ha4 : E.a₄ = (A : L) := shortCurve_baseChange_a₄ A B
  have ha6 : E.a₆ = (B : L) := shortCurve_baseChange_a₆ A B
  have hy1_sq : y₁ ^ 2 = e ^ 3 + (A : L) * e + (B : L) := by
    have h := (E.toAffine.equation_iff e y₁).mp h₁.1
    dsimp only [WeierstrassCurve.toAffine] at h
    rw [ha1, ha2, ha3, ha4, ha6] at h
    linear_combination h
  have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by rw [hy1_sq, he])
  have hxy : ¬ (e = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂) := fun h => hx₂ h.1.symm
  have hAdd : (WeierstrassCurve.Affine.Point.some h₁ : E.toAffine.Point) + .some h₂ =
      .some (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) :=
    WeierstrassCurve.Affine.Point.add_some hxy
  rw [hAdd]
  let lam := E.toAffine.slope e x₂ y₁ y₂
  let x₃ := E.toAffine.addX e x₂ lam
  have hlam_eq : lam = E.toAffine.slope e x₂ 0 y₂ := by dsimp [lam]; rw [hy1]
  have hx3_eq : x₃ = E.toAffine.addX e x₂ (E.toAffine.slope e x₂ 0 y₂) := by
    dsimp [x₃]; rw [hlam_eq]
  have hid := torsion_cubic_identity A B e he h₂.1 hx₂
  have hd_ne : 3 * e ^ 2 + (A : L) ≠ 0 := deriv_ne_zero_of_root hD he
  have hx2_ne : x₂ - e ≠ 0 := sub_ne_zero.mpr hx₂
  have hx3_ne : x₃ - e ≠ 0 := by
    intro h0
    apply hd_ne
    rw [hx3_eq] at h0
    rw [hid, h0, mul_zero]
  have hx3 : x₃ ≠ e := sub_ne_zero.mp hx3_ne
  have hphi_lhs : phiRoot A B hD e he (.some (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy)) =
      toModSq (x₃ - e) (sub_ne_zero.mpr hx3) := by
    change (if h : x₃ = e then _ else toModSq (x₃ - e) _) = _
    rw [dif_neg hx3]
  have hphi_h1 : phiRoot A B hD e he (.some h₁) =
      toModSq (3 * e ^ 2 + (A : L)) (deriv_ne_zero_of_root hD he) := by
    change (if h : e = e then toModSq (3 * e ^ 2 + (A : L)) _ else _) = _
    rw [dif_pos rfl]
  have hphi_h2 : phiRoot A B hD e he (.some h₂) =
      toModSq (x₂ - e) (sub_ne_zero.mpr hx₂) := by
    change (if h : x₂ = e then _ else toModSq (x₂ - e) _) = _
    rw [dif_neg hx₂]
  rw [hphi_lhs, hphi_h1, hphi_h2]
  have hmul : (3 * e ^ 2 + (A : L)) * (x₂ - e) * (x₃ - e) =
      ((x₂ - e) * (x₃ - e)) ^ 2 := by
    rw [hx3_eq, hid]
    ring
  have hprod_ne : (x₂ - e) * (x₃ - e) ≠ 0 := mul_ne_zero hx2_ne hx3_ne
  exact toModSq_eq_mul_of_prod_sq hd_ne hx2_ne hx3_ne hprod_ne hmul

private lemma phiRoot_add {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0)
    (P Q : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Point) :
    phiRoot A B hD e he (P + Q) = phiRoot A B hD e he P * phiRoot A B hD e he Q := by
  let E := (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L
  have ha1 : E.a₁ = 0 := shortCurve_baseChange_a₁ A B
  have ha2 : E.a₂ = 0 := shortCurve_baseChange_a₂ A B
  have ha3 : E.a₃ = 0 := shortCurve_baseChange_a₃ A B
  have ha4 : E.a₄ = (A : L) := shortCurve_baseChange_a₄ A B
  have ha6 : E.a₆ = (B : L) := shortCurve_baseChange_a₆ A B
  rcases P with _ | @⟨x₁, y₁, h₁⟩
  · change phiRoot A B hD e he (0 + Q) = 1 * phiRoot A B hD e he Q
    rw [zero_add, one_mul]
  rcases Q with _ | @⟨x₂, y₂, h₂⟩
  · change phiRoot A B hD e he (_ + 0) = phiRoot A B hD e he _ * 1
    rw [add_zero, mul_one]
  by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, phiRoot_zero]
    have hx12 : x₁ = x₂ := hxy.1
    subst hx12
    have hEq : phiRoot A B hD e he (.some h₁) = phiRoot A B hD e he (.some h₂) := rfl
    rw [← hEq, modSq_mul_self]
  · by_cases hx1 : x₁ = e
    · have h₁' : E.toAffine.Nonsingular e y₁ := hx1 ▸ h₁
      have hP' : (WeierstrassCurve.Affine.Point.some h₁ : E.toAffine.Point) = .some h₁' := by
        cases hx1; rfl
      by_cases hx2 : x₂ = e
      · have hy1_sq : y₁ ^ 2 = e ^ 3 + (A : L) * e + (B : L) := by
          have h := (E.toAffine.equation_iff x₁ y₁).mp h₁.1
          dsimp only [WeierstrassCurve.toAffine] at h
          rw [ha1, ha2, ha3, ha4, ha6, hx1] at h
          linear_combination h
        have hy2_sq : y₂ ^ 2 = e ^ 3 + (A : L) * e + (B : L) := by
          have h := (E.toAffine.equation_iff x₂ y₂).mp h₂.1
          dsimp only [WeierstrassCurve.toAffine] at h
          rw [ha1, ha2, ha3, ha4, ha6, hx2] at h
          linear_combination h
        have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by rw [hy1_sq, he])
        have hy2 : y₂ = 0 := sq_eq_zero_iff.mp (by rw [hy2_sq, he])
        exfalso
        apply hxy
        refine ⟨hx1.trans hx2.symm, ?_⟩
        unfold WeierstrassCurve.Affine.negY
        dsimp only [WeierstrassCurve.toAffine]
        rw [ha1, ha3, hy1, hy2]
        ring
      · rw [hP']
        exact phiRoot_add_torsion A B hD e he h₁' h₂ hx2
    · by_cases hx2 : x₂ = e
      · have h₂' : E.toAffine.Nonsingular e y₂ := hx2 ▸ h₂
        have hQ' : (WeierstrassCurve.Affine.Point.some h₂ : E.toAffine.Point) = .some h₂' := by
          cases hx2; rfl
        rw [hQ', add_comm, mul_comm]
        exact phiRoot_add_torsion A B hD e he h₂' h₁ hx1
      · have hAdd : (WeierstrassCurve.Affine.Point.some h₁ : E.toAffine.Point) + .some h₂ =
            .some (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) :=
          WeierstrassCurve.Affine.Point.add_some hxy
        rw [hAdd]
        let lam := E.toAffine.slope x₁ x₂ y₁ y₂
        let x₃ := E.toAffine.addX x₁ x₂ lam
        by_cases hx3 : x₃ = e
        · have hid := chord_cubic_identity A B e he h₁.1 h₂.1 hxy
          have hx1_ne : x₁ - e ≠ 0 := sub_ne_zero.mpr hx1
          have hx2_ne : x₂ - e ≠ 0 := sub_ne_zero.mpr hx2
          have hx3_sub : x₃ - e = 0 := sub_eq_zero.mpr hx3
          have ht_zero : lam * (e - x₁) + y₁ = 0 := by
            have hsq : (lam * (e - x₁) + y₁) ^ 2 = 0 := by
              rw [← hid, hx3_sub, mul_zero]
            exact sq_eq_zero_iff.mp hsq
          have hphi_P : phiRoot A B hD e he (.some h₁) =
              toModSq (x₁ - e) (sub_ne_zero.mpr hx1) := by
            change (if h : x₁ = e then _ else toModSq (x₁ - e) _) = _
            rw [dif_neg hx1]
          have hphi_Q : phiRoot A B hD e he (.some h₂) =
              toModSq (x₂ - e) (sub_ne_zero.mpr hx2) := by
            change (if h : x₂ = e then _ else toModSq (x₂ - e) _) = _
            rw [dif_neg hx2]
          have hphi_Add : phiRoot A B hD e he (.some (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy)) =
              toModSq (3 * e ^ 2 + (A : L)) (deriv_ne_zero_of_root hD he) := by
            change (if h : x₃ = e then toModSq (3 * e ^ 2 + (A : L)) _ else _) = _
            rw [dif_pos hx3]
          rw [hphi_Add, hphi_P, hphi_Q]
          have hlam_e : lam = (y₁ - 0) / (x₁ - e) := by
            have h1 : lam * (e - x₁) = -y₁ := eq_neg_of_add_eq_zero_left ht_zero
            have h4 : lam * (x₁ - e) = y₁ := by
              calc
                lam * (x₁ - e) = -(lam * (e - x₁)) := by ring
                _ = -(-y₁) := by rw [h1]
                _ = y₁ := neg_neg y₁
            rw [sub_zero, ← h4]
            exact (mul_div_cancel_right₀ lam hx1_ne).symm
          have hdvd : 3 * e ^ 2 + (A : L) = (x₁ - e) * (x₂ - e) := by
            have htor := torsion_cubic_identity A B e he h₁.1 hx1
            dsimp only [E] at htor
            have hslope_eq : E.toAffine.slope e x₁ 0 y₁ = lam := by
              dsimp only [WeierstrassCurve.toAffine]
              rw [WeierstrassCurve.Affine.slope_of_X_ne (Ne.symm hx1)]
              have hsub0 : (0 : L) - y₁ = -y₁ := zero_sub y₁
              rw [hsub0]
              have h1 : lam * (e - x₁) = -y₁ := eq_neg_of_add_eq_zero_left ht_zero
              rw [← h1]
              exact mul_div_cancel_right₀ lam (sub_ne_zero.mpr (Ne.symm hx1))
            have hx3_def : x₃ = lam ^ 2 - x₁ - x₂ := by
              dsimp only [x₃]
              unfold WeierstrassCurve.Affine.addX
              dsimp only [WeierstrassCurve.toAffine]
              rw [ha1, ha2]
              ring
            have haddX_eq : E.toAffine.addX e x₁ (E.toAffine.slope e x₁ 0 y₁) = x₂ := by
              rw [hslope_eq]
              unfold WeierstrassCurve.Affine.addX
              dsimp only [WeierstrassCurve.toAffine]
              rw [ha1, ha2]
              linear_combination -hx3_def + hx3
            rw [haddX_eq] at htor
            rw [htor, mul_comm]
          have hd_ne : 3 * e ^ 2 + (A : L) ≠ 0 := deriv_ne_zero_of_root hD he
          have hmul : (x₁ - e) * (x₂ - e) * (3 * e ^ 2 + (A : L)) =
              (3 * e ^ 2 + (A : L)) ^ 2 := by
            rw [← hdvd]
            ring
          exact toModSq_eq_mul_of_prod_sq hx1_ne hx2_ne hd_ne hd_ne hmul
        · have hid := chord_cubic_identity A B e he h₁.1 h₂.1 hxy
          have hx1_ne : x₁ - e ≠ 0 := sub_ne_zero.mpr hx1
          have hx2_ne : x₂ - e ≠ 0 := sub_ne_zero.mpr hx2
          have hx3_ne : x₃ - e ≠ 0 := sub_ne_zero.mpr hx3
          have ht_ne : lam * (e - x₁) + y₁ ≠ 0 := by
            intro h0
            have hprod : (x₁ - e) * (x₂ - e) * (x₃ - e) = 0 := by
              rw [hid, h0]; norm_num
            exact mul_ne_zero (mul_ne_zero hx1_ne hx2_ne) hx3_ne hprod
          dsimp only [phiRoot]
          rw [dif_neg hx3, dif_neg hx1, dif_neg hx2]
          exact toModSq_eq_mul_of_prod_sq hx1_ne hx2_ne hx3_ne ht_ne hid

private lemma phiRoot_two_smul {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (A B : ℤ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : L) (he : e ^ 3 + (A : L) * e + (B : L) = 0)
    (P : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).baseChange L).toAffine.Point) :
    phiRoot A B hD e he ((2 : ℕ) • P) = 1 := by
  rw [two_nsmul, phiRoot_add, modSq_mul_self]

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.integral_den_cube_eq_sq
#print axioms Imscribing.Millennium.BSDResolution.integral_point_den_sq_cube
#print axioms Imscribing.Millennium.BSDResolution.shortIntegralModel_exists
