/-
Copyright (c) 2025. All rights reserved.
-/
module
import Imscribing.Millennium.StarkDualLimitEven4
import Imscribing.Millennium.StarkChirpGaussGeneral
import Imscribing.Millennium.StarkQuadraticGeneral

/-!
# StarkChirpEven4 — the parity split of the quadratic Weyl sum at `4d`

For odd `d ≡ 3 (mod 4)` the quadratic Weyl sum at level `4d` splits by
residue parity: even residues contribute `2·G(d)`, odd residues contribute
`−2i·G(d)` (completing the square with the inverse of `4` mod `d`), giving

`chirpPhaseSum (4*d) = 2 * (1 - I) * chirpPhaseSum d`.

Combined with the even-modulus engine evaluation
`chirpPhaseSum (4*d) = (1 + I)·√(4d)` (`StarkDualLimitEven4.chirpPhaseSum_eq`)
and the odd-modulus identification `chirpPhaseSum d = τ(χ_d)`
(`chirpPhaseSum_eq_gaussSum`), this forces the odd quadratic Gauss-sum sign:

`τ(χ_d) = i·√d` for squarefree `d ≡ 3 (mod 4)`,

with no remaining hypotheses — the companion of the `D ≡ 1 (mod 4)` sign
`τ(χ_D) = +√D` closed in `StarkQuadraticGeneralSign`.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

open Complex Real ZMod
open Imscribing.Millennium.StarkDualLimitGeneral
open Imscribing.Millennium.StarkDualLimitEven4
open Imscribing.Millennium.StarkChirpGaussGeneral
open Imscribing.Millennium.StarkQuadraticGeneral

noncomputable section

namespace Imscribing.Millennium.StarkChirpEven4

/-! ## chiExp toolkit -/

private lemma chiExp_zero (f : ℕ) : chiExp 0 f = 1 := by
  unfold chiExp
  rw [show (((0 : ℕ) : ℝ) : ℂ) = 0 from by push_cast; rfl]
  simp

private lemma chiExp_dvd_one {f s : ℕ} [NeZero f] (hd : f ∣ s) : chiExp s f = 1 := by
  rw [← chiExp_val_mod s, Nat.dvd_iff_mod_eq_zero.mp hd, chiExp_zero]

private lemma chiExp_add (f : ℕ) [NeZero f] (a b : ℕ) :
    chiExp (a + b) f = chiExp a f * chiExp b f := by
  have hf0 : ((f : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne f
  unfold chiExp
  have hexp : 2 * (π : ℂ) * I * (((a + b : ℕ) : ℝ) : ℂ) / ((f : ℕ) : ℂ)
      = (2 * (π : ℂ) * I * (((a : ℕ) : ℝ) : ℂ) / ((f : ℕ) : ℂ))
        + (2 * (π : ℂ) * I * (((b : ℕ) : ℝ) : ℂ) / ((f : ℕ) : ℂ)) := by
    push_cast
    field_simp [hf0]
  rw [hexp, Complex.exp_add]

private lemma chiExp_four (d : ℕ) [NeZero d] (m : ℕ) :
    chiExp (4 * m) (4 * d) = chiExp m d := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  have hD0 : ((4 * d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos (4 * d)).ne'
  have hd0 : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold chiExp
  refine congrArg cexp ?_
  rw [div_eq_div_iff hD0 hd0]
  push_cast
  ring

/-- Congruent representatives give the same phase. -/
private lemma chiExp_congr {f a b : ℕ} [NeZero f]
    (h : ((f : ℕ) : ℤ) ∣ (((a : ℕ) : ℤ)) - (((b : ℕ) : ℤ))) :
    chiExp a f = chiExp b f := by
  obtain ⟨k, hk⟩ := h
  rcases Int.lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have hab : b = a + f * (-k).toNat := by
      have h1 : (((b : ℕ) : ℤ))
          = (((a : ℕ) : ℤ)) + (((f : ℕ) : ℤ)) * ((((-k).toNat : ℕ)) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -k)]
        linarith
      exact_mod_cast h1
    rw [hab, chiExp_add, chiExp_dvd_one (Nat.dvd_mul_right f (-k).toNat), mul_one]
  · subst hk0
    have hab : a = b := by
      omega
    rw [hab]
  · have hab : a = b + f * k.toNat := by
      have h1 : (((a : ℕ) : ℤ))
          = (((b : ℕ) : ℤ)) + (((f : ℕ) : ℤ)) * ((((k.toNat : ℕ)) : ℤ)) := by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k)]
        linarith
      exact_mod_cast h1
    rw [hab, chiExp_add, chiExp_dvd_one (Nat.dvd_mul_right f k.toNat), mul_one]

private lemma chiExp_three_fourth (d : ℕ) [NeZero d] :
    chiExp (3 * d) (4 * d) = -(I : ℂ) := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  have hD0 : ((4 * d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos (4 * d)).ne'
  unfold chiExp
  have hkey : 2 * (π : ℂ) * I * (((3 * d : ℕ) : ℝ) : ℂ) / ((4 * d : ℕ) : ℂ)
      = I * Complex.ofReal (3 * π / 2) := by
    rw [div_eq_iff hD0]
    push_cast
    ring
  rw [hkey]
  have h2π : (3 * π / 2 : ℝ) = -(π / 2) + (((1 : ℤ) : ℝ)) * 2 * π := by ring
  have hsplit : I * Complex.ofReal (3 * π / 2)
      = I * Complex.ofReal (-(π / 2)) + I * Complex.ofReal (((1 : ℤ) : ℝ) * 2 * π) := by
    rw [h2π, ← mul_add, ← Complex.ofReal_add]
  rw [hsplit, Complex.exp_add, exp_I_neg_half, exp_I_two_pi 1]
  ring

/-! ## chiExp on `ZMod` -/

/-- `e^{2πi z/Q}` for `z : ZMod Q`, through the representative. -/
private def qexpZ (Q : ℕ) (z : ZMod Q) : ℂ := chiExp z.val Q

private lemma qexpZ_eq_of_val_eq {Q : ℕ} [NeZero Q] {z w : ZMod Q} (h : z.val = w.val) :
    qexpZ Q z = qexpZ Q w := by rw [qexpZ, qexpZ, h]

private lemma qexpZ_natCast (Q : ℕ) [NeZero Q] (m : ℕ) :
    qexpZ Q (((m : ℕ)) : ZMod Q) = chiExp m Q := by
  show chiExp ((((m : ℕ)) : ZMod Q)).val Q = chiExp m Q
  rw [ZMod.val_natCast, chiExp_val_mod]

private lemma qexpZ_add {Q : ℕ} [NeZero Q] (a b : ZMod Q) :
    qexpZ Q (a + b) = qexpZ Q a * qexpZ Q b := by
  show chiExp (a + b).val Q = chiExp a.val Q * chiExp b.val Q
  rw [ZMod.val_add, chiExp_val_mod, chiExp_add]

/-- The quadratic Weyl sum as a finite sum of `qexpZ` over squares. -/
private lemma chirpPhaseSum_qexpZ (Q : ℕ) [NeZero Q] :
    chirpPhaseSum Q = ∑ x : ZMod Q, qexpZ Q (x * x) := by
  rw [chirpPhaseSum, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hv : (x * x : ZMod Q).val = x.val ^ 2 % Q := by
    rw [ZMod.val_mul]; simp [sq]
  rw [show qexpZ Q (x * x) = chiExp ((x * x : ZMod Q).val) Q from rfl, hv, chiExp_val_mod]
  rfl

/-! ## The finite bijections -/

/-- `Fin n ≃ ZMod n` through the representatives. -/
private def finZ (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := ((j : ℕ) : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv j := Fin.ext (by
    show (((j : ℕ) : ZMod n)).val = ((j : Fin n)).val
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt j.isLt)
  right_inv x := ZMod.val_injective n (by
    show ((((x.val : ℕ)) : ZMod n)).val = x.val
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (ZMod.val_lt x))

/-- `Fin d × Fin 2 ≃ Fin (2 * d)`: any bijection, used to halve the even part. -/
private def pairF (d : ℕ) [NeZero d] : Fin d × Fin 2 ≃ Fin (2 * d) where
  toFun p := ⟨(p.1 : ℕ) + (p.2 : ℕ) * d, by
    have hb : (p.2 : ℕ) = 0 ∨ (p.2 : ℕ) = 1 := by have := p.2.isLt; omega
    rcases hb with h | h
    · rw [h]; have := p.1.isLt; have := NeZero.pos d; omega
    · rw [h]; have := p.1.isLt; have := NeZero.pos d; omega⟩
  invFun u := (⟨u.val % d, Nat.mod_lt _ (NeZero.pos d)⟩,
    ⟨u.val / d, by
      have := u.isLt
      exact Nat.div_lt_of_lt_mul (by omega)⟩)
  left_inv p := by
    refine Prod.ext (Fin.ext (by
      show (((p.1 : ℕ) + (p.2 : ℕ) * d) % d : ℕ) = p.1.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt])) (Fin.ext (by
      show (((p.1 : ℕ) + (p.2 : ℕ) * d) / d : ℕ) = p.2.val
      rw [mul_comm ((p.2 : ℕ)) d, Nat.add_mul_div_left _ _ (NeZero.pos d),
        Nat.div_eq_of_lt p.1.isLt]
      simp))
  right_inv u := Fin.ext (by
    show (((u.val % d : ℕ) + (u.val / d) * d) : ℕ) = u.val
    linarith [Nat.div_add_mod (u : ℕ) d])

/-- The odd-half bijection: `(t, b) ↦ ⟨2t + b⟩`, so that `2u + 1 = 4t + 1 + 2b`. -/
private def oddPairF (d : ℕ) [NeZero d] : Fin d × Fin 2 ≃ Fin (2 * d) where
  toFun p := ⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by
    have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun u := (⟨u.val / 2, by have := u.isLt; omega⟩, ⟨u.val % 2, by have := u.isLt; omega⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · exact Fin.ext (by
        show ((2 * (p.1 : ℕ) + (p.2 : ℕ)) / 2 : ℕ) = p.1.val
        have hb : (p.2 : ℕ) = 0 ∨ (p.2 : ℕ) = 1 := by have := p.2.isLt; omega
        rcases hb with h | h
        · rw [h]; omega
        · rw [h]; omega)
    · exact Fin.ext (by
        show ((2 * (p.1 : ℕ) + (p.2 : ℕ)) % 2 : ℕ) = p.2.val
        have hb : (p.2 : ℕ) = 0 ∨ (p.2 : ℕ) = 1 := by have := p.2.isLt; omega
        rcases hb with h | h
        · rw [h]; omega
        · rw [h]; omega)
  right_inv j := Fin.ext (by
    show ((2 * (j.val / 2) + j.val % 2) : ℕ) = j.val
    omega)

/-- The doubling bijection on `ZMod d` for `d` odd. -/
private lemma twoZ_mul_inv (d : ℕ) [NeZero d] (hodd : Odd d) :
    ((2 : ℕ) : ZMod d) * ((((d + 1) / 2 : ℕ)) : ZMod d) = 1 := by
  have hkey : 2 * ((d + 1) / 2 : ℕ) = d + 1 := by
    obtain ⟨k, hk⟩ := hodd
    subst hk
    have hrw : ((2 * k + 1 + 1 : ℕ)) = 2 * (k + 1) := by ring
    rw [hrw]
    omega
  have hmod : ((d + 1 : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
    refine ZMod.natCast_eq_natCast_iff (d + 1) 1 d |>.mpr ?_
    rw [show ((d + 1 : ℕ)) = 1 + 1 * d from by ring]
    show ((1 + 1 * d : ℕ)) % d = ((1 : ℕ)) % d
    rw [Nat.add_mul_mod_self_right]
  rw [show ((2 : ℕ) : ZMod d) * ((((d + 1) / 2 : ℕ)) : ZMod d)
      = ((((2 * ((d + 1) / 2 : ℕ)) : ℕ)) : ZMod d) from by rw [← Nat.cast_mul]]
  rw [hkey, hmod, Nat.cast_one]

private lemma fourZ_mul_inv_one (d : ℕ) [NeZero d] (hd4 : d % 4 = 1) :
    ((4 : ℕ) : ZMod d) * ((((3 * d + 1) / 4 : ℕ)) : ZMod d) = 1 := by
  have hkey : 4 * ((3 * d + 1) / 4 : ℕ) = 3 * d + 1 := by omega
  have hmod : ((3 * d + 1 : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
    refine ZMod.natCast_eq_natCast_iff (3 * d + 1) 1 d |>.mpr ?_
    rw [show ((3 * d + 1 : ℕ)) = 1 + 3 * d from by ring]
    show ((1 + 3 * d : ℕ)) % d = ((1 : ℕ)) % d
    rw [Nat.add_mul_mod_self_right]
  rw [show ((4 : ℕ) : ZMod d) * ((((3 * d + 1) / 4 : ℕ)) : ZMod d)
      = ((((4 * ((3 * d + 1) / 4 : ℕ)) : ℕ)) : ZMod d) from by rw [← Nat.cast_mul]]
  rw [hkey, hmod, Nat.cast_one]

private lemma fourZ_mul_inv_three (d : ℕ) [NeZero d] (hd4 : d % 4 = 3) :
    ((4 : ℕ) : ZMod d) * ((((d + 1) / 4 : ℕ)) : ZMod d) = 1 := by
  have hkey : 4 * ((d + 1) / 4 : ℕ) = d + 1 := by omega
  have hmod : ((d + 1 : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
    refine ZMod.natCast_eq_natCast_iff (d + 1) 1 d |>.mpr ?_
    rw [show ((d + 1 : ℕ)) = 1 + 1 * d from by ring]
    show ((1 + 1 * d : ℕ)) % d = ((1 : ℕ)) % d
    rw [Nat.add_mul_mod_self_right]
  rw [show ((4 : ℕ) : ZMod d) * ((((d + 1) / 4 : ℕ)) : ZMod d)
      = ((((4 * ((d + 1) / 4 : ℕ)) : ℕ)) : ZMod d) from by rw [← Nat.cast_mul]]
  rw [hkey, hmod, Nat.cast_one]

private lemma fourZ_mul_inv (d : ℕ) [NeZero d] (hodd : Odd d) :
    ((4 : ZMod d)) * (((4 : ZMod d))⁻¹) = 1 := by
  have h2 : d % 2 = 1 := Nat.odd_iff.mp hodd
  have h1 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hu : IsUnit ((4 : ZMod d)) := by
    rcases h1 with h | h
    · exact IsUnit.of_mul_eq_one _ (fourZ_mul_inv_one d h)
    · exact IsUnit.of_mul_eq_one _ (fourZ_mul_inv_three d h)
  exact ZMod.mul_inv_of_unit 4 hu

private def twoZ (d : ℕ) [NeZero d] (hodd : Odd d) : ZMod d ≃ ZMod d where
  toFun s := ((2 : ℕ) : ZMod d) * s
  invFun r := ((((d + 1) / 2 : ℕ)) : ZMod d) * r
  left_inv s := by
    show ((((d + 1) / 2 : ℕ)) : ZMod d) * (((2 : ℕ) : ZMod d) * s) = s
    rw [← mul_assoc, mul_comm ((((d + 1) / 2 : ℕ)) : ZMod d) (((2 : ℕ) : ZMod d)),
      twoZ_mul_inv d hodd, one_mul]
  right_inv r := by
    show ((2 : ℕ) : ZMod d) * (((((d + 1) / 2 : ℕ)) : ZMod d) * r) = r
    rw [← mul_assoc, twoZ_mul_inv d hodd, one_mul]

/-! ## The completing-the-square shift -/

/-- The odd-residue inner sum: completing the square with the inverse of `4`
    modulo `d`, then halving with the doubling bijection. -/
private lemma oddShift (d : ℕ) [NeZero d] (hodd : Odd d)
    (v : ZMod d) :
    (∑ t : ZMod d, qexpZ d ((4 : ZMod d) * t * t + 2 * v * t))
      = (∑ r : ZMod d, qexpZ d (r * r)) *
        qexpZ d (-(4 : ZMod d) * (v * ((4 : ZMod d))⁻¹) * (v * ((4 : ZMod d))⁻¹)) := by
  set c := v * ((4 : ZMod d))⁻¹ with hc
  have h4inv : ((4 : ZMod d)) * (((4 : ZMod d))⁻¹) = 1 := fourZ_mul_inv d hodd
  have h4c : (4 : ZMod d) * c = v := by
    rw [hc, ← mul_assoc, mul_comm ((4 : ZMod d)) v, mul_assoc, h4inv, mul_one]
  have hpow : ∀ t : ZMod d, (4 : ZMod d) * t * t + 2 * v * t
      = (4 : ZMod d) * (t + c) * (t + c) + -(4 : ZMod d) * c * c := by
    intro t
    calc (4 : ZMod d) * t * t + 2 * v * t
        = (4 : ZMod d) * t * t + 2 * ((4 : ZMod d) * c) * t := by rw [h4c]
      _ = (4 : ZMod d) * (t + c) * (t + c) + -(4 : ZMod d) * c * c := by ring
  have hstep : ∀ t : ZMod d, qexpZ d ((4 : ZMod d) * t * t + 2 * v * t)
      = qexpZ d ((4 : ZMod d) * (t + c) * (t + c)) * qexpZ d (-(4 : ZMod d) * c * c) := by
    intro t
    rw [hpow t, qexpZ_add]
  rw [Fintype.sum_congr _ _ hstep, Finset.sum_mul]
  rw [Fintype.sum_equiv (Equiv.addRight c)
    (fun t => qexpZ d ((4 : ZMod d) * (t + c) * (t + c)) * qexpZ d (-(4 : ZMod d) * c * c))
    (fun t => qexpZ d ((((2 : ℕ) : ZMod d) * t) * (((2 : ℕ) : ZMod d) * t))
      * qexpZ d (-(4 : ZMod d) * c * c))
    (fun t => by
      show qexpZ d ((4 : ZMod d) * (t + c) * (t + c)) * qexpZ d (-(4 : ZMod d) * c * c)
        = qexpZ d ((((2 : ℕ) : ZMod d) * (t + c)) * (((2 : ℕ) : ZMod d) * (t + c)))
          * qexpZ d (-(4 : ZMod d) * c * c)
      rw [show ((4 : ZMod d) * (t + c) * (t + c))
        = (((2 : ℕ) : ZMod d) * (t + c)) * (((2 : ℕ) : ZMod d) * (t + c)) from by ring])]
  rw [Fintype.sum_equiv (twoZ d hodd)
    (fun t => qexpZ d ((((2 : ℕ) : ZMod d) * t) * (((2 : ℕ) : ZMod d) * t))
      * qexpZ d (-(4 : ZMod d) * c * c))
    (fun r => qexpZ d (r * r) * qexpZ d (-(4 : ZMod d) * c * c)) (fun t => rfl)]

/-- The per-residue constant: for `v ∈ {1, 3}`,
    `e^{2πi(−4(v·4⁻¹)²)/d} · e^{2πiv²/(4d)} = e^{2πi(3d)/(4d)} = −i`. -/
private lemma oddConst (d : ℕ) [NeZero d] (hd3 : d % 4 = 3)
    (v : ℕ) (hv : v = 1 ∨ v = 3) :
    qexpZ d (-(4 : ZMod d) * ((((v : ℕ)) : ZMod d) * ((4 : ZMod d))⁻¹)
        * ((((v : ℕ)) : ZMod d) * ((4 : ZMod d))⁻¹))
      * chiExp (v * v) (4 * d) = chiExp (3 * d) (4 * d) := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  set vz : ZMod d := (((v : ℕ)) : ZMod d) with hvz
  set c : ZMod d := vz * ((4 : ZMod d))⁻¹ with hcd
  have h4inv : ((4 : ZMod d)) * (((4 : ZMod d))⁻¹) = 1 := by
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    exact fourZ_mul_inv d hodd
  have h4c : (4 : ZMod d) * c = vz := by
    rw [hcd, ← mul_assoc, mul_comm ((4 : ZMod d)) vz, mul_assoc, h4inv, mul_one]
  set zz : ZMod d := -(4 : ZMod d) * c * c with hzz
  set nz : ℕ := zz.val with hnz
  have hnzrep : (((nz : ℕ)) : ZMod d) = zz := by
    rw [hnz, ZMod.natCast_val, ZMod.cast_id]
  have hzero : (4 : ZMod d) * zz + vz * vz = 0 := by
    have hsq : ((4 : ZMod d) * c) * ((4 : ZMod d) * c) = vz * vz := by rw [h4c]
    calc (4 : ZMod d) * (-(4 : ZMod d) * c * c) + vz * vz
        = -(((4 : ZMod d) * c) * ((4 : ZMod d) * c)) + vz * vz := by ring
      _ = -(vz * vz) + vz * vz := by rw [hsq]
      _ = 0 := by ring
  have hdvd : d ∣ (4 * nz + v * v : ℕ) := by
    refine (ZMod.natCast_eq_zero_iff (4 * nz + v * v) d).mp ?_
    have e1 : ((((4 * nz + v * v : ℕ)) : ZMod d))
        = (4 : ZMod d) * (((nz : ℕ)) : ZMod d)
          + (((v : ℕ)) : ZMod d) * (((v : ℕ)) : ZMod d) := by
      push_cast; ring
    rw [e1, hnzrep, ← hvz, hzero]
  have hk4 : (4 : ℕ) * ((d - 3) / 4) = d - 3 := by omega
  have hv4 : (v * v - 1 : ℕ) % 4 = 0 := by
    rcases hv with h | h
    · rw [h]
    · rw [h]
  have hB4 : (3 * d - 1 : ℕ) % 4 = 0 := by omega
  have hbez : ∃ s t : ℤ, (4 : ℤ) * s + (((d : ℕ)) : ℤ) * t = 1 :=
    ⟨((((d - 3) / 4 + 1 : ℕ)) : ℤ), (-1 : ℤ), by
      push_cast
      have := hk4
      omega⟩
  obtain ⟨s, t, hst⟩ := hbez
  have hX4 : (4 : ℤ) ∣ ((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ)) := by
    have h1 : (4 : ℤ) ∣ ((((4 * nz : ℕ)) : ℤ)) := ⟨(nz : ℤ), by push_cast; ring⟩
    have h2 : (4 : ℤ) ∣ ((((v * v - 1 : ℕ)) : ℤ)) := by
      show ((4 : ℕ) : ℤ) ∣ ((((v * v - 1 : ℕ)) : ℤ))
      rw [Int.natCast_dvd_natCast]
      exact Nat.dvd_iff_mod_eq_zero.mpr hv4
    have h3 : (4 : ℤ) ∣ ((((3 * d - 1 : ℕ)) : ℤ)) := by
      show ((4 : ℕ) : ℤ) ∣ ((((3 * d - 1 : ℕ)) : ℤ))
      rw [Int.natCast_dvd_natCast]
      exact Nat.dvd_iff_mod_eq_zero.mpr hB4
    have e : ((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ))
        = ((((4 * nz : ℕ)) : ℤ)) + ((((v * v - 1 : ℕ)) : ℤ)) - ((((3 * d - 1 : ℕ)) : ℤ)) := by
      have hd0 : 0 < d := NeZero.pos d
      have hvv1 : 1 ≤ v * v := by
        rcases hv with h | h
        · rw [h]
        · rw [h]; norm_num
      have hd1 : 1 ≤ 3 * d := by omega
      push_cast [Nat.cast_sub hvv1, Nat.cast_sub hd1]
      ring
    rw [e]
    exact Int.dvd_sub (Int.dvd_add h1 h2) h3
  have hXd : (((d : ℕ)) : ℤ) ∣ ((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ)) := by
    refine Int.dvd_sub ?_ ?_
    · rw [Int.natCast_dvd_natCast]; exact hdvd
    · rw [Int.natCast_dvd_natCast]; exact ⟨3, mul_comm 3 d⟩
  obtain ⟨W1, hW1⟩ := hXd
  obtain ⟨W2, hW2⟩ := hX4
  have h1 : (4 : ℤ) * (s * (((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ))))
      = ((((4 * d : ℕ)) : ℤ)) * (s * W1) := by
    rw [hW1]
    push_cast
    ring
  have h2 : (((d : ℕ)) : ℤ) * (t * (((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ))))
      = ((((4 * d : ℕ)) : ℤ)) * (t * W2) := by
    rw [hW2]
    push_cast
    ring
  have hdvd4d : ((((4 * d : ℕ)) : ℤ)) ∣ ((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ)) := by
    refine ⟨s * W1 + t * W2, ?_⟩
    have step2 : ((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ))
        = (4 : ℤ) * (s * (((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ))))
          + (((d : ℕ)) : ℤ) * (t * (((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ)))) := by
      have h9 : (4 : ℤ) * s + (((d : ℕ)) : ℤ) * t = 1 := hst
      linear_combination (norm := ring)
        (((((4 * nz + v * v : ℕ)) : ℤ)) - ((((3 * d : ℕ)) : ℤ))) * h9.symm
    rw [step2, h1, h2]
    ring
  rw [show qexpZ d zz = chiExp (4 * nz) (4 * d) from by
    show chiExp zz.val d = chiExp (4 * nz) (4 * d)
    rw [← hnz, chiExp_four]]
  rw [← chiExp_add (4 * d) (4 * nz) (v * v)]
  exact chiExp_congr hdvd4d

/-! ## The summands and the split -/

/-- The even-residue summand. -/
private def Ev (d : ℕ) [NeZero d] (u : Fin (2 * d)) : ℂ :=
  qexpZ (4 * d) ((((2 * (u : ℕ) : ℕ)) : ZMod (4 * d))
    * (((2 * (u : ℕ) : ℕ)) : ZMod (4 * d)))

/-- The odd-residue summand. -/
private def Od (d : ℕ) [NeZero d] (u : Fin (2 * d)) : ℂ :=
  qexpZ (4 * d) ((((2 * (u : ℕ) + 1 : ℕ)) : ZMod (4 * d))
    * ((((2 * (u : ℕ) + 1 : ℕ)) : ZMod (4 * d))))

/-- The parity split of a `Fin (4 * n)` sum: evens plus odds. -/
private lemma sum_fin_four_split {n : ℕ} [NeZero n] (f : Fin (4 * n) → ℂ) :
    (∑ j : Fin (4 * n), f j)
      = (∑ u : Fin (2 * n), f ⟨2 * (u : ℕ), by omega⟩)
        + (∑ u : Fin (2 * n), f ⟨2 * (u : ℕ) + 1, by omega⟩) := by
  let e : Fin 2 × Fin (2 * n) ≃ Fin (4 * n) := {
    toFun p := ⟨2 * (p.2 : ℕ) + (p.1 : ℕ), by
      have := p.1.isLt; have := p.2.isLt; omega⟩
    invFun j := (⟨j.val % 2, by have := j.isLt; omega⟩,
      ⟨j.val / 2, by have := j.isLt; omega⟩)
    left_inv p := by
      refine Prod.ext ?_ ?_
      · exact Fin.ext (by
          show ((2 * (p.2 : ℕ) + (p.1 : ℕ)) % 2 : ℕ) = p.1.val
          have hb : (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) = 1 := by have := p.1.isLt; omega
          rcases hb with h | h
          · rw [h]; omega
          · rw [h]; omega)
      · exact Fin.ext (by
          show ((2 * (p.2 : ℕ) + (p.1 : ℕ)) / 2 : ℕ) = p.2.val
          have hb : (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) = 1 := by have := p.1.isLt; omega
          rcases hb with h | h
          · rw [h]; omega
          · rw [h]; omega)
    right_inv j := Fin.ext (by
      simp only
      show ((2 * (j.val / 2) + j.val % 2) : ℕ) = j.val
      omega) }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun p => rfl)]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [Fin.sum_univ_two]
  congr 1

private lemma chirpSplit (d : ℕ) [NeZero d] :
    (∑ x : ZMod (4 * d), qexpZ (4 * d) (x * x))
      = (∑ u : Fin (2 * d), Ev d u) + (∑ u : Fin (2 * d), Od d u) := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  rw [Fintype.sum_equiv (finZ (4 * d)).symm (fun x => qexpZ (4 * d) (x * x))
    (fun j => qexpZ (4 * d) (finZ (4 * d) j * finZ (4 * d) j)) (fun x => by
      show qexpZ (4 * d) (x * x)
        = qexpZ (4 * d) (finZ (4 * d) ((finZ (4 * d)).symm x)
            * finZ (4 * d) ((finZ (4 * d)).symm x))
      have hz : finZ (4 * d) ((finZ (4 * d)).symm x) = (((x.val : ℕ)) : ZMod (4 * d)) := rfl
      rw [hz]
      refine qexpZ_eq_of_val_eq ?_
      rw [ZMod.val_mul, ZMod.val_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt (ZMod.val_lt x)])]
  rw [sum_fin_four_split (fun j => qexpZ (4 * d) (finZ (4 * d) j * finZ (4 * d) j))]
  exact congrArg₂ (· + ·) (Fintype.sum_congr _ _ fun u => rfl)
    (Fintype.sum_congr _ _ fun u => rfl)

/-- The even part equals `2·G(d)`. -/
private lemma evenPart_eq (d : ℕ) [NeZero d] :
    (∑ u : Fin (2 * d), Ev d u) = 2 * chirpPhaseSum d := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  have hstep : ∀ u : Fin (2 * d),
      Ev d u = qexpZ d (((((u : ℕ) * (u : ℕ) : ℕ)) : ZMod d)) := by
    intro u
    show chiExp ((((((2 * (u : ℕ) : ℕ)) : ZMod (4 * d))) *
      ((((2 * (u : ℕ) : ℕ)) : ZMod (4 * d)))).val) (4 * d)
      = qexpZ d (((((u : ℕ) * (u : ℕ) : ℕ)) : ZMod d))
    rw [show (((((2 * (u : ℕ) : ℕ)) : ZMod (4 * d))) * ((((2 * (u : ℕ) : ℕ)) : ZMod (4 * d))))
        = ((((2 * (u : ℕ) * (2 * (u : ℕ)) : ℕ)) : ZMod (4 * d))) from by
        rw [← Nat.cast_mul],
      ZMod.val_natCast, chiExp_val_mod,
      show (((2 * (u : ℕ)) * (2 * (u : ℕ)) : ℕ)) = 4 * ((u : ℕ) * (u : ℕ)) from by ring,
      chiExp_four, ← qexpZ_natCast d ((u : ℕ) * (u : ℕ))]
  rw [Fintype.sum_congr _ _ hstep]
  rw [← Fintype.sum_equiv (pairF d)
    (fun p => qexpZ d (((((pairF d p : ℕ)) * ((pairF d p : ℕ)) : ℕ)) : ZMod d))
    (fun u => qexpZ d (((((u : ℕ) * (u : ℕ) : ℕ)) : ZMod d))) (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_congr _ _ fun w => by
    have hcong : ∀ b : Fin 2,
        qexpZ d (((((pairF d (w, b) : ℕ)) * ((pairF d (w, b) : ℕ)) : ℕ)) : ZMod d)
          = qexpZ d (((((w : ℕ) * (w : ℕ) : ℕ)) : ZMod d)) := by
      intro b
      refine qexpZ_eq_of_val_eq ?_
      have hp : ((pairF d (w, b) : ℕ)) = (w : ℕ) + (b : ℕ) * d := rfl
      rw [ZMod.val_natCast, ZMod.val_natCast, hp,
        show (((w : ℕ) + (b : ℕ) * d) * ((w : ℕ) + (b : ℕ) * d))
          = ((w : ℕ) * (w : ℕ)) + d * (2 * (w : ℕ) * (b : ℕ) + (b : ℕ) * (b : ℕ) * d) from by ring,
        Nat.add_mul_mod_self_left]
    rw [Fin.sum_univ_two, hcong 0, hcong 1, ← two_mul]]
  rw [← Finset.mul_sum]
  rw [Fintype.sum_equiv (finZ d)
    (fun w => qexpZ d (((((w : ℕ) * (w : ℕ) : ℕ)) : ZMod d)))
    (fun x => qexpZ d (x * x)) (fun w => by
      refine qexpZ_eq_of_val_eq ?_
      rw [show ((finZ d) w) = ((((w : ℕ)) : ZMod d)) from rfl]
      rw [ZMod.val_natCast, ZMod.val_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt w.isLt])]
  rw [chirpPhaseSum_qexpZ]

/-- The odd part equals `2·(−i)·G(d)`. -/
private lemma oddPart_eq (d : ℕ) [NeZero d] (hodd : Odd d) (hd3 : d % 4 = 3) :
    (∑ u : Fin (2 * d), Od d u) = 2 * (-(I : ℂ)) * chirpPhaseSum d := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  have hstepA : ∀ p : Fin d × Fin 2, Od d (oddPairF d p)
      = chiExp (4 * (p.1 : ℕ) * (p.1 : ℕ) + 2 * (1 + 2 * (p.2 : ℕ)) * (p.1 : ℕ)) d
        * chiExp ((1 + 2 * (p.2 : ℕ)) * (1 + 2 * (p.2 : ℕ))) (4 * d) := by
    intro p
    have hM : (2 * (oddPairF d p : ℕ) + 1 : ℕ) = 4 * (p.1 : ℕ) + 2 * (p.2 : ℕ) + 1 := by
      have hp : ((oddPairF d p : ℕ)) = 2 * (p.1 : ℕ) + (p.2 : ℕ) := rfl
      omega
    have hsq : ((4 * (p.1 : ℕ) + 2 * (p.2 : ℕ) + 1 : ℕ)
          * (4 * (p.1 : ℕ) + 2 * (p.2 : ℕ) + 1 : ℕ))
        = 4 * (4 * (p.1 : ℕ) * (p.1 : ℕ))
          + 4 * (2 * (1 + 2 * (p.2 : ℕ)) * (p.1 : ℕ))
          + ((1 + 2 * (p.2 : ℕ)) * (1 + 2 * (p.2 : ℕ))) := by ring
    show chiExp ((((((2 * (oddPairF d p : ℕ) + 1 : ℕ)) : ZMod (4 * d))) *
      ((((2 * (oddPairF d p : ℕ) + 1 : ℕ)) : ZMod (4 * d)))).val) (4 * d) = _
    rw [show (((((2 * (oddPairF d p : ℕ) + 1 : ℕ)) : ZMod (4 * d))) *
          ((((2 * (oddPairF d p : ℕ) + 1 : ℕ)) : ZMod (4 * d))))
        = ((((2 * (oddPairF d p : ℕ) + 1) * (2 * (oddPairF d p : ℕ) + 1) : ℕ))
            : ZMod (4 * d)) from by
        rw [← Nat.cast_mul],
      ZMod.val_natCast, chiExp_val_mod, hM, hsq, chiExp_add, chiExp_add,
      chiExp_four (d := d) (4 * (p.1 : ℕ) * (p.1 : ℕ)),
      chiExp_four (d := d) (2 * (1 + 2 * (p.2 : ℕ)) * (p.1 : ℕ)),
      ← chiExp_add]
  have hperb : ∀ b : Fin 2,
      (∑ t : Fin d, chiExp (4 * (t : ℕ) * (t : ℕ) + 2 * (1 + 2 * (b : ℕ)) * (t : ℕ)) d
        * chiExp ((1 + 2 * (b : ℕ)) * (1 + 2 * (b : ℕ))) (4 * d))
      = chirpPhaseSum d * (-(I : ℂ)) := by
    intro b
    rw [← Finset.sum_mul]
    rw [Fintype.sum_equiv (finZ d)
      (fun t => chiExp (4 * (t : ℕ) * (t : ℕ) + 2 * (1 + 2 * (b : ℕ)) * (t : ℕ)) d)
      (fun x => qexpZ d ((4 : ZMod d) * x * x + 2 * ((((1 + 2 * (b : ℕ)) : ℕ)) : ZMod d) * x))
      (fun t => by
        show chiExp (4 * (t : ℕ) * (t : ℕ) + 2 * (1 + 2 * (b : ℕ)) * (t : ℕ)) d
          = qexpZ d ((4 : ZMod d) * ((finZ d) t) * ((finZ d) t)
            + 2 * ((((1 + 2 * (b : ℕ)) : ℕ)) : ZMod d) * ((finZ d) t))
        rw [← qexpZ_natCast d (4 * (t : ℕ) * (t : ℕ) + 2 * (1 + 2 * (b : ℕ)) * (t : ℕ)),
          show ((finZ d) t) = ((((t : ℕ)) : ZMod d)) from rfl]
        exact congrArg (qexpZ d) (by push_cast; ring))]
    rw [oddShift d hodd ((((1 + 2 * (b : ℕ)) : ℕ)) : ZMod d), ← chirpPhaseSum_qexpZ,
      mul_assoc, oddConst d hd3 (1 + 2 * (b : ℕ)) (by have := b.isLt; omega),
      chiExp_three_fourth]
  rw [← Fintype.sum_equiv (oddPairF d) (fun p => Od d (oddPairF d p)) (fun u => Od d u)
    (fun p => rfl)]
  rw [Fintype.sum_congr _ _ hstepA, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_comm]
  simp only [hperb]
  rw [Fin.sum_univ_two]
  ring

/-! ## The main theorem -/

/-- **The parity split of the quadratic Weyl sum at `4d`** (`d` odd, `d ≡ 3 (mod 4)`),
    unconditional: even residues give `2·G(d)`, odd residues give `−2i·G(d)`. -/
theorem chirpPhaseSum_four_mul (d : ℕ) [NeZero d] (hodd : Odd d) (hd3 : d % 4 = 3) :
    chirpPhaseSum (4 * d) = 2 * (1 - I) * chirpPhaseSum d := by
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  rw [chirpPhaseSum_qexpZ, chirpSplit, evenPart_eq, oddPart_eq d hodd hd3]
  ring

/-! ## The odd quadratic Gauss-sum sign -/

/-- **The odd quadratic Gauss-sum sign, unconditional:** for squarefree
    `d ≡ 3 (mod 4)`, `τ(χ_d) = i·√d`. -/
theorem gaussSum_odd_three (d : ℕ) [NeZero d] (hd3 : d % 4 = 3) (hsq : Squarefree d) :
    gaussSum (quadChar' d) (stdAddChar (N := d)) = I * (((Real.sqrt ((d : ℕ)) : ℝ)) : ℂ) := by
  have hd1 : 1 < d := by omega
  have hodd : Odd d := ⟨(d - 1) / 2, by omega⟩
  have hG : chirpPhaseSum d = gaussSum (quadChar' d) (stdAddChar (N := d)) :=
    chirpPhaseSum_eq_gaussSum d hd1 hodd hsq
  haveI h4d : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  have hE : chirpPhaseSum (4 * d) = ((1 : ℂ) + I) * (((Real.sqrt ((4 * d : ℕ)) : ℝ)) : ℂ) :=
    chirpPhaseSum_eq (4 * d) (by omega)
  have hS : chirpPhaseSum (4 * d) = 2 * (1 - I) * chirpPhaseSum d :=
    chirpPhaseSum_four_mul d hodd hd3
  have hsqrt : (((Real.sqrt ((4 * d : ℕ)) : ℝ)) : ℂ)
      = (2 : ℂ) * (((Real.sqrt ((d : ℕ)) : ℝ)) : ℂ) := by
    have hrw : (((4 * d : ℕ)) : ℝ) = 4 * (((d : ℕ)) : ℝ) := by push_cast; ring
    rw [hrw, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : (Real.sqrt (4 : ℝ) : ℝ) = 2 := by norm_num
    rw [h4]
    push_cast
    ring
  rw [hsqrt] at hE
  have hkey : ((1 : ℂ) + I) * ((2 : ℂ) * (((Real.sqrt ((d : ℕ)) : ℝ)) : ℂ))
      = (2 : ℂ) * ((1 - I) * chirpPhaseSum d) := by
    rw [← mul_assoc (2 : ℂ) (1 - I) (chirpPhaseSum d), ← hS, hE]
  have hI : ((1 : ℂ) + I) = I * (1 - I) := by
    rw [mul_sub, Complex.I_mul_I]
    ring
  rw [hI] at hkey
  have hfin : (2 : ℂ) * ((1 - I) * (I * (((Real.sqrt ((d : ℕ)) : ℝ)) : ℂ)))
      = (2 : ℂ) * ((1 - I) * gaussSum (quadChar' d) (stdAddChar (N := d))) := by
    rw [← hG]
    linear_combination hkey
  have hstep := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hfin
  have hne : (1 - I : ℂ) ≠ 0 := by
    intro h
    have h3 : ((1 : ℂ) - I) * (1 + I) = 2 := by
      have hII : (I : ℂ) * I = -1 := Complex.I_mul_I
      calc ((1 : ℂ) - I) * (1 + I) = (1 + I) - I * (1 + I) := by ring
        _ = 1 + I - (I + I * I) := by ring
        _ = 1 + I - (I + -1) := by rw [hII]
        _ = 2 := by ring
    rw [h] at h3
    norm_num at h3
  have hres := mul_left_cancel₀ hne hstep
  exact hres.symm

end Imscribing.Millennium.StarkChirpEven4

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkChirpEven4.chirpPhaseSum_four_mul
#print axioms Imscribing.Millennium.StarkChirpEven4.gaussSum_odd_three
#print axioms Imscribing.Millennium.StarkChirpEven4.chiExp_add
#print axioms Imscribing.Millennium.StarkChirpEven4.chiExp_congr
#print axioms Imscribing.Millennium.StarkChirpEven4.chiExp_dvd_one
#print axioms Imscribing.Millennium.StarkChirpEven4.chiExp_four
#print axioms Imscribing.Millennium.StarkChirpEven4.chiExp_three_fourth
#print axioms Imscribing.Millennium.StarkChirpEven4.chiExp_zero
#print axioms Imscribing.Millennium.StarkChirpEven4.chirpPhaseSum_qexpZ
#print axioms Imscribing.Millennium.StarkChirpEven4.chirpSplit
#print axioms Imscribing.Millennium.StarkChirpEven4.evenPart_eq
#print axioms Imscribing.Millennium.StarkChirpEven4.fourZ_mul_inv
#print axioms Imscribing.Millennium.StarkChirpEven4.fourZ_mul_inv_one
#print axioms Imscribing.Millennium.StarkChirpEven4.fourZ_mul_inv_three
#print axioms Imscribing.Millennium.StarkChirpEven4.oddConst
#print axioms Imscribing.Millennium.StarkChirpEven4.oddPart_eq
#print axioms Imscribing.Millennium.StarkChirpEven4.oddShift
#print axioms Imscribing.Millennium.StarkChirpEven4.qexpZ_add
#print axioms Imscribing.Millennium.StarkChirpEven4.qexpZ_eq_of_val_eq
#print axioms Imscribing.Millennium.StarkChirpEven4.qexpZ_natCast
#print axioms Imscribing.Millennium.StarkChirpEven4.sum_fin_four_split
#print axioms Imscribing.Millennium.StarkChirpEven4.twoZ_mul_inv
