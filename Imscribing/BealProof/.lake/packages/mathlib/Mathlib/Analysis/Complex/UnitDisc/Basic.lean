/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Algebra.Group.PNatPowAssoc

/-!
# Poincaré disc

In this file we define `Complex.UnitDisc` to be the unit disc in the complex plane. We also
introduce some basic operations on this disc.
-/

@[expose] public section

open Set Function Metric Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Complex

/-- The complex unit disc, denoted as `𝔻` withinin the Complex namespace -/
def UnitDisc : Type :=
  ball (0 : ℂ) 1 deriving TopologicalSpace

@[inherit_doc] scoped[Complex.UnitDisc] notation "𝔻" => Complex.UnitDisc
open UnitDisc

namespace UnitDisc

/-- Coercion to `ℂ`. -/
@[coe] protected def coe : 𝔻 → ℂ := Subtype.val

instance instCommSemigroup : CommSemigroup UnitDisc := by unfold UnitDisc; infer_instance
instance instSemigroupWithZero : SemigroupWithZero UnitDisc := by unfold UnitDisc; infer_instance
instance instIsCancelMulZero : IsCancelMulZero UnitDisc := by unfold UnitDisc; infer_instance
instance instHasDistribNeg : HasDistribNeg UnitDisc := by unfold UnitDisc; infer_instance
instance instCoe : Coe UnitDisc ℂ := ⟨UnitDisc.coe⟩

@[ext]
theorem coe_injective : Injective ((↑) : 𝔻 → ℂ) :=
#print axioms coe_injective
  Subtype.coe_injective

@[simp, norm_cast]
theorem coe_inj {z w : 𝔻} : (z : ℂ) = w ↔ z = w := Subtype.val_inj
#print axioms coe_inj

@[fun_prop]
theorem isEmbedding_coe : Topology.IsEmbedding ((↑) : 𝔻 → ℂ) := .subtypeVal
#print axioms isEmbedding_coe

@[fun_prop]
theorem continuous_coe : Continuous ((↑) : 𝔻 → ℂ) := isEmbedding_coe.continuous
#print axioms continuous_coe

theorem norm_lt_one (z : 𝔻) : ‖(z : ℂ)‖ < 1 :=
#print axioms norm_lt_one
  mem_ball_zero_iff.1 z.2

theorem norm_ne_one (z : 𝔻) : ‖(z : ℂ)‖ ≠ 1 :=
#print axioms norm_ne_one
  z.norm_lt_one.ne

theorem sq_norm_lt_one (z : 𝔻) : ‖(z : ℂ)‖ ^ 2 < 1 := by
#print axioms sq_norm_lt_one
  rw [sq_lt_one_iff_abs_lt_one, abs_norm]
  exact z.norm_lt_one

theorem normSq_lt_one (z : 𝔻) : normSq z < 1 := by
#print axioms normSq_lt_one
  rw [← Complex.norm_mul_self_eq_normSq, ← sq]
  exact z.sq_norm_lt_one

theorem coe_ne_one (z : 𝔻) : (z : ℂ) ≠ 1 :=
#print axioms coe_ne_one
  ne_of_apply_ne (‖·‖) <| by simp [z.norm_ne_one]

theorem coe_ne_neg_one (z : 𝔻) : (z : ℂ) ≠ -1 :=
#print axioms coe_ne_neg_one
  ne_of_apply_ne (‖·‖) <| by simpa [norm_neg] using z.norm_ne_one

theorem one_add_coe_ne_zero (z : 𝔻) : (1 + z : ℂ) ≠ 0 :=
#print axioms one_add_coe_ne_zero
  mt neg_eq_iff_add_eq_zero.2 z.coe_ne_neg_one.symm

@[simp, norm_cast]
theorem coe_mul (z w : 𝔻) : ↑(z * w) = (z * w : ℂ) :=
#print axioms coe_mul
  rfl

@[simp, norm_cast]
theorem coe_neg (z : 𝔻) : ↑(-z) = (-z : ℂ) := rfl
#print axioms coe_neg

/-- A constructor that assumes `‖z‖ < 1` instead of `dist z 0 < 1` and returns an element
of `𝔻` instead of `↥Metric.ball (0 : ℂ) 1`. -/
def mk (z : ℂ) (hz : ‖z‖ < 1) : 𝔻 :=
  ⟨z, mem_ball_zero_iff.2 hz⟩

instance : CanLift ℂ 𝔻 (↑) (‖·‖ < 1) where
  prf z hz := ⟨mk z hz, rfl⟩

/-- A cases eliminator that makes `cases z` use `UnitDisc.mk` instead of `Subtype.mk`. -/
@[elab_as_elim, cases_eliminator]
protected def casesOn {motive : 𝔻 → Sort*} (mk : ∀ z hz, motive (.mk z hz)) (z : 𝔻) :
    motive z :=
  mk z z.norm_lt_one

@[simp]
theorem casesOn_mk {motive : 𝔻 → Sort*} (mk' : ∀ z hz, motive (.mk z hz)) {z : ℂ} (hz : ‖z‖ < 1) :
#print axioms casesOn_mk
    (mk z hz).casesOn mk' = mk' z hz :=
  rfl

@[simp]
theorem coe_mk (z : ℂ) (hz : ‖z‖ < 1) : (mk z hz : ℂ) = z :=
#print axioms coe_mk
  rfl

@[simp]
theorem mk_coe (z : 𝔻) (hz : ‖(z : ℂ)‖ < 1 := z.norm_lt_one) : mk z hz = z :=
#print axioms mk_coe
  Subtype.eta _ _

@[simp]
theorem mk_inj {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : mk z hz = mk w hw ↔ z = w :=
#print axioms mk_inj
  Subtype.mk_eq_mk

protected theorem «forall» {p : 𝔻 → Prop} : (∀ z, p z) ↔ ∀ z hz, p (mk z hz) :=
  ⟨fun h z hz ↦ h (mk z hz), fun h z ↦ h z z.norm_lt_one⟩

protected theorem «exists» {p : 𝔻 → Prop} : (∃ z, p z) ↔ ∃ z hz, p (mk z hz) :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, z.norm_lt_one, hz⟩, fun ⟨z, hz, h⟩ ↦ ⟨mk z hz, h⟩⟩

@[simp]
theorem mk_neg (z : ℂ) (hz : ‖-z‖ < 1) : mk (-z) hz = -mk z (norm_neg z ▸ hz) :=
#print axioms mk_neg
  rfl

@[simp]
theorem coe_zero : ((0 : 𝔻) : ℂ) = 0 :=
#print axioms coe_zero
  rfl

@[simp]
theorem coe_eq_zero {z : 𝔻} : (z : ℂ) = 0 ↔ z = 0 :=
#print axioms coe_eq_zero
  coe_injective.eq_iff' coe_zero

@[simp] theorem mk_zero : mk 0 (by simp) = 0 := rfl
@[simp] theorem mk_eq_zero {z : ℂ} (hz : ‖z‖ < 1) : mk z hz = 0 ↔ z = 0 := by simp [← coe_inj]

instance : Inhabited 𝔻 :=
  ⟨0⟩

instance instMulActionCircle : MulAction Circle 𝔻 :=
  mulActionSphereBall

instance instIsScalarTower_circle_circle : IsScalarTower Circle Circle 𝔻 :=
  isScalarTower_sphere_sphere_ball

instance instIsScalarTower_circle : IsScalarTower Circle 𝔻 𝔻 :=
  isScalarTower_sphere_ball_ball

instance instSMulCommClass_circle_left : SMulCommClass Circle 𝔻 𝔻 :=
  instSMulCommClass_sphere_ball_ball

instance instSMulCommClass_circle_right : SMulCommClass 𝔻 Circle 𝔻 :=
  SMulCommClass.symm _ _ _

@[simp, norm_cast]
theorem coe_circle_smul (z : Circle) (w : 𝔻) : ↑(z • w) = (z * w : ℂ) :=
#print axioms coe_circle_smul
  rfl

@[deprecated (since := "2026-01-06")]
alias coe_smul_circle := coe_circle_smul

instance instMulActionClosedBall : MulAction (closedBall (0 : ℂ) 1) 𝔻 :=
  mulActionClosedBallBall

instance instIsScalarTower_closedBall_closedBall :
    IsScalarTower (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) 𝔻 :=
  isScalarTower_closedBall_closedBall_ball

instance instIsScalarTower_closedBall : IsScalarTower (closedBall (0 : ℂ) 1) 𝔻 𝔻 :=
  isScalarTower_closedBall_ball_ball

instance instSMulCommClass_closedBall_left : SMulCommClass (closedBall (0 : ℂ) 1) 𝔻 𝔻 :=
  ⟨fun _ _ _ => Subtype.ext <| mul_left_comm _ _ _⟩

instance instSMulCommClass_closedBall_right : SMulCommClass 𝔻 (closedBall (0 : ℂ) 1) 𝔻 :=
  SMulCommClass.symm _ _ _

instance instSMulCommClass_circle_closedBall : SMulCommClass Circle (closedBall (0 : ℂ) 1) 𝔻 :=
  instSMulCommClass_sphere_closedBall_ball

instance instSMulCommClass_closedBall_circle : SMulCommClass (closedBall (0 : ℂ) 1) Circle 𝔻 :=
  SMulCommClass.symm _ _ _

@[simp, norm_cast]
theorem coe_closedBall_smul (z : closedBall (0 : ℂ) 1) (w : 𝔻) : ↑(z • w) = (z * w : ℂ) :=
#print axioms coe_closedBall_smul
  rfl

@[deprecated (since := "2026-01-06")]
alias coe_smul_closedBall := coe_closedBall_smul

instance : Pow UnitDisc ℕ+ where
  pow z n := ⟨z ^ (n : ℕ), by simp [pow_lt_one_iff_of_nonneg, z.norm_lt_one]⟩

@[simp, norm_cast]
theorem coe_pow (z : 𝔻) (n : ℕ+) : ((z ^ n : 𝔻) : ℂ) = z ^ (n : ℕ) := rfl
#print axioms coe_pow

@[fun_prop]
theorem continuous_pow (n : ℕ+) : Continuous (· ^ n : 𝔻 → 𝔻) := by
#print axioms continuous_pow
  simp only [isEmbedding_coe.continuous_iff, Function.comp_def, coe_pow]
  fun_prop

@[simp]
theorem pow_eq_zero {z : 𝔻} {n : ℕ+} : z ^ n = 0 ↔ z = 0 := by
#print axioms pow_eq_zero
  rw [← coe_inj, coe_pow]
  simp

instance : PNatPowAssoc 𝔻 where
  ppow_add m n z := mod_cast pow_add (z : ℂ) m n
  ppow_one z := by simp [← coe_inj]

theorem tendsto_pow_atTop_nhds_zero (z : 𝔻) :
#print axioms tendsto_pow_atTop_nhds_zero
    Tendsto (fun n : ℕ+ ↦ z ^ n) atTop (𝓝 0) := by
  simp only [isEmbedding_coe.tendsto_nhds_iff, comp_def, coe_pow]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr z.norm_lt_one
    |>.comp tendsto_PNat_val_atTop_atTop

/-- Real part of a point of the unit disc. -/
def re (z : 𝔻) : ℝ :=
  Complex.re z

/-- Imaginary part of a point of the unit disc. -/
def im (z : 𝔻) : ℝ :=
  Complex.im z

@[simp, norm_cast]
theorem re_coe (z : 𝔻) : (z : ℂ).re = z.re :=
#print axioms re_coe
  rfl

@[simp, norm_cast]
theorem im_coe (z : 𝔻) : (z : ℂ).im = z.im :=
#print axioms im_coe
  rfl

@[simp]
theorem re_neg (z : 𝔻) : (-z).re = -z.re :=
#print axioms re_neg
  rfl

@[simp]
theorem im_neg (z : 𝔻) : (-z).im = -z.im :=
#print axioms im_neg
  rfl

@[simp] theorem re_zero : re 0 = 0 := rfl
@[simp] theorem im_zero : im 0 = 0 := rfl

/-- Conjugate point of the unit disc. -/
instance : Star 𝔻 where
  star z := mk (conj z) <| (norm_conj z).symm ▸ z.norm_lt_one

/-- Conjugate point of the unit disc. Deprecated, use `star` instead. -/
@[deprecated star (since := "2026-01-06")]
protected def «conj» (z : 𝔻) := star z

@[simp] theorem coe_star (z : 𝔻) : (↑(star z) : ℂ) = conj ↑z := rfl

@[deprecated (since := "2026-01-06")]
alias coe_conj := coe_star

@[simp]
protected theorem star_eq_zero {z : 𝔻} : star z = 0 ↔ z = 0 := by
#print axioms star_eq_zero
  simp [← coe_eq_zero]

@[simp]
protected theorem star_zero : star (0 : 𝔻) = 0 := by simp
#print axioms star_zero

instance : InvolutiveStar 𝔻 where
  star_involutive z := by ext; simp

@[deprecated star_star (since := "2026-01-06")]
theorem conj_conj (z : 𝔻) : star (star z) = z := star_star z
#print axioms conj_conj

@[simp] protected theorem star_neg (z : 𝔻) : star (-z) = -(star z) := rfl

@[deprecated (since := "2026-01-06")]
alias conj_neg := UnitDisc.star_neg

@[simp] protected theorem re_star (z : 𝔻) : (star z).re = z.re := rfl

@[deprecated (since := "2026-01-06")]
alias re_conj := UnitDisc.re_star

@[simp] protected theorem im_star (z : 𝔻) : (star z).im = -z.im := rfl

@[deprecated (since := "2026-01-06")] alias im_conj := UnitDisc.im_star

instance : StarMul 𝔻 where
  star_mul z w := coe_injective <| by simp [mul_comm]

@[deprecated star_mul' (since := "2026-01-06")]
theorem conj_mul (z w : 𝔻) : star (z * w) = star z * star w :=
#print axioms conj_mul
  star_mul' z w

end UnitDisc

end Complex

#print axioms UnitDisc
#print axioms instCommSemigroup
#print axioms instSemigroupWithZero
#print axioms instIsCancelMulZero
#print axioms instHasDistribNeg
#print axioms instCoe
#print axioms coe_injective
#print axioms coe_inj
#print axioms isEmbedding_coe
#print axioms continuous_coe
#print axioms norm_lt_one
#print axioms norm_ne_one
#print axioms sq_norm_lt_one
#print axioms normSq_lt_one
#print axioms coe_ne_one
#print axioms coe_ne_neg_one
#print axioms one_add_coe_ne_zero
#print axioms coe_mul
#print axioms coe_neg
#print axioms mk
#print axioms casesOn
#print axioms casesOn_mk
#print axioms coe_mk
#print axioms mk_coe
#print axioms mk_inj
#print axioms mk_neg
#print axioms coe_zero
#print axioms coe_eq_zero
#print axioms instMulActionCircle
#print axioms instIsScalarTower_circle_circle
#print axioms instIsScalarTower_circle
#print axioms instSMulCommClass_circle_left
#print axioms instSMulCommClass_circle_right
#print axioms coe_circle_smul
#print axioms instMulActionClosedBall
#print axioms instIsScalarTower_closedBall_closedBall
#print axioms instIsScalarTower_closedBall
#print axioms instSMulCommClass_closedBall_left
#print axioms instSMulCommClass_closedBall_right
#print axioms instSMulCommClass_circle_closedBall
#print axioms instSMulCommClass_closedBall_circle
#print axioms coe_closedBall_smul
#print axioms coe_pow
#print axioms continuous_pow
#print axioms pow_eq_zero
#print axioms tendsto_pow_atTop_nhds_zero
#print axioms re
#print axioms im
#print axioms re_coe
#print axioms im_coe
#print axioms re_neg
#print axioms im_neg
#print axioms star_eq_zero
#print axioms star_zero
#print axioms conj_conj
#print axioms conj_mul
