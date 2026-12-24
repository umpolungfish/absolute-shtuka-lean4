import Imscribing.Millennium.BSD_Universal_Components

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

section VariableChangePoints

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

def vcX (x : F) : F := (C.u : F) ^ 2 * x + C.r

def vcY (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vcX_inj {x₁ x₂ : F} (h : vcX C x₁ = vcX C x₂) : x₁ = x₂ := by
  dsimp [vcX] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero) (add_right_cancel h)

lemma vcY_inj {x y₁ y₂ : F} (h : vcY C x y₁ = vcY C x y₂) : y₁ = y₂ := by
  dsimp [vcY] at h
  exact mul_left_cancel₀ (pow_ne_zero 3 C.u.ne_zero) (add_right_cancel (add_right_cancel h))

lemma vcX_inv (x : F) : vcX C (vcX C⁻¹ x) = x := by
  dsimp [vcX]
  rw [WeierstrassCurve.VariableChange.inv_def]
  simp only [Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu]; ring

lemma vcY_inv (x y : F) : vcY C (vcX C⁻¹ x) (vcY C⁻¹ x y) = y := by
  dsimp [vcX, vcY]
  rw [WeierstrassCurve.VariableChange.inv_def]
  simp only [Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu]; ring

lemma vcX_inv_left (x : F) : vcX C⁻¹ (vcX C x) = x := by
  simpa using vcX_inv C⁻¹ x

lemma vcY_inv_left (x y : F) : vcY C⁻¹ (vcX C x) (vcY C x y) = y := by
  simpa using vcY_inv C⁻¹ x y

lemma vc_equation (x y : F) :
    (C • W).toAffine.Equation x y ↔ W.toAffine.Equation (vcX C x) (vcY C x y) := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  change
    y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆) = 0 ↔
      (vcY C x y) ^ 2 + W.a₁ * (vcX C x) * (vcY C x y) + W.a₃ * (vcY C x y) -
        ((vcX C x) ^ 3 + W.a₂ * (vcX C x) ^ 2 + W.a₄ * (vcX C x) + W.a₆) = 0
  rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆]
  simp only [Units.val_inv_eq_inv_val, vcX, vcY]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hrel :
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
          (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
            W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) =
        (C.u : F) ^ 6 *
          (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
            (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
            (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
              (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
                (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) * x +
              (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
                C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁))) := by
    field_simp [hu]; ring
  rw [hrel]
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hu6

lemma vc_negY (x y : F) :
    vcY C x ((C • W).toAffine.negY x y) = W.toAffine.negY (vcX C x) (vcY C x y) := by
  change
    (C.u : F) ^ 3 * (-y - (C • W).a₁ * x - (C • W).a₃) + (C.u : F) ^ 2 * C.s * x + C.t =
      -((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) - W.a₁ * ((C.u : F) ^ 2 * x + C.r) - W.a₃
  rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃]
  simp only [Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu]; ring

lemma vc_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX (vcX C x₁) (vcX C x₂) ((C.u : F) * ℓ + C.s) =
      vcX C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  change
    ((C.u : F) * ℓ + C.s) ^ 2 + W.a₁ * ((C.u : F) * ℓ + C.s) - W.a₂ -
        ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) =
      (C.u : F) ^ 2 * (ℓ ^ 2 + (C • W).a₁ * ℓ - (C • W).a₂ - x₁ - x₂) + C.r
  rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂]
  simp only [Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu]; ring

lemma vc_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : F) * ℓ + C.s) =
      vcY C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  dsimp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
  rw [vc_addX, vc_negY]
  congr 1
  dsimp only [vcX, vcY]
  ring

lemma vc_nonsingular [W.IsElliptic] (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔ W.toAffine.Nonsingular (vcX C x) (vcY C x y) := by
  have hΔW : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  have hΔCW : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔW
  rw [← (C • W).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔCW,
    ← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔW]
  exact vc_equation W C x y

lemma vc_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hyW : vcY C x₁ y₁ ≠ W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) := by
      intro h; rw [← vc_negY] at h; exact hy (vcY_inj C h)
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyW,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    have hdenW : vcY C x₁ y₁ - W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) ≠ 0 := sub_ne_zero.mpr hyW
    have hdenCW : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden_eq :
        (vcY C x₁ y₁ - W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁)) =
          (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      dsimp only [vcX, vcY, WeierstrassCurve.Affine.negY]
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
        Units.val_inv_eq_inv_val]
      field_simp [hu]; ring
    have hnum_eq :
        (3 * (vcX C x₁) ^ 2 + 2 * W.a₂ * (vcX C x₁) + W.a₄ - W.a₁ * (vcY C x₁ y₁)) =
          (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
            (C.u : F) ^ 3 * C.s * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      dsimp only [vcX, vcY, WeierstrassCurve.Affine.negY]
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        Units.val_inv_eq_inv_val]
      field_simp [hu]; ring
    rw [hnum_eq, hden_eq]
    have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
    have hcancel :
        ((C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
            (C.u : F) ^ 3 * C.s * (y₁ - (C • W).toAffine.negY x₁ y₁)) /
          ((C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) =
        ((C.u : F) * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
            C.s * (y₁ - (C • W).toAffine.negY x₁ y₁)) /
          (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      have hmul :
          (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
              (C.u : F) ^ 3 * C.s * (y₁ - (C • W).toAffine.negY x₁ y₁) =
            (C.u : F) ^ 3 * ((C.u : F) * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
              C.s * (y₁ - (C • W).toAffine.negY x₁ y₁)) := by ring
      rw [hmul, mul_div_mul_left _ _ hu3]
    rw [hcancel, add_div, mul_div_cancel_right₀ _ hdenCW]
    ring
  · have hXne : vcX C x₁ ≠ vcX C x₂ := fun h => hx (vcX_inj C h)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hXne, WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsub1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub2 : vcX C x₁ - vcX C x₂ ≠ 0 := sub_ne_zero.mpr hXne
    dsimp only [vcX, vcY] at hsub2 ⊢
    field_simp [hu, hsub1, hsub2]; ring

noncomputable def variableChangePointAddEquiv [DecidableEq F] [W.IsElliptic] :
    (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun
    | .zero => .zero
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y h =>
      .some ((vc_nonsingular W C x y).mp h)
  invFun
    | .zero => .zero
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y h =>
      .some ((vc_nonsingular W C (vcX C⁻¹ x) (vcY C⁻¹ x y)).mpr (by rwa [vcX_inv, vcY_inv]))
  left_inv := by
    rintro (_ | @⟨x, y, h⟩)
    · rfl
    · simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨vcX_inv_left C x, vcY_inv_left C x y⟩
  right_inv := by
    rintro (_ | @⟨x, y, h⟩)
    · rfl
    · simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨vcX_inv C x, vcY_inv C x y⟩
  map_add' := by
    rintro (_ | @⟨x₁, y₁, h₁⟩) (_ | @⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · have hxyW : vcX C x₁ = vcX C x₂ ∧ vcY C x₁ y₁ = W.toAffine.negY (vcX C x₂) (vcY C x₂ y₂) :=
          ⟨congrArg (vcX C) hxy.1, by rw [hxy.2, hxy.1, vc_negY]⟩
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          WeierstrassCurve.Affine.Point.add_of_Y_eq hxyW.1 hxyW.2]
        rfl
      · have hxyW : ¬ (vcX C x₁ = vcX C x₂ ∧ vcY C x₁ y₁ = W.toAffine.negY (vcX C x₂) (vcY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          have hx' := vcX_inj C hx
          rw [hx', ← vc_negY] at hy
          exact hxy ⟨hx', vcY_inj C hy⟩
        rw [WeierstrassCurve.Affine.Point.add_some hxy,
          WeierstrassCurve.Affine.Point.add_some hxyW]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        have hsl := vc_slope W C h₁.1 h₂.1 hxy
        exact ⟨by rw [hsl, vc_addX], by rw [hsl, vc_addY]⟩

end VariableChangePoints

noncomputable def eModPnEquivOfVariableChange
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ)
    [(C • W).IsElliptic] (p n : ℕ) :
    E_mod_pn (C • W) p n ≃+ E_mod_pn W p n := by
  let φ := variableChangePointAddEquiv W C
  have hRange :
      AddSubgroup.map φ.toAddMonoidHom
          (mulByNatHom (RationalPoints (C • W)) (p ^ n)).range =
        (mulByNatHom (RationalPoints W) (p ^ n)).range := by
    ext P
    constructor
    · rintro ⟨Q, ⟨R, rfl⟩, rfl⟩
      refine ⟨φ R, (map_nsmul φ (p ^ n) R).symm⟩
    · rintro ⟨R, rfl⟩
      refine ⟨(p ^ n) • φ.symm R, ⟨φ.symm R, rfl⟩, ?_⟩
      change φ ((p ^ n) • φ.symm R) = (p ^ n) • R
      rw [map_nsmul, AddEquiv.apply_symm_apply]
  exact QuotientAddGroup.congr
    (mulByNatHom (RationalPoints (C • W)) (p ^ n)).range
    (mulByNatHom (RationalPoints W) (p ^ n)).range
    φ hRange

theorem finite_eModPn_iff_of_variableChange
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ)
    [(C • W).IsElliptic] (p n : ℕ) :
    Finite (E_mod_pn (C • W) p n) ↔ Finite (E_mod_pn W p n) :=
  Equiv.finite_iff (eModPnEquivOfVariableChange W C p n).toEquiv

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.variableChangePointAddEquiv
#print axioms Imscribing.Millennium.BSDResolution.finite_eModPn_iff_of_variableChange
