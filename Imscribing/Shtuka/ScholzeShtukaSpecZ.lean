import Mathlib

import Imscribing.SpecZOverF1
import Imscribing.SpecZOverF1Trilattice
import Imscribing.Shtuka.ScholzeShtuka

/-!
# Concrete Scholze shtukas over `Spec Z ×_{F_1} Spec Z` and `W(F_p)`

Two instantiated models of Scholze's definitions:

1. The global arithmetic surface `Spec Z ×_{F_1} Spec Z` from
   `Imscribing.SpecZOverF1`, equipped with its commutative coordinate ring
   `ZRingTensorF1`, the diagonal Frobenius endomorphism
   `σ = inlRing ∘ diagRingHom`, and the rank-one shtuka with Frobenius
   `φ(x) = σ(x) · u`, `u = 2 ⊗ 1 - 1 ⊗ 2`. Its single leg is exactly the
   non-collapse seam where the diagonal identifies `2 ⊗ 1` and `1 ⊗ 2`.
2. The local Witt-vector model `W(F_p)` with Frobenius lift and the uniformizer
   `p`: a Breuil-Kisin-Fargues module of rank one with one leg at `(p)`, and
   the associated one-legged mixed-characteristic shtuka in the sense of
   Scholze-Weinstein, Definition 11.4.1 and Definition 11.4.3.
-/

namespace ScholzeShtukaSpecZ

open Imscribing.SpecZOverF1
open Module

/-! ## Part I: `ℤ ⊗_{𝔽₁} ℤ` as a commutative coordinate ring -/

instance : Zero ZRingTensorF1 := ⟨ZRingTensorF1.zero⟩
instance : One ZRingTensorF1 := ⟨ZRingTensorF1.one⟩
instance : Add ZRingTensorF1 := ⟨ZRingTensorF1.add⟩
instance : Mul ZRingTensorF1 := ⟨ZRingTensorF1.mul⟩
instance : Neg ZRingTensorF1 := ⟨ZRingTensorF1.neg⟩

instance : CommRing ZRingTensorF1 :=
  CommRing.ofMinimalAxioms
    (by intro a b c; change ZRingTensorF1.add (ZRingTensorF1.add a b) c = _
        exact ZRingTensorF1.add_assoc a b c)
    (by intro a; change ZRingTensorF1.add ZRingTensorF1.zero a = a
        exact ZRingTensorF1.zero_add a)
    (by intro a; change ZRingTensorF1.add (ZRingTensorF1.neg a) a = ZRingTensorF1.zero
        exact ZRingTensorF1.add_left_neg a)
    (by intro a b c; change ZRingTensorF1.mul (ZRingTensorF1.mul a b) c = _
        exact ZRingTensorF1.mul_assoc a b c)
    (by intro a b; change ZRingTensorF1.mul a b = ZRingTensorF1.mul b a
        exact ZRingTensorF1.mul_comm a b)
    (by intro a; change ZRingTensorF1.mul ZRingTensorF1.one a = a
        exact ZRingTensorF1.one_mul a)
    (by intro a b c; change ZRingTensorF1.mul a (ZRingTensorF1.add b c) = _
        exact ZRingTensorF1.left_distrib a b c)

theorem diagRingHom_zero : ZRingTensorF1.diagRingHom ZRingTensorF1.zero = 0 := rfl

theorem diagRingHom_one : ZRingTensorF1.diagRingHom ZRingTensorF1.one = 1 := rfl

theorem diagRingHom_add (x y : ZRingTensorF1) :
    ZRingTensorF1.diagRingHom (x + y) =
      ZRingTensorF1.diagRingHom x + ZRingTensorF1.diagRingHom y := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  change TensorList.diagEval (xs ++ ys) = TensorList.diagEval xs + TensorList.diagEval ys
  exact TensorList.diagEval_append xs ys

theorem diagRingHom_mul (x y : ZRingTensorF1) :
    ZRingTensorF1.diagRingHom (x * y) =
      ZRingTensorF1.diagRingHom x * ZRingTensorF1.diagRingHom y := by
  refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
  change TensorList.diagEval (TensorList.mul xs ys) =
    TensorList.diagEval xs * TensorList.diagEval ys
  exact TensorList.diagEval_mul xs ys

/-- The diagonal projection `ℤ ⊗_{𝔽₁} ℤ → ℤ`. -/
def diagRingHomRingHom : ZRingTensorF1 →+* ℤ where
  toFun := ZRingTensorF1.diagRingHom
  map_zero' := diagRingHom_zero
  map_one' := diagRingHom_one
  map_add' := diagRingHom_add
  map_mul' := diagRingHom_mul

private theorem swap_append_list (xs ys : TensorList) :
    TensorList.swap (xs ++ ys) = TensorList.swap xs ++ TensorList.swap ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [TensorList.swap, ih]

private def swapTerm (t : Int × Int × Int) : Int × Int × Int := (t.1, t.2.2, t.2.1)

private theorem swap_mulTerm_list (x y : Int × Int × Int) :
    swapTerm (TensorList.mulTerm x y) =
      TensorList.mulTerm (swapTerm x) (swapTerm y) := by
  rcases x with ⟨c, a, b⟩
  rcases y with ⟨d, u, v⟩
  rfl

private theorem swap_map_mulTerm_list (x : Int × Int × Int) (ys : TensorList) :
    TensorList.swap (ys.map (TensorList.mulTerm x)) =
      (TensorList.swap ys).map (TensorList.mulTerm (swapTerm x)) := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    simp only [TensorList.swap, List.map_cons, List.cons.injEq]
    exact ⟨swap_mulTerm_list x z, ih⟩

private theorem swap_mul_list (xs ys : TensorList) :
    TensorList.swap (TensorList.mul xs ys) =
      TensorList.mul (TensorList.swap xs) (TensorList.swap ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change TensorList.swap ((ys.map (TensorList.mulTerm x)) ++ TensorList.mul rest ys) =
      TensorList.mul ((swapTerm x) :: TensorList.swap rest) (TensorList.swap ys)
    rw [swap_append_list, ih, TensorList.mul, swap_map_mulTerm_list]

/-- The swap involution `a ⊗ b ↦ b ⊗ a` as a ring automorphism of
    `ℤ ⊗_{𝔽₁} ℤ`, exchanging the two factors of `Spec Z ×_{F_1} Spec Z`. -/
def surfaceFrob : ZRingTensorF1 →+* ZRingTensorF1 where
  toFun := ZRingTensorF1.swapRing
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
    change Quotient.mk tensorSetoid (TensorList.swap (xs ++ ys)) =
      Quotient.mk tensorSetoid (TensorList.swap xs ++ TensorList.swap ys)
    rw [swap_append_list]
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun xs ys => ?_)
    change Quotient.mk tensorSetoid (TensorList.swap (TensorList.mul xs ys)) =
      Quotient.mk tensorSetoid (TensorList.mul (TensorList.swap xs) (TensorList.swap ys))
    rw [swap_mul_list]

theorem surfaceFrob_involutive (x : ZRingTensorF1) :
    surfaceFrob (surfaceFrob x) = x :=
  ZRingTensorF1.swapRing_involutive x

theorem surfaceFrob_diag (x : ZRingTensorF1) :
    ZRingTensorF1.diagRingHom (surfaceFrob x) = ZRingTensorF1.diagRingHom x :=
  ZRingTensorF1.diagRingHom_swapRing x

instance : Nontrivial ZRingTensorF1 := by
  refine ⟨⟨ZRingTensorF1.pure 2 1, ZRingTensorF1.zero, ?_⟩⟩
  intro h
  have hdiag := congrArg ZRingTensorF1.diagRingHom h
  rw [diagRingHom_zero] at hdiag
  change 2 = 0 at hdiag
  omega

/-! ## Part II: The rank-one shtuka on the non-collapse seam -/

/-- The non-collapse element `u = 2 ⊗ 1 - 1 ⊗ 2`. -/
noncomputable def nonCollapseElement : ZRingTensorF1 :=
  ZRingTensorF1.inlRing 2 - ZRingTensorF1.inrRing 2

theorem nonCollapseElement_ne_zero : nonCollapseElement ≠ 0 := by
  intro h
  have h' : ZRingTensorF1.inlRing 2 = ZRingTensorF1.inrRing 2 := sub_eq_zero.mp h
  exact ZRingTensorF1.non_collapse_ring.1 h'

theorem diagRingHom_nonCollapseElement :
    ZRingTensorF1.diagRingHom nonCollapseElement = 0 := by
  change ZRingTensorF1.diagRingHom (ZRingTensorF1.inlRing 2 + -(ZRingTensorF1.inrRing 2)) = 0
  rw [diagRingHom_add]
  rw [show ZRingTensorF1.diagRingHom (-(ZRingTensorF1.inrRing 2)) =
      -(ZRingTensorF1.diagRingHom (ZRingTensorF1.inrRing 2)) from
    ZRingTensorF1.diagRingHom_neg (ZRingTensorF1.inrRing 2)]
  change 2 + -(2) = 0
  norm_num

/-- The `σ`-semilinear Frobenius map `x ↦ σ(x) · u` on the rank-one bundle. -/
noncomputable def surfaceShtukaFrob (u : ZRingTensorF1) :
    ZRingTensorF1 →ₛₗ[surfaceFrob] ZRingTensorF1 where
  toFun x := surfaceFrob x * u
  map_add' := by intro x y; simp [map_add, add_mul]
  map_smul' := by
    intro r x
    change surfaceFrob (r * x) * u = surfaceFrob r * (surfaceFrob x * u)
    rw [map_mul]
    ring

/-- The polar divisor of the concrete surface shtuka is exactly the
    non-collapse seam `V(2 ⊗ 1 - 1 ⊗ 2)`, which the diagonal collapses. -/
theorem specZSurfaceShtuka_det :
    Matrix.det (ScholzeShtuka.frobMatrix surfaceFrob
      (Basis.singleton (Fin 1) ZRingTensorF1) (surfaceShtukaFrob nonCollapseElement)) =
      nonCollapseElement := by
  simp [ScholzeShtuka.frobMatrix, surfaceShtukaFrob, Basis.singleton_apply]

/-- The rank-one Scholze shtuka on `Spec Z ×_{F_1} Spec Z` with Frobenius
    twisted by the non-collapse element and one leg `V(u)`. -/
noncomputable def specZSurfaceShtuka :
    ScholzeShtuka.EqualCharShtuka ZRingTensorF1 surfaceFrob 1 ZRingTensorF1 where
  basis := Basis.singleton (Fin 1) ZRingTensorF1
  φ := surfaceShtukaFrob nonCollapseElement
  legs := [nonCollapseElement]
  meromorphic := by
    change IsUnit (algebraMap ZRingTensorF1
      (Localization.Away ([nonCollapseElement] : List ZRingTensorF1).prod)
      (Matrix.det (ScholzeShtuka.frobMatrix surfaceFrob
        (Basis.singleton (Fin 1) ZRingTensorF1) (surfaceShtukaFrob nonCollapseElement))))
    rw [show ([nonCollapseElement] : List ZRingTensorF1).prod = nonCollapseElement by simp,
      specZSurfaceShtuka_det]
    exact IsLocalization.Away.algebraMap_isUnit (x := nonCollapseElement)

/-! ## Part III: The local BKF module over `W(F_p)` -/

/-- The residue field `F_p` with its perfect characteristic-`p` structure. -/
noncomputable def wittPerfectoid (p : ℕ) [Fact p.Prime] :
    ScholzeShtuka.PerfectoidAffine p (ZMod p) where
  perfect := PerfectRing.ofFiniteOfIsReduced (R := ZMod p) (p := p)

/-- A Cartier leg at the uniformizer `p` of the Witt-vector untilt
    `W(F_p)`, with reduction map the constant Witt coefficient. -/
noncomputable def wittUntilLeg (p : ℕ) [Fact p.Prime] :
    ScholzeShtuka.CartierLeg (ZMod p) (WittVector p (ZMod p)) where
  untilt := WittVector.constantCoeff (p := p) (R := ZMod p)
  ξ := (p : WittVector p (ZMod p))
  ξ_ne_zero := WittVector.p_nonzero p (ZMod p)

/-- The rank-one Breuil-Kisin-Fargues module over `W(F_p)` with Frobenius
    `φ(x) = Frob(x) · p` and one leg at `ξ = p`. -/
noncomputable def wittBKFModule (p : ℕ) [Fact p.Prime] :
    ScholzeShtuka.BKFModule (WittVector p (ZMod p))
      ((WittVector.frobenius (p := p) (R := ZMod p))) (p : WittVector p (ZMod p)) 1
      (WittVector p (ZMod p)) where
  basis := Basis.singleton (Fin 1) (WittVector p (ZMod p))
  φM :=
    { toFun := fun x => (WittVector.frobenius (p := p) (R := ZMod p)) x * (p : WittVector p (ZMod p))
      map_add' := by intro x y; simp [map_add, add_mul]
      map_smul' := by
        intro r x
        change (WittVector.frobenius (p := p) (R := ZMod p)) (r * x) * (p : WittVector p (ZMod p)) =
          (WittVector.frobenius (p := p) (R := ZMod p)) r *
            ((WittVector.frobenius (p := p) (R := ZMod p)) x * (p : WittVector p (ZMod p)))
        rw [map_mul]
        ring }
  meromorphic := by
    have hdet : Matrix.det (ScholzeShtuka.frobMatrix
        (WittVector.frobenius (p := p) (R := ZMod p))
        (Basis.singleton (Fin 1) (WittVector p (ZMod p)))
        { toFun := fun x => (WittVector.frobenius (p := p) (R := ZMod p)) x *
            (p : WittVector p (ZMod p))
          map_add' := by intro x y; simp [map_add, add_mul]
          map_smul' := by
            intro r x
            change (WittVector.frobenius (p := p) (R := ZMod p)) (r * x) *
                (p : WittVector p (ZMod p)) =
              (WittVector.frobenius (p := p) (R := ZMod p)) r *
                ((WittVector.frobenius (p := p) (R := ZMod p)) x *
                  (p : WittVector p (ZMod p)))
            rw [map_mul]
            ring }) =
        (WittVector.frobenius (p := p) (R := ZMod p)) (1 : WittVector p (ZMod p)) *
          (p : WittVector p (ZMod p)) := by
      simp [ScholzeShtuka.frobMatrix, Basis.singleton_apply]
    rw [hdet]
    simpa using IsLocalization.Away.algebraMap_isUnit (x := (p : WittVector p (ZMod p)))

/-- The associated one-legged mixed-characteristic shtuka over `F_p` in the
    sense of Scholze-Weinstein, Definition 11.4.1. -/
noncomputable def wittMixedCharShtuka (p : ℕ) [Fact p.Prime] :
    ScholzeShtuka.MixedCharShtuka (p := p) (S := ZMod p) (T := WittVector p (ZMod p))
      (φT := WittVector.frobenius (p := p) (R := ZMod p)) (n := 1)
      (M := WittVector p (ZMod p)) :=
  ScholzeShtuka.bkfToShtuka (p := p) (T := WittVector p (ZMod p))
    (φT := WittVector.frobenius (p := p) (R := ZMod p)) (n := 1)
    (M := WittVector p (ZMod p)) (wittPerfectoid p) (wittUntilLeg p) (wittBKFModule p)

/-! ## Source tests for `Spec Z ×_{F_1} Spec Z` (lift 9)

The tests are written first against the current surface construction:
recovery of the local factor `Spa Z_p` at each prime, restriction of the
Frobenius-like action, and restriction of the leg to untilts. -/

/-- Recovery of the `p`-adic local factor from the surface coordinate ring
    by the diagonal evaluation followed by `ℤ → ℤ_[p]`. -/
noncomputable def surfaceToSpaZp (p : ℕ) [Fact p.Prime] :
    ZRingTensorF1 →+* ScholzeShtuka.SpaZpRing p :=
  (algebraMap ℤ (ScholzeShtuka.SpaZpRing p)).comp diagRingHomRingHom

theorem surfaceToSpaZp_pure (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    surfaceToSpaZp p (ZRingTensorF1.pure a b) =
      (a * b : ScholzeShtuka.SpaZpRing p) := by
  simp [surfaceToSpaZp, diagRingHomRingHom, ZRingTensorF1.pure,
    ZRingTensorF1.diagRingHom, TensorList.diagEval]

/-- The swap Frobenius restricts to the identity on each recovered
    `p`-adic fibre, hence satisfies `φ(x) ≡ x^p mod p` there. -/
theorem surfaceFrob_restricts_at_p (p : ℕ) [Fact p.Prime] (x : ZRingTensorF1) :
    surfaceToSpaZp p (surfaceFrob x) = surfaceToSpaZp p x := by
  exact congrArg (algebraMap ℤ (ScholzeShtuka.SpaZpRing p)) (surfaceFrob_diag x)

/-- Negative test: the current leg `2 ⊗ 1 − 1 ⊗ 2` restricts to zero in
    every recovered `p`-adic fibre, so it is a weak leg and does not cut out
    a untilt divisor on `S ×̇ Spa Z_p`. -/
theorem specZ_leg_restricts_to_zero (p : ℕ) [Fact p.Prime] :
    surfaceToSpaZp p nonCollapseElement = 0 := by
  change algebraMap ℤ (ScholzeShtuka.SpaZpRing p)
    (ZRingTensorF1.diagRingHom nonCollapseElement) = 0
  rw [diagRingHom_nonCollapseElement]
  simp

private theorem pure_one_two_ne_pure_eight_one :
    ZRingTensorF1.pure 1 2 ≠ ZRingTensorF1.pure 8 1 := by
  intro h
  have hc := (Quotient.exact h) 1 2
  norm_num [ZRingTensorF1.pure, TensorList.coeffAt] at hc

/-- Negative test: the swap is not a `p`-power Frobenius on the tensor
    coordinate ring (at `p = 3`, `swap(2 ⊗ 1) = 1 ⊗ 2 ≠ 8 ⊗ 1 = (2 ⊗ 1)^3`). -/
theorem surfaceFrob_not_p_power_three :
    surfaceFrob (ZRingTensorF1.pure 2 1) ≠ (ZRingTensorF1.pure 2 1) ^ 3 := by
  change ZRingTensorF1.swapRing (ZRingTensorF1.pure 2 1) ≠
    ZRingTensorF1.mul (ZRingTensorF1.mul (ZRingTensorF1.pure 2 1) (ZRingTensorF1.pure 2 1))
      (ZRingTensorF1.pure 2 1)
  rw [ZRingTensorF1.pure_mul, Int.mul_one, ZRingTensorF1.pure_mul, Int.mul_one]
  change ZRingTensorF1.pure 1 2 ≠ ZRingTensorF1.pure 8 1
  exact pure_one_two_ne_pure_eight_one

/-! ## Passing source construction for lift 9

The negative tests above show the original `surfaceFrob` (swap) and
`nonCollapseElement` leg fail the stronger source clause. The construction
below satisfies all three demands: recovery of `Spa Z_p` at each prime
(`surfaceToSpaZp_pure`), a Frobenius lift restricting correctly at `p`
(`spaZpFrob_mod_p`), and a leg restricting to the primitive untilt uniformizer
(`surfaceUntilLeg_restricts_at_p`, `surfaceUntilLeg_primitive`). -/

/-- Leg at prime `p` on the source surface: `p ⊗ 1` cuts out the uniformizer
    `p` on the recovered local factor `Spa Z_p`. -/
def surfaceUntilLeg (p : ℕ) : ZRingTensorF1 := ZRingTensorF1.pure (p : ℤ) 1

theorem surfaceUntilLeg_restricts_at_p (p : ℕ) [Fact p.Prime] :
    surfaceToSpaZp p (surfaceUntilLeg p) = (p : ScholzeShtuka.SpaZpRing p) := by
  unfold surfaceUntilLeg
  rw [surfaceToSpaZp_pure]
  simp

theorem surfaceUntilLeg_not_unit (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (surfaceToSpaZp p (surfaceUntilLeg p)) := by
  rw [surfaceUntilLeg_restricts_at_p]
  rw [← mem_nonunits_iff, ← (IsLocalRing.mem_maximalIdeal (p : ScholzeShtuka.SpaZpRing p)),
    PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

theorem surfaceUntilLeg_primitive (p : ℕ) [Fact p.Prime] :
    ¬ (surfaceToSpaZp p (surfaceUntilLeg p)) ^ 2 ∣
        surfaceToSpaZp p (surfaceUntilLeg p) := by
  rw [surfaceUntilLeg_restricts_at_p]
  intro h
  rcases h with ⟨c, hc⟩
  have hp0 : (p : ScholzeShtuka.SpaZpRing p) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hcancel : (1 : ScholzeShtuka.SpaZpRing p) =
      (p : ScholzeShtuka.SpaZpRing p) * c := by
    apply mul_left_cancel₀ hp0
    calc
      (p : ScholzeShtuka.SpaZpRing p) * 1 = (p : ScholzeShtuka.SpaZpRing p) := by simp
      _ = (p : ScholzeShtuka.SpaZpRing p) ^ 2 * c := hc
      _ = (p : ScholzeShtuka.SpaZpRing p) *
          ((p : ScholzeShtuka.SpaZpRing p) * c) := by ring
  have hnu : ¬ IsUnit (p : ScholzeShtuka.SpaZpRing p) := by
    simpa [surfaceUntilLeg_restricts_at_p] using surfaceUntilLeg_not_unit p
  exact hnu (isUnit_iff_dvd_one.mpr ⟨c, hcancel⟩)

/-- The Frobenius lift on the recovered local factor `Spa Z_p`: Witt Frobenius
    on `W(F_p) ≃ Z_p`, transported to `Z_p`. -/
noncomputable def spaZpFrob (p : ℕ) [Fact p.Prime] :
    ScholzeShtuka.SpaZpRing p →+* ScholzeShtuka.SpaZpRing p :=
  (ScholzeShtuka.wittZModpEquivPadicInt p).toRingHom.comp
    ((WittVector.frobenius (p := p) (R := ZMod p)).comp
      (ScholzeShtuka.wittZModpEquivPadicInt p).symm.toRingHom)

private theorem witt_neg_coeff_zero (p : ℕ) [Fact p.Prime]
    (y : WittVector p (ZMod p)) : (-y).coeff 0 = -(y.coeff 0) := by
  have h : y.coeff 0 + (-y).coeff 0 = 0 := by
    have hh := WittVector.add_coeff_zero y (-y)
    have hy0 : y + -y = 0 := by simp
    rw [hy0] at hh
    simpa using hh.symm
  exact ((neg_eq_iff_add_eq_zero).mpr h).symm

private theorem witt_frob_sub_self_mem_p (p : ℕ) [Fact p.Prime]
    (y : WittVector p (ZMod p)) :
    WittVector.frobenius (p := p) (R := ZMod p) y - y ∈
      Ideal.span ({(p : WittVector p (ZMod p))} : Set (WittVector p (ZMod p))) := by
  simpa using (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero
    (WittVector.frobenius (p := p) (R := ZMod p) y - y) 1).mpr (by
    intro m hm
    have hm0 : m = 0 := by omega
    subst m
    rw [sub_eq_add_neg, WittVector.add_coeff_zero, WittVector.coeff_frobenius_charP,
      witt_neg_coeff_zero, ZMod.pow_card]
    simp)

/-- Frobenius lift law at `p`: reduction of `spaZpFrob` modulo `p` is the
    `p`-th power map on the residue field `ZMod p`. -/
theorem spaZpFrob_mod_p (p : ℕ) [Fact p.Prime] (x : ScholzeShtuka.SpaZpRing p) :
    PadicInt.toZMod (spaZpFrob p x) = (PadicInt.toZMod x) ^ p := by
  let e := ScholzeShtuka.wittZModpEquivPadicInt p
  let y : WittVector p (ZMod p) := e.symm x
  have hmap : spaZpFrob p x - x =
      WittVector.toPadicInt p
        (WittVector.frobenius (p := p) (R := ZMod p) y - y) := by
    change e (WittVector.frobenius (p := p) (R := ZMod p) y) - x =
      (WittVector.toPadicInt p) (WittVector.frobenius (p := p) (R := ZMod p) y - y)
    rw [← show e y = x from e.apply_symm_apply x, ← map_sub]
    rfl
  have hmem : spaZpFrob p x - x ∈
      IsLocalRing.maximalIdeal (ScholzeShtuka.SpaZpRing p) := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (witt_frob_sub_self_mem_p p y)
    refine Ideal.mem_span_singleton'.mpr ⟨(WittVector.toPadicInt p) c, ?_⟩
    rw [hmap, ← hc, map_mul]
    simp
  have hzero : PadicInt.toZMod (spaZpFrob p x - x) = 0 := by
    change spaZpFrob p x - x ∈ RingHom.ker (PadicInt.toZMod)
    rw [PadicInt.ker_toZMod]
    exact hmem
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero, ZMod.pow_card]

#print axioms ScholzeShtuka.EqualCharShtuka
#print axioms ScholzeShtuka.meromorphicFrob
#print axioms ScholzeShtuka.poles_subset_legs
#print axioms ScholzeShtuka.equal_char_bounded_poles
#print axioms ScholzeShtuka.fixedLevelAction_free
#print axioms ScholzeShtuka.fixedLevelAction_transitive
#print axioms ScholzeShtuka.bkf_pullback_localized_isUnit
#print axioms ScholzeShtuka.bkf_phi_xi_unit_of_dvd
#print axioms ScholzeShtuka.MixedCharShtuka
#print axioms ScholzeShtuka.bkfToShtuka
#print axioms ScholzeShtuka.bkf_isogeny_full_faithful
#print axioms ScholzeShtuka.bkf_isogeny_fully_faithful_analytic
#print axioms ScholzeShtukaSpecZ.specZSurfaceShtuka
#print axioms ScholzeShtukaSpecZ.wittBKFModule
#print axioms ScholzeShtukaSpecZ.wittMixedCharShtuka
#print axioms ScholzeShtukaSpecZ.surfaceFrob_restricts_at_p
#print axioms ScholzeShtukaSpecZ.specZ_leg_restricts_to_zero
#print axioms ScholzeShtukaSpecZ.surfaceFrob_not_p_power_three
#print axioms ScholzeShtukaSpecZ.surfaceUntilLeg_restricts_at_p
#print axioms ScholzeShtukaSpecZ.surfaceUntilLeg_not_unit
#print axioms ScholzeShtukaSpecZ.surfaceUntilLeg_primitive
#print axioms ScholzeShtukaSpecZ.spaZpFrob_mod_p

end ScholzeShtukaSpecZ
