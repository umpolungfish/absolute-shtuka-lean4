import Imscribing.Millennium.TrilatticeBSDArithmetic

/-!
# Frobenius algebra kernel for `W11a1` (`11a1`)

Foundation for the unconditional Hasse bound. This module sets up the
Frobenius endomorphism of the special fiber of `11a1` at a prime `p` and
identifies the Frobenius-fixed point group with `E(𝔽_p)`.

The minimal model of `11a1` is `Y² + Y = X³ - X²` with discriminant `Δ = -11`.
Frobenius `x ↦ x ^ p` acts as an `𝔽_p`-algebra endomorphism of an algebraic
closure `K` of `𝔽_p`, hence as a group endomorphism `Φ` of the point group
`E(K)` via `WeierstrassCurve.Affine.Point.map`. Its fixed subgroup is exactly
the image of `E(𝔽_p)`, and

`t_p = p + 1 - |E(𝔽_p)| = p + 1 - |ker(Φ - 1)|`.

Subsequent increments build the divisor/Picard machinery, the Weil pairing,
the Tate module, the characteristic polynomial `X² - t_p X + p`, the quadratic
law, and finally the kernel-counting statement and the Hasse bound.
-/

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open WeierstrassCurve.Affine Polynomial

variable (p : ℕ) [Fact (Nat.Prime p)]

/-! ## The special fiber of `11a1` at `p` -/

/-- The special fiber of the minimal model of `11a1` at `p`:
`Y² + Y = X³ - X²` over `𝔽_p`. -/
def W11a1p : WeierstrassCurve (ZMod p) := W11a1_int.map (Int.castRingHom (ZMod p))

theorem W11a1p_toAffine_Point :
    (W11a1p p).toAffine.Point = WeierstrassCurve.Affine.Point (W11a1p p) := rfl

/-! ## Frobenius on an algebraic closure of `𝔽_p` -/

/-- An algebraic closure of `𝔽_p`. -/
abbrev FrobK := AlgebraicClosure (ZMod p)

local instance decEqFrobK : DecidableEq (FrobK p) := fun a b => Classical.propDecidable (a = b)

theorem algebraMap_FrobK_injective :
    Function.Injective (algebraMap (ZMod p) (FrobK p)) := by
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hzero : algebraMap (ZMod p) (FrobK p) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have key : (1 : FrobK p) = 0 := by
    have h1 : ((a - b) * (a - b)⁻¹ : ZMod p) = 1 := mul_inv_cancel₀ hsub
    calc (1 : FrobK p)
        = algebraMap (ZMod p) (FrobK p) ((a - b) * (a - b)⁻¹) := by rw [h1, map_one]
      _ = algebraMap (ZMod p) (FrobK p) (a - b)
            * algebraMap (ZMod p) (FrobK p) (a - b)⁻¹ := map_mul _ _ _
      _ = 0 := by rw [hzero, zero_mul]
  exact one_ne_zero key

/-- The natural number cast into `K` factors through `algebraMap` from `𝔽_p`. -/
theorem natCast_FrobK_eq (n : ℕ) :
    (n : FrobK p) = algebraMap (ZMod p) (FrobK p) (n : ZMod p) :=
  (map_natCast (algebraMap (ZMod p) (FrobK p)) n).symm

local instance charP_FrobK : CharP (FrobK p) p where
  cast_eq_zero_iff n := by
    rw [natCast_FrobK_eq, map_eq_zero_iff _ (algebraMap_FrobK_injective p),
      CharP.cast_eq_zero_iff]

/-- Frobenius `x ↦ x ^ p` as an `𝔽_p`-algebra endomorphism of `K`. -/
def frobHom : FrobK p →ₐ[ZMod p] FrobK p where
  toFun x := x ^ p
  map_one' := by simp
  map_zero' := by
    rw [zero_pow (n := p) (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))]
  map_add' x y := by rw [_root_.add_pow_char]
  map_mul' x y := by simp [mul_pow]
  commutes' r := by rw [← map_pow, ZMod.pow_card]

theorem frobHom_apply (x : FrobK p) : frobHom p x = x ^ p := rfl

theorem frobHom_injective : Function.Injective (frobHom p) := by
  have hp0 : p ≠ 0 := by
    have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  intro x y h
  have h0 : (frobHom p) (x - y) = 0 := by rw [map_sub, h, sub_self]
  rw [frobHom_apply] at h0
  have hy : x - y = 0 := (pow_eq_zero_iff (n := p) hp0).mp h0
  rw [sub_eq_zero] at hy
  exact hy

theorem frobHom_surjective : Function.Surjective (frobHom p) := by
  intro y
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (k := FrobK p) y
    ((Fact.out : Nat.Prime p).pos)
  exact ⟨x, by rw [frobHom_apply]; exact hx⟩

theorem frobHom_bijective : Function.Bijective (frobHom p) :=
  ⟨frobHom_injective p, frobHom_surjective p⟩

/-- Frobenius fixes exactly the prime subfield. -/
theorem frobHom_fixed_iff (x : FrobK p) :
    frobHom p x = x ↔ x ∈ (⊥ : Subfield (FrobK p)) := by
  rw [frobHom_apply, ← Subfield.mem_bot_iff_pow_eq_self (F := FrobK p) p]

/-- Every element of the prime subfield is hit by `algebraMap` from `𝔽_p`. -/
theorem exists_algebraMap_of_mem_bot {x : FrobK p} (hx : x ∈ (⊥ : Subfield (FrobK p))) :
    ∃ a : ZMod p, algebraMap (ZMod p) (FrobK p) a = x := by
  rw [mem_bot_iff_intCast p (K := FrobK p)] at hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨(n : ZMod p), ?_⟩
  have hsame : algebraMap (ZMod p) (FrobK p) ((n : ℤ) : ZMod p) = ((n : ℤ) : FrobK p) :=
    map_intCast (algebraMap (ZMod p) (FrobK p)) n
  exact hsame.trans hn

/-! ## The Frobenius endomorphism of `E(K)` -/

/-- The point group `E(K)` of the special fiber over the algebraic closure. -/
abbrev EK : Type := WeierstrassCurve.Affine.Point ((W11a1p p).baseChange (FrobK p))

/-- The `x`-coordinate of a `K`-point, junk value `0` at infinity. -/
def pointX (P : EK p) : FrobK p := by
  rcases P with _ | @⟨x, y, h⟩
  · exact 0
  · exact x

/-- The `y`-coordinate of a `K`-point, junk value `0` at infinity. -/
def pointY (P : EK p) : FrobK p := by
  rcases P with _ | @⟨x, y, h⟩
  · exact 0
  · exact y

/-- The Frobenius endomorphism of `E(K)`: `(x, y) ↦ (x ^ p, y ^ p)`. -/
def frobPoint : EK p →+ EK p := WeierstrassCurve.Affine.Point.map (frobHom p)

/-- The Frobenius-fixed subgroup of `E(K)`, i.e. `E(𝔽_p)`. -/
def frobFixedSub : AddSubgroup (EK p) where
  carrier := {P | frobPoint p P = P}
  zero_mem' := by simp [frobPoint, WeierstrassCurve.Affine.Point.map_zero]
  add_mem' := by
    intro a b ha hb
    show frobPoint p (a + b) = a + b
    rw [map_add, ha, hb]
  neg_mem' := by
    intro a ha
    show frobPoint p (-a) = -a
    rw [map_neg, ha]

theorem mem_frobFixedSub (P : EK p) : P ∈ frobFixedSub p ↔ frobPoint p P = P := Iff.rfl

/-- The base-change embedding `E(𝔽_p) ↪ E(K)`. -/
def embFp : WeierstrassCurve.Affine.Point (W11a1p p) →+ EK p :=
  WeierstrassCurve.Affine.Point.map (IsScalarTower.toAlgHom (ZMod p) (ZMod p) (FrobK p))

/-! ## Frobenius-fixed points equal `E(𝔽_p)` -/

theorem frobHom_fixed_algebraMap (a : ZMod p) :
    frobHom p (algebraMap (ZMod p) (FrobK p) a) = algebraMap (ZMod p) (FrobK p) a :=
  (frobHom p).commutes a

private lemma toAlgHomFrob_injective :
    Function.Injective (IsScalarTower.toAlgHom (ZMod p) (ZMod p) (FrobK p)) := by
  intro u v h
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at h
  exact algebraMap_FrobK_injective p h

theorem embFp_injective : Function.Injective (embFp p) :=
  WeierstrassCurve.Affine.Point.map_injective
    (IsScalarTower.toAlgHom (ZMod p) (ZMod p) (FrobK p))

theorem frobPoint_embFp (P : WeierstrassCurve.Affine.Point (W11a1p p)) :
    frobPoint p (embFp p P) = embFp p P := by
  rcases P with _ | @⟨x, y, h⟩
  · rfl
  · simp only [frobPoint, embFp]
    show WeierstrassCurve.Affine.Point.some _ = WeierstrassCurve.Affine.Point.some _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨(frobHom p).commutes x, (frobHom p).commutes y⟩

theorem exists_embFp_of_frobFixed (P : EK p) (hP : frobPoint p P = P) :
    ∃ Q : WeierstrassCurve.Affine.Point (W11a1p p), embFp p Q = P := by
  rcases P with _ | @⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · simp only [frobPoint] at hP
    rw [WeierstrassCurve.Affine.Point.map_some] at hP
    obtain ⟨hx, hy⟩ : frobHom p x = x ∧ frobHom p y = y := by
      simpa only [WeierstrassCurve.Affine.Point.some.injEq] using
        WeierstrassCurve.Affine.Point.some.inj hP
    obtain ⟨a, ha⟩ := exists_algebraMap_of_mem_bot p ((frobHom_fixed_iff p x).mp hx)
    obtain ⟨b, hb⟩ := exists_algebraMap_of_mem_bot p ((frobHom_fixed_iff p y).mp hy)
    have h' : ((W11a1p p).baseChange (FrobK p)).toAffine.Nonsingular
        (algebraMap (ZMod p) (FrobK p) a) (algebraMap (ZMod p) (FrobK p) b) := by
      rw [← ha, ← hb] at h
      exact h
    have h₀ : ((W11a1p p).baseChange (ZMod p)).toAffine.Nonsingular a b :=
      (WeierstrassCurve.Affine.baseChange_nonsingular _ _ (toAlgHomFrob_injective p)).mp h'
    refine ⟨WeierstrassCurve.Affine.Point.some h₀, ?_⟩
    have hms := WeierstrassCurve.Affine.Point.map_some
      (IsScalarTower.toAlgHom (ZMod p) (ZMod p) (FrobK p)) h₀
    have hfin : WeierstrassCurve.Affine.Point.some
        ((WeierstrassCurve.Affine.baseChange_nonsingular a b
          (toAlgHomFrob_injective p)).mpr h₀) = Point.some h := by
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(IsScalarTower.toAlgHom_apply (ZMod p) (ZMod p) (FrobK p) a).trans ha,
        (IsScalarTower.toAlgHom_apply (ZMod p) (ZMod p) (FrobK p) b).trans hb⟩
    exact hms.trans hfin

/-- The bijection `E(𝔽_p) → Frobenius-fixed subgroup of `E(K)`. -/
noncomputable def toFixed (Q : WeierstrassCurve.Affine.Point (W11a1p p)) : frobFixedSub p :=
  ⟨embFp p Q, frobPoint_embFp p Q⟩

theorem toFixed_injective : Function.Injective (toFixed p) := fun u v h =>
  embFp_injective p (congrArg Subtype.val h)

theorem toFixed_surjective : Function.Surjective (toFixed p) := by
  rintro ⟨P, hP⟩
  obtain ⟨Q, hQ⟩ := exists_embFp_of_frobFixed p P hP
  exact ⟨Q, Subtype.ext hQ⟩

theorem natCard_frobFixedSub :
    Nat.card (WeierstrassCurve.Affine.Point (W11a1p p)) = Nat.card (frobFixedSub p) :=
  Nat.card_eq_of_bijective (toFixed p) ⟨toFixed_injective p, toFixed_surjective p⟩

/-- The trace identity `a_p = p + 1 - |E(𝔽_p)| = p + 1 - |ker(Φ - 1)|`. -/
theorem frobeniusTraceAtPrime_eq_frobFixed :
    frobeniusTraceAtPrime W11a1_int p =
      (p : ℤ) + 1 - (Nat.card (frobFixedSub p) : ℤ) := by
  show (p : ℤ) + 1 -
    (Nat.card (WeierstrassCurve.Affine.Point (W11a1p p)) : ℤ) = _
  rw [natCard_frobFixedSub p]

/-! ## Frobenius is an automorphism of `E(K)`

The relative Frobenius of the special fiber is purely inseparable of degree
`p`; on `𝔽̄_p`-points its kernel is trivial and it is bijective.  These facts
are the input to the torsion counting that discharges the kernel-counting
input of `BSD_W11a1_KernelCount`. -/

/-- Frobenius is injective on `E(K)`. -/
theorem frobPoint_injective : Function.Injective ⇑(frobPoint p) := by
  intro a b h
  cases hsub : a - b with
  | zero => exact sub_eq_zero.mp hsub
  | @some x y hns =>
    exfalso
    have hz : frobPoint p (Point.some hns) = 0 := by
      rw [← hsub, map_sub, h, sub_self]
    exact absurd hz ((WeierstrassCurve.Affine.Point.some_ne_zero _).elim)

/-- Frobenius has trivial kernel on `E(K)`. -/
theorem frobPoint_ker_trivial : AddMonoidHom.ker (frobPoint p) = ⊥ := by
  ext P
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
  constructor
  · intro h
    exact frobPoint_injective p (h.trans (map_zero (frobPoint p)).symm)
  · intro h
    rw [h]
    exact map_zero (frobPoint p)

/-- Frobenius is surjective on `E(K)`: preimages are obtained coordinatewise
from the surjectivity of `x ↦ x ^ p` on `𝔽̄_p`, and nonsingularity pulls back
along the injective map `frobHom`. -/
theorem frobPoint_surjective : Function.Surjective ⇑(frobPoint p) := by
  intro P
  rcases P with _ | @⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨u, hu⟩ := frobHom_surjective p x
    obtain ⟨v, hv⟩ := frobHom_surjective p y
    have h' : ((W11a1p p).baseChange (FrobK p)).toAffine.Nonsingular
        (frobHom p u) (frobHom p v) := by
      rw [hu, hv]
      exact h
    have h₀ : ((W11a1p p).baseChange (FrobK p)).toAffine.Nonsingular u v :=
      (WeierstrassCurve.Affine.baseChange_nonsingular u v (frobHom_injective p)).mp h'
    refine ⟨WeierstrassCurve.Affine.Point.some h₀, ?_⟩
    simp only [frobPoint]
    show WeierstrassCurve.Affine.Point.some _ = WeierstrassCurve.Affine.Point.some _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hu, hv⟩

/-- Frobenius is an automorphism of the group `E(K)`. -/
theorem frobPoint_bijective : Function.Bijective ⇑(frobPoint p) :=
  ⟨frobPoint_injective p, frobPoint_surjective p⟩

/-- A point is Frobenius-fixed exactly when both coordinates are fixed. -/
theorem frobPoint_eq_self_iff_coords (P : EK p) :
    frobPoint p P = P ↔
      frobHom p (pointX p P) = pointX p P ∧ frobHom p (pointY p P) = pointY p P := by
  rcases P with _ | @⟨x, y, h⟩
  · exact ⟨fun _ => ⟨map_zero (frobHom p), map_zero (frobHom p)⟩, fun _ => rfl⟩
  · constructor
    · intro hP
      simp only [frobPoint] at hP
      rw [WeierstrassCurve.Affine.Point.map_some] at hP
      obtain ⟨hx, hy⟩ : frobHom p x = x ∧ frobHom p y = y := by
        simpa only [WeierstrassCurve.Affine.Point.some.injEq] using
          WeierstrassCurve.Affine.Point.some.inj hP
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      have hP : frobPoint p (Point.some h) = Point.some h := by
        simp only [frobPoint]
        rw [WeierstrassCurve.Affine.Point.map_some,
          WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx, hy⟩
      obtain ⟨Q, hQ⟩ := exists_embFp_of_frobFixed p _ hP
      calc frobPoint p (Point.some h) = frobPoint p (embFp p Q) := by rw [hQ]
        _ = embFp p Q := frobPoint_embFp p Q
        _ = Point.some h := hQ

end Imscribing.Millennium.TrilatticeBSD
