module
import Mathlib
import Imscribing.Millennium.StarkDualLimitGeneral
import Imscribing.Millennium.StarkQuadraticGeneral

/-!
# StarkChirpGaussGeneral — the chirp-Gauss identity at a general odd squarefree level

For an odd squarefree level `Q ≥ 2` this module proves the chirp-Gauss identity

  `chirpPhaseSum Q = gaussSum (quadChar' Q) (stdAddChar (N := Q))`.

The route is the classical character decomposition:

* the fiber count `#{x : x² = y}` over `ZMod Q` splits multiplicatively across
  the prime factorization (CRT), and each odd prime contributes `1 + (y | p)`
  (Euler criterion), so `#{x : x² = y} = ∑_{d ∣ Q} (y | d)`;
* each proper-divisor term `∑_y (y | d) · ψ(y)` vanishes by the translation
  trick: reindexing `y ↦ y + d` multiplies the sum by `exp(2πi d / Q) ≠ 1`;
  this covers `d = 1` as well, since `(0 | 1) = 1`;
* the full-modulus term is exactly the Gauss sum.

Combined with `StarkDualLimitGeneral` (which identifies `chirpPhaseSum Q` with
`√Q` unconditionally via the two matched `t → 0⁺` limits) this discharges the
Gauss-sign hypothesis `hsign` of `StarkQuadraticGeneral` at the application
site.
-/

set_option maxHeartbeats 8000000

noncomputable section

namespace Imscribing.Millennium.StarkChirpGaussGeneral

open Complex Real Finset ZMod AddChar
open Imscribing.Millennium.StarkDualLimitGeneral
open Imscribing.Millennium.StarkQuadraticGeneral

/-! ## The phase -/

/-- `exp(2πi r / f)` on natural representatives, in the exact shape of the
`chirpPhaseSum` summand. -/
noncomputable def chiExp (r f : ℕ) : ℂ :=
  cexp (2 * (π : ℂ) * I * (((r : ℕ) : ℝ) : ℂ) / ((f : ℕ) : ℂ))

/-- Reducing the representative modulo `f` does not change the phase. -/
theorem chiExp_val_mod {f : ℕ} [NeZero f] (r : ℕ) :
    chiExp (r % f) f = chiExp r f := by
  have hf0 : ((f : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne f
  have hnatC : (((r : ℕ) : ℝ) : ℂ)
      = (((r / f : ℕ) : ℝ) : ℂ) * (((f : ℕ) : ℝ) : ℂ) + (((r % f : ℕ) : ℝ) : ℂ) := by
    rw [show (((r : ℕ) : ℝ) : ℂ)
        = ((((f : ℕ) * (r / f) + r % f : ℕ) : ℝ) : ℂ) from by
          rw [Nat.div_add_mod r f]]
    push_cast
    ring
  unfold chiExp
  have hstep : (2 * (π : ℂ) * I * (((r : ℕ) : ℝ) : ℂ) / ((f : ℕ) : ℂ))
      = 2 * (π : ℂ) * I * (((r % f : ℕ) : ℝ) : ℂ) / ((f : ℕ) : ℂ)
        + (((r / f : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) * I) := by
    rw [hnatC]
    field_simp [hf0]
    push_cast
    ring
  rw [hstep, Complex.exp_add]
  have hper : cexp ((((r / f : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) * I)) = 1 := by
    have h1 := Complex.exp_int_mul_two_pi_mul_I ((r / f : ℕ) : ℤ)
    rw [show ((((r / f : ℕ) : ℤ) : ℂ)) * (2 * (π : ℂ) * I)
          = ((((r / f : ℕ) : ℝ) : ℂ)) * (2 * (π : ℂ) * I) from by
          rw [Int.cast_natCast]
          rfl] at h1
    exact h1
  rw [hper, mul_one]

/-- Mathlib's standard additive character is the phase on representatives. -/
theorem stdAddChar_chiExp {N : ℕ} [NeZero N] (j : ZMod N) :
    stdAddChar (N := N) j = chiExp j.val N := by
  have hj : ((j.val : ℤ) : ZMod N) = j := by simp
  have h1 := stdAddChar_coe (N := N) (j.val : ℤ)
  rw [hj] at h1
  rw [h1]
  unfold chiExp
  push_cast
  ring_nf

/-- The chirp term at `x` is the additive character at `x * x`. -/
theorem phase_eq_stdAddChar {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    cexp (2 * (π : ℂ) * I * (((x.val ^ 2 : ℕ) : ℝ) : ℂ) / ((Q : ℕ) : ℂ))
      = stdAddChar (N := Q) (x * x) := by
  rw [stdAddChar_chiExp]
  have hval : ((x * x : ZMod Q).val : ℕ) = x.val ^ 2 % Q := by
    rw [ZMod.val_mul]
    simp [sq]
  rw [hval, chiExp_val_mod]
  rfl

/-- The phase is never `1` at a proper nonzero residue class. -/
theorem chiExp_ne_one {n : ℕ} [NeZero n] {d : ℕ} (hpos : 0 < d) (hlt : d < n) :
    chiExp d n ≠ 1 := by
  intro h1
  rw [chiExp, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hN0 : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h2 : (((d : ℕ) : ℝ) : ℂ) / ((n : ℕ) : ℂ) = ((k : ℤ) : ℂ) := by
    refine mul_right_cancel₀ hpi ?_
    calc (((d : ℕ) : ℝ) : ℂ) / ((n : ℕ) : ℂ) * (2 * (π : ℂ) * I)
        = 2 * (π : ℂ) * I * (((d : ℕ) : ℝ) : ℂ) / ((n : ℕ) : ℂ) := by ring
      _ = ((k : ℤ) : ℂ) * (2 * (π : ℂ) * I) := hk
  have h4 : (((d : ℕ) : ℝ) : ℂ) = ((k : ℤ) : ℂ) * ((n : ℕ) : ℂ) := by
    rw [← h2, div_mul_cancel₀ _ hN0]
  have h5 : (d : ℝ) = ((k : ℤ) : ℝ) * ((n : ℕ) : ℝ) := by
    have h6 := congrArg Complex.re h4
    simp only [Complex.natCast_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at h6
    exact h6
  have hn0 : 0 ≤ k := by
    by_contra hneg
    have h7 : ((k : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : k < 0)
    have hfpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast NeZero.pos n
    have hmul : ((k : ℤ) : ℝ) * ((n : ℕ) : ℝ) < 0 := by nlinarith
    have hnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [h5] at hnn
    linarith
  have h8 : (k.toNat : ℕ) * n = d := by
    have h11 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hn0
    have h10' : (k : ℤ) * ((n : ℕ) : ℤ) = ((d : ℕ) : ℤ) := by
      have hcc : (((k : ℤ) * ((n : ℕ) : ℤ) : ℤ) : ℝ) = (((d : ℕ) : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, h5]
      exact Int.cast_injective hcc
    rw [← h11] at h10'
    exact_mod_cast h10'
  have hle : n ≤ d :=
    Nat.le_of_dvd hpos ⟨k.toNat, h8.symm.trans (mul_comm (k.toNat) n)⟩
  omega

/-! ## The Kronecker character at divisors -/

/-- The Kronecker symbol `(y | d)` as a ℂ-function of `y : ZMod n`. -/
noncomputable def chiF (n d : ℕ) (y : ZMod n) : ℂ :=
  ((jacobiSym (y.val : ℤ) d : ℤ) : ℂ)

/-- `(y | d)` is periodic in `y` with period `d` (well-defined on `ZMod n`
once `d ∣ n` and `d < n`). -/
theorem chiF_add {n d : ℕ} [NeZero n] (hdn : d ∣ n) (hlt : d < n) (y : ZMod n) :
    chiF n d (y + (d : ZMod n)) = chiF n d y := by
  have hval : (y + (d : ZMod n)).val = (y.val + d) % n := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [chiF, hval]
  have hmod : (((y.val + d) % n : ℕ) : ℤ) % (d : ℤ) = ((y.val % d : ℕ) : ℤ) := by
    rw [← Int.natCast_emod, Nat.mod_mod_of_dvd _ hdn, Nat.add_mod_right]
  rw [jacobiSym.mod_left, hmod, Int.natCast_emod, ← jacobiSym.mod_left (y.val : ℤ) d]

/-- Multiplicativity of `(y | ·)` in the first argument. -/
theorem chiF_mul {n d e : ℕ} (hd0 : d ≠ 0) (he0 : e ≠ 0) (y : ZMod n) :
    chiF n d y * chiF n e y = chiF n (d * e) y := by
  show ((jacobiSym (y.val : ℤ) d : ℤ) : ℂ) * ((jacobiSym (y.val : ℤ) e : ℤ) : ℂ)
      = ((jacobiSym (y.val : ℤ) (d * e) : ℤ) : ℂ)
  rw [jacobiSym.mul_right' (y.val : ℤ) hd0 he0]
  push_cast
  rfl

/-- Reading `(y | e)` through the cast `ZMod n → ZMod e`. -/
theorem chiF_cast {n e : ℕ} [NeZero n] (hen : e ∣ n) (y : ZMod n) :
    ((jacobiSym ((ZMod.castHom hen (ZMod e) y).val : ℤ) e : ℤ) : ℂ) = chiF n e y := by
  have hv : (ZMod.castHom hen (ZMod e) y).val = y.val % e := by
    have h1 : ZMod.castHom hen (ZMod e) y = ZMod.cast y := ZMod.castHom_apply y
    have h2 : ZMod.cast y = ((y.val : ℕ) : ZMod e) := (ZMod.natCast_val (R := ZMod e) y).symm
    rw [h1, h2, ZMod.val_natCast]
  simp only [chiF, hv]
  rw [Int.natCast_emod, ← jacobiSym.mod_left (y.val : ℤ) e]

/-- Reading `(y | e)` at level `c` through the cast `ZMod n → ZMod c`. -/
theorem chiF_level_cast {n c e : ℕ} [NeZero n] (hcd : c ∣ n) (hed : e ∣ c) (y : ZMod n) :
    chiF c e (ZMod.castHom hcd (ZMod c) y) = chiF n e y := by
  have hv : (ZMod.castHom hcd (ZMod c) y).val = y.val % c := by
    have h1 : ZMod.castHom hcd (ZMod c) y = ZMod.cast y := ZMod.castHom_apply y
    have h2 : ZMod.cast y = ((y.val : ℕ) : ZMod c) := (ZMod.natCast_val (R := ZMod c) y).symm
    rw [h1, h2, ZMod.val_natCast]
  simp only [chiF, hv]
  have hmod : (((y.val % c : ℕ) : ℤ)) % (e : ℤ) = ((y.val % e : ℕ) : ℤ) := by
    rw [← Int.natCast_emod, Nat.mod_mod_of_dvd _ hed]
  rw [jacobiSym.mod_left, hmod, Int.natCast_emod, ← jacobiSym.mod_left (y.val : ℤ) e]

/-! ## The square-root count -/

/-- The number of square roots of `y` in `ZMod N`. -/
noncomputable def sqFiber (N : ℕ) [NeZero N] (y : ZMod N) : ℕ :=
  Fintype.card {x : ZMod N // x ^ 2 = y}

theorem sqFiber_filter (N : ℕ) [NeZero N] (y : ZMod N) :
    (Finset.univ.filter (fun x : ZMod N => x ^ 2 = y)).card = sqFiber N y := by
  rw [← Fintype.card_coe (Finset.univ.filter (fun x : ZMod N => x ^ 2 = y) : Finset (ZMod N))]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (ZMod N)) fun x => ?_)
  simp [Finset.mem_filter]

/-- Fiber decomposition of a finite sum: group the terms by the value of `h`. -/
theorem sum_fiber_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (h : α → β) (F : α → ℂ) :
    ∑ x, F x = ∑ y, ∑ x ∈ Finset.univ.filter (fun x => h x = y), F x := by
  classical
  have h1 : ∑ y, ∑ x ∈ Finset.univ.filter (fun x => h x = y), F x
      = ∑ y, ∑ x, (if h x = y then F x else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq (Finset.univ : Finset β) (h x) (fun _ => F x)]
  simp

/-- CRT multiplicativity of the square-root count. -/
theorem sqFiber_mul {d c : ℕ} [NeZero d] [NeZero c] [NeZero (d * c)]
    (hcop : Nat.Coprime d c) (y : ZMod (d * c)) :
    sqFiber (d * c) y
      = sqFiber d (ZMod.castHom (Nat.dvd_mul_right d c) (ZMod d) y)
        * sqFiber c (ZMod.castHom (Nat.dvd_mul_left c d) (ZMod c) y) := by
  let hE := ZMod.chineseRemainder hcop
  have hEc1 : ∀ w : ZMod (d * c), (hE w).1 = ZMod.castHom (Nat.dvd_mul_right d c) (ZMod d) w := by
    intro w
    have h2 : (hE w).1 = (ZMod.cast (R := ZMod d × ZMod c) w).1 := rfl
    rw [h2, Prod.fst_zmod_cast, ZMod.castHom_apply]
  have hEc2 : ∀ w : ZMod (d * c), (hE w).2 = ZMod.castHom (Nat.dvd_mul_left c d) (ZMod c) w := by
    intro w
    have h2 : (hE w).2 = (ZMod.cast (R := ZMod d × ZMod c) w).2 := rfl
    rw [h2, Prod.snd_zmod_cast, ZMod.castHom_apply]
  have hpow : ∀ w : ZMod (d * c), (hE w) ^ 2 = hE (w ^ 2) := by
    intro w
    rw [pow_two, ← map_mul, ← pow_two]
  have h1 : Fintype.card {x : ZMod (d * c) // x ^ 2 = y}
      = Fintype.card {u : ZMod d × ZMod c //
          u.1 ^ 2 = (ZMod.castHom (Nat.dvd_mul_right d c) (ZMod d)) y
            ∧ u.2 ^ 2 = (ZMod.castHom (Nat.dvd_mul_left c d) (ZMod c)) y} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv hE.toEquiv fun x => ?_)
    constructor
    · intro hx
      have hmap : (hE x) ^ 2 = hE y := by rw [hpow, hx]
      exact ⟨by rw [← hEc1 y]; exact congrArg Prod.fst hmap,
        by rw [← hEc2 y]; exact congrArg Prod.snd hmap⟩
    · intro hx
      refine hE.toEquiv.injective ?_
      show hE (x ^ 2) = hE y
      rw [← hpow]
      refine Prod.ext ?_ ?_
      · rw [hEc1 y]; exact hx.1
      · rw [hEc2 y]; exact hx.2
  simp only [sqFiber]
  rw [h1, Fintype.card_congr (Equiv.subtypeProdEquivProd
    (p := fun x : ZMod d => x ^ 2 = ZMod.castHom (Nat.dvd_mul_right d c) (ZMod d) y)
    (q := fun x : ZMod c => x ^ 2 = ZMod.castHom (Nat.dvd_mul_left c d) (ZMod c) y)),
    Fintype.card_prod]

/-- Per-prime square-root count (Euler criterion). -/
theorem sqFiber_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (y : ZMod p) :
    (sqFiber p y : ℂ) = 1 + ((jacobiSym (y.val : ℤ) p : ℤ) : ℂ) := by
  classical
  haveI : NeZero p := ⟨Nat.ne_of_gt (‹Fact p.Prime›.1.pos)⟩
  have hset : {x : ZMod p | x ^ 2 = ((y.val : ℤ) : ZMod p)} = {x : ZMod p | x ^ 2 = y} := by
    ext x
    simp
  have h2 := legendreSym.card_sqrts p hp (y.val : ℤ)
  simp only [hset] at h2
  rw [jacobiSym.legendreSym.to_jacobiSym p (y.val : ℤ)] at h2
  have h3 : ({x : ZMod p | x ^ 2 = y}).toFinset.card
      = Fintype.card {x : ZMod p // x ^ 2 = y} := by
    rw [Set.toFinset_card]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (ZMod p)) fun _ => Iff.rfl)
  rw [h3] at h2
  rw [sqFiber]
  have h5 : ((Fintype.card {x : ZMod p // x ^ 2 = y} : ℕ) : ℤ)
      = (jacobiSym (y.val : ℤ) p : ℤ) + 1 := h2
  have h6 : ((Fintype.card {x : ZMod p // x ^ 2 = y} : ℕ) : ℂ)
      = (((Fintype.card {x : ZMod p // x ^ 2 = y} : ℕ) : ℤ) : ℂ) := by
    rw [Int.cast_natCast]
  rw [h6, h5, Int.cast_add, Int.cast_one]
  ring

/-! ## Divisor vanishing by the translation trick -/

/-- If `d` is a proper nonzero divisor of `n`, then `∑_y (y | d) · ψ(y) = 0`:
reindexing `y ↦ y + d` multiplies the sum by `exp(2πi d / n) ≠ 1`. -/
theorem sum_chiF_mul_stdAddChar_eq_zero {n d : ℕ} [NeZero n] (hdn : d ∣ n)
    (hpos : 0 < d) (hlt : d < n) :
    ∑ y : ZMod n, chiF n d y * stdAddChar (N := n) y = 0 := by
  classical
  have hsub : ∀ y : ZMod n, y - (d : ZMod n) + (d : ZMod n) = y := fun y =>
    sub_add_cancel _ _
  have hadd : ∀ y : ZMod n, y + (d : ZMod n) - (d : ZMod n) = y := fun y =>
    add_sub_cancel_right y (d : ZMod n)
  let τ : ZMod n ≃ ZMod n :=
    { toFun := fun y => y + (d : ZMod n)
      invFun := fun y => y - (d : ZMod n)
      left_inv := hadd
      right_inv := hsub }
  have hre : ∑ y : ZMod n, chiF n d y * stdAddChar (N := n) y
      = ∑ y : ZMod n,
          chiF n d (y + (d : ZMod n)) * stdAddChar (N := n) (y + (d : ZMod n)) :=
    (Equiv.sum_comp τ (fun y => chiF n d y * stdAddChar (N := n) y)).symm
  rw [hre]
  have hshift : (∑ y : ZMod n,
        chiF n d (y + (d : ZMod n)) * stdAddChar (N := n) (y + (d : ZMod n)))
      = (∑ y : ZMod n, chiF n d y * stdAddChar (N := n) y) * chiExp d n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [chiF_add hdn hlt y]
    have hval : (y + (d : ZMod n)).val = (y.val + d) % n := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [stdAddChar_chiExp, hval, chiExp_val_mod (y.val + d)]
    have h2 : chiExp (y.val + d) n = chiExp y.val n * chiExp d n := by
      unfold chiExp
      have hnatC : (((y.val + d : ℕ) : ℝ) : ℂ)
          = (((y.val : ℕ) : ℝ) : ℂ) + (((d : ℕ) : ℝ) : ℂ) := by push_cast; ring
      have hN0 : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
      rw [hnatC, mul_add, add_div, ← Complex.exp_add]
    rw [h2, stdAddChar_chiExp]
    ring
  have hfac : (∑ y : ZMod n, chiF n d y * stdAddChar (N := n) y) * (1 - chiExp d n) = 0 := by
    rw [mul_sub, mul_one, ← hshift, hre, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · rw [hshift, h0, zero_mul]
  · exact absurd h1 (sub_ne_zero_of_ne (Ne.symm (chiExp_ne_one hpos hlt)))

/-! ## The count identity -/

/-- **Square-root count at odd squarefree level:**
`#{x : x² = y} = ∑_{d ∣ n} (y | d)` for every `y : ZMod n`. -/
theorem sqFiber_eq_sum : ∀ (n : ℕ) (hnpos : 0 < n), Odd n → Squarefree n → ∀ y : ZMod n,
    (@sqFiber n ⟨Nat.ne_of_gt hnpos⟩ y : ℂ) = ∑ d ∈ Nat.divisors n, chiF n d y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih => ?_
  intro hnpos hodd hsq
  by_cases hn1 : n = 1
  · subst hn1
    intro y
    haveI hsub1 : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    have hy : y = 0 := Subsingleton.elim y 0
    have hcard : (@sqFiber 1 ⟨Nat.ne_of_gt hnpos⟩ y : ℂ) = ((1 : ℕ) : ℂ) := by
      have h1 : sqFiber 1 y = 1 := by
        rw [sqFiber, Fintype.card_eq_one_iff]
        exact ⟨⟨0, by simp [hy]⟩, fun b => Subtype.ext (Subsingleton.elim b.val 0)⟩
      exact congrArg ((↑) : ℕ → ℂ) h1
    rw [hcard, Nat.divisors_one]
    simp [chiF, jacobiSym.one_right]
  · intro y
    obtain ⟨p, hp, hdvp⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp1 : 1 < p := hp.one_lt
    have hp2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (by rw [← h]; exact hdvp)
    haveI hppFact : Fact p.Prime := ⟨hp⟩
    obtain ⟨c, hce⟩ : ∃ c, p * c = n := ⟨n / p, Nat.mul_div_cancel' hdvp⟩
    subst hce
    haveI hpcN : NeZero (p * c) := ⟨by omega⟩
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hnpos
        exact absurd hnpos (Nat.not_lt_zero 0)
      · exact h
    haveI hcN : NeZero c := ⟨Nat.ne_of_gt hcpos⟩
    have hclt : c < p * c := by
      calc c = c * 1 := (mul_one c).symm
        _ < c * p := Nat.mul_lt_mul_of_pos_left hp1 hcpos
        _ = p * c := mul_comm c p
    have hcodd : Odd c := by
      rcases Nat.even_or_odd c with ⟨k, hk⟩ | hco
      · exact absurd (⟨p * k, by rw [hk]; ring⟩ : Even (p * c))
            (Nat.not_even_iff_odd.mpr hodd)
      · exact hco
    have hcd : c ∣ p * c := ⟨p, mul_comm p c⟩
    have hcsq : Squarefree c := hsq.squarefree_of_dvd hcd
    have hpc : ¬ p ∣ c := by
      intro hpcd
      have hppd : p * p ∣ p * c := Nat.mul_dvd_mul_left p hpcd
      have hu : IsUnit p := hsq p hppd
      rw [Nat.isUnit_iff] at hu
      omega
    have hcop : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpc
    -- the CRT split and the induction hypothesis at `c`
    have hsplit := sqFiber_mul (d := p) (c := c) hcop y
    have hihc := ih c hclt hcpos hcodd hcsq
      (ZMod.castHom (Nat.dvd_mul_left c p) (ZMod c) y)
    have hb1 : ((jacobiSym ((ZMod.castHom (Nat.dvd_mul_right p c) (ZMod p) y).val : ℤ) p : ℤ) : ℂ)
        = chiF (p * c) p y := chiF_cast (Nat.dvd_mul_right p c) y
    have hb2 : ∀ e ∈ Nat.divisors c,
        chiF c e (ZMod.castHom (Nat.dvd_mul_left c p) (ZMod c) y) = chiF (p * c) e y :=
      fun e he => chiF_level_cast (Nat.dvd_mul_left c p) (Nat.mem_divisors.mp he).1 y
    -- the divisor set splits as p·(divisors c) ∪ (divisors c)
    have hdiv : Nat.divisors (p * c)
        = (Nat.divisors c).image (fun e => p * e) ∪ Nat.divisors c := by
      ext k
      constructor
      · intro hk
        obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hk
        have hc0 : c ≠ 0 := fun h => hn0 (by rw [h, mul_zero])
        by_cases hpk : p ∣ k
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k / p, ?_, ?_⟩)
          · refine Nat.mem_divisors.mpr ⟨?_, hc0⟩
            have hpp : p * (k / p) ∣ p * c := by
              rw [Nat.mul_div_cancel' hpk]
              exact hdvd
            exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
          · show p * (k / p) = k
            rw [Nat.mul_div_cancel' hpk]
        · refine Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨?_, hc0⟩)
          exact (Nat.Coprime.dvd_mul_right (hp.coprime_iff_not_dvd.mpr hpk).symm).mp
            (by rwa [Nat.mul_comm])
      · intro hmem
        rcases Finset.mem_union.mp hmem with hmem | hmem
        · obtain ⟨e, he, hke⟩ := Finset.mem_image.mp hmem
          obtain ⟨hed, hn0⟩ := Nat.mem_divisors.mp he
          refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hp.ne_zero hn0⟩
          subst hke
          exact Nat.mul_dvd_mul_left p hed
        · obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hmem
          exact Nat.mem_divisors.mpr ⟨hdvd.trans (Nat.dvd_mul_left c p), mul_ne_zero hp.ne_zero hn0⟩
    have hdisj : Disjoint ((Nat.divisors c).image (fun e => p * e)) (Nat.divisors c) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨e, he, hke⟩ := Finset.mem_image.mp hk1
      obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hk2
      rw [← hke] at hdvd
      exact hpc (dvd_trans (Nat.dvd_mul_right p e) hdvd)
    have hinj : Set.InjOn (fun e => p * e) (Nat.divisors c) := fun a _ b _ hab =>
      Nat.eq_of_mul_eq_mul_left hp.pos hab
    rw [hsplit, Nat.cast_mul, sqFiber_prime p hp2
      (ZMod.castHom (Nat.dvd_mul_right p c) (ZMod p) y), hihc, hb1,
      Finset.sum_congr rfl (fun e he => hb2 e he), hdiv, Finset.sum_union hdisj,
      Finset.sum_image hinj, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : e ≠ 0 := by
      obtain ⟨hdvd, hc0⟩ := Nat.mem_divisors.mp he
      rintro rfl
      exact hc0 (Nat.eq_zero_of_zero_dvd hdvd)
    rw [add_mul, one_mul, chiF_mul hp.ne_zero he0]
    exact add_comm _ _

/-! ## The chirp-Gauss identity -/

/-- **The chirp-Gauss identity at a general odd squarefree level:** for `Q ≥ 2`
odd and squarefree, the quadratic chirp phase sum equals the quadratic Gauss
sum `τ(χ_Q) = ∑_y (y | Q) · exp(2πi y / Q)`. -/
theorem chirpPhaseSum_eq_gaussSum (Q : ℕ) [NeZero Q] (hQ1 : 1 < Q) (hodd : Odd Q)
    (hsq : Squarefree Q) :
    chirpPhaseSum Q = gaussSum (quadChar' Q) (stdAddChar (N := Q)) := by
  haveI hQn : NeZero Q := ⟨by omega⟩
  have hstep1 : chirpPhaseSum Q = ∑ x : ZMod Q, stdAddChar (N := Q) (x * x) := by
    rw [chirpPhaseSum, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ => phase_eq_stdAddChar x
  rw [hstep1, sum_fiber_eq (fun x : ZMod Q => x ^ 2) (fun x => stdAddChar (N := Q) (x * x))]
  have hinner : ∀ y : ZMod Q,
      ∑ x ∈ Finset.univ.filter (fun x : ZMod Q => x ^ 2 = y), stdAddChar (N := Q) (x * x)
        = (sqFiber Q y : ℂ) * stdAddChar (N := Q) y := by
    intro y
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod Q => x ^ 2 = y),
        stdAddChar (N := Q) (x * x) = stdAddChar (N := Q) y := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← pow_two, hx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, sqFiber_filter]
  simp only [hinner]
  simp only [sqFiber_eq_sum Q (NeZero.pos Q) hodd hsq]
  have hswap : ∑ y : ZMod Q, (∑ d ∈ Nat.divisors Q, chiF Q d y) * stdAddChar (N := Q) y
      = ∑ d ∈ Nat.divisors Q, ∑ y : ZMod Q, chiF Q d y * stdAddChar (N := Q) y := by
    exact (Finset.sum_congr rfl fun y _ =>
        Finset.sum_mul (Nat.divisors Q) (fun d => chiF Q d y) (stdAddChar (N := Q) y)).trans
      (Finset.sum_comm (s := (Finset.univ : Finset (ZMod Q))) (t := Nat.divisors Q))
  rw [hswap]
  have hmemQ : Q ∈ Nat.divisors Q := Nat.mem_divisors_self Q (by omega)
  rw [← Finset.sum_erase_add (Nat.divisors Q)
    (fun d => ∑ y : ZMod Q, chiF Q d y * stdAddChar (N := Q) y) hmemQ]
  have hzero : ∀ d ∈ (Nat.divisors Q).erase Q,
      (∑ y : ZMod Q, chiF Q d y * stdAddChar (N := Q) y) = 0 := by
    intro d hd
    obtain ⟨hdne, hmem⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdvd, hnQ⟩ := Nat.mem_divisors.mp hmem
    have hd0 : d ≠ 0 := by
      intro h
      exact hnQ (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
    have hdlt : d < Q :=
      Nat.lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hnQ) hdvd) hdne
    exact sum_chiF_mul_stdAddChar_eq_zero hdvd (Nat.pos_of_ne_zero hd0) hdlt
  rw [Finset.sum_congr rfl (fun d hd => hzero d hd)]
  simp only [Finset.sum_const_zero, zero_add]
  rfl

end Imscribing.Millennium.StarkChirpGaussGeneral

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chiExp_ne_one
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chiExp_val_mod
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chiF_add
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chiF_cast
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chiF_level_cast
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chiF_mul
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chirpPhaseSum_eq_gaussSum
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.phase_eq_stdAddChar
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.sqFiber_eq_sum
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.sqFiber_filter
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.sqFiber_mul
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.sqFiber_prime
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.stdAddChar_chiExp
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.sum_chiF_mul_stdAddChar_eq_zero
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.sum_fiber_eq
