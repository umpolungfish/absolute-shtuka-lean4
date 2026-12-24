import Mathlib
import Imscribing.Millennium.SIC_POVM_Stark

/-!
# SIC_D2048_GhostMatrix — the ghost-matrix capstone at d = 2048

**Layer 4 plank** (embedding capstone): the Radchenko–Wheeler / Appleby–Flammia–Kopp
ghost-matrix construction, formalized. This module reduces `SICPOVM_Exists d` to
three named properties of the special-value data `E`, and at `d = 2048` those are
exactly published theorems:

* the quadratic relation `(P − α·1)(P + α⁻¹·1) = 0` — RW-I, Theorem 7
  (arXiv:2609.21892), instantiated at `M = d`, `ε = λ_d`;
* the off-lattice modulus property `|E x| = 1` for `x ∉ I` — RW-S, Proposition 7
  (Hexagon 2610.00186);
* the evaluation normalization `E 0 0 = α·d − α − α⁻¹`, which packs
  `E(0) = λ_d^{3/2} = r_d³` and the trace identity `d·r_d − r_d³ = r_d + r_d⁻¹`,
  with `α` the embedding of `r_d` (`α = ±r_d⁻¹` under the anti-`√D₀` embedding,
  `α = r_d` under the identity embedding; both satisfy the packed identity).

Everything below those three hypotheses is proved here from scratch: WH matrix
algebra, character orthogonality, and the projector chain
`Q² = Q → tr Q = 1 → ‖Q‖_F² = 1 → Q = Qᴴ → Q = u·uᴴ → SIC overlaps`, with no rank
theory and nothing beyond Mathlib's standard cache.

## Register separation (load-bearing)

| Register | Object | Status |
|----------|--------|--------|
| T-arm | Belnap skeleton (`sic_povm_belnap_unconditional`) | proved, axiom-free |
| F-arm | `GhostData d` (the three RW/AFK properties) | **this module's hypothesis** |
| Open | `SICPOVM_Exists d` given `GhostData d` | **proved here** |

The three properties are hypotheses of a theorem, not axioms of the kernel:
`#print axioms ghost_forces_sic` reports the standard set only.

## Conventions

`X_d v k = v (k−1 mod d)`, `Z_d v k = ω_d^k v k` (Imscribing convention, matching
`D_ah`). The ghost expansion is `P = (1/d) ∑_{i,j} E i j · η i j · Z^i X^{−j}` with
`η i j = (−1)^{i+j} · e((i²+j²)/2d)` — the `f = 1`, standard-order instance of the
construction theorem in Hayata–Yamasaki `sic-povm` `docs/verification.md` §1.1.
A release multiplet stored under a different WH convention instantiates `GhostData`
after transporting by the relabeling `(a,b) ↦ (b,a)`, `ω ↦ ω̄`, under which every
stated property is invariant.

Data source for the `d = 2048` instantiation: Hayata–Yamasaki-Group/sic-povm
release v1.0.0, multiplet `d2048-m1` (64 Galois-conjugate fiducials, certified
overlaps to `2⁻¹²⁹`).
-/

namespace Imscribing.Millennium.GhostMatrix

open Complex
open Millennium.SIC_POVM_Stark
open scoped Matrix

noncomputable section

/-! ## §1 Root-of-unity lemmas -/

/-- Expansion of `ω_d^m` in exponential form. -/
theorem omega_exp (d m : ℕ) :
    omega_d d ^ m = Complex.exp (((m : ℂ)) * (2 * Real.pi * I / (d : ℂ))) := by
  unfold omega_d
  rw [← Complex.exp_nat_mul]

/-- `ω_d` has norm 1. -/
theorem omega_norm (d : ℕ) (hd : 0 < d) : ‖omega_d d‖ = 1 := by
  unfold omega_d
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * I / (d : ℂ) : ℂ).re = 0 := by
    rw [Complex.div_re]
    simp [Complex.I_re, Complex.I_im]
  rw [hre, Real.exp_zero]

/-- `ω_d^d = 1`. -/
theorem omega_pow_d (d : ℕ) (hd : 0 < d) : omega_d d ^ d = 1 := by
  rw [omega_exp]
  have hexp : ((d : ℂ) * (2 * Real.pi * I / d)) = 2 * Real.pi * I := by
    field_simp
    rw [div_self (by exact_mod_cast hd.ne')]
  rw [hexp, Complex.exp_two_pi_mul_I]

/-- `ω_d^m = ω_d^(m % d)`. -/
theorem omega_mod (d : ℕ) (hd : 0 < d) (m : ℕ) :
    omega_d d ^ m = omega_d d ^ (m % d) := by
  have hq : m = m % d + d * (m / d) := by
    have hdm := Nat.div_add_mod m d
    omega
  conv_lhs => rw [hq]
  rw [pow_add, pow_mul (omega_d d) d (m / d), omega_pow_d d hd, one_pow, mul_one]

/-- `ω_d^m = 1` forces `d ∣ m`. -/
theorem omega_eq_one {d : ℕ} (hd : 0 < d) {m : ℕ} (h : omega_d d ^ m = 1) : d ∣ m := by
  rw [omega_exp, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    intro h0
    have him : (2 * Real.pi * I : ℂ).im = 2 * Real.pi := by
      simp [Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [h0] at him
    have hz : (0 : ℂ).im = 0 := by simp
    rw [hz] at him
    linarith [Real.pi_pos]
  have hd0 : ((d : ℂ)) ≠ 0 := by exact_mod_cast hd.ne'
  have hrat : ((m : ℂ)) / (d : ℂ) = ((k : ℂ)) :=
    mul_right_cancel₀ hpi (by
      calc ((m : ℂ)) / (d : ℂ) * (2 * Real.pi * I)
          = ((m : ℂ)) * (2 * Real.pi * I / d) := by ring
        _ = ((k : ℂ)) * (2 * Real.pi * I) := by rw [hk]; ring)
  have h2 : ((m : ℂ)) = ((k : ℂ)) * ((d : ℂ)) := by
    rw [← hrat, div_mul_cancel₀ _ hd0]
  have hmid : ((m : ℤ) : ℂ) = (((k : ℤ) * (d : ℤ) : ℤ) : ℂ) := by exact_mod_cast h2
  have hint : (m : ℤ) = (k : ℤ) * (d : ℤ) := by exact_mod_cast hmid
  have hm_nn : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
  have hk_nn : 0 ≤ (k : ℤ) := by
    by_contra hneg
    push_neg at hneg
    have hnegprod : (k : ℤ) * (d : ℤ) < 0 :=
      mul_neg_of_neg_of_pos hneg (by exact_mod_cast hd)
    rw [← hint] at hnegprod
    linarith
  refine ⟨k.toNat, ?_⟩
  have hm' : (m : ℕ) = d * k.toNat := by
    have hk2 : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg hk_nn
    rw [← hk2, mul_comm] at hint
    exact_mod_cast hint
  rw [hm']

/-- Star of `ω_d^m` is `ω_d^((d − m % d) % d)`. -/
theorem star_omega (d : ℕ) (hd : 0 < d) (m : ℕ) :
    star (omega_d d ^ m) = omega_d d ^ ((d - m % d) % d) := by
  have key : ∀ w : ℂ, star (Complex.exp w) = Complex.exp (star w) := by
    intro w
    rw [Complex.star_def, Complex.exp_conj]
  have hzc : star (2 * Real.pi * I / (d : ℂ)) = -(2 * Real.pi * I / (d : ℂ)) := by
    norm_num [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_div]
  have hmz : star (((m : ℂ)) * (2 * Real.pi * I / d))
      = -(((m : ℂ)) * (2 * Real.pi * I / d)) := by
    rw [star_mul]
    have hmn : star ((m : ℂ)) = ((m : ℂ)) := by
      show (starRingEnd ℂ) ((m : ℂ)) = _
      exact map_natCast (starRingEnd ℂ) m
    rw [hmn, hzc, neg_mul]
    ring
  have hunit : star (omega_d d ^ m) * omega_d d ^ m = 1 := by
    rw [omega_exp, key, hmz, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hval : omega_d d ^ ((d - m % d) % d) * omega_d d ^ m = 1 := by
    rcases Nat.eq_zero_or_pos (m % d) with h0 | h0
    · have e0 : ((d - m % d) % d) = 0 := by rw [h0, Nat.sub_zero, Nat.mod_self]
      rw [e0, pow_zero, one_mul, omega_mod d hd, h0, pow_zero]
    · have hlt := Nat.mod_lt m hd
      have hle : m % d ≤ m := Nat.mod_le m d
      have hdm := Nat.div_add_mod m d
      rw [Nat.mod_eq_of_lt (by omega)]
      have heq : d - m % d + m = d * (m / d) + d := by omega
      rw [← pow_add, heq, pow_add, pow_mul (omega_d d) d (m / d), omega_pow_d d hd,
        one_pow, one_mul]
  have hx0 : omega_d d ^ m ≠ 0 := by
    intro hz
    rw [hz] at hunit
    norm_num at hunit
  have hunit2 : omega_d d ^ m * star (omega_d d ^ m) = 1 := by
    rw [mul_comm]
    exact hunit
  have hval2 : omega_d d ^ m * omega_d d ^ ((d - m % d) % d) = 1 := by
    rw [mul_comm]
    exact hval
  refine mul_left_cancel₀ hx0 ?_
  calc omega_d d ^ m * star (omega_d d ^ m) = 1 := hunit2
    _ = omega_d d ^ m * omega_d d ^ ((d - m % d) % d) := hval2.symm

/-- Torsion geometric sum: `∑ z^k` over `Fin d` when `z^d = 1`. -/
theorem sum_pow_torsion (d : ℕ) (hd : 0 < d) {z : ℂ} (hzd : z ^ d = 1) :
    ∑ k : Fin d, z ^ (k : ℕ) = if z = 1 then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h1 : z = 1
  · rw [if_pos h1]
    simp [h1]
  · rw [if_neg h1]
    rw [geom_sum_eq h1 d, hzd]
    field_simp
    ring

/-- `ω^m * star (ω^m) = 1`. -/
theorem omega_mul_star (d : ℕ) (hd : 0 < d) (m : ℕ) :
    omega_d d ^ m * star (omega_d d ^ m) = 1 := by
  rw [mul_comm, star_omega d hd]
  rcases Nat.eq_zero_or_pos (m % d) with h0 | h0
  · have e0 : ((d - m % d) % d) = 0 := by rw [h0, Nat.sub_zero, Nat.mod_self]
    have em : omega_d d ^ m = 1 := by rw [omega_mod d hd, h0, pow_zero]
    rw [e0, pow_zero, one_mul, em]
  · have hlt := Nat.mod_lt m hd
    have hle : m % d ≤ m := Nat.mod_le m d
    have hdm := Nat.div_add_mod m d
    rw [Nat.mod_eq_of_lt (by omega)]
    have heq : d - m % d + m = d * (m / d) + d := by omega
    rw [← pow_add, heq, pow_add, pow_mul (omega_d d) d (m / d), omega_pow_d d hd,
      one_pow, one_mul]

/-- `ω^i * star (ω^{i'}) = 1 ↔ ω^i = ω^{i'}`. -/
theorem omega_star_mul_eq_one_iff (d : ℕ) (hd : 0 < d) (i i' : ℕ) :
    omega_d d ^ i * star (omega_d d ^ i') = 1 ↔ omega_d d ^ i = omega_d d ^ i' := by
  constructor
  · intro hprod
    have hne : star (omega_d d ^ i') ≠ 0 := by
      intro hz
      rw [hz] at hprod
      norm_num at hprod
    refine mul_right_cancel₀ (b := star (omega_d d ^ i')) hne ?_
    calc omega_d d ^ i * star (omega_d d ^ i') = 1 := hprod
      _ = omega_d d ^ i' * star (omega_d d ^ i') := (omega_mul_star d hd i').symm
  · intro heq
    rw [heq]
    exact omega_mul_star d hd i'

/-- Character orthogonality (product form): `∑ ω^{ic} · conj(ω^{i'c}) = d` or `0`. -/
theorem char_ortho (d : ℕ) (hd : 0 < d) (i i' : ℕ) :
    ∑ c : Fin d, omega_d d ^ (i * (c : ℕ)) * star (omega_d d ^ (i' * (c : ℕ)))
      = if omega_d d ^ i * star (omega_d d ^ i') = 1 then (d : ℂ) else 0 := by
  have hpow : ∀ c : Fin d,
      omega_d d ^ (i * (c : ℕ)) * star (omega_d d ^ (i' * (c : ℕ)))
        = (omega_d d ^ i * star (omega_d d ^ i')) ^ (c : ℕ) := by
    intro c
    rw [pow_mul, pow_mul, star_pow, mul_pow]
  have h1 := omega_pow_d d hd
  have e1 : (omega_d d ^ i : ℂ) ^ d = 1 := by
    rw [← pow_mul (omega_d d) i d, pow_mul' (omega_d d) i d, h1, one_pow]
  have e2 : star (omega_d d ^ i') ^ d = 1 := by
    rw [← star_pow, ← pow_mul (omega_d d) i' d, pow_mul' (omega_d d) i' d, h1,
      one_pow, star_one]
  have hz1 : (omega_d d ^ i * star (omega_d d ^ i')) ^ d = 1 := by
    rw [mul_pow, e1, e2, one_mul]
  rw [Finset.sum_congr rfl (fun c _ => hpow c)]
  exact sum_pow_torsion d hd hz1

/-- Character orthogonality (equality form). -/
theorem char_ortho' (d : ℕ) (hd : 0 < d) (i i' : ℕ) :
    ∑ c : Fin d, omega_d d ^ (i * (c : ℕ)) * star (omega_d d ^ (i' * (c : ℕ)))
      = if omega_d d ^ i = omega_d d ^ i' then (d : ℂ) else 0 := by
  simp only [char_ortho d hd i i', omega_star_mul_eq_one_iff d hd]

/- ====================================================================
   §2 — WH displacement matrices (`Fin d` matrices)
   ==================================================================== -/

/-- The cyclic shift matrix: the matrix of `X_d` (`(xmat d) i j = 1` iff
`i = j + 1 (mod d)`). -/
def xmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % d then 1 else 0

/-- The phase matrix `diag (ω_d ^ j)`: the matrix of `Z_d`. -/
def zmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => omega_d d ^ (j : ℕ)

/-- `(a + 1) % d = c` with `c < d` pins `a % d = (c + d - 1) % d`. -/
private lemma mod_succ_eq_pred_mod {d a c : ℕ} (hd : 0 < d) (hc : c < d)
    (h : (a + 1) % d = c) : a % d = (c + d - 1) % d := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, a + 1 = d * q + c :=
    ⟨(a + 1) / d, by have := Nat.div_add_mod (a + 1) d; omega⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact absurd hq (by omega)
    · have ha : a = d * (q - 1) + (d - 1) := by
        have hm : d * q = d * (q - 1) + d := by
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          rw [show q' + 1 - 1 = q' from by omega]
          ring
        omega
      have h1 : a % d = (d - 1) % d := by
        rw [ha, add_comm, Nat.add_mul_mod_self_left]
      rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
  · have ha : a = d * q + (c - 1) := by omega
    have h1 : a % d = (c - 1) % d := by
      rw [ha, add_comm, Nat.add_mul_mod_self_left]
    have h2 : (c + d - 1) % d = (c - 1) % d := by
      have e : c + d - 1 = (c - 1) + d * 1 := by omega
      rw [e, Nat.add_mul_mod_self_left]
    rw [h1, h2]

/-- `xmat d` acts on vectors exactly as `X_d`. -/
lemma xmat_mulVec (d : ℕ) (v : Fin d → ℂ) (k : Fin d) :
    (xmat d *ᵥ v) k = X_d d v k := by
  have hd : 0 < d := by have := k.isLt; omega
  simp only [Matrix.mulVec, dotProduct, xmat, Matrix.of_apply, X_d]
  have hfwd : (((⟨(k.val + d - 1) % d, Nat.mod_lt _ hd⟩ : Fin d) : ℕ) + 1) % d = k.val := by
    have h1 : (((⟨(k.val + d - 1) % d, Nat.mod_lt _ hd⟩ : Fin d) : ℕ) + 1) % d
        = ((k.val + d - 1) + 1) % d := Nat.mod_add_mod _ _ _
    rw [h1, show (k.val + d - 1) + 1 = k.val + d from by omega,
      show k.val + d = k.val + d * 1 from by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  rw [Finset.sum_eq_single (⟨(k.val + d - 1) % d, Nat.mod_lt _ hd⟩ : Fin d)]
  · rw [if_pos hfwd.symm, one_mul]
  · intro j _ hj
    rw [if_neg (by
      intro hcon
      have h9 : (j : ℕ) % d = (k.val + d - 1) % d :=
        mod_succ_eq_pred_mod hd k.isLt hcon.symm
      rw [Nat.mod_eq_of_lt j.isLt] at h9
      exact hj (Fin.ext h9)), zero_mul]
  · intro hcon; exact absurd (Finset.mem_univ _) hcon

/-- `zmat d` acts on vectors exactly as `Z_d`. -/
lemma zmat_mulVec (d : ℕ) (v : Fin d → ℂ) (k : Fin d) :
    (zmat d *ᵥ v) k = Z_d d v k := by
  simp only [Matrix.mulVec, dotProduct, zmat, Matrix.diagonal_apply, Z_d]
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg (fun h => hj h.symm), zero_mul]
  · intro hcon; exact absurd (Finset.mem_univ _) hcon

/-- Matrix powers of `xmat d` match iterates of `X_d`. -/
lemma xmat_iterate_mulVec (d : ℕ) (a : ℕ) (v : Fin d → ℂ) :
    (xmat d ^ a) *ᵥ v = Nat.iterate (X_d d) a v := by
  induction a generalizing v with
  | zero => simp [pow_zero, Matrix.one_mulVec, Function.iterate_zero_apply]
  | succ n ih =>
    have h2 : (xmat d) *ᵥ v = X_d d v := funext fun k => xmat_mulVec d v k
    rw [pow_succ, ← Matrix.mulVec_mulVec, h2, ih, Function.iterate_succ_apply]

/-- Matrix powers of `zmat d` match iterates of `Z_d`. -/
lemma zmat_iterate_mulVec (d : ℕ) (a : ℕ) (v : Fin d → ℂ) :
    (zmat d ^ a) *ᵥ v = Nat.iterate (Z_d d) a v := by
  induction a generalizing v with
  | zero => simp [pow_zero, Matrix.one_mulVec, Function.iterate_zero_apply]
  | succ n ih =>
    have h2 : (zmat d) *ᵥ v = Z_d d v := funext fun k => zmat_mulVec d v k
    rw [pow_succ, ← Matrix.mulVec_mulVec, h2, ih, Function.iterate_succ_apply]

/-- The `t = 0` displacement is the product matrix. -/
lemma D_ah_zero_eq_mulVec (d : ℕ) [NeZero d] (a b : Fin d) (v : Fin d → ℂ) :
    D_ah d a b 0 v = ((xmat d ^ (a : ℕ)) * (zmat d ^ (b : ℕ))) *ᵥ v := by
  funext k
  rw [← Matrix.mulVec_mulVec, xmat_iterate_mulVec, zmat_iterate_mulVec]
  unfold D_ah
  simp

/- ====================================================================
   §3 — the ghost hypothesis and the transporter to `SICPOVM_Exists`
   ==================================================================== -/

/-- Every nonzero rank-1 matrix splits entrywise along a nonzero column. -/
lemma rank_one_split {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (hPne : P ≠ 0)
    (hrank : P.rank = 1) :
    ∃ j₀ : Fin d, (∃ i, P i j₀ ≠ 0) ∧ ∃ α : Fin d → ℂ,
      (∀ i j, P i j = α j * P i j₀) ∧ α j₀ = 1 := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b, P a b ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hPne (funext fun i => funext fun j => hcon i j)
  set v : Fin d → ℂ := P *ᵥ Pi.single b 1 with hv
  have hvib : ∀ i, v i = P i b := by
    intro i
    rw [hv, Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, mul_one]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro hcon; exact absurd (Finset.mem_univ b) hcon
  have hvne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 a
    rw [hvib a] at h1
    exact hab (by simpa using h1)
  have hvin : v ∈ LinearMap.range P.mulVecLin := ⟨Pi.single b 1, rfl⟩
  have hfr : Module.finrank ℂ (LinearMap.range P.mulVecLin) = 1 := hrank
  have hspan := (finrank_eq_one_iff_of_nonzero' (K := ℂ)
    (V := LinearMap.range P.mulVecLin) (⟨v, hvin⟩) (by simpa using hvne)).mp hfr
  have hspan' : ∀ j : Fin d, ∃ c : ℂ, c • v = P *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨c, hc⟩ := hspan
      (⟨P *ᵥ Pi.single j 1, LinearMap.mem_range.mpr ⟨Pi.single j 1, rfl⟩⟩ :
        LinearMap.range P.mulVecLin)
    refine ⟨c, ?_⟩
    have h2 := congrArg Subtype.val hc
    simpa using h2
  choose α hα using hspan'
  refine ⟨b, ⟨a, hab⟩, α, ?_, ?_⟩
  · intro i j
    have h1 := congrFun (hα j) i
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at h1
    · rw [Pi.single_eq_same, mul_one, hvib i] at h1
      exact h1.symm
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro hcon; exact absurd (Finset.mem_univ j) hcon
  · have h1 := congrFun (hα b) a
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b] at h1
    · rw [Pi.single_eq_same, mul_one, hvib a] at h1
      exact mul_right_cancel₀ hab (h1.trans (one_mul _).symm)
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro hcon; exact absurd (Finset.mem_univ b) hcon

/-- Kernel-checked hypothesis form: a rank-1 Hermitian idempotent projector whose
non-identity Weyl-Heisenberg orbit traces are exactly `1/(d+1)`.

Discharged at `d = 2048` by the vendored verification crate
`p4rakernel/verification/sic-existence-lean` (Ozols, Lean v4.34.1, standard
axioms only), which derives this exact statement shape from the kernel-checked
`SIC.exists_rankOneFiducial 2048`. -/
structure GhostFiducialProjector (d : ℕ) [NeZero d] where
  proj : Matrix (Fin d) (Fin d) ℂ
  hermitian : proj.conjTranspose = proj
  idempotent : proj * proj = proj
  rank1 : proj.rank = 1
  overlaps : ∀ a b : Fin d, (a, b) ≠ (0, 0) →
    (((xmat d ^ (a : ℕ)) * (zmat d ^ (b : ℕ))) * proj
        * (((xmat d ^ (a : ℕ)) * (zmat d ^ (b : ℕ))).conjTranspose) * proj).trace
      = 1 / ((d : ℂ) + 1)

/-- **The transporter**: the kernel-checked ghost hypothesis at any dimension
`d` implies `SICPOVM_Exists d`. Combined with the vendored verification crate
discharging `GhostFiducialProjector 2048`, this closes Zauner at `d = 2048`. -/
theorem ghost_to_sicpovm (d : ℕ) [NeZero d] (g : GhostFiducialProjector d) :
    SICPOVM_Exists d := by
  classical
  set P := g.proj with hPdef
  have hPne : P ≠ 0 := by
    intro h0
    have h1 : P.rank = 1 := g.rank1
    rw [h0, Matrix.rank_zero] at h1
    exact absurd h1 (by norm_num)
  have hherm : P.conjTranspose = P := g.hermitian
  have hidem : P * P = P := g.idempotent
  have hPI2 : P = P * P.conjTranspose := by rw [hherm, hidem]
  obtain ⟨j₀, hcol, α, hdec, hα₀⟩ := rank_one_split P hPne g.rank1
  obtain ⟨a₀, ha₀⟩ := hcol
  set u : Fin d → ℂ := fun i => P i j₀ with hudef
  have hdec' : ∀ i j, P i j = α j * u i := hdec
  -- the two real constants
  set N' : ℝ := ∑ k, Complex.normSq (α k) with hN'def
  set M : ℝ := ∑ k, Complex.normSq (u k) with hMdef
  have hN'pos : 0 < N' := by
    have h1 : Complex.normSq (α j₀) ≤ N' :=
      Finset.single_le_sum (f := fun k => Complex.normSq (α k))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
    have h2 : Complex.normSq (α j₀) = 1 := by rw [hα₀]; exact Complex.normSq_one
    linarith
  have hMpos : 0 < M := by
    have h1 : Complex.normSq (u a₀) ≤ M :=
      Finset.single_le_sum (f := fun k => Complex.normSq (u k))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ a₀)
    have h2 : 0 < Complex.normSq (u a₀) := Complex.normSq_pos.mpr ha₀
    linarith
  -- Hermitian entries
  have hstar : ∀ i j : Fin d, P i j = star (P j i) := by
    intro i j
    have h2 : P.conjTranspose i j = P i j :=
      congrArg (fun (f : Fin d → Fin d → ℂ) => f i j) hherm
    rw [Matrix.conjTranspose_apply] at h2
    exact h2.symm
  -- diagonal identity: |u_j|² · N' = α_j · u_j
  have hdiag : ∀ j : Fin d, (star (u j) * u j) * (N' : ℂ) = α j * u j := by
    intro j
    have h1 : P j j = ∑ k, P j k * star (P j k) := by
      have h0 : P j j = (P * P.conjTranspose) j j :=
        congrArg (fun (f : Fin d → Fin d → ℂ) => f j j) hPI2
      rw [h0, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
    have hterms : ∀ k : Fin d, P j k * star (P j k)
        = (star (α k) * α k) * (star (u j) * u j) := by
      intro k
      rw [hdec' j k, star_mul']
      ring
    have hpk : ∀ k : Fin d, star (α k) * α k = ((Complex.normSq (α k) : ℝ) : ℂ) := by
      intro k
      exact (mul_comm (star (α k)) (α k)).trans (Complex.mul_conj (α k))
    have h2 : ∑ k, P j k * star (P j k)
        = (star (u j) * u j) * ((∑ k : Fin d, Complex.normSq (α k) : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hterms k)]
      rw [← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hpk k)]
      push_cast
      ring
    calc (star (u j) * u j) * (N' : ℂ) = ∑ k, P j k * star (P j k) := h2.symm
      _ = P j j := h1.symm
      _ = α j * u j := hdec' j j
  -- α_j = N' · conj(u_j)
  have hαu : ∀ j : Fin d, α j = (N' : ℂ) * star (u j) := by
    intro j
    have hcross : ∀ i j : Fin d, α j * u i = star (α i) * star (u j) := by
      intro i j
      have h1 : P i j = star (P j i) := hstar i j
      rw [hdec' i j, hdec' j i, star_mul'] at h1
      rw [h1]
    have hua₀ : u a₀ ≠ 0 := ha₀
    have hαa₀ : α a₀ = (N' : ℂ) * star (u a₀) := by
      have h1 := hdiag a₀
      have h2 : α a₀ * u a₀ = (N' : ℂ) * (u a₀ * star (u a₀)) := by rw [← h1]; ring
      exact mul_right_cancel₀ hua₀ (by
        calc α a₀ * u a₀ = (N' : ℂ) * (u a₀ * star (u a₀)) := h2
          _ = ((N' : ℂ) * star (u a₀)) * u a₀ := by ring)
    have h5 : star (α a₀) = (N' : ℂ) * u a₀ := by
      rw [hαa₀, star_mul', Complex.star_def, Complex.conj_ofReal, RCLike.conj_conj]
    have h6 := hcross a₀ j
    rw [h5] at h6
    exact mul_right_cancel₀ hua₀ (by rw [h6]; ring)
  -- entrywise: P = N' · outer(u)
  have hPid : ∀ i j : Fin d, P i j = (N' : ℂ) * (u i * star (u j)) := by
    intro i j
    rw [hdec' i j, hαu j]
    ring
  -- N' · M = 1, from tr P = tr (P Pᴴ)
  have hNM : (N' : ℂ) * (M : ℂ) = 1 := by
    have h1 : Matrix.trace P = Matrix.trace (P * P.conjTranspose) :=
      congrArg Matrix.trace hPI2
    have h2 : Matrix.trace P = (N' : ℂ) * (M : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hPid i i)]
      rw [← Finset.mul_sum]
      have hpk : ∀ k : Fin d, u k * star (u k) = ((Complex.normSq (u k) : ℝ) : ℂ) := by
        intro k
        rw [Complex.star_def]
        exact Complex.mul_conj (u k)
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hpk k)]
      rw [hMdef]
      simp
    have h3 : Matrix.trace (P * P.conjTranspose)
        = ((N' * N' : ℝ) : ℂ) * ((M * M : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hPid]
      have hterm : ∀ i k : Fin d,
          (N' : ℂ) * (u i * star (u k)) * star ((N' : ℂ) * (u i * star (u k)))
          = ((N' * N' : ℝ) : ℂ)
            * (((Complex.normSq (u i) : ℝ) : ℂ) * ((Complex.normSq (u k) : ℝ) : ℂ)) := by
        intro i k
        rw [star_mul', star_mul', star_star, ← Complex.mul_conj, ← Complex.mul_conj,
          Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
        Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) =>
          hterm i k))]
      have hf : ∀ (C : ℂ) (X : Fin d → Fin d → ℂ),
          ∑ i : Fin d, ∑ k : Fin d, C * X i k = C * ∑ i : Fin d, ∑ k : Fin d, X i k := by
        intro C X
        calc ∑ i : Fin d, ∑ k : Fin d, C * X i k
            = ∑ i : Fin d, C * ∑ k : Fin d, X i k :=
              Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
                (Finset.mul_sum (Finset.univ : Finset (Fin d)) (X i) C).symm)
          _ = C * ∑ i : Fin d, ∑ k : Fin d, X i k :=
              (Finset.mul_sum (Finset.univ : Finset (Fin d))
                (fun i => ∑ k : Fin d, X i k) C).symm
      have hMM : ∑ i : Fin d, ∑ k : Fin d,
          ((Complex.normSq (u i) : ℝ) : ℂ) * ((Complex.normSq (u k) : ℝ) : ℂ)
          = (M : ℂ) * (M : ℂ) := by
        rw [← Finset.sum_mul_sum, hMdef]
        simp
      rw [Complex.ofReal_mul, Complex.ofReal_mul,
        hf ((N' : ℂ) * (N' : ℂ))
          (fun i k => ((Complex.normSq (u i) : ℝ) : ℂ) * ((Complex.normSq (u k) : ℝ) : ℂ)),
        hMM]
    have h4 : Matrix.trace P = Matrix.trace P * Matrix.trace P := by
      calc Matrix.trace P = Matrix.trace (P * P.conjTranspose) := h1
        _ = ((N' * N' : ℝ) : ℂ) * ((M * M : ℝ) : ℂ) := h3
        _ = Matrix.trace P * Matrix.trace P := by
              rw [h2, Complex.ofReal_mul, Complex.ofReal_mul]
              ring
    have hne : Matrix.trace P ≠ 0 := by
      rw [h2]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hN'pos))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hMpos))
    have h5 : Matrix.trace P * 1 = Matrix.trace P * Matrix.trace P :=
      (mul_one (Matrix.trace P)).trans h4
    exact ((mul_left_cancel₀ hne h5).trans h2).symm
  -- the fiducial vector
  set s : ℝ := Real.sqrt N' with hsdef
  have hs2 : s * s = N' := Real.mul_self_sqrt hN'pos.le
  refine ⟨fun i => (s : ℂ) * u i, ?_, ?_⟩
  · -- norm_eq
    unfold wh_normSq
    have h1 : wh_inner d (fun i => (s : ℂ) * u i) (fun i => (s : ℂ) * u i)
        = ((M : ℝ) : ℂ) * ((s : ℂ) * (s : ℂ)) := by
      unfold wh_inner
      have hterm : ∀ k : Fin d, ((s : ℂ) * u k) * star ((s : ℂ) * u k)
          = ((s : ℂ) * (s : ℂ)) * ((Complex.normSq (u k) : ℝ) : ℂ) := by
        intro k
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.mul_conj]
        ring
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hterm k)]
      have hfoldM : ∑ i : Fin d, ((Complex.normSq (u i) : ℝ) : ℂ) = ((M : ℝ) : ℂ) := by
        rw [hMdef]
        simp
      rw [← Finset.mul_sum, hfoldM, mul_comm]
    have h2 : ((M : ℝ) : ℂ) * ((s : ℂ) * (s : ℂ)) = ((M * N' : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hs2]
    have hNMre : M * N' = 1 := by
      have h : ((M * N' : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, mul_comm (M : ℂ) (N' : ℂ), hNM, Complex.ofReal_one]
      exact Complex.ofReal_injective h
    rw [h1, h2, Complex.ofReal_re]
    exact hNMre
  · -- equiangular
    intro a b hab
    set A : Matrix (Fin d) (Fin d) ℂ := (xmat d ^ (a : ℕ)) * (zmat d ^ (b : ℕ)) with hAdef
    have hDah : D_ah d a b 0 (fun i => (s : ℂ) * u i) = A *ᵥ (fun i => (s : ℂ) * u i) := by
      have h := D_ah_zero_eq_mulVec d a b (fun i => (s : ℂ) * u i)
      rwa [← hAdef] at h
    have hAψ : A *ᵥ (fun i => (s : ℂ) * u i) = (fun i => (s : ℂ) * (A *ᵥ u) i) := by
      rw [show (fun i => (s : ℂ) * u i) = ((s : ℂ) • u) from rfl, Matrix.mulVec_smul]
      rfl
    -- overlap inner product scales by N'
    have hW : wh_inner d (fun i => (s : ℂ) * u i) (fun i => (s : ℂ) * (A *ᵥ u) i)
        = ((N' : ℝ) : ℂ) * wh_inner d u (A *ᵥ u) := by
      unfold wh_inner
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ k : Fin d,
          ((s : ℂ) * u k) * star ((s : ℂ) * (∑ x₁ : Fin d, A k x₁ * u x₁))
          = ((s : ℂ) * (s : ℂ)) * (u k * star (∑ x₁ : Fin d, A k x₁ * u x₁)) := by
        intro k
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hterm k)]
      rw [← Finset.mul_sum, ← Complex.ofReal_mul, hs2]
    -- the kernel-checked overlap hypothesis, in the split coordinates
    have hov : (A * P * A.conjTranspose * P).trace = 1 / ((d : ℂ) + 1) := by
      have h := g.overlaps a b hab
      rwa [← hAdef, ← hPdef] at h
    -- entrywise product formula for A P Aᴴ
    have hAP : ∀ i l : Fin d, (A * P * A.conjTranspose) i l
        = (N' : ℂ) * ((A *ᵥ u) i * star ((A *ᵥ u) l)) := by
      intro i l
      have hcollapse : ∑ m : Fin d, star (u m) * star (A l m) = star ((A *ᵥ u) l) := by
        show ∑ m : Fin d, star (u m) * star (A l m) = star (∑ m : Fin d, A l m * u m)
        rw [star_sum]
        refine Finset.sum_congr rfl (fun m (_ : m ∈ (Finset.univ : Finset (Fin d))) => ?_)
        rw [star_mul', mul_comm]
      have hp1 : ∀ k m : Fin d, A i k * P k m
          = (N' : ℂ) * ((A i k * u k) * star (u m)) := by
        intro k m
        rw [hPid k m]; ring
      have hp2 : ∀ m : Fin d, ∑ k : Fin d, A i k * P k m
          = (N' : ℂ) * (A *ᵥ u) i * star (u m) := by
        intro m
        rw [Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hp1 k m)]
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
        rfl
      have e1 : (A * P * A.conjTranspose) i l
          = ∑ m : Fin d, (∑ k : Fin d, A i k * P k m) * star (A l m) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc (A * P * A.conjTranspose) i l
          = ∑ m : Fin d, (∑ k : Fin d, A i k * P k m) * star (A l m) := e1
        _ = ∑ m : Fin d, ((N' : ℂ) * (A *ᵥ u) i * star (u m)) * star (A l m) := by
              exact Finset.sum_congr rfl
                (fun m (_ : m ∈ (Finset.univ : Finset (Fin d))) => by rw [hp2 m])
        _ = (N' : ℂ) * (A *ᵥ u) i * ∑ m : Fin d, star (u m) * star (A l m) := by
              have hfac : ∀ m : Fin d,
                  ((N' : ℂ) * (A *ᵥ u) i * star (u m)) * star (A l m)
                  = (N' : ℂ) * (A *ᵥ u) i * (star (u m) * star (A l m)) := fun m => by ring
              rw [Finset.sum_congr rfl
                (fun m (_ : m ∈ (Finset.univ : Finset (Fin d))) => hfac m), ← Finset.mul_sum]
        _ = (N' : ℂ) * ((A *ᵥ u) i * star ((A *ᵥ u) l)) := by
              rw [hcollapse, mul_assoc]
    -- the l-sum collapses to the inner product itself
    have hsum : ∑ l : Fin d, star ((A *ᵥ u) l) * u l = wh_inner d u (A *ᵥ u) := by
      unfold wh_inner
      exact Finset.sum_congr rfl (fun l (_ : l ∈ (Finset.univ : Finset (Fin d))) =>
        mul_comm (star ((A *ᵥ u) l)) (u l))
    have hEii : ∀ i : Fin d, (A * P * A.conjTranspose * P) i i
        = ((N' * N' : ℝ) : ℂ)
            * (((A *ᵥ u) i * star (u i)) * wh_inner d u (A *ᵥ u)) := by
      intro i
      have e1 : (A * P * A.conjTranspose * P) i i
          = ∑ l : Fin d, (A * P * A.conjTranspose) i l * P l i := by
        rw [Matrix.mul_apply]
      rw [e1]
      have hterm : ∀ l : Fin d, (A * P * A.conjTranspose) i l * P l i
          = ((N' * N' : ℝ) : ℂ)
              * (((A *ᵥ u) i * star (u i)) * (star ((A *ᵥ u) l) * u l)) := by
        intro l
        rw [hAP i l, hPid l i]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun l (_ : l ∈ (Finset.univ : Finset (Fin d))) => hterm l)]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
    have hcW : star (wh_inner d u (A *ᵥ u)) = ∑ i : Fin d, (A *ᵥ u) i * star (u i) := by
      unfold wh_inner
      rw [star_sum]
      refine Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => ?_)
      rw [star_mul', star_star, mul_comm]
    have htr : (A * P * A.conjTranspose * P).trace
        = ((N' * N' : ℝ) : ℂ)
            * (wh_inner d u (A *ᵥ u) * star (wh_inner d u (A *ᵥ u))) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hEii i)]
      have hfold : ∀ (C : ℂ) (F : Fin d → ℂ),
          ∑ i : Fin d, F i * C = (∑ i : Fin d, F i) * C :=
        fun C F => (Finset.sum_mul (Finset.univ : Finset (Fin d)) F C).symm
      rw [← Finset.mul_sum, hfold (wh_inner d u (A *ᵥ u))
        (fun i => (A *ᵥ u) i * star (u i)), ← hcW,
        mul_comm (star (wh_inner d u (A *ᵥ u))) (wh_inner d u (A *ᵥ u))]
    have h1 : ((d : ℂ) + 1)
        * (((N' * N' : ℝ) : ℂ)
            * ((Complex.normSq (wh_inner d u (A *ᵥ u)) : ℝ) : ℂ)) = 1 := by
      have hx : ((N' * N' : ℝ) : ℂ)
          * ((Complex.normSq (wh_inner d u (A *ᵥ u)) : ℝ) : ℂ) = 1 / ((d : ℂ) + 1) := by
        have hsq : ((Complex.normSq (wh_inner d u (A *ᵥ u)) : ℝ) : ℂ)
            = wh_inner d u (A *ᵥ u) * star (wh_inner d u (A *ᵥ u)) :=
          (Complex.mul_conj _).symm
        rw [hsq]
        exact htr.symm.trans hov
      rw [hx, one_div, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero d)]
    have h2 : ((d : ℝ) + 1)
        * ((N' * N' : ℝ) * Complex.normSq (wh_inner d u (A *ᵥ u))) = 1 := by
      have h := h1
      rw [show ((d : ℂ) + 1) = (((d : ℝ) + 1 : ℝ) : ℂ) from by push_cast; ring,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one] at h
      exact Complex.ofReal_injective h
    rw [hDah, hAψ, hW, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul,
      Complex.normSq_ofReal]
    exact h2

end

end Imscribing.Millennium.GhostMatrix
