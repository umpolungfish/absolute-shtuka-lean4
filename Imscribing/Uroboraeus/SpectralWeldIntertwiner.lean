import Mathlib

/-!
# The spectral-weld interface (conditional scaffolding)

This module constructs **no** spectral weld for the Wilson transfer operator and
proves **no** mass gap.

`WeldInterface` below records, as explicit hypotheses, the estimate identified as
outstanding in `YMMASSGAPPER.md` §26–27 (eq. (50)/(78)/(89)). The theorems proved
here are the elementary scalar consequences of those hypotheses. Producing a
`WeldInterface` for the actual Wilson block kernel — uniformly in the cutoff and
volume — is the open problem. Nothing in this file supplies it.
-/

namespace Uroboraeus.YangMills

noncomputable section

/-- Lattice regulator data. `s2` is the least weld coercivity `s_η(a)^2`
(in lattice units), `α` the block-influence norm. -/
structure Regulator where
  a  : ℝ
  g₀ : ℝ
  Λ  : ℝ
  s2 : ℝ
  α  : ℝ
  ha  : 0 < a
  hg₀ : 0 < g₀
  hΛ  : 0 < Λ

/-- RG normalization of the weld scale, `YMMASSGAPPER` (62). -/
def RGNorm (r : Regulator) (c : ℝ) : Prop :=
  r.s2 = 2 * r.a * c * r.Λ / r.g₀ ^ 2

/-- Under the RG normalization the electric prefactor times the weld coercivity
is the cutoff-independent energy `c · Λ`. Pure algebra. -/
theorem weld_energy_eq (r : Regulator) (c : ℝ) (h : RGNorm r c) :
    r.g₀ ^ 2 / (2 * r.a) * r.s2 = c * r.Λ := by
  have _ := r.hg₀
  have _ := r.ha
  rw [h]
  field_simp

/-- **The unproved interface.** `hcomp` is the welded block-composition estimate
(50); `hα` is the Dobrushin contraction (43). Both are hypotheses here. -/
structure WeldInterface (r : Regulator) where
  Δ    : ℝ
  hcomp : r.g₀ ^ 2 / (2 * r.a) * r.s2 * (1 - r.α) ≤ Δ
  hα   : r.α < 1

/-- Conditional form of (66): *if* the interface holds with the RG normalization,
the regulator gap is bounded below by `c · Λ · (1 − α)`. -/
theorem conditional_gap_bound (r : Regulator) (c : ℝ)
    (h : RGNorm r c) (w : WeldInterface r) :
    c * r.Λ * (1 - r.α) ≤ w.Δ := by
  have e := weld_energy_eq r c h
  have hc := w.hcomp
  rw [e] at hc
  exact hc

/-- Conditional positivity. The content is entirely in `WeldInterface`. -/
theorem conditional_gap_pos (r : Regulator) (c : ℝ) (hc : 0 < c)
    (h : RGNorm r c) (w : WeldInterface r) : 0 < w.Δ := by
  have h1 : (0 : ℝ) < 1 - r.α := by linarith [w.hα]
  have h2 : 0 < c * r.Λ * (1 - r.α) := mul_pos (mul_pos hc r.hΛ) h1
  linarith [conditional_gap_bound r c h w]

#print axioms weld_energy_eq
#print axioms conditional_gap_bound
#print axioms conditional_gap_pos

end

end Uroboraeus.YangMills