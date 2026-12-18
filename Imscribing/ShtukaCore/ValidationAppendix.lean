module
import Imscribing.YangMills.UnifiedClosure
import Imscribing.Millennium.Stark_Resolution
import Judge.WeakBSD32a
import Imscribing.ShtukaCore.FeshbachRigidity
import Imscribing.ShtukaCore.Figure8ParitySheet
import Imscribing.UnifiedShtukaTower

/-!
  Imscribing/ShtukaCore/ValidationAppendix.lean
  Validation record wiring the three Millennium benchmark closures, the shared
  Shtuka-core rigidity mechanism, and the Figure-8 parity weld into one module.

  Benchmarks:
  1. Yang-Mills (SU(N), N >= 2): `Imscribing.YangMills.UnifiedClosure`
     - unconditional Clay mass-gap closure (Wightman route + trilattice
       certificate + Wilson-kernel weld),
     - volume-independent blocked perp decay.
  2. Hilbert's 12th (d = 2048): `Imscribing.Millennium.Stark_Resolution`
     - `validation_h12`: the master Stark closure conditional on the analytic
       inputs, axiom footprint [propext, Classical.choice, Quot.sound];
     - `validation_h12_unconditional`: the unconditional master closure, axiom
       footprint [propext, Classical.choice, Quot.sound] (the class-number
       chain is certified by kernel-evaluated Bool/ℕ reflection, no native
       computation axioms).
  3. BSD (E : y^2 = x^3 - x, conductor 32): `Judge.WeakBSD32a`
     - ellipticity of the concrete curve (Delta = 64),
     - the three 2-torsion points,
     - the rank-0 weak-BSD collapse given a strong contract.

  Shtuka core:
  4. `Imscribing.ShtukaCore.FeshbachRigidity`: one Feshbach/Schur rigidity
     mechanism, three instantiations (YM transfer gap, H12 zero-dimensionality,
     BSD regulator nondegeneracy).
  5. `Imscribing.ShtukaCore.Figure8ParitySheet`: one Z2 double-cover weld,
     three instantiations (H12 sign sheets, YM center reflection, BSD root
     number) with the single alternation law.
  6. `feshbach_gap_fires`: a concrete 1x1 spectral window where the rigidity
     mechanism provably produces a strictly positive gap (non-vacuity witness).
  7. `parity_weld_consistent`: the Init-level threefold realization and the
     Mathlib-level parity weld coexist (both are inhabited).
-/

namespace Imscribing.ShtukaCore.ValidationAppendix

open Imscribing.YangMills.UnifiedClosure
open Imscribing.YangMills.Weld
open Imscribing.YangMills.SpectralWeld
open Imscribing.TrilatticeYM
open Imscribing.Millennium.ClinkStarkBridge
open Imscribing.Millennium.StarkCharacterD2048
open Imscribing.Millennium.StarkRungOne
open Imscribing.Millennium.StarkRungFour
open Imscribing.Millennium.StarkTheoremD2048
open Imscribing.Millennium.StarkDualLimit
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkGaloisD2048
open Imscribing.Paraconsistent.Shor.MultilatticeProof
open Imscribing.Millennium.SIC_POVM_DualLinkClosure
open Imscribing.Millennium.GrammarSICPOVM_ZaunerBridge
open Complex Real ZMod
open scoped ComplexOrder MatrixOrder

/-! ## 1. Yang-Mills benchmark -/

/-- Unconditional Clay Yang-Mills mass-gap closure for every `SU(N)`, `N >= 2`:
    Wightman existence with positive physical mass gap, the trilattice spectral
    certificate (gap `2 log(52/27) > 0`, contraction `729/2704 < 1`), and the
    Wilson-kernel weld with volume-independent blocked decay. -/
theorem validation_ym (N : ℕ) (hN : 2 ≤ N) :
    YangMills.ClayYangMillsMassGap4D N hN ∧
      (∃ cert : UnconditionalClayCertificate,
        cert.mass_gap = 2 * Real.log (52 / 27) ∧ 0 < cert.mass_gap ∧
        cert.contraction_ratio = 729 / 2704 ∧ cert.contraction_ratio < 1) ∧
      (∀ (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β),
        let S := (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup
        0 < S.Δ ∧
        (Real.exp (-S.Δ)) ^ (weldStepsSpectral S.Δ) < q_4D ∧
        0 < weldedSpectralGap S.Δ ∧ weldedSpectralGap S.Δ < S.Δ) :=
  Imscribing.YangMills.UnifiedClosure.unified_clay_yang_mills N hN

/-! ## 2. Hilbert's 12th benchmark (d = 2048) -/

/-- Master Stark closure at d = 2048, conditional on the analytic inputs.
    Axiom footprint: [propext, Classical.choice, Quot.sound]. -/
theorem validation_h12 (h : Imscribing.Millennium.StarkClassNumberField.StarkAnalyticInputs) :
    (epsilonReal 2048 * epsilonConjReal 2048 = 1 ∧
     epsilonReal 2048 + epsilonConjReal 2048 = (2047 : ℝ) ∧
     (2046 : ℝ) < epsilonReal 2048 ∧ epsilonReal 2048 < (2047 : ℝ) ∧
     (1/2047 : ℝ) < epsilonConjReal 2048 ∧ epsilonConjReal 2048 < (1/2046 : ℝ) ∧
     epsilonReal 2048 ≠ 0 ∧ epsilonConjReal 2048 ≠ 0 ∧
     2 * Real.cosh (Real.log (epsilonReal 2048)) = (2047 : ℝ) ∧
     Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0) ∧
    (gaussSum qchar' stdAddChar = ((Real.sqrt (con : ℝ) : ℝ) : ℂ)) ∧
    (deriv (ZMod.LFunction qchar) 0
      = ((((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048) : ℝ) : ℂ)) ∧
    (∀ g k : E ≃ₐ[ℚ] E, g.trans k = k.trans g) ∧
    ((mlOrbit 11).card = 4 ^ 11) :=
  Imscribing.Millennium.StarkResolution.stark_master_closure h

/-- Unconditional master Stark closure at d = 2048: Stark unit invariants,
    Gauss sum `τ = +√con`, the L-derivative identity `L'(0, χ) = 64 log ε`,
    Galois abelianity of the splitting field, and the SIC-POVM orbit size.
    Axiom footprint: [propext, Classical.choice, Quot.sound] -/
theorem validation_h12_unconditional :
    (epsilonReal 2048 * epsilonConjReal 2048 = 1 ∧
     epsilonReal 2048 + epsilonConjReal 2048 = (2047 : ℝ) ∧
     (2046 : ℝ) < epsilonReal 2048 ∧ epsilonReal 2048 < (2047 : ℝ) ∧
     (1/2047 : ℝ) < epsilonConjReal 2048 ∧ epsilonConjReal 2048 < (1/2046 : ℝ) ∧
     epsilonReal 2048 ≠ 0 ∧ epsilonConjReal 2048 ≠ 0 ∧
     2 * Real.cosh (Real.log (epsilonReal 2048)) = (2047 : ℝ) ∧
     Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0) ∧
    (gaussSum qchar' stdAddChar = ((Real.sqrt (con : ℝ) : ℝ) : ℂ)) ∧
    (deriv (ZMod.LFunction qchar) 0
      = (((64 : ℕ) : ℝ) * Real.log (epsilonReal 2048) : ℂ)) ∧
    (∀ g k : E ≃ₐ[ℚ] E, g.trans k = k.trans g) ∧
    ((mlOrbit 11).card = 4 ^ 11) :=
  Imscribing.Millennium.StarkResolution.stark_master_closure_unconditional

/-! ## 3. BSD benchmark (conductor-32 curve) -/

/-- Rank-0 BSD collapse for `E : y^2 = x^3 - x`: any strong BSD contract on `E`
    closes the central-nonvanishing equivalence. -/
theorem validation_bsd (hw : ParaconsistentBSD.HasseWeilLFunction)
    (C : Judge.BSDBridge.StrongBSDContract Judge.WeakBSD32a.W32a hw) :
    (∀ L' : ℂ → ℂ,
      (Differentiable ℂ L' ∧
        ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L' s = LSeries (fun n => hw.aCoeff n) s) →
      L' 1 ≠ 0) ↔ Finite Judge.WeakBSD32a.W32a.toAffine.Point :=
  Judge.WeakBSD32a.weak_bsd_32a hw C

/-- The benchmark curve is elliptic: `Delta = 64`, a unit of `Q`. -/
theorem validation_bsd_elliptic : Judge.WeakBSD32a.W32a.IsElliptic :=
  Judge.WeakBSD32a.W32a_isElliptic

/-! ## 4. Shtuka-core rigidity: non-vacuity witness -/

private lemma zeroMat_psd (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · exact Matrix.isHermitian_zero
  · intro x
    rw [Matrix.zero_mulVec, dotProduct_zero]

/-- The Feshbach rigidity mechanism fires on concrete data: in the spectral
    window `h0 = 2`, `delta = 3`, `v = 0` the coupled block transfer operator
    `blockOp` carries a strictly positive spectral gap `m > 0`. -/
theorem feshbach_gap_fires :
    ∃ m : ℝ, 0 < m ∧
      (Imscribing.ShtukaCore.blockOp
          (Matrix.of fun _ _ : Fin 1 => (2 : ℂ))
          (0 : Matrix (Fin 1) (Fin 1) ℂ)
          (Matrix.of fun _ _ : Fin 1 => (3 : ℂ)) -
        (m : ℂ) •
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)).PosSemidef := by
  have hH00 : (Matrix.of fun _ _ : Fin 1 => (2 : ℂ)) -
      ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp
  have hH11 : (Matrix.of fun _ _ : Fin 1 => (3 : ℂ)) -
      ((3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp
  have hV : (((0 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      Matrix.conjTranspose (0 : Matrix (Fin 1) (Fin 1) ℂ) *
        (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp
  refine Imscribing.ShtukaCore.ym_transfer_gap _ _ _ 2 3 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [hH00]; exact zeroMat_psd 1
  · rw [hH11]; exact zeroMat_psd 1
  · rw [hV]; exact zeroMat_psd 1

/-! ## 5. Figure-8 parity weld: consistency with the Init-level tower -/

/-- The Init-level threefold realization is inhabited, and the Mathlib-level
    Figure-8 weld holds: the single Z2 alternation law across the H12 sign
    sheets, the YM center reflection, and the BSD root number. -/
theorem parity_weld_consistent :
    Nonempty
        Imscribing.UnifiedShtukaTower.UnifiedThreefoldRealization.{0, 0, 0, 0, 0, 0, 0, 0} ∧
      ((∀ b : Bool, Imscribing.ShtukaCore.h12Sign (!b) =
          -Imscribing.ShtukaCore.h12Sign b) ∧
        ((∀ u : Units ℤ, Imscribing.ShtukaCore.ymCenterSheet.flip u ≠ u ∧
            Imscribing.ShtukaCore.ymCenterSheet.flip
              (Imscribing.ShtukaCore.ymCenterSheet.flip u) = u) ∧
          ∀ b : Bool, Imscribing.ShtukaCore.rootNumber (!b) =
            -Imscribing.ShtukaCore.rootNumber b)) :=
  ⟨Imscribing.UnifiedShtukaTower.unified_threefold_consistent,
    Imscribing.ShtukaCore.figure8_weld_universal⟩

end Imscribing.ShtukaCore.ValidationAppendix

#print axioms Imscribing.ShtukaCore.ValidationAppendix.validation_ym
#print axioms Imscribing.ShtukaCore.ValidationAppendix.validation_h12
#print axioms Imscribing.ShtukaCore.ValidationAppendix.validation_h12_unconditional
#print axioms Imscribing.ShtukaCore.ValidationAppendix.validation_bsd
#print axioms Imscribing.ShtukaCore.ValidationAppendix.validation_bsd_elliptic
#print axioms Imscribing.ShtukaCore.ValidationAppendix.feshbach_gap_fires
#print axioms Imscribing.ShtukaCore.ValidationAppendix.parity_weld_consistent
