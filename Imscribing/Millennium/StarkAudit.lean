/-
  Stark audit module.

  Compile-time certificate for the Stark general-sign chain:
  `StarkDualLimitEven4`, `StarkChirpGaussGeneral`, `StarkChirpEven4`,
  `StarkQuadraticGeneralSign`.

  Each `example` below is a restatement check: it elaborates only if the
  corresponding theorem still holds with exactly the claimed statement, so
  the audit target fails to build if any link in the chain is weakened or
  renamed. Each `#print axioms` reports the dependency footprint; a leaking
  `sorryAx` shows up there and is reported by the build as a warning on this
  file, so the audit output is checked by `lake build Imscribing.Millennium.StarkAudit`
  output: every listed axiom set must be a subset of
  `[propext, Classical.choice, Quot.sound]`.
-/
module
import Imscribing.Millennium.StarkDualLimitEven4
import Imscribing.Millennium.StarkChirpGaussGeneral
import Imscribing.Millennium.StarkChirpEven4
import Imscribing.Millennium.StarkQuadraticGeneralSign

open Complex Real ZMod
open Imscribing.Millennium.StarkDualLimitGeneral
open Imscribing.Millennium.StarkDualLimitEven4
open Imscribing.Millennium.StarkChirpGaussGeneral
open Imscribing.Millennium.StarkChirpEven4
open Imscribing.Millennium.StarkQuadraticGeneral

namespace Imscribing.Millennium.StarkAudit

/-- Restatement check: the chirp sum at a multiple of `4` evaluates to
    `(1 + i)·√Q` (even case of the quadratic Gauss sum). -/
example (Q : ℕ) [NeZero Q] (hQ0 : Q % 4 = 0) :
    chirpPhaseSum Q = ((1 : ℂ) + I) * (((Real.sqrt (Q : ℕ) : ℝ) : ℂ)) :=
  chirpPhaseSum_eq Q hQ0

/-- Restatement check: chirp-Gauss identity at odd squarefree level. -/
example (Q : ℕ) [NeZero Q] (hQ1 : 1 < Q) (hodd : Odd Q) (hsq : Squarefree Q) :
    chirpPhaseSum Q = gaussSum (quadChar' Q) (stdAddChar (N := Q)) :=
  chirpPhaseSum_eq_gaussSum Q hQ1 hodd hsq

/-- Restatement check: parity split of the quadratic Weyl sum at `4d`
    for odd `d ≡ 3 (mod 4)`: `chirpPhaseSum (4d) = 2(1 - i)·chirpPhaseSum d`. -/
example (d : ℕ) [NeZero d] (hodd : Odd d) (hd3 : d % 4 = 3) :
    chirpPhaseSum (4 * d) = 2 * (1 - I) * chirpPhaseSum d :=
  chirpPhaseSum_four_mul d hodd hd3

/-- Restatement check: the odd quadratic Gauss-sum sign,
    `τ(χ_d) = i·√d` for squarefree `d ≡ 3 (mod 4)`. -/
example (d : ℕ) [NeZero d] (hd3 : d % 4 = 3) (hsq : Squarefree d) :
    gaussSum (quadChar' d) (stdAddChar (N := d))
      = I * (((Real.sqrt (d : ℕ) : ℝ) : ℂ)) :=
  gaussSum_odd_three d hd3 hsq

/- Axiom footprint of the parity split. -/
#print axioms Imscribing.Millennium.StarkChirpEven4.chirpPhaseSum_four_mul

/- Axiom footprint of the odd Gauss-sum sign. -/
#print axioms Imscribing.Millennium.StarkChirpEven4.gaussSum_odd_three

/- Axiom footprint of the even `4d` evaluation. -/
#print axioms Imscribing.Millennium.StarkDualLimitEven4.chirpPhaseSum_eq

/- Axiom footprint of the chirp-Gauss identity. -/
#print axioms Imscribing.Millennium.StarkChirpGaussGeneral.chirpPhaseSum_eq_gaussSum

end Imscribing.Millennium.StarkAudit
