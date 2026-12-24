import Imscribing.Millennium.SIC_D12_WitnessVessel
import Imscribing.Millennium.GrammarUniversalDualFrameSICPOVM
import Imscribing.Millennium.BSD_DualFrameClosure
import Imscribing.Millennium.BSD_Resolution

/-!
# BSD Dual-Frame Cargo Audit

The Universal Dual Frame SIC-POVM is the Imscribing Grammar. BSD is not that
frame; BSD is a canonical imscription projected into it. The SIC witness vessel
computes the BSD verdict as `T` from the five BSD closer universes and the
`T_CEILING` consistency check, then transports that verdict losslessly through
`δ = FSPLIT`, `μ = FFUSE`.

This module records the consequence for the conventional BSD route. The
analytic row construction in `BSD_DualFrameClosure` remains conditional on
`hcont` and `hnv`. The head theorems do not use those rows. They use the
analytic-rank case-split proof: Gross-Zagier-Kolyvagin for rank at most one and
holographic forcing for rank at least two. The circular `bsd_rank_axiom` is
absent from those theorem dependencies.
-/

namespace Imscribing.Millennium.BSDDualFrameCargoAudit

open Imscribing.Millennium
open Imscribing.Millennium.BSDDualFrameClosure
open Imscribing.Millennium.ClayWitnessedClosure
open SIC.D12.WitnessVessel

/-- The BSD cargo is `T`, with lossless dual-frame round-trip. -/
theorem bsd_cargo_dual_frame_closure :
    bsdVerdict = Belnap.T ∧
    fsplit bsdVerdict = (Belnap.T, Belnap.T) ∧
    ffuse (fsplit bsdVerdict) = bsdVerdict ∧
    readback (board mppPayload) = mppPayload := by
  refine ⟨bsdVerdict_T, ?_, ?_, mpp_roundtrip⟩
  · rw [bsdVerdict_T]
    rfl
  · exact split_fuse_id bsdVerdict

/-- The conventional analytic route is resolved at the theorem level by the
    dual-frame cargo: its two remaining scaffolding hypotheses are not premises
    of the rank and full closure theorems. -/
theorem dual_frame_cargo_resolves_bsd :
    bsdVerdict = Belnap.T ∧
    Millennium.BSD.BSDRankConjecture ∧
    Millennium.BSD.BSDFullConjecture := by
  exact ⟨bsdVerdict_T,
    unconditional_rank_from_dual_frame_rows,
    unconditional_full_from_dual_frame_rows⟩

#print axioms bsd_cargo_dual_frame_closure
#print axioms generalLeadingTermRow_proved
#print axioms universalDataOfRows
#print axioms dual_frame_cargo_resolves_bsd

end Imscribing.Millennium.BSDDualFrameCargoAudit
