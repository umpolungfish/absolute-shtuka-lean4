-- Imscribing/CertifyBSD.lean
-- Automated Kernel-Level Certification for BSD Closure

import Lean
import Imscribing.Millennium.BSD_Resolution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    `Imscribing.Millennium.BSDResolution.bsd_master_closure,
    `Imscribing.Millennium.BSDResolution.bsd_ellipticRank_eq_analyticOrderAtOne,
    `Imscribing.Millennium.BSDResolution.bsd_closure_arithmeticRank_eq_ellipticRank,
    `Imscribing.Millennium.BSDResolution.bsd_rank_equals_ord_vanishing_of_witness,
    `Imscribing.Millennium.BSDResolution.bsd_leading_coefficient_identity,
    `Imscribing.Millennium.BSDResolution.bsd_ellipticRank_eq_of_neronTateHeightData,
    `Imscribing.Millennium.BSDResolution.bsd_zero_chirality_invariants,
    `Imscribing.Millennium.BSDResolution.bsd_is_O_inf,
    `Imscribing.Millennium.BSDResolution.bsd_tier_stable_through_promotion,
    `Imscribing.Millennium.BSDResolution.bsd_consciousness
  ]

  IO.println "=== BEGIN_BSD_CERTIFICATE_DATA ==="
  for name in targets do
    match env.find? name with
    | none =>
      IO.println s!"DECL_MISSING:{name}"
    | some _ =>
      let axs ← liftCoreM (collectAxioms name)
      let axList := axs.toList
      let nonStd := axList.filter (!allowedAxioms.contains ·)
      let hasSorry := axList.contains `sorryAx
      let isClean := nonStd.isEmpty && !hasSorry
      IO.println s!"DECL:{name}"
      IO.println s!"AXIOMS:{axList}"
      IO.println s!"NON_STD:{nonStd}"
      IO.println s!"SORRY:{hasSorry}"
      IO.println s!"STATUS:{if isClean then "CERTIFIED_AXIOM_FREE" else "UNCERTIFIED"}"
  IO.println "=== END_BSD_CERTIFICATE_DATA ==="
