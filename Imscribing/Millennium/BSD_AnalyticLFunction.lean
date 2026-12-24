import Imscribing.Millennium.BSD_Universal_Components
import Imscribing.Millennium.BSD_AnalyticBase

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.continuedLFunction
#print axioms Imscribing.Millennium.BSDResolution.continuedLFunction_eq_LSeries_of_re_gt

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

noncomputable def continuedAnalyticRank (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ := by
  classical
  exact if h : ∃ (r : ℕ) (a : ℂ),
      Nonempty (EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W)) (continuedLFunction W) r a)
    then Classical.choose h else 0

theorem analyticOrderAtOne_eq_continuedAnalyticRank
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (c : Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure W)
    (hMin : c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W))
    (hL : c.witness.L = continuedLFunction W) :
    c.analyticOrderAtOne = continuedAnalyticRank W := by
  classical
  dsimp [continuedAnalyticRank]
  have hOrdRank : c.analyticOrderAtOne = c.witness.rank :=
    c.rank_equals_ord_vanishing.2.symm.trans c.master_bsd_resolution_closure.2.1
  have hNF_witness :
      EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W))
        (continuedLFunction W) c.witness.rank c.witness.leadingCoeff := by
    have hNF := c.witness.normalForm
    rw [hMin, hL] at hNF
    exact hNF
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨_a, hNonempty⟩
    exact hOrdRank.trans
      (EllipticLeadingTermNormalForm.order_unique hNF_witness (Classical.choice hNonempty))
  · exfalso
    exact h ⟨c.witness.rank, c.witness.leadingCoeff, ⟨hNF_witness⟩⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.continuedAnalyticRank
#print axioms Imscribing.Millennium.BSDResolution.analyticOrderAtOne_eq_continuedAnalyticRank
