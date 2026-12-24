-- IGProtocol scaffold: ⊢ → ⊣ → ⊙ → ≻ → ≺ → ⋈ → ∈ → ⊤ → ⊥ → ⊞ → ∋ → ⊡ → ⋈ → ⊤ → ⊥ → ⊞ → ⊡
-- Class: Paraconsistent_P_vs_NP
-- Fingerprint: sig=(7,2,6,2)
--   self_ref=False | frobenius_order=1
--   dialetheia_complete=True | period=17
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(6, 10)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [2] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [3] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [4] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [7] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [8] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [9] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [10] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [11] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [12] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [13] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [14] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [15] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [16] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def paraconsistent_p_vs_np_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def paraconsistent_p_vs_np_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def paraconsistent_p_vs_np_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def paraconsistent_p_vs_np_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def paraconsistent_p_vs_np_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def paraconsistent_p_vs_np_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def paraconsistent_p_vs_np_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def paraconsistent_p_vs_np_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l3 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def paraconsistent_p_vs_np_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def paraconsistent_p_vs_np_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def paraconsistent_p_vs_np_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def paraconsistent_p_vs_np_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def paraconsistent_p_vs_np_protocol : IGProtocol paraconsistent_p_vs_np_initial paraconsistent_p_vs_np_s16 :=
  .withGram Grammar.measure <|
  (.seq (.arrow paraconsistent_p_vs_np_l0 paraconsistent_p_vs_np_initial paraconsistent_p_vs_np_s0) (.seq (.arrow paraconsistent_p_vs_np_l1 paraconsistent_p_vs_np_s0 paraconsistent_p_vs_np_s1) (.seq (.arrow paraconsistent_p_vs_np_l2 paraconsistent_p_vs_np_s1 paraconsistent_p_vs_np_s2) (.seq (.arrow paraconsistent_p_vs_np_l3 paraconsistent_p_vs_np_s2 paraconsistent_p_vs_np_s3) (.seq (.arrow paraconsistent_p_vs_np_l4 paraconsistent_p_vs_np_s3 paraconsistent_p_vs_np_s4) (.seq (.arrow paraconsistent_p_vs_np_l5 paraconsistent_p_vs_np_s4 paraconsistent_p_vs_np_s5) (.seq (.arrow paraconsistent_p_vs_np_l6 paraconsistent_p_vs_np_s5 paraconsistent_p_vs_np_s6) (.seq (.prod (.arrow paraconsistent_p_vs_np_l7 paraconsistent_p_vs_np_s6 paraconsistent_p_vs_np_s7) (.seq (.arrow paraconsistent_p_vs_np_l8 paraconsistent_p_vs_np_s6 paraconsistent_p_vs_np_s8) (.arrow paraconsistent_p_vs_np_l9 paraconsistent_p_vs_np_s8 paraconsistent_p_vs_np_s9))) (.seq (.arrow paraconsistent_p_vs_np_l10 (tensorProduct paraconsistent_p_vs_np_s7 paraconsistent_p_vs_np_s9) paraconsistent_p_vs_np_s10) (.seq (.arrow paraconsistent_p_vs_np_l11 paraconsistent_p_vs_np_s10 paraconsistent_p_vs_np_s11) (.seq (.arrow paraconsistent_p_vs_np_l12 paraconsistent_p_vs_np_s11 paraconsistent_p_vs_np_s12) (.seq (.arrow paraconsistent_p_vs_np_l13 paraconsistent_p_vs_np_s12 paraconsistent_p_vs_np_s13) (.seq (.arrow paraconsistent_p_vs_np_l14 paraconsistent_p_vs_np_s13 paraconsistent_p_vs_np_s14) (.seq (.arrow paraconsistent_p_vs_np_l15 paraconsistent_p_vs_np_s14 paraconsistent_p_vs_np_s15) (.arrow paraconsistent_p_vs_np_l16 paraconsistent_p_vs_np_s15 paraconsistent_p_vs_np_s16)))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def paraconsistent_p_vs_np_true_arm : IGProtocol paraconsistent_p_vs_np_initial paraconsistent_p_vs_np_s16 :=
  (paraconsistent_p_vs_np_protocol).restrictToEVALT

-- false arm
noncomputable def paraconsistent_p_vs_np_false_arm : IGProtocol paraconsistent_p_vs_np_initial paraconsistent_p_vs_np_s16 :=
  (paraconsistent_p_vs_np_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def paraconsistent_p_vs_np_tier_ground : OuroboricityTier := TierFunctor.obj paraconsistent_p_vs_np_initial
def paraconsistent_p_vs_np_tier : OuroboricityTier := TierFunctor.obj paraconsistent_p_vs_np_s16
#eval paraconsistent_p_vs_np_tier_ground  -- tier of the ground (pre-transformation)
#eval paraconsistent_p_vs_np_tier  -- the Grammar's tuple-tier verdict

-- Frobenius (split → fuse): μ∘δ = id on the ground imscription
theorem paraconsistent_p_vs_np_frobenius :
    igFrobeniusAlg.mul paraconsistent_p_vs_np_initial paraconsistent_p_vs_np_initial = paraconsistent_p_vs_np_initial :=
  igFrobAlg_self_fusion paraconsistent_p_vs_np_initial

theorem paraconsistent_p_vs_np_protocol_depth :
    paraconsistent_p_vs_np_protocol.depth = 16 := by rfl

end Imscribing