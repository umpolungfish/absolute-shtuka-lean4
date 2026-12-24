-- IGProtocol scaffold: ⊢ → ⊙ → ⊣ → ≻ → ∈ → ⋈ → ⊤ → ∈ → ⊤ → ⊥ → ∋ → ⊙ → ⋈ → ⊥ → ∈ → ⊤ → ⊥ → ∋ → ⊙ → ∋ → ⊞ → ≺ → ⊡ → ⊣ → ⊙
-- Class: l-adic comparison
-- Fingerprint: sig=(11,6,7,1)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=25
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(7, 10), (14, 17), (4, 19)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [2] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [3] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [4] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [7] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [8] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [9] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [10] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [11] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [12] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [13] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [14] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [15] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [16] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [17] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [18] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [19] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [20] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [21] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [22] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [23] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [24] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def l_adic_comparison_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def l_adic_comparison_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def l_adic_comparison_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def l_adic_comparison_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def l_adic_comparison_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def l_adic_comparison_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l3 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def l_adic_comparison_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def l_adic_comparison_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def l_adic_comparison_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def l_adic_comparison_l24 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def l_adic_comparison_protocol : IGProtocol l_adic_comparison_initial l_adic_comparison_s24 :=
  .withGram Grammar.measure <|
  (.seq (.arrow l_adic_comparison_l0 l_adic_comparison_initial l_adic_comparison_s0) (.seq (.arrow l_adic_comparison_l1 l_adic_comparison_s0 l_adic_comparison_s1) (.seq (.arrow l_adic_comparison_l2 l_adic_comparison_s1 l_adic_comparison_s2) (.seq (.arrow l_adic_comparison_l3 l_adic_comparison_s2 l_adic_comparison_s3) (.seq (.arrow l_adic_comparison_l4 l_adic_comparison_s3 l_adic_comparison_s4) (.seq (.prod (.seq (.arrow l_adic_comparison_l5 l_adic_comparison_s4 l_adic_comparison_s5) (.seq (.arrow l_adic_comparison_l6 l_adic_comparison_s5 l_adic_comparison_s6) (.seq (.arrow l_adic_comparison_l7 l_adic_comparison_s6 l_adic_comparison_s7) (.seq (.prod (.arrow l_adic_comparison_l8 l_adic_comparison_s7 l_adic_comparison_s8) (.arrow l_adic_comparison_l9 l_adic_comparison_s7 l_adic_comparison_s9)) (.seq (.arrow l_adic_comparison_l10 (tensorProduct l_adic_comparison_s8 l_adic_comparison_s9) l_adic_comparison_s10) (.seq (.arrow l_adic_comparison_l11 l_adic_comparison_s10 l_adic_comparison_s11) (.arrow l_adic_comparison_l12 l_adic_comparison_s11 l_adic_comparison_s12))))))) (.seq (.arrow l_adic_comparison_l13 l_adic_comparison_s4 l_adic_comparison_s13) (.seq (.arrow l_adic_comparison_l14 l_adic_comparison_s13 l_adic_comparison_s14) (.seq (.prod (.arrow l_adic_comparison_l15 l_adic_comparison_s14 l_adic_comparison_s15) (.arrow l_adic_comparison_l16 l_adic_comparison_s14 l_adic_comparison_s16)) (.seq (.arrow l_adic_comparison_l17 (tensorProduct l_adic_comparison_s15 l_adic_comparison_s16) l_adic_comparison_s17) (.arrow l_adic_comparison_l18 l_adic_comparison_s17 l_adic_comparison_s18)))))) (.seq (.arrow l_adic_comparison_l19 (tensorProduct l_adic_comparison_s12 l_adic_comparison_s18) l_adic_comparison_s19) (.seq (.arrow l_adic_comparison_l20 l_adic_comparison_s19 l_adic_comparison_s20) (.seq (.arrow l_adic_comparison_l21 l_adic_comparison_s20 l_adic_comparison_s21) (.seq (.arrow l_adic_comparison_l22 l_adic_comparison_s21 l_adic_comparison_s22) (.seq (.arrow l_adic_comparison_l23 l_adic_comparison_s22 l_adic_comparison_s23) (.arrow l_adic_comparison_l24 l_adic_comparison_s23 l_adic_comparison_s24))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def l_adic_comparison_true_arm : IGProtocol l_adic_comparison_initial l_adic_comparison_s24 :=
  (l_adic_comparison_protocol).restrictToEVALT

-- false arm
noncomputable def l_adic_comparison_false_arm : IGProtocol l_adic_comparison_initial l_adic_comparison_s24 :=
  (l_adic_comparison_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def l_adic_comparison_tier_ground : OuroboricityTier := TierFunctor.obj l_adic_comparison_initial
def l_adic_comparison_tier : OuroboricityTier := TierFunctor.obj l_adic_comparison_s24
#eval l_adic_comparison_tier_ground  -- tier of the ground (pre-transformation)
#eval l_adic_comparison_tier  -- the Grammar's tuple-tier verdict

theorem l_adic_comparison_protocol_depth :
    l_adic_comparison_protocol.depth = 18 := by rfl

end Imscribing