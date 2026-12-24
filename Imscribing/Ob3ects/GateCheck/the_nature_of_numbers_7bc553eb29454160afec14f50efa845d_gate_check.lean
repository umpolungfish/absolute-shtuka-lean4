-- IGProtocol scaffold: ⊢ → ⊙ → ⊣ → ≻ → ≺ → ⋈ → ∈ → ⊤ → ⊥ → ⊞ → ∋ → ⊤ → ⊥ → ⋈ → ≻ → ≺ → ⊡
-- Class: the_nature_of_numbers
-- Fingerprint: sig=(9,2,5,1)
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
--   [1] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [2] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [3] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [4] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [7] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [8] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [9] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [10] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [11] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [12] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [13] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [14] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [15] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [16] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def the_nature_of_numbers_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def the_nature_of_numbers_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def the_nature_of_numbers_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l3 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def the_nature_of_numbers_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def the_nature_of_numbers_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l14 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def the_nature_of_numbers_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def the_nature_of_numbers_protocol : IGProtocol the_nature_of_numbers_initial the_nature_of_numbers_s16 :=
  .withGram Grammar.measure <|
  (.seq (.arrow the_nature_of_numbers_l0 the_nature_of_numbers_initial the_nature_of_numbers_s0) (.seq (.arrow the_nature_of_numbers_l1 the_nature_of_numbers_s0 the_nature_of_numbers_s1) (.seq (.arrow the_nature_of_numbers_l2 the_nature_of_numbers_s1 the_nature_of_numbers_s2) (.seq (.arrow the_nature_of_numbers_l3 the_nature_of_numbers_s2 the_nature_of_numbers_s3) (.seq (.arrow the_nature_of_numbers_l4 the_nature_of_numbers_s3 the_nature_of_numbers_s4) (.seq (.arrow the_nature_of_numbers_l5 the_nature_of_numbers_s4 the_nature_of_numbers_s5) (.seq (.arrow the_nature_of_numbers_l6 the_nature_of_numbers_s5 the_nature_of_numbers_s6) (.seq (.prod (.arrow the_nature_of_numbers_l7 the_nature_of_numbers_s6 the_nature_of_numbers_s7) (.seq (.arrow the_nature_of_numbers_l8 the_nature_of_numbers_s6 the_nature_of_numbers_s8) (.arrow the_nature_of_numbers_l9 the_nature_of_numbers_s8 the_nature_of_numbers_s9))) (.seq (.arrow the_nature_of_numbers_l10 (tensorProduct the_nature_of_numbers_s7 the_nature_of_numbers_s9) the_nature_of_numbers_s10) (.seq (.arrow the_nature_of_numbers_l11 the_nature_of_numbers_s10 the_nature_of_numbers_s11) (.seq (.arrow the_nature_of_numbers_l12 the_nature_of_numbers_s11 the_nature_of_numbers_s12) (.seq (.arrow the_nature_of_numbers_l13 the_nature_of_numbers_s12 the_nature_of_numbers_s13) (.seq (.arrow the_nature_of_numbers_l14 the_nature_of_numbers_s13 the_nature_of_numbers_s14) (.seq (.arrow the_nature_of_numbers_l15 the_nature_of_numbers_s14 the_nature_of_numbers_s15) (.arrow the_nature_of_numbers_l16 the_nature_of_numbers_s15 the_nature_of_numbers_s16)))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def the_nature_of_numbers_true_arm : IGProtocol the_nature_of_numbers_initial the_nature_of_numbers_s16 :=
  (the_nature_of_numbers_protocol).restrictToEVALT

-- false arm
noncomputable def the_nature_of_numbers_false_arm : IGProtocol the_nature_of_numbers_initial the_nature_of_numbers_s16 :=
  (the_nature_of_numbers_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def the_nature_of_numbers_tier_ground : OuroboricityTier := TierFunctor.obj the_nature_of_numbers_initial
def the_nature_of_numbers_tier : OuroboricityTier := TierFunctor.obj the_nature_of_numbers_s16
#eval the_nature_of_numbers_tier_ground  -- tier of the ground (pre-transformation)
#eval the_nature_of_numbers_tier  -- the Grammar's tuple-tier verdict

-- Frobenius (split → fuse): μ∘δ = id on the ground imscription
theorem the_nature_of_numbers_frobenius :
    igFrobeniusAlg.mul the_nature_of_numbers_initial the_nature_of_numbers_initial = the_nature_of_numbers_initial :=
  igFrobAlg_self_fusion the_nature_of_numbers_initial

theorem the_nature_of_numbers_protocol_depth :
    the_nature_of_numbers_protocol.depth = 16 := by rfl

end Imscribing