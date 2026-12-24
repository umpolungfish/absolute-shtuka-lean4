-- IGProtocol scaffold: ⊢ → ⊙ → ⊣ → ⋈ → ≻ → ⋈ → ≺ → ⋈ → ∈ → ⊙ → ⊙ → ⊤ → ⊥ → ⊤ → ⊥ → ∋ → ⊞ → ⊡ → ⋈ → ≻ → ≺ → ⊙ → ⊣ → ⊡
-- Class: numbers_as_holonomic_tensors
-- Fingerprint: sig=(15,2,5,2)
--   self_ref=False | frobenius_order=1
--   dialetheia_complete=True | period=24
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(8, 15)]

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
--   [3] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [4] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [7] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [8] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [9] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [10] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [11] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [12] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [13] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [14] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [15] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [16] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [17] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [18] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [19] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [20] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [21] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [22] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [23] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def numbers_as_holonomic_tensors_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s3 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def numbers_as_holonomic_tensors_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def numbers_as_holonomic_tensors_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def numbers_as_holonomic_tensors_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def numbers_as_holonomic_tensors_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def numbers_as_holonomic_tensors_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def numbers_as_holonomic_tensors_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def numbers_as_holonomic_tensors_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def numbers_as_holonomic_tensors_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l4 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def numbers_as_holonomic_tensors_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def numbers_as_holonomic_tensors_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l19 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def numbers_as_holonomic_tensors_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def numbers_as_holonomic_tensors_protocol : IGProtocol numbers_as_holonomic_tensors_initial numbers_as_holonomic_tensors_s23 :=
  .withGram Grammar.measure <|
  (.seq (.arrow numbers_as_holonomic_tensors_l0 numbers_as_holonomic_tensors_initial numbers_as_holonomic_tensors_s0) (.seq (.arrow numbers_as_holonomic_tensors_l1 numbers_as_holonomic_tensors_s0 numbers_as_holonomic_tensors_s1) (.seq (.arrow numbers_as_holonomic_tensors_l2 numbers_as_holonomic_tensors_s1 numbers_as_holonomic_tensors_s2) (.seq (.arrow numbers_as_holonomic_tensors_l3 numbers_as_holonomic_tensors_s2 numbers_as_holonomic_tensors_s3) (.seq (.arrow numbers_as_holonomic_tensors_l4 numbers_as_holonomic_tensors_s3 numbers_as_holonomic_tensors_s4) (.seq (.arrow numbers_as_holonomic_tensors_l5 numbers_as_holonomic_tensors_s4 numbers_as_holonomic_tensors_s5) (.seq (.arrow numbers_as_holonomic_tensors_l6 numbers_as_holonomic_tensors_s5 numbers_as_holonomic_tensors_s6) (.seq (.arrow numbers_as_holonomic_tensors_l7 numbers_as_holonomic_tensors_s6 numbers_as_holonomic_tensors_s7) (.seq (.arrow numbers_as_holonomic_tensors_l8 numbers_as_holonomic_tensors_s7 numbers_as_holonomic_tensors_s8) (.seq (.prod (.seq (.arrow numbers_as_holonomic_tensors_l9 numbers_as_holonomic_tensors_s8 numbers_as_holonomic_tensors_s9) (.seq (.arrow numbers_as_holonomic_tensors_l10 numbers_as_holonomic_tensors_s9 numbers_as_holonomic_tensors_s10) (.arrow numbers_as_holonomic_tensors_l11 numbers_as_holonomic_tensors_s10 numbers_as_holonomic_tensors_s11))) (.seq (.arrow numbers_as_holonomic_tensors_l12 numbers_as_holonomic_tensors_s8 numbers_as_holonomic_tensors_s12) (.seq (.arrow numbers_as_holonomic_tensors_l13 numbers_as_holonomic_tensors_s12 numbers_as_holonomic_tensors_s13) (.arrow numbers_as_holonomic_tensors_l14 numbers_as_holonomic_tensors_s13 numbers_as_holonomic_tensors_s14)))) (.seq (.arrow numbers_as_holonomic_tensors_l15 (tensorProduct numbers_as_holonomic_tensors_s11 numbers_as_holonomic_tensors_s14) numbers_as_holonomic_tensors_s15) (.seq (.arrow numbers_as_holonomic_tensors_l16 numbers_as_holonomic_tensors_s15 numbers_as_holonomic_tensors_s16) (.seq (.arrow numbers_as_holonomic_tensors_l17 numbers_as_holonomic_tensors_s16 numbers_as_holonomic_tensors_s17) (.seq (.arrow numbers_as_holonomic_tensors_l18 numbers_as_holonomic_tensors_s17 numbers_as_holonomic_tensors_s18) (.seq (.arrow numbers_as_holonomic_tensors_l19 numbers_as_holonomic_tensors_s18 numbers_as_holonomic_tensors_s19) (.seq (.arrow numbers_as_holonomic_tensors_l20 numbers_as_holonomic_tensors_s19 numbers_as_holonomic_tensors_s20) (.seq (.arrow numbers_as_holonomic_tensors_l21 numbers_as_holonomic_tensors_s20 numbers_as_holonomic_tensors_s21) (.seq (.arrow numbers_as_holonomic_tensors_l22 numbers_as_holonomic_tensors_s21 numbers_as_holonomic_tensors_s22) (.arrow numbers_as_holonomic_tensors_l23 numbers_as_holonomic_tensors_s22 numbers_as_holonomic_tensors_s23)))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def numbers_as_holonomic_tensors_true_arm : IGProtocol numbers_as_holonomic_tensors_initial numbers_as_holonomic_tensors_s23 :=
  (numbers_as_holonomic_tensors_protocol).restrictToEVALT

-- false arm
noncomputable def numbers_as_holonomic_tensors_false_arm : IGProtocol numbers_as_holonomic_tensors_initial numbers_as_holonomic_tensors_s23 :=
  (numbers_as_holonomic_tensors_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def numbers_as_holonomic_tensors_tier_ground : OuroboricityTier := TierFunctor.obj numbers_as_holonomic_tensors_initial
def numbers_as_holonomic_tensors_tier : OuroboricityTier := TierFunctor.obj numbers_as_holonomic_tensors_s23
#eval numbers_as_holonomic_tensors_tier_ground  -- tier of the ground (pre-transformation)
#eval numbers_as_holonomic_tensors_tier  -- the Grammar's tuple-tier verdict

-- Frobenius (split → fuse): μ∘δ = id on the ground imscription
theorem numbers_as_holonomic_tensors_frobenius :
    igFrobeniusAlg.mul numbers_as_holonomic_tensors_initial numbers_as_holonomic_tensors_initial = numbers_as_holonomic_tensors_initial :=
  igFrobAlg_self_fusion numbers_as_holonomic_tensors_initial

theorem numbers_as_holonomic_tensors_protocol_depth :
    numbers_as_holonomic_tensors_protocol.depth = 21 := by rfl

end Imscribing