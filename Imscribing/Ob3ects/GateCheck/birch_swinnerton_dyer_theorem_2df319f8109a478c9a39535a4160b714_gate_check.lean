-- IGProtocol scaffold: ⊢ → ⊙ → ⊣ → ≻ → ⋈ → ⋈ → ≻ → ≺ → ⊙ → ≻ → ⋈ → ⊙ → ≻ → ≺ → ⊙ → ∈ → ≻ → ⋈ → ⊙ → ⊤ → ≻ → ≺ → ⊙ → ⊥ → ⋈ → ⋈ → ≻ → ⊙ → ⋈ → ⊞ → ⊤ → ⊥ → ∋ → ⊙ → ⊡ → ⊣
-- Class: birch_swinnerton_dyer_theorem
-- Fingerprint: sig=(28,2,5,1)
--   self_ref=False | frobenius_order=1
--   dialetheia_complete=True | period=36
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(15, 32)]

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
--   [4] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [7] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [8] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [9] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [10] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [11] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [12] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [13] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [14] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [15] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [16] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [17] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [18] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [19] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [20] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [21] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [22] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [23] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [24] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [25] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [26] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [27] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [28] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [29] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [30] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [31] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [32] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [33] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [34] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [35] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def birch_swinnerton_dyer_theorem_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s26 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s27 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s28 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s29 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def birch_swinnerton_dyer_theorem_s30 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def birch_swinnerton_dyer_theorem_s31 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def birch_swinnerton_dyer_theorem_s32 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s33 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_s34 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def birch_swinnerton_dyer_theorem_s35 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def birch_swinnerton_dyer_theorem_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l3 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l6 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l9 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l12 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l16 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l20 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l24 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l26 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l27 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l28 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l29 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def birch_swinnerton_dyer_theorem_l30 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l31 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l32 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l33 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def birch_swinnerton_dyer_theorem_l34 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def birch_swinnerton_dyer_theorem_l35 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def birch_swinnerton_dyer_theorem_protocol : IGProtocol birch_swinnerton_dyer_theorem_initial birch_swinnerton_dyer_theorem_s35 :=
  .withGram Grammar.measure <|
  (.seq (.arrow birch_swinnerton_dyer_theorem_l0 birch_swinnerton_dyer_theorem_initial birch_swinnerton_dyer_theorem_s0) (.seq (.arrow birch_swinnerton_dyer_theorem_l1 birch_swinnerton_dyer_theorem_s0 birch_swinnerton_dyer_theorem_s1) (.seq (.arrow birch_swinnerton_dyer_theorem_l2 birch_swinnerton_dyer_theorem_s1 birch_swinnerton_dyer_theorem_s2) (.seq (.arrow birch_swinnerton_dyer_theorem_l3 birch_swinnerton_dyer_theorem_s2 birch_swinnerton_dyer_theorem_s3) (.seq (.arrow birch_swinnerton_dyer_theorem_l4 birch_swinnerton_dyer_theorem_s3 birch_swinnerton_dyer_theorem_s4) (.seq (.arrow birch_swinnerton_dyer_theorem_l5 birch_swinnerton_dyer_theorem_s4 birch_swinnerton_dyer_theorem_s5) (.seq (.arrow birch_swinnerton_dyer_theorem_l6 birch_swinnerton_dyer_theorem_s5 birch_swinnerton_dyer_theorem_s6) (.seq (.arrow birch_swinnerton_dyer_theorem_l7 birch_swinnerton_dyer_theorem_s6 birch_swinnerton_dyer_theorem_s7) (.seq (.arrow birch_swinnerton_dyer_theorem_l8 birch_swinnerton_dyer_theorem_s7 birch_swinnerton_dyer_theorem_s8) (.seq (.arrow birch_swinnerton_dyer_theorem_l9 birch_swinnerton_dyer_theorem_s8 birch_swinnerton_dyer_theorem_s9) (.seq (.arrow birch_swinnerton_dyer_theorem_l10 birch_swinnerton_dyer_theorem_s9 birch_swinnerton_dyer_theorem_s10) (.seq (.arrow birch_swinnerton_dyer_theorem_l11 birch_swinnerton_dyer_theorem_s10 birch_swinnerton_dyer_theorem_s11) (.seq (.arrow birch_swinnerton_dyer_theorem_l12 birch_swinnerton_dyer_theorem_s11 birch_swinnerton_dyer_theorem_s12) (.seq (.arrow birch_swinnerton_dyer_theorem_l13 birch_swinnerton_dyer_theorem_s12 birch_swinnerton_dyer_theorem_s13) (.seq (.arrow birch_swinnerton_dyer_theorem_l14 birch_swinnerton_dyer_theorem_s13 birch_swinnerton_dyer_theorem_s14) (.seq (.arrow birch_swinnerton_dyer_theorem_l15 birch_swinnerton_dyer_theorem_s14 birch_swinnerton_dyer_theorem_s15) (.seq (.prod (.seq (.arrow birch_swinnerton_dyer_theorem_l16 birch_swinnerton_dyer_theorem_s15 birch_swinnerton_dyer_theorem_s16) (.seq (.arrow birch_swinnerton_dyer_theorem_l17 birch_swinnerton_dyer_theorem_s16 birch_swinnerton_dyer_theorem_s17) (.seq (.arrow birch_swinnerton_dyer_theorem_l18 birch_swinnerton_dyer_theorem_s17 birch_swinnerton_dyer_theorem_s18) (.seq (.arrow birch_swinnerton_dyer_theorem_l19 birch_swinnerton_dyer_theorem_s18 birch_swinnerton_dyer_theorem_s19) (.seq (.arrow birch_swinnerton_dyer_theorem_l20 birch_swinnerton_dyer_theorem_s19 birch_swinnerton_dyer_theorem_s20) (.seq (.arrow birch_swinnerton_dyer_theorem_l21 birch_swinnerton_dyer_theorem_s20 birch_swinnerton_dyer_theorem_s21) (.arrow birch_swinnerton_dyer_theorem_l22 birch_swinnerton_dyer_theorem_s21 birch_swinnerton_dyer_theorem_s22))))))) (.seq (.arrow birch_swinnerton_dyer_theorem_l23 birch_swinnerton_dyer_theorem_s15 birch_swinnerton_dyer_theorem_s23) (.seq (.arrow birch_swinnerton_dyer_theorem_l24 birch_swinnerton_dyer_theorem_s23 birch_swinnerton_dyer_theorem_s24) (.seq (.arrow birch_swinnerton_dyer_theorem_l25 birch_swinnerton_dyer_theorem_s24 birch_swinnerton_dyer_theorem_s25) (.seq (.arrow birch_swinnerton_dyer_theorem_l26 birch_swinnerton_dyer_theorem_s25 birch_swinnerton_dyer_theorem_s26) (.seq (.arrow birch_swinnerton_dyer_theorem_l27 birch_swinnerton_dyer_theorem_s26 birch_swinnerton_dyer_theorem_s27) (.seq (.arrow birch_swinnerton_dyer_theorem_l28 birch_swinnerton_dyer_theorem_s27 birch_swinnerton_dyer_theorem_s28) (.seq (.arrow birch_swinnerton_dyer_theorem_l29 birch_swinnerton_dyer_theorem_s28 birch_swinnerton_dyer_theorem_s29) (.seq (.arrow birch_swinnerton_dyer_theorem_l30 birch_swinnerton_dyer_theorem_s29 birch_swinnerton_dyer_theorem_s30) (.arrow birch_swinnerton_dyer_theorem_l31 birch_swinnerton_dyer_theorem_s30 birch_swinnerton_dyer_theorem_s31)))))))))) (.seq (.arrow birch_swinnerton_dyer_theorem_l32 (tensorProduct birch_swinnerton_dyer_theorem_s22 birch_swinnerton_dyer_theorem_s31) birch_swinnerton_dyer_theorem_s32) (.seq (.arrow birch_swinnerton_dyer_theorem_l33 birch_swinnerton_dyer_theorem_s32 birch_swinnerton_dyer_theorem_s33) (.seq (.arrow birch_swinnerton_dyer_theorem_l34 birch_swinnerton_dyer_theorem_s33 birch_swinnerton_dyer_theorem_s34) (.arrow birch_swinnerton_dyer_theorem_l35 birch_swinnerton_dyer_theorem_s34 birch_swinnerton_dyer_theorem_s35)))))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def birch_swinnerton_dyer_theorem_true_arm : IGProtocol birch_swinnerton_dyer_theorem_initial birch_swinnerton_dyer_theorem_s35 :=
  (birch_swinnerton_dyer_theorem_protocol).restrictToEVALT

-- false arm
noncomputable def birch_swinnerton_dyer_theorem_false_arm : IGProtocol birch_swinnerton_dyer_theorem_initial birch_swinnerton_dyer_theorem_s35 :=
  (birch_swinnerton_dyer_theorem_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def birch_swinnerton_dyer_theorem_tier_ground : OuroboricityTier := TierFunctor.obj birch_swinnerton_dyer_theorem_initial
def birch_swinnerton_dyer_theorem_tier : OuroboricityTier := TierFunctor.obj birch_swinnerton_dyer_theorem_s35
#eval birch_swinnerton_dyer_theorem_tier_ground  -- tier of the ground (pre-transformation)
#eval birch_swinnerton_dyer_theorem_tier  -- the Grammar's tuple-tier verdict

-- Frobenius (split → fuse): μ∘δ = id on the ground imscription
theorem birch_swinnerton_dyer_theorem_frobenius :
    igFrobeniusAlg.mul birch_swinnerton_dyer_theorem_initial birch_swinnerton_dyer_theorem_initial = birch_swinnerton_dyer_theorem_initial :=
  igFrobAlg_self_fusion birch_swinnerton_dyer_theorem_initial

theorem birch_swinnerton_dyer_theorem_protocol_depth :
    birch_swinnerton_dyer_theorem_protocol.depth = 29 := by rfl

end Imscribing