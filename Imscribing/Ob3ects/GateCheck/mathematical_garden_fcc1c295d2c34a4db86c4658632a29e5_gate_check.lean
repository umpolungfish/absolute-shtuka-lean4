-- IGProtocol scaffold: ⊢ → ⊙ → ⊣ → ≻ → ⋈ → ∈ → ⊤ → ≻ → ⊙ → ⊥ → ≺ → ∈ → ⊤ → ⋈ → ⊥ → ≺ → ∋ → ⋈ → ∋ → ∈ → ⊤ → ⊥ → ∋ → ⋈ → ∈ → ⊤ → ⊥ → ∋ → ∈ → ⊤ → ⊥ → ∋ → ⊞ → ⊣ → ⊡ → ⊡ → ⊡ → ⊡ → ⊙
-- Class: mathematical garden
-- Fingerprint: sig=(14,10,11,4)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=39
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(11, 16), (5, 18), (19, 22), (24, 27), (28, 31)]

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
--   [5] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [6] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [7] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [8] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [9] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [10] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [11] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [12] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [13] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [14] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [15] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [16] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [17] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [18] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [19] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [20] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [21] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [22] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [23] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [24] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [25] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [26] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [27] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [28] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [29] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [30] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [31] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [32] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [33] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [34] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [35] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [36] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [37] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [38] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def mathematical_garden_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s26 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s27 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s28 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s29 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s30 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s31 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_s32 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def mathematical_garden_s33 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def mathematical_garden_s34 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def mathematical_garden_s35 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def mathematical_garden_s36 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def mathematical_garden_s37 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def mathematical_garden_s38 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def mathematical_garden_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l3 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l7 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l24 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l26 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_l27 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l28 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l29 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l30 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def mathematical_garden_l31 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l32 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def mathematical_garden_l33 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def mathematical_garden_l34 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def mathematical_garden_l35 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def mathematical_garden_l36 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def mathematical_garden_l37 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def mathematical_garden_l38 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def mathematical_garden_protocol : IGProtocol mathematical_garden_initial mathematical_garden_s38 :=
  .withGram Grammar.measure <|
  (.seq (.arrow mathematical_garden_l0 mathematical_garden_initial mathematical_garden_s0) (.seq (.arrow mathematical_garden_l1 mathematical_garden_s0 mathematical_garden_s1) (.seq (.arrow mathematical_garden_l2 mathematical_garden_s1 mathematical_garden_s2) (.seq (.arrow mathematical_garden_l3 mathematical_garden_s2 mathematical_garden_s3) (.seq (.arrow mathematical_garden_l4 mathematical_garden_s3 mathematical_garden_s4) (.seq (.arrow mathematical_garden_l5 mathematical_garden_s4 mathematical_garden_s5) (.seq (.prod (.seq (.arrow mathematical_garden_l6 mathematical_garden_s5 mathematical_garden_s6) (.seq (.arrow mathematical_garden_l7 mathematical_garden_s6 mathematical_garden_s7) (.arrow mathematical_garden_l8 mathematical_garden_s7 mathematical_garden_s8))) (.seq (.arrow mathematical_garden_l9 mathematical_garden_s5 mathematical_garden_s9) (.seq (.arrow mathematical_garden_l10 mathematical_garden_s9 mathematical_garden_s10) (.seq (.arrow mathematical_garden_l11 mathematical_garden_s10 mathematical_garden_s11) (.seq (.prod (.seq (.arrow mathematical_garden_l12 mathematical_garden_s11 mathematical_garden_s12) (.arrow mathematical_garden_l13 mathematical_garden_s12 mathematical_garden_s13)) (.seq (.arrow mathematical_garden_l14 mathematical_garden_s11 mathematical_garden_s14) (.arrow mathematical_garden_l15 mathematical_garden_s14 mathematical_garden_s15))) (.seq (.arrow mathematical_garden_l16 (tensorProduct mathematical_garden_s13 mathematical_garden_s15) mathematical_garden_s16) (.arrow mathematical_garden_l17 mathematical_garden_s16 mathematical_garden_s17))))))) (.seq (.arrow mathematical_garden_l18 (tensorProduct mathematical_garden_s8 mathematical_garden_s17) mathematical_garden_s18) (.seq (.arrow mathematical_garden_l19 mathematical_garden_s18 mathematical_garden_s19) (.seq (.prod (.arrow mathematical_garden_l20 mathematical_garden_s19 mathematical_garden_s20) (.arrow mathematical_garden_l21 mathematical_garden_s19 mathematical_garden_s21)) (.seq (.arrow mathematical_garden_l22 (tensorProduct mathematical_garden_s20 mathematical_garden_s21) mathematical_garden_s22) (.seq (.arrow mathematical_garden_l23 mathematical_garden_s22 mathematical_garden_s23) (.seq (.arrow mathematical_garden_l24 mathematical_garden_s23 mathematical_garden_s24) (.seq (.prod (.arrow mathematical_garden_l25 mathematical_garden_s24 mathematical_garden_s25) (.arrow mathematical_garden_l26 mathematical_garden_s24 mathematical_garden_s26)) (.seq (.arrow mathematical_garden_l27 (tensorProduct mathematical_garden_s25 mathematical_garden_s26) mathematical_garden_s27) (.seq (.arrow mathematical_garden_l28 mathematical_garden_s27 mathematical_garden_s28) (.seq (.prod (.arrow mathematical_garden_l29 mathematical_garden_s28 mathematical_garden_s29) (.arrow mathematical_garden_l30 mathematical_garden_s28 mathematical_garden_s30)) (.seq (.arrow mathematical_garden_l31 (tensorProduct mathematical_garden_s29 mathematical_garden_s30) mathematical_garden_s31) (.seq (.arrow mathematical_garden_l32 mathematical_garden_s31 mathematical_garden_s32) (.seq (.arrow mathematical_garden_l33 mathematical_garden_s32 mathematical_garden_s33) (.seq (.arrow mathematical_garden_l34 mathematical_garden_s33 mathematical_garden_s34) (.seq (.arrow mathematical_garden_l35 mathematical_garden_s34 mathematical_garden_s35) (.seq (.arrow mathematical_garden_l36 mathematical_garden_s35 mathematical_garden_s36) (.seq (.arrow mathematical_garden_l37 mathematical_garden_s36 mathematical_garden_s37) (.arrow mathematical_garden_l38 mathematical_garden_s37 mathematical_garden_s38)))))))))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def mathematical_garden_true_arm : IGProtocol mathematical_garden_initial mathematical_garden_s38 :=
  (mathematical_garden_protocol).restrictToEVALT

-- false arm
noncomputable def mathematical_garden_false_arm : IGProtocol mathematical_garden_initial mathematical_garden_s38 :=
  (mathematical_garden_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def mathematical_garden_tier_ground : OuroboricityTier := TierFunctor.obj mathematical_garden_initial
def mathematical_garden_tier : OuroboricityTier := TierFunctor.obj mathematical_garden_s38
#eval mathematical_garden_tier_ground  -- tier of the ground (pre-transformation)
#eval mathematical_garden_tier  -- the Grammar's tuple-tier verdict

theorem mathematical_garden_protocol_depth :
    mathematical_garden_protocol.depth = 31 := by rfl

end Imscribing