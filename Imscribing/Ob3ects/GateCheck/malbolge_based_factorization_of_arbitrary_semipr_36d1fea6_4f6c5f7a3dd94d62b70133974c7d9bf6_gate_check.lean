-- IGProtocol scaffold: ⊢ → ⊣ → ≻ → ⋈ → ⊙ → ≻ → ⋈ → ≺ → ≻ → ⋈ → ⋈ → ∈ → ⊤ → ≻ → ⋈ → ⊥ → ≺ → ⋈ → ⊞ → ∋ → ∈ → ⊤ → ⊙ → ⊥ → ≻ → ∋ → ⋈ → ∈ → ⊤ → ⊥ → ≺ → ∋ → ≻ → ⋈ → ⊡ → ⊣
-- Class: Malbolge_based_factorization_of_arbitrary_semiprimes
-- Fingerprint: sig=(22,6,7,1)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=36
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(11, 19), (20, 25), (27, 31)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [2] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [3] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [4] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [5] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [6] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [7] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [8] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [9] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [10] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [11] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [12] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [13] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [14] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [15] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [16] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [17] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [18] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [19] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [20] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [21] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [22] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [23] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [24] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [25] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [26] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [27] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [28] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [29] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [30] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [31] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [32] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [33] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [34] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [35] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def malbolge_based_factorization_of_53ca0a_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s2 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s26 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s27 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s28 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s29 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s30 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s31 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s32 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s33 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_s34 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def malbolge_based_factorization_of_53ca0a_s35 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def malbolge_based_factorization_of_53ca0a_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l2 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l5 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l8 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l13 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l24 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l26 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l27 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l28 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l29 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l30 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l31 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l32 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l33 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def malbolge_based_factorization_of_53ca0a_l34 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def malbolge_based_factorization_of_53ca0a_l35 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def malbolge_based_factorization_of_53ca0a_protocol : IGProtocol malbolge_based_factorization_of_53ca0a_initial malbolge_based_factorization_of_53ca0a_s35 :=
  .withGram Grammar.measure <|
  (.seq (.arrow malbolge_based_factorization_of_53ca0a_l0 malbolge_based_factorization_of_53ca0a_initial malbolge_based_factorization_of_53ca0a_s0) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l1 malbolge_based_factorization_of_53ca0a_s0 malbolge_based_factorization_of_53ca0a_s1) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l2 malbolge_based_factorization_of_53ca0a_s1 malbolge_based_factorization_of_53ca0a_s2) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l3 malbolge_based_factorization_of_53ca0a_s2 malbolge_based_factorization_of_53ca0a_s3) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l4 malbolge_based_factorization_of_53ca0a_s3 malbolge_based_factorization_of_53ca0a_s4) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l5 malbolge_based_factorization_of_53ca0a_s4 malbolge_based_factorization_of_53ca0a_s5) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l6 malbolge_based_factorization_of_53ca0a_s5 malbolge_based_factorization_of_53ca0a_s6) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l7 malbolge_based_factorization_of_53ca0a_s6 malbolge_based_factorization_of_53ca0a_s7) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l8 malbolge_based_factorization_of_53ca0a_s7 malbolge_based_factorization_of_53ca0a_s8) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l9 malbolge_based_factorization_of_53ca0a_s8 malbolge_based_factorization_of_53ca0a_s9) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l10 malbolge_based_factorization_of_53ca0a_s9 malbolge_based_factorization_of_53ca0a_s10) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l11 malbolge_based_factorization_of_53ca0a_s10 malbolge_based_factorization_of_53ca0a_s11) (.seq (.prod (.seq (.arrow malbolge_based_factorization_of_53ca0a_l12 malbolge_based_factorization_of_53ca0a_s11 malbolge_based_factorization_of_53ca0a_s12) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l13 malbolge_based_factorization_of_53ca0a_s12 malbolge_based_factorization_of_53ca0a_s13) (.arrow malbolge_based_factorization_of_53ca0a_l14 malbolge_based_factorization_of_53ca0a_s13 malbolge_based_factorization_of_53ca0a_s14))) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l15 malbolge_based_factorization_of_53ca0a_s11 malbolge_based_factorization_of_53ca0a_s15) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l16 malbolge_based_factorization_of_53ca0a_s15 malbolge_based_factorization_of_53ca0a_s16) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l17 malbolge_based_factorization_of_53ca0a_s16 malbolge_based_factorization_of_53ca0a_s17) (.arrow malbolge_based_factorization_of_53ca0a_l18 malbolge_based_factorization_of_53ca0a_s17 malbolge_based_factorization_of_53ca0a_s18))))) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l19 (tensorProduct malbolge_based_factorization_of_53ca0a_s14 malbolge_based_factorization_of_53ca0a_s18) malbolge_based_factorization_of_53ca0a_s19) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l20 malbolge_based_factorization_of_53ca0a_s19 malbolge_based_factorization_of_53ca0a_s20) (.seq (.prod (.seq (.arrow malbolge_based_factorization_of_53ca0a_l21 malbolge_based_factorization_of_53ca0a_s20 malbolge_based_factorization_of_53ca0a_s21) (.arrow malbolge_based_factorization_of_53ca0a_l22 malbolge_based_factorization_of_53ca0a_s21 malbolge_based_factorization_of_53ca0a_s22)) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l23 malbolge_based_factorization_of_53ca0a_s20 malbolge_based_factorization_of_53ca0a_s23) (.arrow malbolge_based_factorization_of_53ca0a_l24 malbolge_based_factorization_of_53ca0a_s23 malbolge_based_factorization_of_53ca0a_s24))) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l25 (tensorProduct malbolge_based_factorization_of_53ca0a_s22 malbolge_based_factorization_of_53ca0a_s24) malbolge_based_factorization_of_53ca0a_s25) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l26 malbolge_based_factorization_of_53ca0a_s25 malbolge_based_factorization_of_53ca0a_s26) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l27 malbolge_based_factorization_of_53ca0a_s26 malbolge_based_factorization_of_53ca0a_s27) (.seq (.prod (.arrow malbolge_based_factorization_of_53ca0a_l28 malbolge_based_factorization_of_53ca0a_s27 malbolge_based_factorization_of_53ca0a_s28) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l29 malbolge_based_factorization_of_53ca0a_s27 malbolge_based_factorization_of_53ca0a_s29) (.arrow malbolge_based_factorization_of_53ca0a_l30 malbolge_based_factorization_of_53ca0a_s29 malbolge_based_factorization_of_53ca0a_s30))) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l31 (tensorProduct malbolge_based_factorization_of_53ca0a_s28 malbolge_based_factorization_of_53ca0a_s30) malbolge_based_factorization_of_53ca0a_s31) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l32 malbolge_based_factorization_of_53ca0a_s31 malbolge_based_factorization_of_53ca0a_s32) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l33 malbolge_based_factorization_of_53ca0a_s32 malbolge_based_factorization_of_53ca0a_s33) (.seq (.arrow malbolge_based_factorization_of_53ca0a_l34 malbolge_based_factorization_of_53ca0a_s33 malbolge_based_factorization_of_53ca0a_s34) (.arrow malbolge_based_factorization_of_53ca0a_l35 malbolge_based_factorization_of_53ca0a_s34 malbolge_based_factorization_of_53ca0a_s35)))))))))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def malbolge_based_factorization_of_53ca0a_true_arm : IGProtocol malbolge_based_factorization_of_53ca0a_initial malbolge_based_factorization_of_53ca0a_s35 :=
  (malbolge_based_factorization_of_53ca0a_protocol).restrictToEVALT

-- false arm
noncomputable def malbolge_based_factorization_of_53ca0a_false_arm : IGProtocol malbolge_based_factorization_of_53ca0a_initial malbolge_based_factorization_of_53ca0a_s35 :=
  (malbolge_based_factorization_of_53ca0a_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def malbolge_based_factorization_of_53ca0a_tier_ground : OuroboricityTier := TierFunctor.obj malbolge_based_factorization_of_53ca0a_initial
def malbolge_based_factorization_of_53ca0a_tier : OuroboricityTier := TierFunctor.obj malbolge_based_factorization_of_53ca0a_s35
#eval malbolge_based_factorization_of_53ca0a_tier_ground  -- tier of the ground (pre-transformation)
#eval malbolge_based_factorization_of_53ca0a_tier  -- the Grammar's tuple-tier verdict

theorem malbolge_based_factorization_of_53ca0a_protocol_depth :
    malbolge_based_factorization_of_53ca0a_protocol.depth = 30 := by rfl

end Imscribing