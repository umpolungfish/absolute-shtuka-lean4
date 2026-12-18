module
import Imscribing.Millennium.SIC_D12_OverlapBase
import Imscribing.Millennium.SIC_D12_OverlapRow0
import Imscribing.Millennium.SIC_D12_OverlapRow1
import Imscribing.Millennium.SIC_D12_OverlapRow2
import Imscribing.Millennium.SIC_D12_OverlapRow3
import Imscribing.Millennium.SIC_D12_OverlapRow4
import Imscribing.Millennium.SIC_D12_OverlapRow5
import Imscribing.Millennium.SIC_D12_OverlapRow6
import Imscribing.Millennium.SIC_D12_OverlapRow7
import Imscribing.Millennium.SIC_D12_OverlapRow8
import Imscribing.Millennium.SIC_D12_OverlapRow9
import Imscribing.Millennium.SIC_D12_OverlapRow10
import Imscribing.Millennium.SIC_D12_OverlapRow11
import Imscribing.Millennium.SIC_D12_OverlapTCanon
import Imscribing.Millennium.SIC_D12_OverlapAux

/-! Aggregate certificates. The overlap-unit theorem is reused from the arithmetic
    existence ring instead of recomputing 143 products in this embedding layer. -/
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace SIC.D12.Embedding

open SIC.D12.ExistenceRing

private lemma all_range12_of_12 {f : ℕ → Bool}
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true)
    (h8 : f 8 = true) (h9 : f 9 = true) (h10 : f 10 = true) (h11 : f 11 = true) :
    (List.range 12).all f = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  interval_cases i <;> assumption

private lemma all_range12_of_6x2 {f : ℕ → Bool}
    (h0 : (List.range 6).all (fun i => f (0 + i)) = true)
    (h1 : (List.range 6).all (fun i => f (6 + i)) = true) :
    (List.range 12).all f = true := by
  rw [List.all_eq_true] at h0 h1 ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases hi6 : i < 6
  · have h := h0 i (List.mem_range.mpr hi6)
    simpa only [Nat.zero_add] using h
  · have h := h1 (i - 6) (List.mem_range.mpr (by omega))
    simpa only [show 6 + (i - 6) = i by omega] using h

private lemma all_range12_of_4x3 {f : ℕ → Bool}
    (h0 : (List.range 4).all (fun i => f (0 + i)) = true)
    (h1 : (List.range 4).all (fun i => f (4 + i)) = true)
    (h2 : (List.range 4).all (fun i => f (8 + i)) = true) :
    (List.range 12).all f = true := by
  rw [List.all_eq_true] at h0 h1 h2 ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases hi4 : i < 4
  · have h := h0 i (List.mem_range.mpr hi4)
    simpa only [Nat.zero_add] using h
  · by_cases hi8 : i < 8
    · have h := h1 (i - 4) (List.mem_range.mpr (by omega))
      simpa only [show 4 + (i - 4) = i by omega] using h
    · have h := h2 (i - 8) (List.mem_range.mpr (by omega))
      simpa only [show 8 + (i - 8) = i by omega] using h

private lemma all_range12_of_3x4 {f : ℕ → Bool}
    (h0 : (List.range 3).all (fun i => f (0 + i)) = true)
    (h1 : (List.range 3).all (fun i => f (3 + i)) = true)
    (h2 : (List.range 3).all (fun i => f (6 + i)) = true)
    (h3 : (List.range 3).all (fun i => f (9 + i)) = true) :
    (List.range 12).all f = true := by
  rw [List.all_eq_true] at h0 h1 h2 h3 ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases hi3 : i < 3
  · have h := h0 i (List.mem_range.mpr hi3)
    simpa only [Nat.zero_add] using h
  · by_cases hi6 : i < 6
    · have h := h1 (i - 3) (List.mem_range.mpr (by omega))
      simpa only [show 3 + (i - 3) = i by omega] using h
    · by_cases hi9 : i < 9
      · have h := h2 (i - 6) (List.mem_range.mpr (by omega))
        simpa only [show 6 + (i - 6) = i by omega] using h
      · have h := h3 (i - 9) (List.mem_range.mpr (by omega))
        simpa only [show 9 + (i - 9) = i by omega] using h

private lemma ocabConj_row (a : ℕ)
    (h0 : ocabConjSlice a 0 4 = true)
    (h1 : ocabConjSlice a 4 4 = true)
    (h2 : ocabConjSlice a 8 4 = true) :
    ((List.range 12).all fun b => Ocab a b == rconj (Oab a b)) = true := by
  unfold ocabConjSlice at h0 h1 h2
  apply all_range12_of_4x3
  · exact h0
  · exact h1
  · exact h2

/-- Every conjugate-side overlap is the formal conjugate of O_{a,b}. -/
theorem Ocab_conj_all :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      Ocab a b == rconj (Oab a b)) = true := by
  apply all_range12_of_12
  · exact ocabConj_row 0 ocabConj_0_0 ocabConj_0_4 ocabConj_0_8
  · exact ocabConj_row 1 ocabConj_1_0 ocabConj_1_4 ocabConj_1_8
  · exact ocabConj_row 2 ocabConj_2_0 ocabConj_2_4 ocabConj_2_8
  · exact ocabConj_row 3 ocabConj_3_0 ocabConj_3_4 ocabConj_3_8
  · exact ocabConj_row 4 ocabConj_4_0 ocabConj_4_4 ocabConj_4_8
  · exact ocabConj_row 5 ocabConj_5_0 ocabConj_5_4 ocabConj_5_8
  · exact ocabConj_row 6 ocabConj_6_0 ocabConj_6_4 ocabConj_6_8
  · exact ocabConj_row 7 ocabConj_7_0 ocabConj_7_4 ocabConj_7_8
  · exact ocabConj_row 8 ocabConj_8_0 ocabConj_8_4 ocabConj_8_8
  · exact ocabConj_row 9 ocabConj_9_0 ocabConj_9_4 ocabConj_9_8
  · exact ocabConj_row 10 ocabConj_10_0 ocabConj_10_4 ocabConj_10_8
  · exact ocabConj_row 11 ocabConj_11_0 ocabConj_11_4 ocabConj_11_8

/-- Per-pair form extracted from the global conjugacy certificate. -/
private lemma ocab_eq_rconj {a b : ℕ} (ha : a < 12) (hb : b < 12) :
    Ocab a b = rconj (Oab a b) := by
  have H := Ocab_conj_all
  rw [List.all_eq_true] at H
  have Ha := H a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at Ha
  exact eq_of_beq (Ha b (List.mem_range.mpr hb))

/-- The 143 unit-overlap identities are extracted from the already-proved ring strata.
    No second overlap table is evaluated in the embedding layer. -/
theorem Oab_unit_all :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (a == 0 && b == 0) || (rmul (Oab a b) (Ocab a b) == rT13)) = true := by
  simpa [stratum, Oab, Ocab] using existence_identities_all

private lemma oabCanon_row (a : ℕ)
    (h0 : oabCanonSlice a 0 6 = true)
    (h1 : oabCanonSlice a 6 6 = true) :
    ((List.range 12).all fun b => (Oab a b).all fun p => decide (p.1 < 128)) = true := by
  unfold oabCanonSlice at h0 h1
  apply all_range12_of_6x2
  · exact h0
  · exact h1

theorem Oab_canon_all :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (Oab a b).all fun p => decide (p.1 < 128)) = true := by
  apply all_range12_of_12
  · exact oabCanon_row 0 oabCanon_0_0 oabCanon_0_6
  · exact oabCanon_row 1 oabCanon_1_0 oabCanon_1_6
  · exact oabCanon_row 2 oabCanon_2_0 oabCanon_2_6
  · exact oabCanon_row 3 oabCanon_3_0 oabCanon_3_6
  · exact oabCanon_row 4 oabCanon_4_0 oabCanon_4_6
  · exact oabCanon_row 5 oabCanon_5_0 oabCanon_5_6
  · exact oabCanon_row 6 oabCanon_6_0 oabCanon_6_6
  · exact oabCanon_row 7 oabCanon_7_0 oabCanon_7_6
  · exact oabCanon_row 8 oabCanon_8_0 oabCanon_8_6
  · exact oabCanon_row 9 oabCanon_9_0 oabCanon_9_6
  · exact oabCanon_row 10 oabCanon_10_0 oabCanon_10_6
  · exact oabCanon_row 11 oabCanon_11_0 oabCanon_11_6

private lemma ocabCanon_row (a : ℕ)
    (h0 : ocabCanonSlice a 0 6 = true)
    (h1 : ocabCanonSlice a 6 6 = true) :
    ((List.range 12).all fun b => (Ocab a b).all fun p => decide (p.1 < 128)) = true := by
  unfold ocabCanonSlice at h0 h1
  apply all_range12_of_6x2
  · exact h0
  · exact h1

theorem Ocab_canon_all :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (Ocab a b).all fun p => decide (p.1 < 128)) = true := by
  apply all_range12_of_12
  · exact ocabCanon_row 0 ocabCanon_0_0 ocabCanon_0_6
  · exact ocabCanon_row 1 ocabCanon_1_0 ocabCanon_1_6
  · exact ocabCanon_row 2 ocabCanon_2_0 ocabCanon_2_6
  · exact ocabCanon_row 3 ocabCanon_3_0 ocabCanon_3_6
  · exact ocabCanon_row 4 ocabCanon_4_0 ocabCanon_4_6
  · exact ocabCanon_row 5 ocabCanon_5_0 ocabCanon_5_6
  · exact ocabCanon_row 6 ocabCanon_6_0 ocabCanon_6_6
  · exact ocabCanon_row 7 ocabCanon_7_0 ocabCanon_7_6
  · exact ocabCanon_row 8 ocabCanon_8_0 ocabCanon_8_6
  · exact ocabCanon_row 9 ocabCanon_9_0 ocabCanon_9_6
  · exact ocabCanon_row 10 ocabCanon_10_0 ocabCanon_10_6
  · exact ocabCanon_row 11 ocabCanon_11_0 ocabCanon_11_6

private lemma tCanon_of (j : ℕ) (h : tCanonRow j = true) :
    ((List.range 12).all fun j' =>
      (rmul (rZB j) (rZ j')).all fun p => decide (p.1 < 128)) = true := h

theorem T_canon_all :
    ((List.range 12).all fun j => (List.range 12).all fun j' =>
      (rmul (rZB j) (rZ j')).all fun p => decide (p.1 < 128)) = true := by
  apply all_range12_of_12
  · exact tCanon_of 0 tCanon_0
  · exact tCanon_of 1 tCanon_1
  · exact tCanon_of 2 tCanon_2
  · exact tCanon_of 3 tCanon_3
  · exact tCanon_of 4 tCanon_4
  · exact tCanon_of 5 tCanon_5
  · exact tCanon_of 6 tCanon_6
  · exact tCanon_of 7 tCanon_7
  · exact tCanon_of 8 tCanon_8
  · exact tCanon_of 9 tCanon_9
  · exact tCanon_of 10 tCanon_10
  · exact tCanon_of 11 tCanon_11

end SIC.D12.Embedding
