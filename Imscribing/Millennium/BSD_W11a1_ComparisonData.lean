import Imscribing.Millennium.BSD_W11a1_FrobeniusComparison
import Imscribing.Millennium.BSD_W11a1_SymbolHecke

/-!
# W11a1 comparison data: the three catalog pieces

Instantiation of the three imscription entries supplying the Frobenius
comparison hypothesis of `BSD_W11a1_FrobeniusComparison`:

* *Entry (a), homological algebra* (`ManinDeRhamTraceData`): the Hecke
  endomorphism `T_p` acts on the 2-dimensional absolute cohomology with
  trace `2 * c11 p`.  At symbol level this is read off the dual-basis
  quotient matrices of `BSD_W11a1_SymbolHecke`: the winding block
  (`db0, db1`) carries `a_p` times the identity for the decided primes
  `p = 2, 3, 5, 7`, proved here.
* *Entry (b), arithmetic geometry* (`ESIsocrystalData`): the Eichler-Shimura
  relation in the F-isocrystal, `T_p = Φ_p + p · Φ_p⁻¹` (the conjugate
  Frobenius is the Verschiebung).
* *Entry (c), operator theory* (`LefschetzWeilData`): Grothendieck-Lefschetz
  plus the Weil determinant, `tr Φ_p = t_p = p + 1 - |E(𝔽_p)|` and
  `det Φ_p = p`.  The norm-form corollary `deg(mΦ+n) = pm² + t_p mn + n² ≥ 0`
  gives the Hasse square bound via `W11a1_hasse_of_degree_positivity`.

Folding (a) + (b) + (c) yields the comparison hypothesis and hence, by
`W11a1_eichler_shimura_of_frobenius_comparison`, the full Eichler-Shimura
identity.  All assembly here is axiom-free bookkeeping.
-/

namespace Imscribing.Millennium.TrilatticeBSD

/-! ## Entry (a): the winding-block trace at symbol level -/

/-- Symbol-level Manin-de Rham trace for `p = 2`: `T_2` acts on the winding
plane with trace `2 * c11 2`. -/
theorem manin_deRham_wind_trace_two :
    2 * (c11 2 : ℤ) = lamW2 (tp2 db0) + lamW1 (tp2 db1) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, _, _, _⟩ := tp2_quot
  rw [c11_two, h00, h11]; ring

/-- Symbol-level Manin-de Rham trace for `p = 3`: `T_3` acts on the winding
plane with trace `2 * c11 3`. -/
theorem manin_deRham_wind_trace_three :
    2 * (c11 3 : ℤ) = lamW2 (tp3 db0) + lamW1 (tp3 db1) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, _, _, _⟩ := tp3_quot
  rw [c11_three, h00, h11]; ring

/-- Symbol-level Manin-de Rham trace for `p = 5`: `T_5` acts on the winding
plane with trace `2 * c11 5`. -/
theorem manin_deRham_wind_trace_five :
    2 * (c11 5 : ℤ) = lamW2 (tp5 db0) + lamW1 (tp5 db1) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, _, _, _⟩ := tp5_quot
  rw [c11_five, h00, h11]; ring

/-- Symbol-level Manin-de Rham trace for `p = 7`: `T_7` acts on the winding
plane with trace `2 * c11 7`. -/
theorem manin_deRham_wind_trace_seven :
    2 * (c11 7 : ℤ) = lamW2 (tp7 db0) + lamW1 (tp7 db1) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, _, _, _⟩ := tp7_quot
  rw [c11_seven, h00, h11]; ring

/-! ## The three comparison data -/

/-- **Entry (c), operator theory:** Grothendieck-Lefschetz trace and Weil
determinant of the Frobenius matrix `Φ` on the 2-dimensional comparison
space. -/
abbrev LefschetzWeilData (p : ℕ) [Fact (Nat.Prime p)]
    (Φ : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  Matrix.det Φ = (p : ℚ) ∧
    Matrix.trace Φ = ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℚ)

/-- **Entry (b), arithmetic geometry:** the Eichler-Shimura relation in the
F-isocrystal of the special fiber: `T_p = Φ_p + p · Φ_p⁻¹`. -/
abbrev ESIsocrystalData (p : ℕ) [Fact (Nat.Prime p)]
    (Tp Φ : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  Tp = Φ + (p : ℚ) • Φ⁻¹

/-- **Entry (a), homological algebra:** the Manin-symbol de Rham trace:
`T_p` acts on the 2-dimensional absolute piece with trace `2 * c11 p`. -/
abbrev ManinDeRhamTraceData (p : ℕ) [Fact (Nat.Prime p)]
    (Tp : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  Matrix.trace Tp = 2 * ((c11 p : ℤ) : ℚ)

/-! ## The fold -/

/-- **The three catalog data imply the full Eichler-Shimura identity.**
Entry (b) rewrites the Eichler-Shimura operator as `Φ + p Φ⁻¹`; entry (a)
fixes its trace at `2 * c11 p`; entry (c) fixes `tr Φ = t_p` and
`det Φ = p`.  The 2×2 assembly of `BSD_W11a1_FrobeniusComparison` then gives
`c11 p = t_p` for every odd `p ≠ 11`, and `p = 2` is the decided check. -/
theorem W11a1_eichler_shimura_of_comparison_data
    (h_data : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → p ≠ 2 →
      ∃ Tp Φ : Matrix (Fin 2) (Fin 2) ℚ,
        LefschetzWeilData p Φ ∧ ESIsocrystalData p Tp Φ ∧ ManinDeRhamTraceData p Tp) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n := by
  apply W11a1_eichler_shimura_of_frobenius_comparison
  intro p _fact hp11 hp2
  obtain ⟨Tp, Φ, ⟨hd, htr⟩, hES, hM⟩ := h_data p hp11 hp2
  exact ⟨Φ, hd, htr, by rw [← hES]; exact hM⟩

/-- The norm-form corollary of entry (c): positivity of the degree form
`deg(mΦ+n) = pm² + t_p mn + n²` forces the Hasse square bound on `t_p`
(via `W11a1_hasse_of_degree_positivity`). -/
theorem W11a1_hasse_of_normForm (p : ℕ) [Fact (Nat.Prime p)] (hp2 : 2 ≤ p)
    (h_form : ∀ m n : ℤ, (0 : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ 2 +
      (frobeniusTraceAtPrime W11a1_int p : ℤ) * (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) :
    ((frobeniusTraceAtPrime W11a1_int p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) :=
  W11a1_hasse_of_degree_positivity p hp2 (frobeniusTraceAtPrime W11a1_int p) h_form

#print axioms W11a1_eichler_shimura_of_comparison_data

end Imscribing.Millennium.TrilatticeBSD
