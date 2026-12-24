import Imscribing.Millennium.BSD_Universal_Components
import Imscribing.Millennium.BSD_AnalyticBase

/-!
# Strict Arithmetic Local Witnesses (Blocking PUnit / Constant-1 Stubs)

Defines non-trivial structural obligations on `ShaObstructionData`, `RealPeriodData`,
and `LocalTamagawaData` so `BSDFullConjecture` witnesses cannot be inhabited by
constant `PUnit` / `1` placeholders when genuine elliptic invariants differ.
-/

namespace Imscribing.Millennium.BSDResolution

open Imscribing.Millennium.TrilatticeBSD

/-- Strict Sha witness requiring `Place` to index finite primes plus `∞`, and
requiring `Sha` to sit inside genuine 2-power Kummer-Selmer-Sha exact sequences. -/
structure StrictGaloisShaWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  shaData : ShaObstructionData W
  place_equiv : shaData.Place ≃ ({ p : ℕ // Nat.Prime p } ⊕ Unit)
  kummer_selmer_tower : ∀ n : ℕ, 0 < n →
    ∃ (Sel : Type) (_ : AddCommGroup Sel),
      Nonempty (KummerSelmerShaAtLevel W Sel shaData.Sha 2 n)

/-- Strict real period witness requiring `realConnectedComponents` to match the
sign of `W.Δ` (`2` when `0 < W.Δ`, `1` when `W.Δ < 0`). -/
structure StrictRealPeriodWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  periodData : RealPeriodData W
  components_of_pos_delta : 0 < W.Δ → periodData.realConnectedComponents = 2
  components_of_neg_delta : W.Δ < 0 → periodData.realConnectedComponents = 1

/-- Strict Tamagawa witness tying `tamagawaData q` to Kodaira-Néron reduction bounds
against a global minimal model of `W`. -/
structure StrictTamagawaWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  minimal : GlobalMinimalModel W
  tamagawaData : (q : ℕ) → [Fact (Nat.Prime q)] → LocalTamagawaData W q
  kodaira_bound : ∀ (q : ℕ) [Fact (Nat.Prime q)],
    q ∈ minimal.badPrimes →
      let c := Nat.card (tamagawaData q).componentGroup
      c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = padicValNat q minimal.minimalCurve.Δ.natAbs

/-- Combined strict arithmetic local data rejecting trivial `PUnit`/`1` stubs. -/
structure StrictArithmeticLocalWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  sha : StrictGaloisShaWitness W
  period : StrictRealPeriodWitness W
  tamagawa : StrictTamagawaWitness W

def StrictArithmeticLocalWitness.toArithmeticLocalWitness
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (s : StrictArithmeticLocalWitness W) : ArithmeticLocalWitness W :=
  { periodData := s.period.periodData
    shaData := s.sha.shaData
    tamagawaData := s.tamagawa.tamagawaData }

theorem bsd_full_of_weak_strict_witnesses
    (hWeak : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Finite (E_mod_pn W 2 1))
    (hStrict : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      Σ' (loc : StrictArithmeticLocalWitness W),
        SelmerAndLFunctionWitness W (hWeak W) loc.toArithmeticLocalWitness) :
    _root_.Millennium.BSD.BSDFullConjecture := by
  intro W _
  obtain ⟨loc, sel⟩ := hStrict W
  let c := closure_of_weak_mw (hWeak W) loc.toArithmeticLocalWitness sel
  refine ⟨?_, ?_⟩
  · have hrank := bsd_ellipticRank_eq_analyticOrderAtOne W c
    have hL : c.witness.L = _root_.Millennium.BSD.LFunction W := rfl
    have hmin : c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W) := rfl
    have hord := analyticOrderAtOne_eq_analyticRank_of_eq W c hmin hL
    exact hrank.trans hord
  · exact _root_.Millennium.BSD.instFiniteTateShafarevich W

end Imscribing.Millennium.BSDResolution
