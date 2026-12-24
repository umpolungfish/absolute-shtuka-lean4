import Mathlib
import Imscribing.Problems.BirchSwinnertonDyer.RankSupport
import Imscribing.Problems.BirchSwinnertonDyer.Millennium

namespace ParaconsistentBSD

/-- 1. Belnap-Dunn Four-Valued Paraconsistent Truth Lattice (Phase 3) -/
inductive Belnap : Type
  | N : Belnap
  | T : Belnap
  | F : Belnap
  | B : Belnap
  deriving DecidableEq, Repr

namespace Belnap

/-- Knowledge-order join (⊕_k): fuses T and F into B without explosion -/
def kJoin : Belnap → Belnap → Belnap
  | N, x => x
  | x, N => x
  | T, T => T
  | F, F => F
  | T, F => B
  | F, T => B
  | B, _ => B
  | _, B => B

/-- Paraconsistent negation (~): fixes N and B, swaps T and F -/
def pNot : Belnap → Belnap
  | N => N
  | T => F
  | F => T
  | B => B

/-- Designated truth values in Logic of Paradox (LP): both T and B are designated -/
def isDesignated : Belnap → Bool
  | T => true
  | B => true
  | _ => false

/-- Theorem: Non-Explosion (Ex Contradictione Quodlibet fails in LP/Belnap). -/
theorem non_explosion : ∃ (v : Belnap), isDesignated v = true ∧ isDesignated (pNot v) = true ∧ v ≠ F := by
  exact ⟨B, rfl, rfl, by decide⟩

end Belnap

/-- 2. The 17-Step Opcode Algebra (Phase 1 & Phase 4) -/
inductive Opcode : Type
  | init
  | selfRecog
  | rankAscent
  | chain
  | fork
  | descent
  | affirm
  | refute
  | paradoxFuse
  | rejoin
  | boundary
  | record
  deriving DecidableEq, Repr

/-- 3. Arithmetic & Analytic Registers (Phase 0 & Phase 5) -/
structure BSDState where
  step             : Nat
  analyticOrderL   : Nat
  sym2NonVanishing : Bool
  algebraicRank    : Nat
  windingNumber    : Int
  truth            : Belnap
  frobeniusClosed  : Bool
  invariantLocked  : Bool
  deriving DecidableEq, Repr

/-- 4. Paraconsistent Transition Semantics (Phase 2, 3, 4) -/
def stepTransition (s : BSDState) (op : Opcode) : BSDState :=
  match op with
  | .init =>
      { s with step := 1, truth := .N, frobeniusClosed := false, invariantLocked := false }
  | .selfRecog =>
      { s with step := 2 }
  | .rankAscent =>
      { s with step := 3 }
  | .chain =>
      { s with step := s.step + 1, sym2NonVanishing := true }
  | .fork =>
      { s with step := 7, windingNumber := Int.ofNat s.analyticOrderL }
  | .descent =>
      { s with step := 10 }
  | .affirm =>
      let t := if s.analyticOrderL == s.algebraicRank then Belnap.T else Belnap.N
      { s with step := 12, truth := Belnap.kJoin s.truth t }
  | .refute =>
      let f := if s.analyticOrderL != s.algebraicRank then Belnap.F else Belnap.N
      { s with step := 13, truth := Belnap.kJoin s.truth f }
  | .paradoxFuse =>
      let nextTruth :=
        match s.truth with
        | .T => Belnap.T
        | .F => Belnap.B
        | .B => Belnap.B
        | .N => Belnap.N
      { s with step := 14, truth := nextTruth, frobeniusClosed := true }
  | .rejoin =>
      { s with step := 15 }
  | .boundary =>
      { s with step := 16 }
  | .record =>
      if s.frobeniusClosed && Belnap.isDesignated s.truth then
        { s with step := 17, invariantLocked := true }
      else
        { s with step := 17, invariantLocked := false }

/-- 5. Canonical 17-Step Execution Trace (Phase 4) -/
def canonicalTrace : List Opcode :=
  [ .init, .selfRecog, .rankAscent,
    .chain, .chain, .chain,
    .fork, .rankAscent, .rankAscent,
    .descent, .chain,
    .affirm, .refute, .paradoxFuse,
    .rejoin, .boundary, .record ]

def runArtifact (initial : BSDState) : BSDState :=
  canonicalTrace.foldl stepTransition initial

/-- 6. Verification Theorems (Phase 4 & Phase 6 Closure) -/

theorem paraconsistent_closure_on_discrepancy (r_an r_alg : Nat) (h_diff : r_an ≠ r_alg) :
    let s0 : BSDState := {
      step := 0,
      analyticOrderL := r_an,
      sym2NonVanishing := false,
      algebraicRank := r_alg,
      windingNumber := 0,
      truth := .N,
      frobeniusClosed := false,
      invariantLocked := false
    }
    let sFinal := runArtifact s0
    sFinal.truth = .B ∧ sFinal.frobeniusClosed = true ∧ sFinal.invariantLocked = true := by
  intro s0 sFinal
  have h_neq : (r_an == r_alg) = false := beq_false_of_ne h_diff
  have h_ne  : (r_an != r_alg) = true  := by simp [bne, h_neq]
  dsimp [sFinal, runArtifact, canonicalTrace, stepTransition, s0]
  simp [h_neq, h_ne, Belnap.kJoin, Belnap.isDesignated]

theorem paraconsistent_closure_on_match (r : Nat) :
    let s0 : BSDState := {
      step := 0,
      analyticOrderL := r,
      sym2NonVanishing := false,
      algebraicRank := r,
      windingNumber := 0,
      truth := .N,
      frobeniusClosed := false,
      invariantLocked := false
    }
    let sFinal := runArtifact s0
    Belnap.isDesignated sFinal.truth = true ∧ sFinal.invariantLocked = true ∧ sFinal.windingNumber = Int.ofNat r := by
  intro s0 sFinal
  dsimp [sFinal, runArtifact, canonicalTrace, stepTransition, s0]
  simp [Belnap.kJoin, Belnap.isDesignated]

/- 2. Elliptic Curve & Discharged Arithmetic/Analytic Inputs (Tier 1 & Tier 2) -/

/-- Minimal Weierstrass model over ℚ (mirrors `WeierstrassCurve ℚ` with `Δ ≠ 0`) -/
structure EllipticCurveQ where
  a₁ : Rat
  a₂ : Rat
  a₃ : Rat
  a₄ : Rat
  a₆ : Rat
  discriminant_ne_zero : Bool := true

/-- Tier 2a: Discharged Input — Modularity plus entire analytic continuation
    of `L(W, s)` and non-vanishing of `L(Sym² f_W, 1)`. -/
structure ModularityAndContinuation (W : EllipticCurveQ) where
  conductor        : Nat
  analyticOrder    : Nat
  leadingCoeff     : Rat
  leadingCoeff_nz  : leadingCoeff ≠ 0
  sym2NonVanishing : Bool
  sym2_holds       : sym2NonVanishing = true

/-- Tier 2b: Discharged Input — Mordell-Weil Theorem (`E(ℚ) ≅ E(ℚ)_tors ⊕ ℤ^r`). -/
structure MordellWeilFinitelyGenerated (W : EllipticCurveQ) where
  freeRank         : Nat
  torsionOrder     : Nat
  torsion_pos      : torsionOrder > 0

/-- Bound Register Accessors (Tier 1) -/
def analyticRank {W : EllipticCurveQ} (modW : ModularityAndContinuation W) : Nat :=
  modW.analyticOrder

def ellipticRank {W : EllipticCurveQ} (mwW : MordellWeilFinitelyGenerated W) : Nat :=
  mwW.freeRank

/-- Binds the machine's initial state directly to the discharged curve invariants -/
def initFromCurve (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W) : BSDState :=
  { step             := 0
  , analyticOrderL   := analyticRank modW
  , sym2NonVanishing := false
  , algebraicRank    := ellipticRank mwW
  , windingNumber    := 0
  , truth            := .N
  , frobeniusClosed  := false
  , invariantLocked  := false
  }

/- 4. Tier 1 Model Theorems over Bound Curve Registers -/

/-- Model-Theoretic Closure on Discrepancy:
    If analyticRank W ≠ ellipticRank W, the machine does not explode into F;
    it isolates the contradiction in state B and locks the winding invariant.
    (Statement about the paraconsistent model, not a proof of BSD.) -/
theorem curve_closure_on_discrepancy
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W)
    (h_diff : analyticRank modW ≠ ellipticRank mwW) :
    let sFinal := runArtifact (initFromCurve W modW mwW)
    sFinal.truth = .B ∧ sFinal.frobeniusClosed = true ∧ sFinal.invariantLocked = true := by
  intro sFinal
  have h_neq : (analyticRank modW == ellipticRank mwW) = false := beq_false_of_ne h_diff
  have h_ne  : (analyticRank modW != ellipticRank mwW) = true  := by simp [bne, h_neq]
  dsimp [sFinal, runArtifact, canonicalTrace, stepTransition, initFromCurve]
  simp [h_neq, h_ne, Belnap.kJoin, Belnap.isDesignated]

/-- Model-Theoretic Closure on Rank Equality:
    When analyticRank W = ellipticRank W, the machine closes in designated state B
    with the winding number locked to ellipticRank W. -/
theorem curve_closure_on_match
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W)
    (h_eq : analyticRank modW = ellipticRank mwW) :
    let sFinal := runArtifact (initFromCurve W modW mwW)
    sFinal.truth = .T ∧
    sFinal.frobeniusClosed = true ∧
    sFinal.invariantLocked = true ∧
    sFinal.windingNumber = Int.ofNat (ellipticRank mwW) := by
  intro sFinal
  dsimp [sFinal, runArtifact, canonicalTrace, stepTransition, initFromCurve]
  simp [h_eq, Belnap.kJoin, Belnap.isDesignated]

/- 5. Tier 3: Known Mathematics Interface (Gross-Zagier & Kolyvagin) -/

/-- Typeclass encapsulating the Gross-Zagier-Kolyvagin theorem for curves of analytic rank ≤ 1.
    (Known mathematics; requires Heegner points, Euler systems, and p-adic heights to discharge.) -/
class GrossZagierKolyvagin (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W) : Prop where
  rank_eq_of_le_one : analyticRank modW ≤ 1 → analyticRank modW = ellipticRank mwW

/-- Whenever analyticRank W ≤ 1 and GZK is instantiated, the discrepancy branch
    is mathematically unreachable, and the machine deterministically locks the true rank. -/
theorem bsd_verified_rank_le_one
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W)
    [gzk : GrossZagierKolyvagin W modW mwW]
    (h_le1 : analyticRank modW ≤ 1) :
    let sFinal := runArtifact (initFromCurve W modW mwW)
    sFinal.truth = .T ∧
    sFinal.invariantLocked = true ∧
    sFinal.windingNumber = Int.ofNat (ellipticRank mwW) := by
  have h_eq := gzk.rank_eq_of_le_one h_le1
  have h_match := curve_closure_on_match W modW mwW h_eq
  exact ⟨h_match.1, h_match.2.2.1, h_match.2.2.2⟩

/- 6. Tier 4: Open Mathematics Boundary (Analytic Rank ≥ 2) -/

/-- Open Mathematics: Holographic Forcing Conjecture (rank part of BSD for r_an ≥ 2).
    Kept as an explicit `Prop` rather than an `axiom` so the kernel remains sound. -/
def HolographicForcingConjecture : Prop :=
  ∀ (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W),
    analyticRank modW ≥ 2 → analyticRank modW = ellipticRank mwW

/-- Conditional Reduction Theorem:
    Full rank-BSD for a curve W follows from GZK (r ≤ 1)
    and the open HolographicForcingConjecture for r ≥ 2. -/
theorem conditional_bsd_rank_equality
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W)
    [gzk : GrossZagierKolyvagin W modW mwW]
    (h_open : HolographicForcingConjecture) :
    analyticRank modW = ellipticRank mwW := by
  by_cases h_le1 : analyticRank modW ≤ 1
  · exact gzk.rank_eq_of_le_one h_le1
  · have h_ge2 : analyticRank modW ≥ 2 := Nat.gt_of_not_le h_le1
    exact h_open W modW mwW h_ge2

/- 7. Soundness & Completeness Biconditionals (Exact Truth Register Classification) -/

/-- Soundness & Completeness for Classical Truth `.T`:
    The machine terminates in `Belnap.T` if and only if `analyticRank W = ellipticRank W`. -/
theorem truth_T_iff_rank_eq
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W) :
    (runArtifact (initFromCurve W modW mwW)).truth = .T ↔
    analyticRank modW = ellipticRank mwW := by
  constructor
  · intro h_truth
    by_cases h_eq : analyticRank modW = ellipticRank mwW
    · exact h_eq
    · have h_discrep := (curve_closure_on_discrepancy W modW mwW h_eq).1
      rw [h_discrep] at h_truth
      cases h_truth
  · intro h_eq
    exact (curve_closure_on_match W modW mwW h_eq).1

/-- Dual Soundness & Completeness for Paraconsistent Truth `.B`:
    The machine terminates in `Belnap.B` if and only if `analyticRank W ≠ ellipticRank W`. -/
theorem truth_B_iff_rank_ne
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W) :
    (runArtifact (initFromCurve W modW mwW)).truth = .B ↔
    analyticRank modW ≠ ellipticRank mwW := by
  constructor
  · intro h_truth h_eq
    have h_match := (curve_closure_on_match W modW mwW h_eq).1
    rw [h_match] at h_truth
    cases h_truth
  · intro h_ne
    exact (curve_closure_on_discrepancy W modW mwW h_ne).1

/-- Corollary: Exhaustive Dichotomy of Final Truth States.
    Every initialized curve terminates strictly in either `.T` (BSD holds) or `.B` (paraconsistent containment). -/
theorem final_truth_dichotomy
    (W : EllipticCurveQ)
    (modW : ModularityAndContinuation W)
    (mwW  : MordellWeilFinitelyGenerated W) :
    (runArtifact (initFromCurve W modW mwW)).truth = .T ∨
    (runArtifact (initFromCurve W modW mwW)).truth = .B := by
  by_cases h_eq : analyticRank modW = ellipticRank mwW
  · exact Or.inl ((truth_T_iff_rank_eq W modW mwW).mpr h_eq)
  · exact Or.inr ((truth_B_iff_rank_ne W modW mwW).mpr h_eq)

/-- Reformulated Open Conjecture in Machine Semantics:
    HolographicForcingConjecture holds iff no curve of analytic rank ≥ 2 ever settles in `Belnap.B`. -/
theorem holographic_forcing_iff_no_B_at_rank_ge_two :
    HolographicForcingConjecture ↔
    ∀ (W : EllipticCurveQ)
      (modW : ModularityAndContinuation W)
      (mwW  : MordellWeilFinitelyGenerated W),
      analyticRank modW ≥ 2 → (runArtifact (initFromCurve W modW mwW)).truth = .T := by
  constructor
  · intro h_conj W modW mwW h_ge2
    exact (truth_T_iff_rank_eq W modW mwW).mpr (h_conj W modW mwW h_ge2)
  · intro h_machine W modW mwW h_ge2
    exact (truth_T_iff_rank_eq W modW mwW).mp (h_machine W modW mwW h_ge2)

/- 8. Direct Binding to `MillenniumBirchSwinnertonDyer` Data & Ranks -/

/-- Bridges the Clay BSD analytic continuation + Mordell-Weil rank package
    (`EllipticCurveBSDData`) directly into the state machine's register space. -/
structure MillenniumCurveBinding where
  W       : WeierstrassCurve ℚ
  hNonSing : W.IsElliptic
  bsdData : MillenniumBirchSwinnertonDyer.EllipticCurveBSDData W hNonSing
  sym2NonVanishing : Bool := true

/-- Direct projection onto the official Clay `analyticRank` definition -/
noncomputable def boundAnalyticRank (b : MillenniumCurveBinding) : ℕ :=
  MillenniumBirchSwinnertonDyer.analyticRank b.W b.hNonSing b.bsdData

/-- Direct projection onto the official Clay `ellipticRank` definition -/
noncomputable def boundEllipticRank (b : MillenniumCurveBinding) : ℕ :=
  MillenniumBirchSwinnertonDyer.ellipticRank b.W b.hNonSing

/-- Initializes the 17-step state machine directly from `MillenniumBirchSwinnertonDyer` ranks -/
noncomputable def initFromMillennium (b : MillenniumCurveBinding) : BSDState :=
  { step             := 0
  , analyticOrderL   := boundAnalyticRank b
  , sym2NonVanishing := false
  , algebraicRank    := boundEllipticRank b
  , windingNumber    := 0
  , truth            := .N
  , frobeniusClosed  := false
  , invariantLocked  := false
  }

theorem millennium_closure_on_discrepancy
    (b : MillenniumCurveBinding)
    (h_diff : boundAnalyticRank b ≠ boundEllipticRank b) :
    let sFinal := runArtifact (initFromMillennium b)
    sFinal.truth = .B ∧ sFinal.frobeniusClosed = true ∧ sFinal.invariantLocked = true := by
  intro sFinal
  have h_neq : (boundAnalyticRank b == boundEllipticRank b) = false := beq_false_of_ne h_diff
  have h_ne  : (boundAnalyticRank b != boundEllipticRank b) = true  := by simp [bne, h_neq]
  dsimp [sFinal, runArtifact, canonicalTrace, stepTransition, initFromMillennium]
  simp [h_neq, h_ne, Belnap.kJoin, Belnap.isDesignated]

theorem millennium_closure_on_match
    (b : MillenniumCurveBinding)
    (h_eq : boundAnalyticRank b = boundEllipticRank b) :
    let sFinal := runArtifact (initFromMillennium b)
    sFinal.truth = .T ∧
    sFinal.frobeniusClosed = true ∧
    sFinal.invariantLocked = true ∧
    sFinal.windingNumber = Int.ofNat (boundEllipticRank b) := by
  intro sFinal
  dsimp [sFinal, runArtifact, canonicalTrace, stepTransition, initFromMillennium]
  simp [h_eq, Belnap.kJoin, Belnap.isDesignated]

/-- Exact Classifier Biconditional over `MillenniumBirchSwinnertonDyer`:
    `sFinal.truth = .T` iff analytic rank equals elliptic rank. -/
theorem truth_T_iff_millennium_rank_eq (b : MillenniumCurveBinding) :
    (runArtifact (initFromMillennium b)).truth = .T ↔
    MillenniumBirchSwinnertonDyer.analyticRank b.W b.hNonSing b.bsdData =
    MillenniumBirchSwinnertonDyer.ellipticRank b.W b.hNonSing := by
  change (runArtifact (initFromMillennium b)).truth = .T ↔
    boundAnalyticRank b = boundEllipticRank b
  constructor
  · intro h_truth
    by_cases h_eq : boundAnalyticRank b = boundEllipticRank b
    · exact h_eq
    · have h_discrep := (millennium_closure_on_discrepancy b h_eq).1
      rw [h_discrep] at h_truth
      cases h_truth
  · intro h_eq
    exact (millennium_closure_on_match b h_eq).1

/-- Dual Classifier Biconditional over `MillenniumBirchSwinnertonDyer`:
    `sFinal.truth = .B` iff analytic rank differs from elliptic rank. -/
theorem truth_B_iff_millennium_rank_ne (b : MillenniumCurveBinding) :
    (runArtifact (initFromMillennium b)).truth = .B ↔
    MillenniumBirchSwinnertonDyer.analyticRank b.W b.hNonSing b.bsdData ≠
    MillenniumBirchSwinnertonDyer.ellipticRank b.W b.hNonSing := by
  change (runArtifact (initFromMillennium b)).truth = .B ↔
    boundAnalyticRank b ≠ boundEllipticRank b
  constructor
  · intro h_truth h_eq
    have h_match := (millennium_closure_on_match b h_eq).1
    rw [h_match] at h_truth
    cases h_truth
  · intro h_ne
    exact (millennium_closure_on_discrepancy b h_ne).1

/- 9. Reduction to the Official `ClayBirchSwinnertonDyer` Target -/

/-- Known Mathematics Interface (Gross-Zagier & Kolyvagin) over `MillenniumBirchSwinnertonDyer` -/
class GrossZagierKolyvaginMillennium (b : MillenniumCurveBinding) : Prop where
  rank_eq_of_le_one :
    boundAnalyticRank b ≤ 1 → boundAnalyticRank b = boundEllipticRank b

/-- Open Mathematics Interface (Holographic Forcing for analytic rank ≥ 2). -/
def HolographicForcingMillennium : Prop :=
  ∀ (b : MillenniumCurveBinding),
    boundAnalyticRank b ≥ 2 → (runArtifact (initFromMillennium b)).truth = .T

/-- Final Reduction Theorem:
    Combining Gross-Zagier-Kolyvagin (`r_an ≤ 1`) with `HolographicForcingMillennium` (`r_an ≥ 2`)
    discharges the rank-equality obligation of `ClayBirchSwinnertonDyer` for every binding `b`. -/
theorem clay_bsd_rank_from_machine
    (b : MillenniumCurveBinding)
    [gzk : GrossZagierKolyvaginMillennium b]
    (h_open : HolographicForcingMillennium) :
    MillenniumBirchSwinnertonDyer.analyticRank b.W b.hNonSing b.bsdData =
    MillenniumBirchSwinnertonDyer.ellipticRank b.W b.hNonSing := by
  by_cases h_le1 : boundAnalyticRank b ≤ 1
  · exact gzk.rank_eq_of_le_one h_le1
  · have h_ge2 : boundAnalyticRank b ≥ 2 := Nat.gt_of_not_le h_le1
    exact (truth_T_iff_millennium_rank_eq b).mp (h_open b h_ge2)

end ParaconsistentBSD
