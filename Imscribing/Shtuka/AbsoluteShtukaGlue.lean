module
import Imscribing.AbsoluteShtukaSpecZ
import Imscribing.AbsoluteShtukaTower
import Imscribing.TrilatticeYM.PrimalSheafGlue

/-!
# Glue: `AbsoluteShtukaSpecZ` (control system) x `AbsoluteShtukaTower` (arithmetic engine)

This file wires the two shtuka formalizations together with three proved bridges:

1. **Logic bridge.** `ParaconsistentShtuka.TruthVal` (SpecZ side) is identified with
   `AbsoluteShtukaTower.BelnapVal` (Tower side). The identification preserves negation
   (`pNot` = `parityRev`), truth-order meet (`pAnd` = `belnapMeetT`), information join
   (`infoJoin` = `belnapJoinI`), and designatedness (`isDesignated` iff `hasT`). The
   Tower `Sixteen3` informational walk is transported to `TruthVal x TruthVal` pairs and
   converges to `(Both, Both)` in at most two steps.

2. **Tower-indexed master system.** A new `ParaconsistentShtuka.AbsoluteShtukaSystem`
   instance on dyadic locales whose holographic universe is
   `WalkPolarity x Ordinal` over the `d = 2048` Stark field: a polarity `w` at ordinal
   level `alpha` is Frobenius-fixed iff the Galois automorphism
   `galoisIso w` (Tower's `clinkToStarkMulEquiv`) fixes the Kodaira-Spencer generator
   `ksGen` with `ksGen^2 = 4190205`. The negF axis fixes `ksGen`, the negT axis negates
   it, and the identity polarity supplies the infinite stitch at every ordinal. The
   thermodynamic cycle lives on `WalkPolarity`-indexed spectral distributions, with the
   second leg obtained by permuting along the negT axis. SpecZ's master coherence
   theorem then applies to this glued system verbatim.

3. **Arithmetic record, both sides stated.** The glued theorems carry the Tower bundle
   facts at `2048` (lossless trilattice shtuka with leg asymmetry, conductor legs
   `[5, 409, 3, 683]`, `ksGen^2 = 4190205`, regulator balance, adelic reciprocity:
   the conductor `4190205` acts trivially on polarities, `15` flips both axes, `5`
   flips the truth axis, `3` flips the falsity axis) together with the SpecZ arithmetic
   record, including its recorded obstruction: the 30-step trace still does not close
   (`closure_verified = false`) while the twisted bundle ranks over `Spec Z` are
   unbounded.

4. **Primal sheaf bridge.** `Imscribing.TrilatticeYM.PrimalSheafGlue` is the finite
   sheaf on the cover `{L, R, O, X}` whose only compatible truth/falsity overlap is
   the paradox value `Belnap4.B`, with a unique global section. Its carrier
   (`Belnap4 -> Bool` states, priority `canonicalMu`) is identified with the Tower
   pair carrier `BelnapVal x BelnapVal` by `phiStates`, preserving the information
   order, the top and void states, and the `mu o delta` values. The paradox global
   section maps to `BelnapVal.both` on the Tower side and to `TruthVal.Both` on the
   SpecZ side.
-/

namespace Imscribing.Millennium.AbsoluteShtukaGlue

open Imscribing.Millennium.AbsoluteShtukaTower
open CategoryTheory MonoidalCategory

/-! ## 1. Logic bridge: SpecZ `TruthVal` = Tower `BelnapVal` -/

open ParaconsistentShtuka in
def truthToBelnap : TruthVal → BelnapVal
  | TruthVal.Void => BelnapVal.neither
  | TruthVal.TrueVal => BelnapVal.t
  | TruthVal.FalseVal => BelnapVal.f
  | TruthVal.Both => BelnapVal.both

open ParaconsistentShtuka in
def belnapToTruth : BelnapVal → TruthVal
  | BelnapVal.neither => TruthVal.Void
  | BelnapVal.t => TruthVal.TrueVal
  | BelnapVal.f => TruthVal.FalseVal
  | BelnapVal.both => TruthVal.Both

open ParaconsistentShtuka in
def truthBelnapEquiv : TruthVal ≃ BelnapVal where
  toFun := truthToBelnap
  invFun := belnapToTruth
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

/-- Truth-order meet on `BelnapVal`: `hasT` by AND, `hasF` by OR. -/
def belnapMeetT (a b : BelnapVal) : BelnapVal :=
  BelnapVal.ofPair (a.hasT && b.hasT) (a.hasF || b.hasF)

/-- Information-order join on `BelnapVal`: componentwise OR on `(hasT, hasF)`. -/
def belnapJoinI (a b : BelnapVal) : BelnapVal :=
  BelnapVal.ofPair (a.hasT || b.hasT) (a.hasF || b.hasF)

theorem truthBelnapEquiv_pNot (v : ParaconsistentShtuka.TruthVal) :
    truthBelnapEquiv (ParaconsistentShtuka.pNot v) =
      BelnapVal.parityRev (truthBelnapEquiv v) := by
  cases v <;> rfl

theorem truthBelnapEquiv_pAnd (a b : ParaconsistentShtuka.TruthVal) :
    truthBelnapEquiv (ParaconsistentShtuka.pAnd a b) =
      belnapMeetT (truthBelnapEquiv a) (truthBelnapEquiv b) := by
  cases a <;> cases b <;> rfl

theorem truthBelnapEquiv_infoJoin (a b : ParaconsistentShtuka.TruthVal) :
    truthBelnapEquiv (ParaconsistentShtuka.infoJoin a b) =
      belnapJoinI (truthBelnapEquiv a) (truthBelnapEquiv b) := by
  cases a <;> cases b <;> rfl

theorem truthBelnapEquiv_designated (v : ParaconsistentShtuka.TruthVal) :
    ParaconsistentShtuka.isDesignated v ↔
      (truthBelnapEquiv v).hasT = true := by
  cases v <;>
    simp [ParaconsistentShtuka.isDesignated, truthBelnapEquiv, truthToBelnap,
      BelnapVal.hasT]

/-- Transported non-explosion: `both` is designated under both polarities, on the
    Tower side, without collapsing the logic. -/
theorem belnap_glut_after_bridge :
    ∃ p : BelnapVal, (belnapMeetT p (BelnapVal.parityRev p)).hasT = true ∧
      (BelnapVal.parityRev p).hasT = true :=
  ⟨BelnapVal.both, rfl, rfl⟩

/-- The Tower informational walk transported to SpecZ truth pairs. -/
def walkTruthPair (p : ParaconsistentShtuka.TruthVal × ParaconsistentShtuka.TruthVal) :
    ParaconsistentShtuka.TruthVal × ParaconsistentShtuka.TruthVal :=
  (truthBelnapEquiv.symm
      (Sixteen3.walk (truthBelnapEquiv p.1, truthBelnapEquiv p.2)).1,
   truthBelnapEquiv.symm
      (Sixteen3.walk (truthBelnapEquiv p.1, truthBelnapEquiv p.2)).2)

theorem walkTruthPair_converges (p : ParaconsistentShtuka.TruthVal × ParaconsistentShtuka.TruthVal) :
    walkTruthPair (walkTruthPair p) = (ParaconsistentShtuka.TruthVal.Both, ParaconsistentShtuka.TruthVal.Both) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-! ## 2. Polarity-Galois axes at `d = 2048`

The Tower isomorphism `WalkPolarity = Gal(E_2048/Q)` (`shtukaPlectic2048.galoisIso`)
specialized axis by axis. The SpecZ parity generator sigma corresponds to the negT
(tower `sigmaT`) axis; the negF axis is the second Tower involution. -/

open ParaconsistentShtuka

noncomputable def galois2048 :
    WalkPolarity ≃* (AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
      AdjoinRoot (generalStarkPoly 2048)) :=
  SpecZShtukaBridge.shtukaPlectic2048.galoisIso

theorem galois2048_negT (x : AdjoinRoot (generalStarkPoly 2048)) :
    galois2048 ⟨true, false⟩ x = starkTower2048.sigmaT x := by
  simp [galois2048, SpecZShtukaBridge.shtukaPlectic2048, SpecZShtukaBridge.buildSpecZShtuka,
    clinkToStarkMulEquiv, clinkToStarkGalois]

theorem galois2048_negF (x : AdjoinRoot (generalStarkPoly 2048)) :
    galois2048 ⟨false, true⟩ x = starkTower2048.sigmaF x := by
  simp [galois2048, SpecZShtukaBridge.shtukaPlectic2048, SpecZShtukaBridge.buildSpecZShtuka,
    clinkToStarkMulEquiv, clinkToStarkGalois]

theorem galois2048_id (x : AdjoinRoot (generalStarkPoly 2048)) :
    galois2048 ⟨false, false⟩ x = x := by
  simp [galois2048, SpecZShtukaBridge.shtukaPlectic2048, SpecZShtukaBridge.buildSpecZShtuka,
    clinkToStarkMulEquiv, clinkToStarkGalois]

theorem galois2048_negTF (x : AdjoinRoot (generalStarkPoly 2048)) :
    galois2048 ⟨true, true⟩ x = starkTower2048.sigmaF (starkTower2048.sigmaT x) := by
  simp [galois2048, SpecZShtukaBridge.shtukaPlectic2048, SpecZShtukaBridge.buildSpecZShtuka,
    clinkToStarkMulEquiv, clinkToStarkGalois]

/-- Kodaira-Spencer transformation laws at `2048`, with the Tower field `tower`
    identified with the concrete `starkTower2048`. -/
theorem ks2048_galois :
    starkTower2048.sigmaT SpecZShtukaBridge.shtukaPlectic2048.ksGen =
        -SpecZShtukaBridge.shtukaPlectic2048.ksGen ∧
    starkTower2048.sigmaF SpecZShtukaBridge.shtukaPlectic2048.ksGen =
      SpecZShtukaBridge.shtukaPlectic2048.ksGen ∧
    starkTower2048.sigmaF (starkTower2048.sigmaT
      SpecZShtukaBridge.shtukaPlectic2048.ksGen) =
      -SpecZShtukaBridge.shtukaPlectic2048.ksGen := by
  have hg := SpecZShtukaBridge.shtukaPlectic2048.ks_galois
  have htow : SpecZShtukaBridge.shtukaPlectic2048.tower = starkTower2048 := rfl
  rw [htow] at hg
  exact ⟨hg.1, hg.2.1, by rw [hg.1, map_neg, hg.2.1]⟩

theorem ks2048_ne_zero : SpecZShtukaBridge.shtukaPlectic2048.ksGen ≠ 0 := by
  intro h
  have hsq := SpecZShtukaBridge.shtukaPlectic2048.ks_sq
  rw [h] at hsq
  norm_num at hsq
  have hne : (sicDiscriminant 2048 : AdjoinRoot (generalStarkPoly 2048)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by decide)
  exact hne hsq.symm

/-- Every polarity sends `ksGen` to `ksGen` or to `-ksGen`. -/
theorem galois2048_ks_sign (w : WalkPolarity) :
    (galois2048 w) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
      SpecZShtukaBridge.shtukaPlectic2048.ksGen ∨
    (galois2048 w) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
      -SpecZShtukaBridge.shtukaPlectic2048.ksGen := by
  rcases w with ⟨t, f⟩
  cases t <;> cases f
  · left; exact galois2048_id _
  · left; rw [galois2048_negF]; exact ks2048_galois.2.1
  · right; rw [galois2048_negT]; exact ks2048_galois.1
  · right; rw [galois2048_negTF]; exact ks2048_galois.2.2

theorem galois2048_negT_ks_ne :
    (galois2048 ⟨true, false⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen ≠
      SpecZShtukaBridge.shtukaPlectic2048.ksGen := by
  rw [galois2048_negT, ks2048_galois.1]
  intro h
  exact ks2048_ne_zero (by linear_combination -h / 2)

/-! ## 3. Tower-indexed holographic universe and thermo cycle

Elements are `(polarity, ordinal)` pairs over the `2048` Stark field. A pair is in
the universe and Frobenius-fixed iff its Galois automorphism fixes `ksGen`; it is a
self-model iff it sends `ksGen` to `+-ksGen` (always true, by `galois2048_ks_sign`).
The identity polarity at the successor ordinal supplies the stitch. -/

noncomputable def towerHolographicUniverse2048 :
    HolographicFixedPointUniverse (WalkPolarity × Ordinal.{0}) where
  inV φ := (galois2048 φ.1) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
    SpecZShtukaBridge.shtukaPlectic2048.ksGen
  isFrobFixed φ := (galois2048 φ.1) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
    SpecZShtukaBridge.shtukaPlectic2048.ksGen
  selfModel φ := (galois2048 φ.1) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
      SpecZShtukaBridge.shtukaPlectic2048.ksGen ∨
    (galois2048 φ.1) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
      -SpecZShtukaBridge.shtukaPlectic2048.ksGen
  rank φ := φ.2
  v_holographic _ h := ⟨h, Or.inl h⟩
  infinite_stitch_ord α :=
    ⟨(1, Order.succ α), Order.lt_succ α, galois2048_id _, galois2048_id _⟩

theorem towerHolographic2048_negF_fixed :
    towerHolographicUniverse2048.isFrobFixed (⟨false, true⟩, 0) := by
  show (galois2048 ⟨false, true⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
    SpecZShtukaBridge.shtukaPlectic2048.ksGen
  rw [galois2048_negF]
  exact ks2048_galois.2.1

theorem towerHolographic2048_negT_not_fixed :
    ¬ towerHolographicUniverse2048.isFrobFixed (⟨true, false⟩, 0) := by
  show ¬ (galois2048 ⟨true, false⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
    SpecZShtukaBridge.shtukaPlectic2048.ksGen
  exact galois2048_negT_ks_ne

theorem towerHolographic2048_selfModel_all (φ : WalkPolarity × Ordinal.{0}) :
    towerHolographicUniverse2048.selfModel φ :=
  galois2048_ks_sign φ.1

instance : Fintype WalkPolarity :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun w => (w.negT, w.negF)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Permute a `WalkPolarity`-indexed distribution along right multiplication by `a`. -/
noncomputable def permutedDist (a : WalkPolarity)
    (d : SpectralDistribution WalkPolarity) :
    SpectralDistribution WalkPolarity where
  p i := d.p (i * a)
  nonneg i := d.nonneg (i * a)
  sum_one := (Equiv.sum_comp (Equiv.mulRight a) d.p).trans d.sum_one

theorem negT_axis_perm_involution (d : SpectralDistribution WalkPolarity)
    (i : WalkPolarity) :
    (permutedDist ⟨true, false⟩ (permutedDist ⟨true, false⟩ d)).p i = d.p i := by
  show d.p ((i * ⟨true, false⟩) * ⟨true, false⟩) = d.p i
  congr 1
  rcases i with ⟨t, f⟩
  cases t <;> cases f <;> rfl

/-- Thermo cycle on polarity distributions: one leg is the negT-axis permutation of
    the other; fusion is the first projection, so `mu o delta = id` and entropy is
    conserved across the cycle. -/
noncomputable def walkPolarityThermoCycle :
    FrobeniusThermoCycle WalkPolarity where
  delta d := (d, permutedDist ⟨true, false⟩ d)
  mu pair := pair.1
  frobenius_id _ := rfl

/-! ## 4. The glued master system and package -/

/-- The SpecZ master system with its holographic universe and thermo index replaced
    by the Tower `2048` polarity structures of Sections 2-3. -/
noncomputable def gluedSystem2048 :
    AbsoluteShtukaSystem.{0, 0, 1, 0, 0, 0} DyadicLocale PolyOp
      (WalkPolarity × Ordinal.{0}) WalkPolarity where
  frobenius_engine := canonicalPMZ2Frobenius
  winding_rom := inscribeWindingROM 1 one_ne_zero
  quantum_bridge := canonicalWeylBridge
  gate_system := exponentialGateSystem
  scale_structure := dyadicRealGranularity
  holographic_univ := towerHolographicUniverse2048
  thermo_cycle := walkPolarityThermoCycle
  flux_lock := by
    simp [inscribeWindingROM, loopOfInt, holonomyIntegral, wind,
      fluxQuantum, canonicalWeylBridge]

/-- The glued package: the SpecZ master system (above) together with the Tower flow
    bundle at `d = 2048`. -/
structure GluedShtuka2048 where
  system : AbsoluteShtukaSystem DyadicLocale PolyOp
    (WalkPolarity × Ordinal.{0}) WalkPolarity := gluedSystem2048
  towerFlow : SpecZFlowShtuka.SpecZFlowShtukaBundle 2048
    (AdjoinRoot (generalStarkPoly 2048)) :=
    SpecZFlowShtuka.specZFlowShtuka2048

noncomputable def glued2048 : GluedShtuka2048 := {}

theorem glued_coherence_2048 (n : ℕ) (d_pre : SpectralDistribution WalkPolarity) :
    (∃ p q : TruthVal, isDesignated (pAnd p (pNot p)) ∧ ¬ isDesignated q) ∧
    (let π := gluedSystem2048.frobenius_engine.toMonad.μ.app fullShtukaChart ≫
        gluedSystem2048.frobenius_engine.toComonad.δ.app fullShtukaChart
     π ≫ π = π) ∧
    (σ • (gluedSystem2048.frobenius_engine.negative_sector.obj fullShtukaChart) =
      gluedSystem2048.frobenius_engine.affirmative_sector.obj fullShtukaChart) ∧
    (holonomyIntegral gluedSystem2048.winding_rom.γ ≠ 0) ∧
    (gluedSystem2048.quantum_bridge.x * gluedSystem2048.quantum_bridge.p ≠
      gluedSystem2048.quantum_bridge.p * gluedSystem2048.quantum_bridge.x) ∧
    (∃ φ : WalkPolarity × Ordinal.{0}, (n : Ordinal.{0}) <
      gluedSystem2048.holographic_univ.rank φ ∧
      gluedSystem2048.holographic_univ.isFrobFixed φ ∧
      gluedSystem2048.holographic_univ.inV φ) ∧
    (gluedSystem2048.gate_system.gate_open fullShtukaChart) ∧
    (deltaS d_pre (gluedSystem2048.thermo_cycle.mu
      (gluedSystem2048.thermo_cycle.delta d_pre)) = 0) :=
  absolute_shtuka_master_coherence gluedSystem2048 fullShtukaChart rfl n d_pre

/-- Lossless return on both sides: SpecZ special closure `delta >> mu = id` for the
    canonical engine, and Tower `comul >> mul = id` with strict leg asymmetry
    `mul >> comul != id` for the `2048` trilattice shtuka. -/
theorem glued_lossless_both_sides :
    (canonicalPMZ2Frobenius.{0}.toComonad.δ.app fullShtukaChart ≫
      canonicalPMZ2Frobenius.{0}.toMonad.μ.app fullShtukaChart =
        𝟙 (canonicalPMZ2Frobenius.{0}.T.obj fullShtukaChart)) ∧
    (SpecZShtukaBridge.shtukaPlectic2048.shtuka.comul ≫
      SpecZShtukaBridge.shtukaPlectic2048.shtuka.mul =
        𝟙 SpecZShtukaBridge.shtukaPlectic2048.shtuka.carrier) ∧
    (SpecZShtukaBridge.shtukaPlectic2048.shtuka.mul ≫
      SpecZShtukaBridge.shtukaPlectic2048.shtuka.comul ≠
        𝟙 (SpecZShtukaBridge.shtukaPlectic2048.shtuka.carrier ⊗
          SpecZShtukaBridge.shtukaPlectic2048.shtuka.carrier)) :=
  ⟨canonicalPMZ2Frobenius.{0}.special_closure fullShtukaChart,
   SpecZShtukaBridge.shtukaPlectic2048.shtuka.lossless,
   SpecZShtukaBridge.shtukaPlectic2048.shtuka.leg_asymmetry⟩

/-! ## 5. Tower arithmetic at `2048`, carried into the glue -/

theorem glued_tower_2048 :
    (SpecZFlowShtuka.specZFlowShtuka2048.plectic.shtuka.comul ≫
      SpecZFlowShtuka.specZFlowShtuka2048.plectic.shtuka.mul =
        𝟙 SpecZFlowShtuka.specZFlowShtuka2048.plectic.shtuka.carrier ∧
     SpecZFlowShtuka.specZFlowShtuka2048.plectic.negLegs.prod *
       SpecZFlowShtuka.specZFlowShtuka2048.plectic.posLegs.prod = 4190205 ∧
     (SpecZFlowShtuka.specZFlowShtuka2048.plectic.ksGen) ^ 2 = 4190205 ∧
     Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0 ∧
     epsilonReal 4 < epsilonReal 2048) ∧
    (galois2048 ⟨true, false⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
        -SpecZShtukaBridge.shtukaPlectic2048.ksGen ∧
    (galois2048 ⟨false, true⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
        SpecZShtukaBridge.shtukaPlectic2048.ksGen ∧
    shtukaOddLegs 2048 = [5, 409, 3, 683] ∧
    SpecZShtukaBridge.shtukaPlectic2048.negLegs.prod *
        SpecZShtukaBridge.shtukaPlectic2048.posLegs.prod = 4190205 := by
  have hprod := SpecZShtukaBridge.shtukaPlectic2048.legsProd
  rw [show sicDiscriminant 2048 = 4190205 from by decide] at hprod
  refine ⟨SpecZFlowShtuka.specZ_shtuka_tower_verified_2048, ?_, ?_,
    shtukaOddLegs_2048_eq, hprod⟩
  · rw [galois2048_negT]; exact ks2048_galois.1
  · rw [galois2048_negF]; exact ks2048_galois.2.1

/-- Adelic reciprocity at `2048`, restated through the glue: the full conductor
    `4190205 = 5 * 409 * 3 * 683` acts trivially on polarities, the mixed pair `15`
    flips both axes, leg `5` flips the truth (negT) axis, leg `3` flips the falsity
    (negF) axis. -/
theorem glued_adelic_reciprocity_2048 (w : WalkPolarity) (r : SpecZFlowShtuka.PosReal) :
    (Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (w, ⟨(4190205 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (w, r)) ∧
    (Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (w, ⟨(15 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (⟨true, true⟩ * w, r)) ∧
    (Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (w, ⟨(5 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (⟨true, false⟩ * w, r)) ∧
    (Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (w, ⟨(3 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (AdelicSpecZFlow.adelicFlowSetoid AdelicSpecZFlow.ps2048
        AdelicSpecZFlow.ps2048_pos (AdelicSpecZFlow.starkLegFrob 2048)
        (AdelicSpecZFlow.starkLegFrob_comm 2048))
      (⟨false, true⟩ * w, r)) :=
  AdelicSpecZFlow.adelic_2048_reciprocity_law w r

/-! ## 6. SpecZ arithmetic record (with its recorded trace obstruction) -/

theorem glued_specZ_arithmetic_record :
    AbsoluteShtukaSpecZ.canonicalTwistedShtuka.closure_verified = false ∧
    ∀ N : ℕ, ∃ k : ℕ,
      ((AbsoluteShtukaSpecZ.twistedEscalationSystem
        ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide⟩).bundle k).rank > N :=
  ⟨AbsoluteShtukaSpecZ.canonical_system_closure_false,
   AbsoluteShtukaSpecZ.twisted_unbounded_rank _⟩

/-! ## 7. Primal sheaf bridge: `TrilatticeYM.PrimalSheafGlue` carrier = Tower `Sixteen3`

The YM carrier is `Sixteen3 := Belnap4 -> Bool` with priority `canonicalMu`
(`B > T > F > N`). The Tower carrier is `BelnapVal x BelnapVal`. The map
`phiStates` sends a YM state to the pair `(ofPair (x T) (x F), ofPair (x N) (x B))`.
It is bijective, preserves the information order (the two conjunction orders differ
only by rearrangement of the four atom implications), and sends `sTopI`/`sVoid` to
`total`/`void`. The UV-domain `Phi` does not intertwine `mu`, so the bridge states
value agreement on `delta` instead: the YM core law `canonicalMu (canonicalDelta b) = b`
and the Tower core law `sixteen3Mu (sixteen3Delta v) = v` agree through `belnap4Equiv`. -/

/-- The four YM truth values as Tower `BelnapVal`s: `N, T, F, B` map to
    `neither, t, f, both`. -/
def belnap4Equiv : Imscribing.TrilatticeYM.Belnap4 ≃ BelnapVal where
  toFun
    | Imscribing.TrilatticeYM.Belnap4.N => BelnapVal.neither
    | Imscribing.TrilatticeYM.Belnap4.T => BelnapVal.t
    | Imscribing.TrilatticeYM.Belnap4.F => BelnapVal.f
    | Imscribing.TrilatticeYM.Belnap4.B => BelnapVal.both
  invFun
    | BelnapVal.neither => Imscribing.TrilatticeYM.Belnap4.N
    | BelnapVal.t => Imscribing.TrilatticeYM.Belnap4.T
    | BelnapVal.f => Imscribing.TrilatticeYM.Belnap4.F
    | BelnapVal.both => Imscribing.TrilatticeYM.Belnap4.B
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

/-- YM states as Tower state pairs, atom by atom: `(T, F)` in the first leg,
    `(N, B)` in the second. -/
def phiStates (x : Imscribing.TrilatticeYM.Sixteen3) : Sixteen3 :=
  (BelnapVal.ofPair (x Imscribing.TrilatticeYM.Belnap4.T)
      (x Imscribing.TrilatticeYM.Belnap4.F),
   BelnapVal.ofPair (x Imscribing.TrilatticeYM.Belnap4.N)
      (x Imscribing.TrilatticeYM.Belnap4.B))

def phiStatesInv (p : Sixteen3) : Imscribing.TrilatticeYM.Sixteen3 := fun b =>
  match b with
  | Imscribing.TrilatticeYM.Belnap4.T => p.1.hasT
  | Imscribing.TrilatticeYM.Belnap4.F => p.1.hasF
  | Imscribing.TrilatticeYM.Belnap4.N => p.2.hasT
  | Imscribing.TrilatticeYM.Belnap4.B => p.2.hasF

theorem hasT_ofPair (a b : Bool) : (BelnapVal.ofPair a b).hasT = a := by
  cases a <;> cases b <;> rfl

theorem hasF_ofPair (a b : Bool) : (BelnapVal.ofPair a b).hasF = b := by
  cases a <;> cases b <;> rfl

theorem phiStates_left_inv (x : Imscribing.TrilatticeYM.Sixteen3) :
    phiStatesInv (phiStates x) = x := by
  funext b
  cases b <;> simp [phiStates, phiStatesInv, hasT_ofPair, hasF_ofPair]

theorem phiStates_right_inv (p : Sixteen3) :
    phiStates (phiStatesInv p) = p := by
  rcases p with ⟨v1, v2⟩
  cases v1 <;> cases v2 <;> rfl

theorem phiStates_bijective : Function.Bijective phiStates :=
  Function.bijective_iff_has_inverse.mpr
    ⟨phiStatesInv, phiStates_left_inv, phiStates_right_inv⟩

/-- Rearrangement of the four atom implications between the Tower grouping
    `((T && F) && (N && B))` and the YM left-associated chain `(N, F, T, B)`.
    Both sides are fully parenthesised: `=` binds tighter than `&&`, so an
    unparenthesised right hand chain would parse the equality into the first
    conjunct. -/
theorem bool_leI_rearrange (a1 b1 a2 b2 a3 b3 a4 b4 : Bool) :
    (((!a1 || b1) && (!a2 || b2)) && ((!a3 || b3) && (!a4 || b4))) =
      ((((!a3 || b3) && (!a2 || b2)) && (!a1 || b1)) && (!a4 || b4)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
    cases a4 <;> cases b4 <;> rfl

theorem phiStates_leI (x y : Imscribing.TrilatticeYM.Sixteen3) :
    Sixteen3.leI (phiStates x) (phiStates y) =
      Imscribing.TrilatticeYM.le_i x y := by
  simp only [phiStates, Sixteen3.leI, BelnapVal.leI, hasT_ofPair, hasF_ofPair,
    Imscribing.TrilatticeYM.le_i, Imscribing.TrilatticeYM.impBool]
  exact bool_leI_rearrange _ _ _ _ _ _ _ _

theorem mu_delta_values_agree (b : Imscribing.TrilatticeYM.Belnap4) :
    belnap4Equiv (Imscribing.TrilatticeYM.canonicalMu
        (Imscribing.TrilatticeYM.canonicalDelta b)) =
      sixteen3Mu (sixteen3Delta (belnap4Equiv b)) := by
  cases b <;> rfl

theorem phiStates_topI :
    phiStates Imscribing.TrilatticeYM.sTopI = Sixteen3.total := rfl

theorem phiStates_void :
    phiStates Imscribing.TrilatticeYM.sVoid = Sixteen3.void := rfl

/-- The paradox overlap `B` of the primal sheaf, on the Tower side. -/
theorem paradox_overlap_is_both :
    belnap4Equiv (Imscribing.TrilatticeYM.PrimalSheafGlue.resOL
      (true : Imscribing.TrilatticeYM.PrimalSheafGlue.SL)) =
      BelnapVal.both := by
  decide

/-- The unique paradox global section folds to `both` through `phiStates` and the
    Tower `sixteen3Mu`. -/
theorem paradox_global_mu_is_both :
    sixteen3Mu (phiStates
      (Imscribing.TrilatticeYM.PrimalSheafGlue.lift
        Imscribing.TrilatticeYM.PrimalSheafGlue.paradoxSection)) =
      BelnapVal.both := by
  decide

theorem paradox_glue_unique_image
    (s : Imscribing.TrilatticeYM.PrimalSheafGlue.SX)
    (h : Imscribing.TrilatticeYM.PrimalSheafGlue.IsGlue true true s) :
    phiStates (Imscribing.TrilatticeYM.PrimalSheafGlue.lift s) =
      phiStates (Imscribing.TrilatticeYM.PrimalSheafGlue.lift
        Imscribing.TrilatticeYM.PrimalSheafGlue.paradoxSection) := by
  rw [Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_global_section_unique s h]

/-- The paradox overlap transported all the way to the SpecZ side is `Both`. -/
theorem transported_to_specZ_both :
    truthBelnapEquiv.symm
      (belnap4Equiv (Imscribing.TrilatticeYM.PrimalSheafGlue.resOL true)) =
      ParaconsistentShtuka.TruthVal.Both := by
  decide

/-- Combined primal sheaf bridge: carrier equivalence, information order, core law
    values, top/void anchors, and the paradox global section on both sides. -/
theorem glued_primal_sheaf_bridge :
    Function.Bijective phiStates ∧
    (∀ x y : Imscribing.TrilatticeYM.Sixteen3,
      Sixteen3.leI (phiStates x) (phiStates y) =
        Imscribing.TrilatticeYM.le_i x y) ∧
    (∀ b : Imscribing.TrilatticeYM.Belnap4,
      belnap4Equiv (Imscribing.TrilatticeYM.canonicalMu
          (Imscribing.TrilatticeYM.canonicalDelta b)) =
        sixteen3Mu (sixteen3Delta (belnap4Equiv b))) ∧
    phiStates Imscribing.TrilatticeYM.sTopI = Sixteen3.total ∧
    phiStates Imscribing.TrilatticeYM.sVoid = Sixteen3.void ∧
    belnap4Equiv (Imscribing.TrilatticeYM.PrimalSheafGlue.resOL true) =
      BelnapVal.both ∧
    sixteen3Mu (phiStates
      (Imscribing.TrilatticeYM.PrimalSheafGlue.lift
        Imscribing.TrilatticeYM.PrimalSheafGlue.paradoxSection)) =
      BelnapVal.both ∧
    (∀ s : Imscribing.TrilatticeYM.PrimalSheafGlue.SX,
      Imscribing.TrilatticeYM.PrimalSheafGlue.IsGlue true true s →
      phiStates (Imscribing.TrilatticeYM.PrimalSheafGlue.lift s) =
        phiStates (Imscribing.TrilatticeYM.PrimalSheafGlue.lift
          Imscribing.TrilatticeYM.PrimalSheafGlue.paradoxSection)) ∧
    truthBelnapEquiv.symm
      (belnap4Equiv (Imscribing.TrilatticeYM.PrimalSheafGlue.resOL true)) =
      ParaconsistentShtuka.TruthVal.Both :=
  ⟨phiStates_bijective, phiStates_leI, mu_delta_values_agree, phiStates_topI,
   phiStates_void, paradox_overlap_is_both, paradox_global_mu_is_both,
   paradox_glue_unique_image, transported_to_specZ_both⟩

/-! ## 8. Summary theorem -/

theorem glued_absolute_shtuka_2048 (n : ℕ) (d_pre : SpectralDistribution WalkPolarity) :
    ((∃ p q : TruthVal, isDesignated (pAnd p (pNot p)) ∧ ¬ isDesignated q) ∧
    (let π := gluedSystem2048.frobenius_engine.toMonad.μ.app fullShtukaChart ≫
        gluedSystem2048.frobenius_engine.toComonad.δ.app fullShtukaChart
     π ≫ π = π) ∧
    (σ • (gluedSystem2048.frobenius_engine.negative_sector.obj fullShtukaChart) =
      gluedSystem2048.frobenius_engine.affirmative_sector.obj fullShtukaChart) ∧
    (holonomyIntegral gluedSystem2048.winding_rom.γ ≠ 0) ∧
    (gluedSystem2048.quantum_bridge.x * gluedSystem2048.quantum_bridge.p ≠
      gluedSystem2048.quantum_bridge.p * gluedSystem2048.quantum_bridge.x) ∧
    (∃ φ : WalkPolarity × Ordinal.{0}, (n : Ordinal.{0}) <
      gluedSystem2048.holographic_univ.rank φ ∧
      gluedSystem2048.holographic_univ.isFrobFixed φ ∧
      gluedSystem2048.holographic_univ.inV φ) ∧
    (gluedSystem2048.gate_system.gate_open fullShtukaChart) ∧
    (deltaS d_pre (gluedSystem2048.thermo_cycle.mu
      (gluedSystem2048.thermo_cycle.delta d_pre)) = 0)) ∧
    ((canonicalPMZ2Frobenius.{0}.toComonad.δ.app fullShtukaChart ≫
      canonicalPMZ2Frobenius.{0}.toMonad.μ.app fullShtukaChart =
        𝟙 (canonicalPMZ2Frobenius.{0}.T.obj fullShtukaChart)) ∧
    (SpecZShtukaBridge.shtukaPlectic2048.shtuka.comul ≫
      SpecZShtukaBridge.shtukaPlectic2048.shtuka.mul =
        𝟙 SpecZShtukaBridge.shtukaPlectic2048.shtuka.carrier) ∧
    (SpecZShtukaBridge.shtukaPlectic2048.shtuka.mul ≫
      SpecZShtukaBridge.shtukaPlectic2048.shtuka.comul ≠
        𝟙 (SpecZShtukaBridge.shtukaPlectic2048.shtuka.carrier ⊗
          SpecZShtukaBridge.shtukaPlectic2048.shtuka.carrier))) ∧
    ((SpecZFlowShtuka.specZFlowShtuka2048.plectic.shtuka.comul ≫
      SpecZFlowShtuka.specZFlowShtuka2048.plectic.shtuka.mul =
        𝟙 SpecZFlowShtuka.specZFlowShtuka2048.plectic.shtuka.carrier ∧
     SpecZFlowShtuka.specZFlowShtuka2048.plectic.negLegs.prod *
       SpecZFlowShtuka.specZFlowShtuka2048.plectic.posLegs.prod = 4190205 ∧
     (SpecZFlowShtuka.specZFlowShtuka2048.plectic.ksGen) ^ 2 = 4190205 ∧
     Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0 ∧
     epsilonReal 4 < epsilonReal 2048) ∧
    (galois2048 ⟨true, false⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
        -SpecZShtukaBridge.shtukaPlectic2048.ksGen ∧
    (galois2048 ⟨false, true⟩) SpecZShtukaBridge.shtukaPlectic2048.ksGen =
        SpecZShtukaBridge.shtukaPlectic2048.ksGen ∧
    shtukaOddLegs 2048 = [5, 409, 3, 683] ∧
    SpecZShtukaBridge.shtukaPlectic2048.negLegs.prod *
        SpecZShtukaBridge.shtukaPlectic2048.posLegs.prod = 4190205) ∧
    (AbsoluteShtukaSpecZ.canonicalTwistedShtuka.closure_verified = false ∧
    ∀ N : ℕ, ∃ k : ℕ,
      ((AbsoluteShtukaSpecZ.twistedEscalationSystem
        ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide⟩).bundle k).rank > N) :=
  ⟨glued_coherence_2048 n d_pre, glued_lossless_both_sides,
   glued_tower_2048, glued_specZ_arithmetic_record⟩

#print axioms truthBelnapEquiv_pAnd
#print axioms truthBelnapEquiv_designated
#print axioms walkTruthPair_converges
#print axioms galois2048_ks_sign
#print axioms towerHolographic2048_negT_not_fixed
#print axioms glued_coherence_2048
#print axioms glued_lossless_both_sides
#print axioms glued_tower_2048
#print axioms glued_adelic_reciprocity_2048
#print axioms glued_absolute_shtuka_2048
#print axioms phiStates_bijective
#print axioms phiStates_leI
#print axioms mu_delta_values_agree
#print axioms paradox_global_mu_is_both
#print axioms paradox_glue_unique_image
#print axioms transported_to_specZ_both
#print axioms glued_primal_sheaf_bridge

end Imscribing.Millennium.AbsoluteShtukaGlue
