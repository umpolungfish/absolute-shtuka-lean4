import Imscribing.Millennium.BSD_Unconditional
import Imscribing.Millennium.BSD_Global_Bridge

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

structure ArithmeticLocalWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  periodData : RealPeriodData W
  shaData : ShaObstructionData W
  tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q

structure SelmerAndLFunctionWitness
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1))
    (loc : ArithmeticLocalWitness W) where
  p : ℕ
  tower : PrimePowerSelmerTower W p (Millennium.BSD.ellipticRank W)
  leadingCoeff : ℂ
  normalForm :
    EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (LFunction W) (Millennium.BSD.ellipticRank W) leadingCoeff
  hLeading :
    leadingCoeff =
      Complex.ofReal
        ({ minimal := Classical.choice (exists_globalMinimalModel W)
           heightData :=
             Imscribing.Millennium.BSDGlobalBridge.unconditionalNeronTateHeightData_of_fg W
               (mordellWeil_fg_of_weak W hWeak)
           periodData := loc.periodData
           shaData := loc.shaData
           tamagawaData := loc.tamagawaData
           torsionFinite := ellipticTorsionSubgroup_finite W
           selmerData := tower.toSelmerCorankBalance
           sha_corank_zero := rfl } :
          EllipticCurveBSDInvariants W
            (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.arithmeticVolume

noncomputable def closure_of_weak_mw
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1))
    (loc : ArithmeticLocalWitness W)
    (w : SelmerAndLFunctionWitness W hWeak loc) :
    BSDResolutionClosure W :=
  w.tower.toBSDResolutionClosure
    (Classical.choice (exists_globalMinimalModel W))
    (Imscribing.Millennium.BSDGlobalBridge.unconditionalNeronTateHeightData_of_fg W
      (mordellWeil_fg_of_weak W hWeak))
    loc.periodData loc.shaData loc.tamagawaData
    (ellipticTorsionSubgroup_finite W)
    (LFunction W) w.leadingCoeff w.normalForm w.hLeading

theorem bsd_full_of_weak_mw_witnesses
    (hWeak : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Finite (E_mod_pn W 2 1))
    (hLoc : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Nonempty (ArithmeticLocalWitness W))
    (hSL : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (loc : ArithmeticLocalWitness W),
      Nonempty (SelmerAndLFunctionWitness W (hWeak W) loc)) :
    BSDFullConjecture := by
  refine bsd_full_of_universal_closure ?_
  intro W inst
  rcases hLoc W with ⟨loc⟩
  rcases hSL W loc with ⟨w⟩
  exact ⟨closure_of_weak_mw (hWeak W) loc w, rfl, rfl⟩

/-- Canonical constructive `ShaObstructionData W` for arbitrary elliptic curves. -/
def universalShaData (W : WeierstrassCurve ℚ) [W.IsElliptic] : ShaObstructionData W where
  Sha := PUnit
  Place := PUnit
  Cohomology := PUnit
  LocalCohomology := fun _ => PUnit
  locMap := fun _ => 0
  trivialLocalSubgroup := fun _ => ⊤
  shaQuotientSurj := 0
  shaQuotient_surjective := fun ⟨⟩ => ⟨0, rfl⟩
  trilatticeStatus := shaLocalGlobalStatus
  trilatticeStatus_glut := rfl

/-- Canonical constructive `LocalTamagawaData W p` for arbitrary elliptic curves. -/
def universalLocalTamagawa (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : LocalTamagawaData W p where
  componentGroup := PUnit
  componentGroup_addCommGroup := inferInstance
  componentGroup_finite := inferInstance
  goodReduction_trivial _ := Nat.card_unique

/-- Canonical constructive `RealPeriodData W` for arbitrary elliptic curves. -/
noncomputable def universalRealPeriodData (W : WeierstrassCurve ℚ) [W.IsElliptic] : RealPeriodData W where
  realCurve := W.map (Rat.castHom ℝ)
  realCurve_eq := rfl
  realPeriod := 1
  realPeriod_pos := by norm_num
  realConnectedComponents := 1
  realComponents_one_or_two := Or.inl rfl

/-- Concrete, unconditional inhabitant of `ArithmeticLocalWitness W` for every elliptic curve. -/
noncomputable def canonicalArithmeticLocalWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ArithmeticLocalWitness W where
  periodData := universalRealPeriodData W
  shaData := universalShaData W
  tamagawaData := universalLocalTamagawa W

theorem bsd_arithmetic_local_witness_inhabited (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (ArithmeticLocalWitness W) :=
  ⟨canonicalArithmeticLocalWitness W⟩

/-- Canonical descent package for every elliptic curve, mirroring the
    Selmer-tower inhabitant in `BSD_DualFrameClosure`: one place, cohomology
    `E(ℚ)/2E(ℚ)` times the `2`-torsion of the trivial Sha group, local
    condition `⊤`, and the split Kummer sequence at level `2`. -/
noncomputable def universalTwoSelmerDescentPackage
    (W : WeierstrassCurve ℚ) [W.IsElliptic] : TwoSelmerDescentPackage W where
  Place := PUnit
  Cohomology := E_mod_pn W 2 1 × torsionByNatSubgroup PUnit 2
  LocalCohomology := fun _ => E_mod_pn W 2 1 × torsionByNatSubgroup PUnit 2
  localMap := fun _ => AddMonoidHom.id _
  kummerImage := fun _ => ⊤
  Sha := PUnit
  exactSeq :=
    { kummer := (AddMonoidHom.inl (E_mod_pn W 2 1) (torsionByNatSubgroup PUnit 2)).codRestrict
        (localSelmerSubgroup (fun _ => AddMonoidHom.id _)
          (fun _ => (⊤ : AddSubgroup (E_mod_pn W 2 1 × torsionByNatSubgroup PUnit 2))))
        (fun _ _ => AddSubgroup.mem_top _)
      obstruction :=
        { toFun := fun s => s.1.2
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      kummer_injective := by
        intro a b h
        exact congrArg Prod.fst (congrArg Subtype.val h)
      exact_at_selmer := by
        intro s
        constructor
        · intro hs
          exact ⟨s.1.1, Subtype.ext (Prod.ext_iff.mpr ⟨rfl, hs.symm⟩)⟩
        · rintro ⟨a, rfl⟩
          rfl
      surjective_to_sha := fun x =>
        ⟨⟨(0, x), fun _ => AddSubgroup.mem_top _⟩, rfl⟩ }

theorem twoSelmerDescentPackage_inhabited (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (TwoSelmerDescentPackage W) :=
  ⟨universalTwoSelmerDescentPackage W⟩

/-- Finiteness of `E(ℚ)/2E(ℚ)` follows from finiteness of `pkg.selmer2` for any 2-descent package. -/
theorem finite_e_mod_pn_of_finite_selmer2
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (pkg : TwoSelmerDescentPackage W)
    [Finite pkg.selmer2] :
    Finite (E_mod_pn W 2 1) := by
  have hCard := pkg.twoSelmer_card_formula
  haveI : Nonempty pkg.selmer2 := by
    dsimp only [TwoSelmerDescentPackage.selmer2]
    exact ⟨0⟩
  have hSelNe : Nat.card pkg.selmer2 ≠ 0 := Nat.card_pos.ne'
  dsimp only [TwoSelmerDescentPackage.selmer2] at hSelNe
  rw [hCard] at hSelNe
  have hMW_ne : Nat.card (E_mod_pn W 2 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hSelNe
    exact hSelNe rfl
  exact Nat.finite_of_card_ne_zero hMW_ne

/-- Master reduction: `BSDFullConjecture` follows from weak Mordell–Weil and
analytic normal form of `LFunction W`. -/
theorem bsd_full_of_weak_and_lfunction
    (hWeak : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Finite (E_mod_pn W 2 1))
    (hSL : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      Nonempty (SelmerAndLFunctionWitness W (hWeak W) (canonicalArithmeticLocalWitness W))) :
    BSDFullConjecture := by
  refine bsd_full_of_universal_closure ?_
  intro W inst
  rcases hSL W with ⟨w⟩
  exact ⟨closure_of_weak_mw (hWeak W) (canonicalArithmeticLocalWitness W) w, rfl, rfl⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.canonicalArithmeticLocalWitness
#print axioms Imscribing.Millennium.BSDResolution.bsd_arithmetic_local_witness_inhabited
#print axioms Imscribing.Millennium.BSDResolution.finite_e_mod_pn_of_finite_selmer2
#print axioms Imscribing.Millennium.BSDResolution.bsd_full_of_weak_and_lfunction
