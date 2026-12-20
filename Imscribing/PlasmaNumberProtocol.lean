import Imscribing.IGMorphism
import Imscribing.IGFunctor
import Imscribing.LefschetzWeilBridge

namespace Imscribing.PlasmaNumberProtocol

open Imscribing
open Imscribing.Primitives
open Imscribing.Frobenius
open Imscribing.IGProtocol
open Imscribing.Primitives.Dimensionality Imscribing.Primitives.Topology
     Imscribing.Primitives.Relational Imscribing.Primitives.Polarity
     Imscribing.Primitives.Grammar Imscribing.Primitives.Fidelity
     Imscribing.Primitives.KineticChar Imscribing.Primitives.Granularity
     Imscribing.Primitives.Criticality Imscribing.Primitives.Protection
     Imscribing.Primitives.Stoichiometry Imscribing.Primitives.Chirality
open Imscribing.SpecZOverF1
open Imscribing.LefschetzZeta
open Imscribing.LefschetzWeilBridge
open PlasmaShtuka
open CategoryTheory

/-! ## 1. `numbers_as_composed_of_plasma_tensors` Protocol (`O₂dag` Tier, Depth 15) -/

def plasma_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea,
    gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

def plasma_s0 : Imscription := { plasma_initial with dim := array }
def plasma_s1 : Imscription := plasma_s0
def plasma_s2 : Imscription := { plasma_s1 with rel := ian }
def plasma_s3 : Imscription := plasma_s2
def plasma_s4 : Imscription := plasma_s3
def plasma_s5 : Imscription := { plasma_s4 with gram := Grammar.measure }
def plasma_s6 : Imscription := { plasma_s5 with gran := thigh }
def plasma_s7 : Imscription := { plasma_s6 with crit := monad }
def plasma_s8 : Imscription := { plasma_s7 with chir := sure }
def plasma_s9 : Imscription := { plasma_s8 with stoi := up }
def plasma_s10 : Imscription := { plasma_s9 with stoi := hung }
def plasma_s11 : Imscription := { plasma_s10 with prot := ah }
def plasma_s12 : Imscription := plasma_s11
def plasma_s13 : Imscription := plasma_s12
def plasma_s14 : Imscription := plasma_s13
def plasma_s15 : Imscription := plasma_s14

def plasma_l0  : Imscription := { plasma_initial with dim := array }
def plasma_l1  : Imscription := plasma_initial
def plasma_l2  : Imscription := { plasma_initial with rel := ian }
def plasma_l3  : Imscription := plasma_initial
def plasma_l4  : Imscription := plasma_initial
def plasma_l5  : Imscription := { plasma_initial with gram := Grammar.measure }
def plasma_l6  : Imscription := { plasma_initial with gran := thigh }
def plasma_l7  : Imscription := { plasma_initial with crit := monad }
def plasma_l8  : Imscription := { plasma_initial with chir := sure }
def plasma_l9  : Imscription := { plasma_initial with stoi := up }
def plasma_l10 : Imscription := plasma_initial
def plasma_l11 : Imscription := { plasma_initial with prot := ah }
def plasma_l12 : Imscription := plasma_initial
def plasma_l13 : Imscription := { plasma_initial with rel := ian }
def plasma_l14 : Imscription := plasma_initial
def plasma_l15 : Imscription := { plasma_initial with gram := Grammar.measure }

noncomputable def plasma_protocol : IGProtocol plasma_initial plasma_s15 :=
  .withGram Grammar.measure <|
  (.seq (.arrow plasma_l0 plasma_initial plasma_s0)
  (.seq (.arrow plasma_l1 plasma_s0 plasma_s1)
  (.seq (.arrow plasma_l2 plasma_s1 plasma_s2)
  (.seq (.arrow plasma_l3 plasma_s2 plasma_s3)
  (.seq (.arrow plasma_l4 plasma_s3 plasma_s4)
  (.seq (.arrow plasma_l5 plasma_s4 plasma_s5)
  (.seq (.arrow plasma_l6 plasma_s5 plasma_s6)
  (.seq (.prod (.arrow plasma_l7 plasma_s6 plasma_s7)
               (.seq (.arrow plasma_l8 plasma_s6 plasma_s8)
                     (.arrow plasma_l9 plasma_s8 plasma_s9)))
  (.seq (.arrow plasma_l10 (tensorProduct plasma_s7 plasma_s9) plasma_s10)
  (.seq (.arrow plasma_l11 plasma_s10 plasma_s11)
  (.seq (.arrow plasma_l12 plasma_s11 plasma_s12)
  (.seq (.arrow plasma_l13 plasma_s12 plasma_s13)
  (.seq (.arrow plasma_l14 plasma_s13 plasma_s14)
        (.arrow plasma_l15 plasma_s14 plasma_s15))))))))))))))

noncomputable def plasma_true_arm : IGProtocol plasma_initial plasma_s15 :=
  plasma_protocol.restrictToEVALT

noncomputable def plasma_false_arm : IGProtocol plasma_initial plasma_s15 :=
  plasma_protocol.restrictToEVALF

theorem plasma_initial_tier : TierFunctor.obj plasma_initial = .O₀ := by
  simp only [TierFunctor_obj]; decide

theorem plasma_terminal_tier : TierFunctor.obj plasma_s15 = .O₂dag := by
  simp only [TierFunctor_obj]; decide

theorem plasma_protocol_tier_ascent : plasma_initial ≤ plasma_s15 := by
  change TierFunctor.obj plasma_initial ≤ TierFunctor.obj plasma_s15
  rw [plasma_initial_tier, plasma_terminal_tier]
  decide

theorem plasma_protocol_depth : plasma_protocol.depth = 15 := rfl

theorem plasma_lift_depth : (paralogicalLift plasma_protocol).depth = 15 := by
  rw [paralogicalLift_depth, plasma_protocol_depth]

theorem plasma_sub_frobenius_cliff (b : Imscription) :
    TierFunctor.obj (tensorProduct plasma_s15 b) ≠ .O_inf :=
  TierFunctor_Frobenius_cliff plasma_s15 b (by decide)

theorem plasma_below_odot :
    TierFunctor.obj plasma_s15 ≤ TierFunctor.obj igFrobeniusAlg.unit :=
  igFrobAlg_unit_at_top plasma_s15 (by decide)


/-! ## 2. `FrobeniusAlg` Instances on `Powerset 4` and `Krasner` -/

def trilatticeFrobeniusAlg : FrobeniusAlg (Powerset 4) where
  mul   := Trilattice16.meetOfSigns Trilattice16.signsI
  comul := fun a => (a, a)
  unit  := Trilattice16.valB
  frob  := fun a => by
    funext i
    dsimp [Trilattice16.meetOfSigns, Trilattice16.signsI]
    cases a i <;> rfl

def krasnerFrobeniusAlg : FrobeniusAlg Krasner where
  mul   := krasnerMul
  comul := fun a => (a, a)
  unit  := .one
  frob  := fun a => by cases a <;> rfl


/-! ## 3. Functor `TrilatticeTierFunctor : State16 ⥤ OuroboricityTier` -/

private def pow4FromBits' (b0 b1 b2 b3 : Bool) : Powerset 4 :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

private theorem pow4_eq_bits' (x : Powerset 4) :
    x = pow4FromBits' (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩) := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

private def allBool' (f : Bool → Bool) : Bool := f false && f true

private theorem allBool_true' {f : Bool → Bool} (h : allBool' f = true) (b : Bool) :
    f b = true := by
  change (f false && f true) = true at h
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def allPow4' (P : Powerset 4 → Bool) : Bool :=
  allBool' fun b0 => allBool' fun b1 => allBool' fun b2 => allBool' fun b3 =>
    P (pow4FromBits' b0 b1 b2 b3)

private theorem allPow4_sound' {P : Powerset 4 → Bool} (h : allPow4' P = true)
    (x : Powerset 4) : P x = true := by
  rw [pow4_eq_bits' x]
  exact allBool_true'
    (allBool_true'
      (allBool_true'
        (allBool_true' h (x ⟨0, by decide⟩))
        (x ⟨1, by decide⟩))
      (x ⟨2, by decide⟩))
    (x ⟨3, by decide⟩)

private theorem allPow4_pair_sound {P : Powerset 4 → Powerset 4 → Bool}
    (h : allPow4' (fun x => allPow4' (fun y => P x y)) = true)
    (x y : Powerset 4) : P x y = true :=
  allPow4_sound' (allPow4_sound' h x) y

def core5ToTier : Trilattice16.Core5 → OuroboricityTier
  | .N  => .O₀
  | .T  => .O₁
  | .F  => .O₂
  | .TF => .O₂dag
  | .B  => .O_inf

def trilatticeTier (x : Powerset 4) : OuroboricityTier :=
  core5ToTier (Trilattice16.fold16 x)

theorem trilatticeTier_mono_le_i {x y : Powerset 4} (h : Trilattice16.le_i x y) :
    trilatticeTier x ≤ trilatticeTier y := by
  have hb : Trilattice16.leOfSignsB Trilattice16.signsI x y = true :=
    (Trilattice16.leOfSignsB_iff Trilattice16.signsI x y).mpr h
  have hall :
      (!(Trilattice16.leOfSignsB Trilattice16.signsI x y) ||
        decide (trilatticeTier x ≤ trilatticeTier y)) = true :=
    allPow4_pair_sound
      (P := fun a b =>
        !(Trilattice16.leOfSignsB Trilattice16.signsI a b) ||
          decide (trilatticeTier a ≤ trilatticeTier b))
      (by decide) x y
  rw [hb] at hall
  exact of_decide_eq_true hall

/-- Wrapper separating `State16` (`≤_i`) from Mathlib's `Pi.preorder` on `Fin 4 → Bool`. -/
structure State16 where
  val : Powerset 4

instance : Preorder State16 where
  le x y := Trilattice16.le_i x.val y.val
  le_refl x := Trilattice16.leOfSigns_refl Trilattice16.signsI x.val
  le_trans _ _ _ h1 h2 := Trilattice16.leOfSigns_trans h1 h2

def state16OrderHom : State16 →o OuroboricityTier where
  toFun x := trilatticeTier x.val
  monotone' {_ _} h := trilatticeTier_mono_le_i h

def TrilatticeTierFunctor : State16 ⥤ OuroboricityTier :=
  state16OrderHom.toFunctor

theorem walkStep_tier_mono (x : Powerset 4) :
    TrilatticeTierFunctor.obj ⟨x⟩ ≤ TrilatticeTierFunctor.obj ⟨Trilattice16.walkStep x⟩ :=
  trilatticeTier_mono_le_i (Trilattice16.walkStep_le_i x)

theorem inc16_tier_mono (x : Powerset 4) :
    TrilatticeTierFunctor.obj ⟨x⟩ ≤ TrilatticeTierFunctor.obj ⟨Trilattice16.inc16 x⟩ :=
  trilatticeTier_mono_le_i (Trilattice16.inc_le_i x)

theorem walk_converges_O_inf :
    TrilatticeTierFunctor.obj ⟨Trilattice16.walkN 4 Trilattice16.valN⟩ = .O_inf := by
  change trilatticeTier (Trilattice16.walkN 4 Trilattice16.valN) = .O_inf
  rw [Trilattice16.walk_converges_to_B.1]
  rfl

theorem adelic_trilatticeTier_O_inf (n : AdelicPlasmaNumber) (x : SpecZPoint) :
    TrilatticeTierFunctor.obj ⟨adelicState16 n x⟩ = .O_inf := by
  dsimp [TrilatticeTierFunctor, state16OrderHom, trilatticeTier, Trilattice16.fold16]
  have hpar := (adelicState16_parity_and_dichotomy n x).2
  change (adelicState16 n x 2 != adelicState16 n x 3) = true at hpar
  cases h2 : adelicState16 n x 2 <;>
    cases h3 : adelicState16 n x 3
  · rw [h2, h3] at hpar; cases hpar
  · rfl
  · rfl
  · rfl


/-! ## 4. Unified Master Theorem -/

theorem plasma_number_protocol_unification
    (γ : ClosedPeriodicOrbit) {q : Nat} (hq : IsPrime q) (hne : q ≠ γ.prime)
    (sys : LefschetzTraceSystem) (hexact : ExactLefschetzFormula sys)
    (amp penalty : ZetaZero → Int) (hRH : RiemannHypothesisOn sys.zeros)
    (f : List Int) (k : Nat) :
    -- 1. IGProtocol tier & paralogical lift
    TierFunctor.obj plasma_initial = .O₀ ∧
    TierFunctor.obj plasma_s15 = .O₂dag ∧
    (paralogicalLift plasma_protocol).depth = 15 ∧
    TierFunctor.obj plasma_s15 ≤ TierFunctor.obj igFrobeniusAlg.unit ∧
    -- 2. Frobenius laws (Imscription + Powerset 4 + Krasner + Adelic μ ∘ δ = id)
    igFrobeniusAlg.mul plasma_s15 plasma_s15 = plasma_s15 ∧
    muAdelic (deltaAdelic (γ.norm : Int) (by have := γ.norm_pos; omega)) = (γ.norm : Int) ∧
    -- 3. TrilatticeTierFunctor places every AdelicPlasmaNumber fiber at O_inf
    TrilatticeTierFunctor.obj ⟨adelicState16 (orbitToAdelic γ) (.prime γ.prime γ.isPrime)⟩ = .O_inf ∧
    -- 4. Arithmetic-Spectral Lefschetz-Weil-CCR-Bell bridge
    (prodPrimesUpTo γ.norm γ.norm = γ.norm ∧
     0 ≤ signedWeilTrace amp penalty sys.zeros ∧
     polyCoeff (derivP (shiftX f)) k - polyCoeff (shiftX (derivP f)) k = polyCoeff f k ∧
     matMul8 (matMul8 bellR12 bellR23) bellR12 = matMul8 (matMul8 bellR23 bellR12) bellR23) := by
  have hbridge := lefschetz_weil_plasma_bridge γ hq hne sys hexact amp penalty hRH f k
  refine ⟨plasma_initial_tier, plasma_terminal_tier, plasma_lift_depth, plasma_below_odot,
          igFrobAlg_self_fusion plasma_s15,
          mu_comp_delta_eq_id (γ.norm : Int) (by have := γ.norm_pos; omega),
          adelic_trilatticeTier_O_inf (orbitToAdelic γ) (.prime γ.prime γ.isPrime),
          hbridge.1, hbridge.2.2.2.2.1, hbridge.2.2.2.2.2.2.1, hbridge.2.2.2.2.2.2.2⟩

#print axioms plasma_initial_tier
#print axioms plasma_terminal_tier
#print axioms plasma_protocol_tier_ascent
#print axioms plasma_protocol_depth
#print axioms plasma_lift_depth
#print axioms plasma_sub_frobenius_cliff
#print axioms plasma_below_odot
#print axioms allPow4_pair_sound
#print axioms trilatticeTier_mono_le_i
#print axioms walkStep_tier_mono
#print axioms inc16_tier_mono
#print axioms walk_converges_O_inf
#print axioms adelic_trilatticeTier_O_inf
#print axioms plasma_number_protocol_unification

end Imscribing.PlasmaNumberProtocol