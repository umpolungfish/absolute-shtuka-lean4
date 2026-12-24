import Mathlib
set_option maxHeartbeats 4000000


/-!
# Uroboraeus Lean 4 mathematical-physics formalization

The file deliberately separates proved finite/algebraic statements from physical
identifications which the source itself leaves as tasks (native re-entry
intertwining, group-level Spin(10) integration, SIC realization, and continuum
field equations).  The represented `so(10)` bivector Lie algebra and its action
on the ten Majorana generators are formalized explicitly below.

No axioms or `sorry`s are used below.
-/

namespace Uroboraeus

/-! ## 1. The native sixteen-state register and ordered inclosure -/

/-- A native register, with membership bits ordered `N,T,F,B`. -/
structure NativeRegister where
  n : Bool
  t : Bool
  f : Bool
  b : Bool
  deriving DecidableEq, Fintype, Repr

/-- The unique fully inclosed register. -/
def unifiedB : NativeRegister := ⟨true, true, true, true⟩

/-- Ordered inclosure: adjoin the first missing member in the order `N,T,F,B`. -/
def wind (s : NativeRegister) : NativeRegister :=
  if s.n = false then { s with n := true }
  else if s.t = false then { s with t := true }
  else if s.f = false then { s with f := true }
  else if s.b = false then { s with b := true }
  else s

/-- Iteration of the native inclosure operator. -/
def windIter : Nat → NativeRegister → NativeRegister
  | 0, s => s
  | k + 1, s => windIter k (wind s)

/-- Every register reaches the unified register in at most four windings. -/
theorem windIter_four (s : NativeRegister) : windIter 4 s = unifiedB := by
  cases s with
  | mk n t f b =>
      cases n <;> cases t <;> cases f <;> cases b <;> rfl

/-- The unified register is the unique fixed point of ordered inclosure. -/
theorem wind_fixed_iff (s : NativeRegister) :
    wind s = s ↔ s = unifiedB := by
  cases s with
  | mk n t f b =>
      cases n <;> cases t <;> cases f <;> cases b <;>
        simp [wind, unifiedB]

/-- Integer-valued Work: the number of primitive memberships still absent. -/
def bitWork (x : Bool) : Nat := if x then 0 else 1

def work (s : NativeRegister) : Nat :=
  bitWork s.n + bitWork s.t + bitWork s.f + bitWork s.b

/-- Every nonterminal winding decreases Work by exactly one. -/
theorem work_decreases (s : NativeRegister) (h : s ≠ unifiedB) :
    work (wind s) + 1 = work s := by
  cases s with
  | mk n t f b =>
      cases n <;> cases t <;> cases f <;> cases b <;>
        simp_all [work, bitWork, wind, unifiedB]

/-- Immediate Glut adjunction: set the `B` membership bit. -/
def heldClosure (s : NativeRegister) : NativeRegister :=
  { s with b := true }

/-- Ordered inclosure commutes with immediate Glut adjunction. -/
theorem wind_held_commute (s : NativeRegister) :
    wind (heldClosure s) = heldClosure (wind s) := by
  cases s with
  | mk n t f b =>
      cases n <;> cases t <;> cases f <;> cases b <;> rfl

/-- The two closure operations agree exactly after `N,T,F` are present. -/
theorem wind_eq_held_iff (s : NativeRegister) :
    wind s = heldClosure s ↔ s.n = true ∧ s.t = true ∧ s.f = true := by
  cases s with
  | mk n t f b =>
      cases n <;> cases t <;> cases f <;> cases b <;>
        simp [wind, heldClosure]

/-- Lifted FDE negation fixes `N,B` and swaps the `T,F` bits. -/
def liftNeg (s : NativeRegister) : NativeRegister :=
  { s with t := s.f, f := s.t }

theorem liftNeg_involutive (s : NativeRegister) :
    liftNeg (liftNeg s) = s := by
  cases s
  rfl

/-- Winding commutes with lifted negation except at `{N}` and `{N,B}`. -/
theorem wind_liftNeg_comm_iff (s : NativeRegister) :
    wind (liftNeg s) = liftNeg (wind s) ↔
      ¬ (s.n = true ∧ s.t = false ∧ s.f = false) := by
  cases s with
  | mk n t f b =>
      cases n <;> cases t <;> cases f <;> cases b <;>
        simp [wind, liftNeg]

/-- The set of the sixteen native registers has cardinality sixteen. -/
theorem native_register_card : Fintype.card NativeRegister = 16 := by
  decide

/-! ## 2. The Boolean support core and its exact fibers -/

/-- The original four-bit trilattice carrier, in the order `T,F,t,f`. -/
structure TrilatticeState where
  T : Bool
  F : Bool
  t : Bool
  f : Bool
  deriving DecidableEq, Fintype, Repr

abbrev BoolCore := Bool × Bool

/-- Positive and negative support, forgetting the realization tags. -/
def support (s : TrilatticeState) : BoolCore :=
  (s.T || s.t, s.F || s.f)

/-- The uppercase (canonical) representative of a Boolean support pair. -/
def coreSection (c : BoolCore) : TrilatticeState :=
  ⟨c.1, c.2, false, false⟩

theorem support_coreSection (c : BoolCore) : support (coreSection c) = c := by
  rcases c with ⟨p, n⟩
  cases p <;> cases n <;> rfl

/-- The support retraction, viewed as an idempotent endomap of the carrier. -/
def supportRetract (s : TrilatticeState) : TrilatticeState :=
  coreSection (support s)

theorem supportRetract_idempotent (s : TrilatticeState) :
    supportRetract (supportRetract s) = supportRetract s := by
  simp [supportRetract, support_coreSection]

/-- A fiber of the support map. -/
abbrev SupportFiber (c : BoolCore) := {s : TrilatticeState // support s = c}

theorem support_fiber_N : Fintype.card (SupportFiber (false, false)) = 1 := by
  decide

theorem support_fiber_T : Fintype.card (SupportFiber (true, false)) = 3 := by
  decide

theorem support_fiber_F : Fintype.card (SupportFiber (false, true)) = 3 := by
  decide

theorem support_fiber_B : Fintype.card (SupportFiber (true, true)) = 9 := by
  decide

/-! ## 3. The three-family dihedral action -/

abbrev Family := Fin 3

def familyRotate (i : Family) : Family :=
  if i.val = 0 then 1 else if i.val = 1 then 2 else 0

def familyReflect (i : Family) : Family :=
  if i.val = 0 then 0 else if i.val = 1 then 2 else 1

theorem familyRotate_order_three :
    familyRotate ∘ familyRotate ∘ familyRotate = id := by
  funext i
  fin_cases i <;> rfl

theorem familyReflect_order_two :
    familyReflect ∘ familyReflect = id := by
  funext i
  fin_cases i <;> rfl

theorem family_dihedral_relation :
    familyReflect ∘ familyRotate ∘ familyReflect =
      familyRotate ∘ familyRotate := by
  funext i
  fin_cases i <;> rfl

theorem family_carrier_card : Fintype.card Family = 3 := by
  decide

/-! ## 4. The three-dimensional Weyl relation -/

/-- The predecessor index for the cyclic shift used in the matrix convention. -/
def familyPrev (i : Family) : Family := familyRotate (familyRotate i)

def familyRotateVec {K : Type*} (v : Family → K) : Family → K :=
  fun i => v (familyPrev i)

def familyPhase {K : Type*} [Pow K Nat] [OfNat K 1] (ω : K) (i : Family) : K :=
  if i.val = 0 then 1 else if i.val = 1 then ω else ω ^ 2

def familyPhaseOp {K : Type*} [Pow K Nat] [OfNat K 1] [Mul K]
    (ω : K) (v : Family → K) : Family → K :=
  fun i => familyPhase ω i * v i

lemma omega_mul_sq_eq_one {K : Type*} [CommRing K] (ω : K)
    (hω : ω ^ 3 = 1) : ω * ω ^ 2 = 1 := by
  calc
    ω * ω ^ 2 = ω ^ 2 * ω := by ring
    _ = ω ^ 3 := by ring
    _ = 1 := hω

/-- With `ω^3=1`, the cyclic and phase operators obey `ZR = ω RZ`. -/
theorem family_weyl_relation {K : Type*} [CommRing K] (ω : K)
    (hω : ω ^ 3 = 1) (v : Family → K) :
    familyPhaseOp ω (familyRotateVec v) =
      fun i => ω * familyRotateVec (familyPhaseOp ω v) i := by
  have hω' : ω * ω ^ 2 = 1 := omega_mul_sq_eq_one ω hω
  funext i
  fin_cases i <;>
    simp [familyPhaseOp, familyRotateVec, familyPhase, familyPrev, familyRotate]
  · rw [← mul_assoc, hω', one_mul]
  · rw [← mul_assoc, ← pow_two]

/-! ## 5. The special Frobenius copy/merge identity -/

/-- Copy a vector onto the diagonal of the pair-indexed carrier. -/
def frobeniusCopy {K : Type*} [Zero K] (v : Family → K) :
    (Family × Family) → K :=
  fun ij => if ij.1 = ij.2 then v ij.1 else 0

/-- Merge by reading the diagonal component. -/
def frobeniusMerge {K : Type*} (v : (Family × Family) → K) : Family → K :=
  fun i => v (i, i)

theorem frobenius_reconstruction {K : Type*} [Zero K] (v : Family → K) :
    frobeniusMerge (frobeniusCopy v) = v := by
  funext i
  simp [frobeniusMerge, frobeniusCopy]

/-! ## 6. The exceptional-point doublet operator -/

/-- The two-branch exceptional-point normal form `(x,y) ↦ (y,lamx)`. -/
def exceptionalDoublet {K : Type*} [Mul K] (lam : K) (v : Fin 2 → K) : Fin 2 → K :=
  fun i => if i.val = 0 then v 1 else lam * v 0

theorem exceptional_doublet_square {K : Type*} [CommRing K] (lam : K)
    (v : Fin 2 → K) :
    exceptionalDoublet lam (exceptionalDoublet lam v) = fun i => lam * v i := by
  funext i
  fin_cases i <;> simp [exceptionalDoublet] <;> ring

theorem exceptional_doublet_zero_nilpotent {K : Type*} [CommRing K]
    (v : Fin 2 → K) :
    exceptionalDoublet (0 : K) (exceptionalDoublet (0 : K) v) = 0 := by
  funext i
  fin_cases i <;> simp [exceptionalDoublet]

/-! ## 7. Five-mode parity completion and the sixteen-dimensional even sector -/

def bxor (a b : Bool) : Bool := if a then !b else b

structure FourBits where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  deriving DecidableEq, Fintype, Repr

structure FiveBits where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  deriving DecidableEq, Fintype, Repr

def parity4 (x : FourBits) : Bool :=
  bxor (bxor x.x0 x.x1) (bxor x.x2 x.x3)

def forgetFifth (x : FiveBits) : FourBits :=
  ⟨x.x0, x.x1, x.x2, x.x3⟩

def completeFifth (x : FourBits) : FiveBits :=
  ⟨x.x0, x.x1, x.x2, x.x3, parity4 x⟩

/-- The even-parity five-mode configurations, expressed by the closure bit. -/
abbrev EvenFive := {x : FiveBits // x.x4 = parity4 (forgetFifth x)}

def parityCompletion : FourBits ≃ EvenFive where
  toFun x := ⟨completeFifth x, rfl⟩
  invFun x := forgetFifth x.1
  left_inv := by
    intro x
    cases x
    rfl
  right_inv := by
    rintro ⟨⟨a, b, c, d, e⟩, h⟩
    apply Subtype.ext
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      simp [completeFifth, forgetFifth, Uroboraeus.parity4, Uroboraeus.bxor] at h ⊢

theorem four_bit_carrier_card : Fintype.card FourBits = 16 := by
  decide

theorem even_five_mode_card : Fintype.card EvenFive = 16 := by
  calc
    Fintype.card EvenFive = Fintype.card FourBits :=
      Fintype.card_congr parityCompletion.symm
    _ = 16 := four_bit_carrier_card

/-- The degree-count identity for `Λ⁰ C⁵ ⊕ Λ² C⁵ ⊕ Λ⁴ C⁵`. -/
theorem even_exterior_dimension : 1 + Nat.choose 5 2 + Nat.choose 5 4 = 16 := by
  decide

/-! ## 8. Standard Model branching data and anomaly identities -/

/-- Dimensions of the left-handed Weyl multiplets in one `16`. -/
def matterDimensions : List Nat := [6, 3, 3, 2, 1, 1]

/-- Hypercharges in the order `Q,uᶜ,dᶜ,L,eᶜ,νᶜ`. -/
def matterHypercharges : List ℚ :=
  [1/6, -2/3, 1/3, -1/2, 1, 0]

theorem one_generation_has_sixteen_components : matterDimensions.sum = 16 := by
  norm_num [matterDimensions]

theorem hypercharge_trace_zero :
    (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) +
      2 * (-1/2) + 1 * 1 + 1 * 0 = 0 := by
  norm_num

theorem hypercharge_cubic_anomaly_zero :
    (6 : ℚ) * (1/6)^3 + 3 * (-2/3)^3 + 3 * (1/3)^3 +
      2 * (-1/2)^3 + 1^3 + 1 * (0 : ℚ)^3 = 0 := by
  norm_num

theorem color_cubic_anomaly_zero : (2 : ℤ) - 1 - 1 = 0 := by
  norm_num

theorem mixed_color_hypercharge_zero :
    (1/6 : ℚ) - 1/3 + 1/6 = 0 := by
  norm_num

theorem mixed_weak_hypercharge_zero :
    (3 : ℚ) * (1/6) * (1/2) + (-1/2) * (1/2) = 0 := by
  norm_num

theorem weak_doublet_count_even : (3 + 1 : Nat) % 2 = 0 := by
  norm_num

theorem three_generations_have_48_components : 3 * matterDimensions.sum = 48 := by
  norm_num [matterDimensions]

theorem five_mode_hypercharge_trace_zero :
    (3 : ℚ) * (-1/3) + 2 * (1/2) = 0 := by
  norm_num

theorem five_mode_hypercharge_square_trace :
    (3 : ℚ) * (-1/3)^2 + 2 * (1/2)^2 = 5/6 := by
  norm_num

/-! ## 9. The transverse `A₂` weight system and the primitive-bracket obstruction -/

structure TransverseState where
  F : Bool
  t : Bool
  f : Bool
  deriving DecidableEq, Fintype, Repr

structure Weight3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def signBit (b : Bool) : Int := if b then 1 else -1

def transverseWeight (s : TransverseState) : Weight3 :=
  ⟨signBit s.F + signBit s.f,
    -signBit s.F + signBit s.t,
    -signBit s.t - signBit s.f⟩

def alpha1 : Weight3 := ⟨2, -2, 0⟩
def alpha2 : Weight3 := ⟨0, 2, -2⟩
def alpha3 : Weight3 := ⟨2, 0, -2⟩
def zeroWeight : Weight3 := ⟨0, 0, 0⟩

theorem transverse_weight_sum_zero (s : TransverseState) :
    (transverseWeight s).x + (transverseWeight s).y +
      (transverseWeight s).z = 0 := by
  cases s with
  | mk F t f => cases F <;> cases t <;> cases f <;> norm_num
      [transverseWeight, signBit]

theorem transverse_weight_table :
    transverseWeight ⟨false, false, false⟩ = ⟨-2, 0, 2⟩ ∧
    transverseWeight ⟨false, false, true⟩ = zeroWeight ∧
    transverseWeight ⟨false, true, false⟩ = ⟨-2, 2, 0⟩ ∧
    transverseWeight ⟨false, true, true⟩ = alpha2 ∧
    transverseWeight ⟨true, false, false⟩ = ⟨0, -2, 2⟩ ∧
    transverseWeight ⟨true, false, true⟩ = alpha1 ∧
    transverseWeight ⟨true, true, false⟩ = zeroWeight ∧
    transverseWeight ⟨true, true, true⟩ = alpha3 := by
  decide

theorem transverse_weights_are_A2_weights (s : TransverseState) :
    transverseWeight s = alpha1 ∨ transverseWeight s = alpha2 ∨
    transverseWeight s = alpha3 ∨
    transverseWeight s = ⟨-2, 2, 0⟩ ∨
    transverseWeight s = ⟨0, -2, 2⟩ ∨
    transverseWeight s = ⟨-2, 0, 2⟩ ∨
    transverseWeight s = zeroWeight := by
  cases s with
  | mk F t f => cases F <;> cases t <;> cases f <;>
      simp [transverseWeight, signBit, alpha1, alpha2, alpha3, zeroWeight]

/-- Coefficient-space realization of the primitive `F`-raising transition. -/
def raiseF (v : TransverseState → ℚ) (s : TransverseState) : ℚ :=
  if s.F then 0 else v { s with F := false }

/-- Coefficient-space realization of the primitive `t`-raising transition. -/
def raiseT (v : TransverseState → ℚ) (s : TransverseState) : ℚ :=
  if s.t then 0 else v { s with t := false }

/-- Primitive flips on different coordinates commute; hence they cannot themselves
    satisfy the nonzero `A₂` Chevalley bracket `[E₁₂,E₂₃]=E₁₃`. -/
theorem primitive_raising_transitions_commute (v : TransverseState → ℚ) :
    raiseF (raiseT v) = raiseT (raiseF v) := by
  funext s
  cases s with
  | mk F t f => cases F <;> cases t <;> cases f <;> rfl

/-! ## 10. A minimal formal statement of the missing `A₂` re-entry condition -/

/-- The Chevalley relation required of any proposed pair of simple-root transitions. -/
def Chevalley12 (E₁ E₂ E₃ : (TransverseState → ℚ) → (TransverseState → ℚ)) : Prop :=
  ∀ v, E₁ (E₂ v) - E₂ (E₁ v) = E₃ v

/-- If the proposed simple-root maps are the two primitive coordinate raises,
    the Chevalley relation forces the composite-root map to vanish. -/
theorem primitive_Chevalley12_forces_zero
    (E₃ : (TransverseState → ℚ) → (TransverseState → ℚ))
    (h : Chevalley12 raiseF raiseT E₃) :
    ∀ v, E₃ v = 0 := by
  intro v
  have hv := h v
  rw [primitive_raising_transitions_commute] at hv
  simp at hv
  exact hv.symm

end Uroboraeus

/-!
## Mathematical-physics development

This layer formalizes exact algebraic and finite-dimensional statements from the
classical, quantum, gauge, gravitational, and particle-physics parts of
`FullDerivation.md`. Continuum variational statements are represented by their
operator identities and hypotheses; they are not silently assumed to follow
from the finite carrier alone.
-/

namespace Uroboraeus.Physics

open scoped BigOperators
open intervalIntegral
open scoped intervalIntegral
noncomputable section

/-! ### A. Orthogonal filtration coordinates and the candidate Lorentzian form -/

/-- Four real primitive coordinates `(T,F,t,f)`. -/
structure Coord4 where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ

/-- The normalized four-dimensional Hadamard transform used by the filtration. -/
def hadamard4 (x : Coord4) : Coord4 :=
  ⟨(x.x0 + x.x1 + x.x2 + x.x3) / 2,
   (x.x0 - x.x1 + x.x2 - x.x3) / 2,
   (x.x0 + x.x1 - x.x2 - x.x3) / 2,
   (x.x0 - x.x1 - x.x2 + x.x3) / 2⟩

def euclideanSq4 (x : Coord4) : ℝ :=
  x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2

def coordinateSum4 (x : Coord4) : ℝ := x.x0 + x.x1 + x.x2 + x.x3

/-- Candidate filtration-basis Lorentzian form `½(sum q)² - sum(qᵢ²)`. -/
def filtrationLorentz4 (q : Coord4) : ℝ :=
  (coordinateSum4 q) ^ 2 / 2 - euclideanSq4 q

/-- The primitive-coordinate Minkowski quadratic form with signature `(1,3)`. -/
def minkowski4 (x : Coord4) : ℝ :=
  x.x0 ^ 2 - x.x1 ^ 2 - x.x2 ^ 2 - x.x3 ^ 2

theorem hadamard4_preserves_euclidean_sq (x : Coord4) :
    euclideanSq4 (hadamard4 x) = euclideanSq4 x := by
  simp only [hadamard4, euclideanSq4]
  ring

theorem hadamard4_common_mode (x : Coord4) :
    coordinateSum4 (hadamard4 x) = 2 * x.x0 := by
  simp [coordinateSum4, hadamard4]
  ring

/-- Exact algebraic congruence for the proposed `(1,3)` form.
    This identity does not by itself select Lorentzian rather than Euclidean
    signature as the physical metric. -/
theorem filtrationLorentz_hadamard (x : Coord4) :
    filtrationLorentz4 (hadamard4 x) = minkowski4 x := by
  rw [filtrationLorentz4, hadamard4_common_mode,
    hadamard4_preserves_euclidean_sq]
  simp [minkowski4, coordinateSum4, euclideanSq4]
  ring

theorem time_axis_timelike : minkowski4 ⟨1, 0, 0, 0⟩ = 1 := by
  norm_num [minkowski4]

theorem each_spatial_axis_spacelike :
    minkowski4 ⟨0, 1, 0, 0⟩ = -1 ∧
    minkowski4 ⟨0, 0, 1, 0⟩ = -1 ∧
    minkowski4 ⟨0, 0, 0, 1⟩ = -1 := by
  norm_num [minkowski4]

theorem unit_time_plus_unit_space_is_null :
    minkowski4 ⟨1, 1, 0, 0⟩ = 0 := by
  norm_num [minkowski4]

/-! ### B. Conserved spherical flux and inverse-square scaling -/

/-- Area of a sphere of radius `r` in three Euclidean dimensions. -/
def sphereArea (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2

/-- The isotropic radial field strength forced by flux `Q`. -/
def radialFluxDensity (Q r : ℝ) : ℝ := Q / sphereArea r

theorem spherical_flux_reconstruction (Q r : ℝ) (hr : r ≠ 0) :
    sphereArea r * radialFluxDensity Q r = Q := by
  simp only [radialFluxDensity, sphereArea]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hr]
  <;> ring

theorem radial_flux_is_inverse_square (Q r : ℝ) :
    radialFluxDensity Q r = Q / (4 * Real.pi * r ^ 2) := by
  rfl

/-! ### C. Newtonian pair forces: action-reaction and centrality -/

/-- A three-dimensional real vector. -/
abbrev Vec3 := Fin 3 → ℝ

def sub3 (a b : Vec3) : Vec3 := fun i => a i - b i

def scale3 (c : ℝ) (v : Vec3) : Vec3 := fun i => c * v i

def dot3 (a b : Vec3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cross3 (a b : Vec3) : Vec3 := fun i =>
  if i.val = 0 then a 1 * b 2 - a 2 * b 1
  else if i.val = 1 then a 2 * b 0 - a 0 * b 2
  else a 0 * b 1 - a 1 * b 0

def inverseCubeKernel (d : Vec3) : ℝ :=
  1 / (dot3 d d * Real.sqrt (dot3 d d))

def pairStrength (G mi mj : ℝ) (qi qj : Vec3) : ℝ :=
  G * mi * mj * inverseCubeKernel (sub3 qj qi)

/-- Newton's inverse-square pair force, written as a vector parallel to separation. -/
def pairForce (G mi mj : ℝ) (qi qj : Vec3) : Vec3 :=
  scale3 (pairStrength G mi mj qi qj) (sub3 qj qi)

lemma sub3_reverse (a b : Vec3) :
    sub3 a b = scale3 (-1) (sub3 b a) := by
  funext i
  simp [sub3, scale3]

lemma inverseCubeKernel_reverse (d : Vec3) :
    inverseCubeKernel (scale3 (-1) d) = inverseCubeKernel d := by
  simp [inverseCubeKernel, dot3, scale3]

theorem pairStrength_symmetric (G mi mj : ℝ) (qi qj : Vec3) :
    pairStrength G mi mj qi qj = pairStrength G mj mi qj qi := by
  unfold pairStrength
  rw [sub3_reverse, inverseCubeKernel_reverse]
  ring

theorem pairForce_antisymmetric (G mi mj : ℝ) (qi qj : Vec3) :
    pairForce G mi mj qi qj = -(pairForce G mj mi qj qi) := by
  have hs := pairStrength_symmetric G mi mj qi qj
  funext k
  simp [pairForce, scale3, sub3, hs]
  ring

/-- The force has zero moment about the source-separation axis. -/
theorem cross3_scale_self (d : Vec3) (c : ℝ) :
    cross3 d (scale3 c d) = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [cross3, scale3] <;> ring

theorem pairForce_is_central (G mi mj : ℝ) (qi qj : Vec3) :
    cross3 (sub3 qj qi) (pairForce G mi mj qi qj) = fun _ => 0 := by
  simpa [pairForce] using
    cross3_scale_self (sub3 qj qi) (pairStrength G mi mj qi qj)

/-- The two forces in an isolated Newtonian pair have zero total torque
    about any fixed origin. -/
theorem pair_force_torque_cancels (G mi mj : ℝ) (qi qj : Vec3) :
    cross3 qi (pairForce G mi mj qi qj) +
      cross3 qj (pairForce G mj mi qj qi) = fun _ => 0 := by
  have hs := pairStrength_symmetric G mi mj qi qj
  funext k
  fin_cases k <;>
    simp [cross3, pairForce, scale3, sub3, hs] <;> ring

theorem pairwise_internal_force_cancels (G mi mj : ℝ) (qi qj : Vec3) :
    pairForce G mi mj qi qj + pairForce G mj mi qj qi = fun _ => 0 := by
  funext k
  have h := congrFun (pairForce_antisymmetric G mi mj qi qj) k
  simp at h ⊢
  linarith

/-- Net internal force on body `i` in a finite Newtonian `n`-body system. -/
def netInternalForce {n : ℕ} (G : ℝ) (mass : Fin n → ℝ)
    (position : Fin n → Vec3) (i : Fin n) : Vec3 :=
  ∑ j : Fin n, pairForce G (mass i) (mass j) (position i) (position j)

/-- The self-interaction term vanishes. -/
theorem self_pair_force_zero (G mi : ℝ) (q : Vec3) :
    pairForce G mi mi q q = fun _ => 0 := by
  funext k
  simp [pairForce, pairStrength, inverseCubeKernel, dot3, sub3, scale3]

/-- Newton's third law implies exact cancellation of total internal force. -/
theorem total_internal_force_zero {n : ℕ} (G : ℝ)
    (mass : Fin n → ℝ) (position : Fin n → Vec3) :
    (∑ i : Fin n, netInternalForce G mass position i) = fun _ => 0 := by
  classical
  let F : Fin n → Fin n → Vec3 := fun i j =>
    pairForce G (mass i) (mass j) (position i) (position j)
  have hanti : ∀ i j, F i j = -F j i := by
    intro i j
    exact pairForce_antisymmetric G (mass i) (mass j) (position i) (position j)
  change (∑ i : Fin n, ∑ j : Fin n, F i j) = fun _ => 0
  have hsum : (∑ i : Fin n, ∑ j : Fin n, F i j) =
      -(∑ i : Fin n, ∑ j : Fin n, F i j) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, F i j)
          = ∑ i : Fin n, ∑ j : Fin n, -(F j i) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [hanti i j]
      _ = -(∑ i : Fin n, ∑ j : Fin n, F j i) := by
            simp [Finset.sum_neg_distrib]
      _ = -(∑ i : Fin n, ∑ j : Fin n, F i j) := by
            rw [Finset.sum_comm]
  ext k
  have hk := congrFun hsum k
  simp only [Pi.neg_apply] at hk
  linarith

/-! ### D. Global histories as Volterra fixed points -/

/-- One-dimensional position/velocity phase history. -/
abbrev PhaseHistory := ℝ → ℝ × ℝ

/-- The global integral operator for `q̇=v`, `v̇=a(q)`. -/
def trajectoryOperator (accel : ℝ → ℝ) (q₀ v₀ : ℝ)
    (σ : PhaseHistory) : PhaseHistory := fun t =>
  (q₀ + (∫ τ in (0 : ℝ)..t, (σ τ).2),
   v₀ + (∫ τ in (0 : ℝ)..t, accel ((σ τ).1)))

def IsGlobalHistory (accel : ℝ → ℝ) (q₀ v₀ : ℝ) (σ : PhaseHistory) : Prop :=
  trajectoryOperator accel q₀ v₀ σ = σ

theorem trajectoryOperator_initial_state (accel : ℝ → ℝ)
    (q₀ v₀ : ℝ) (σ : PhaseHistory) :
    trajectoryOperator accel q₀ v₀ σ 0 = (q₀, v₀) := by
  simp [trajectoryOperator]

theorem global_history_has_initial_data (accel : ℝ → ℝ)
    (q₀ v₀ : ℝ) (σ : PhaseHistory)
    (hσ : IsGlobalHistory accel q₀ v₀ σ) :
    σ 0 = (q₀, v₀) := by
  have h := congrFun hσ 0
  simpa [IsGlobalHistory, trajectoryOperator_initial_state] using h.symm

/-- Coordinatewise Newtonian `n`-body motion as a differentiable phase history.
    The second derivative equation uses the exact internal pair-force sum. -/
structure NewtonianTrajectory (n : ℕ) (G : ℝ) (mass : Fin n → ℝ) where
  mass_pos : ∀ i, 0 < mass i
  position : ℝ → Fin n → Vec3
  velocity : ℝ → Fin n → Vec3
  no_collisions : ∀ (t : ℝ) (i j : Fin n), i ≠ j → position t i ≠ position t j
  position_hasDeriv : ∀ (t : ℝ) (i : Fin n) (k : Fin 3),
    HasDerivAt (fun τ => position τ i k) (velocity t i k) t
  velocity_hasDeriv : ∀ (t : ℝ) (i : Fin n) (k : Fin 3),
    HasDerivAt (fun τ => velocity τ i k)
      ((mass i)⁻¹ * netInternalForce G mass (position t) i k) t

/-- Acceleration field prescribed by the Newtonian pair-force equation. -/
def newtonianAcceleration {n : ℕ} (G : ℝ) (mass : Fin n → ℝ)
    (position : Fin n → Vec3) (i : Fin n) : Vec3 :=
  scale3 ((mass i)⁻¹) (netInternalForce G mass position i)

/-- The mass-weighted accelerations sum to zero: the center of mass has no
    acceleration from internal Newtonian forces alone. -/
theorem center_of_mass_acceleration_zero {n : ℕ} (G : ℝ)
    (mass : Fin n → ℝ) (hmass : ∀ i, 0 < mass i)
    (position : Fin n → Vec3) :
    (∑ i : Fin n, scale3 (mass i)
      (newtonianAcceleration G mass position i)) = fun _ => 0 := by
  classical
  ext k
  simp only [Finset.sum_apply, scale3, newtonianAcceleration]
  calc
    (∑ i : Fin n, mass i *
        ((mass i)⁻¹ * netInternalForce G mass position i k)) =
        ∑ i : Fin n, netInternalForce G mass position i k := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm : mass i ≠ 0 := (hmass i).ne'
      rw [show mass i * ((mass i)⁻¹ * netInternalForce G mass position i k) =
        (mass i * (mass i)⁻¹) * netInternalForce G mass position i k by ring]
      rw [mul_inv_cancel₀ hm, one_mul]
    _ = 0 := by
      have h := congrFun (total_internal_force_zero G mass position) k
      simpa using h

/-! ### E. Dimension-four SIC Gram inversion and probability normalization -/

abbrev SICIndex := Fin 16

/-- The dimension-four SIC Gram matrix: diagonal `1`, off-diagonal `1/5`. -/
def sicGramEntry (i j : SICIndex) : ℚ :=
  if i = j then 1 else 1 / 5

/-- Its action, using `G = (4/5) I + (1/5) J`. -/
def sicGramAction (c : SICIndex → ℚ) (i : SICIndex) : ℚ :=
  (4 / 5) * c i + (1 / 5) * (∑ j : SICIndex, c j)

/-- The dual coefficient for normalized SIC probabilities in dimension four. -/
def sicNormalizedCoefficient (p : SICIndex → ℚ) (i : SICIndex) : ℚ :=
  5 * p i - 1 / 4

/-- The Gram inverse is exact when the coefficient vector has total mass one. -/
theorem sicGramEntry_decomposition (i j : SICIndex) :
    sicGramEntry i j = (4 / 5) * (if i = j then 1 else 0) + 1 / 5 := by
  unfold sicGramEntry
  split_ifs <;> norm_num

theorem sic_gram_reconstruction (p c : SICIndex → ℚ) (i : SICIndex)
    (hTotal : (∑ j : SICIndex, c j) = 1)
    (hPoint : c i = sicNormalizedCoefficient p i) :
    sicGramAction c i = 4 * p i := by
  unfold sicGramAction sicNormalizedCoefficient at *
  rw [hTotal, hPoint]
  ring

theorem sic_normalized_coefficients_total (p : SICIndex → ℚ)
    (hp : (∑ i : SICIndex, p i) = 1) :
    (∑ i : SICIndex, sicNormalizedCoefficient p i) = 1 := by
  unfold sicNormalizedCoefficient
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : (∑ _i : SICIndex, (1 / 4 : ℚ)) = 4 := by
    norm_num
  rw [hp, hconst]
  norm_num

theorem sic_normalized_reconstruction (p : SICIndex → ℚ)
    (hp : (∑ i : SICIndex, p i) = 1) (i : SICIndex) :
    sicGramAction (sicNormalizedCoefficient p) i = 4 * p i := by
  apply sic_gram_reconstruction p (sicNormalizedCoefficient p) i
  · exact sic_normalized_coefficients_total p hp
  · rfl

/-- For trace probabilities `xᵢ = Tr(ρ Πᵢ)`, the sum is `4`, not `1`. -/
def sicTraceCoefficient (x : SICIndex → ℚ) (i : SICIndex) : ℚ :=
  (5 / 4) * x i - 1 / 4

theorem sic_probability_normalization_correction (x : SICIndex → ℚ)
    (i : SICIndex) :
    sicNormalizedCoefficient (fun j => x j / 4) i = sicTraceCoefficient x i := by
  simp [sicNormalizedCoefficient, sicTraceCoefficient]
  ring

theorem sic_trace_coefficients_total (x : SICIndex → ℚ)
    (hx : (∑ i : SICIndex, x i) = 4) :
    (∑ i : SICIndex, sicTraceCoefficient x i) = 1 := by
  unfold sicTraceCoefficient
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : (∑ _i : SICIndex, (1 / 4 : ℚ)) = 4 := by
    norm_num
  rw [hx, hconst]
  norm_num

theorem sic_trace_reconstruction_normalized (x : SICIndex → ℚ)
    (hx : (∑ i : SICIndex, x i) = 4) (i : SICIndex) :
    sicGramAction (sicTraceCoefficient x) i = x i := by
  have hPoint : sicTraceCoefficient x i =
      sicNormalizedCoefficient (fun j => x j / 4) i := by
    rw [sic_probability_normalization_correction]
  have h := sic_gram_reconstruction (fun j => x j / 4)
    (sicTraceCoefficient x) i (sic_trace_coefficients_total x hx) hPoint
  have hscale : 4 * (x i / 4) = x i := by ring
  rw [hscale] at h
  exact h

theorem sic_trace_gram_reconstruction (x c : SICIndex → ℚ) (i : SICIndex)
    (hTotal : (∑ j : SICIndex, c j) = 1)
    (hPoint : c i = sicTraceCoefficient x i) :
    sicGramAction c i = x i := by
  have h := sic_gram_reconstruction (fun j => x j / 4) c i hTotal
    (by rw [hPoint, sic_probability_normalization_correction])
  have hx : 4 * (x i / 4) = x i := by ring
  rw [hx] at h
  exact h

/-- Index set for the `d²` outcomes of a dimension-`d` SIC. -/
abbrev GeneralSICIndex (d : ℕ) := Fin (d ^ 2)

/-- The normalized SIC overlap matrix has diagonal `1` and off-diagonal
    `1/(d+1)`. -/
def generalSICGramEntry (d : ℕ) (i j : GeneralSICIndex d) : ℚ :=
  if i = j then 1 else 1 / ((d : ℚ) + 1)

theorem general_sic_gram_diagonal (d : ℕ) (i : GeneralSICIndex d) :
    generalSICGramEntry d i i = 1 := by
  simp [generalSICGramEntry]

theorem general_sic_gram_off_diagonal (d : ℕ)
    (i j : GeneralSICIndex d) (h : i ≠ j) :
    generalSICGramEntry d i j = 1 / ((d : ℚ) + 1) := by
  simp [generalSICGramEntry, h]

/-- Coefficients in the SIC reconstruction formula when `p` is the normalized
    probability `Tr(ρ Πᵢ)/d`, so `∑ pᵢ = 1`. -/
def generalSICCoefficient (d : ℕ) (p : GeneralSICIndex d → ℚ)
    (i : GeneralSICIndex d) : ℚ :=
  ((d : ℚ) + 1) * p i - 1 / (d : ℚ)

/-- The Gram action associated with diagonal overlap `1` and off-diagonal
    overlap `1/(d+1)`. -/
def generalSICGramAction (d : ℕ) (c : GeneralSICIndex d → ℚ)
    (i : GeneralSICIndex d) : ℚ :=
  ((d : ℚ) * c i + ∑ j : GeneralSICIndex d, c j) / ((d : ℚ) + 1)

theorem general_sic_coefficients_total (d : ℕ) (hd : 0 < d)
    (p : GeneralSICIndex d → ℚ) (hp : (∑ i, p i) = 1) :
    (∑ i : GeneralSICIndex d, generalSICCoefficient d p i) = 1 := by
  classical
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hconst :
      (∑ _i : GeneralSICIndex d, (1 / (d : ℚ))) = (d : ℚ) := by
    have hcard :
        (∑ _i : GeneralSICIndex d, (1 / (d : ℚ))) =
          (Fintype.card (GeneralSICIndex d) : ℚ) * (1 / (d : ℚ)) := by
      simp
    rw [hcard]
    simp [GeneralSICIndex, Fintype.card_fin, Nat.cast_pow]
    field_simp [hdq]
    <;> ring
  unfold generalSICCoefficient
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hconst]
  ring

theorem general_sic_normalized_reconstruction (d : ℕ) (hd : 0 < d)
    (p : GeneralSICIndex d → ℚ) (hp : (∑ i, p i) = 1)
    (i : GeneralSICIndex d) :
    generalSICGramAction d (generalSICCoefficient d p) i =
      (d : ℚ) * p i := by
  have htotal := general_sic_coefficients_total d hd p hp
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
  unfold generalSICGramAction
  rw [htotal]
  simp only [generalSICCoefficient]
  field_simp [hdq, hd1]
  <;> ring

/-! ### F. Discrete gauge transport, plaquette holonomy, and covariance -/

variable {Vertex : Type*} {GaugeGroup : Type*} [Group GaugeGroup]

/-- Edge transport from source `u` to target `v`. -/
def edgeGaugeTransform (g : Vertex → GaugeGroup)
    (A : Vertex → Vertex → GaugeGroup) (u v : Vertex) : GaugeGroup :=
  g v * A u v * (g u)⁻¹

/-- Oriented holonomy around `a → b → c → d → a`. -/
def plaquetteHolonomy (A : Vertex → Vertex → GaugeGroup)
    (a b c d : Vertex) : GaugeGroup :=
  A d a * A c d * A b c * A a b

theorem plaquette_holonomy_gauge_covariant
    (g : Vertex → GaugeGroup) (A : Vertex → Vertex → GaugeGroup)
    (a b c d : Vertex) :
    plaquetteHolonomy (edgeGaugeTransform g A) a b c d =
      g a * plaquetteHolonomy A a b c d * (g a)⁻¹ := by
  simp [plaquetteHolonomy, edgeGaugeTransform, mul_assoc]

/-- A closed-loop holonomy is gauge invariant up to conjugation. -/
theorem plaquette_holonomy_conjugacy_invariant
    (g : Vertex → GaugeGroup) (A : Vertex → Vertex → GaugeGroup)
    (a b c d : Vertex) :
    ∃ h : GaugeGroup,
      plaquetteHolonomy (edgeGaugeTransform g A) a b c d =
        h * plaquetteHolonomy A a b c d * h⁻¹ := by
  exact ⟨g a, plaquette_holonomy_gauge_covariant g A a b c d⟩

/-! ### G. Bianchi identity as the Jacobi identity for covariant operators -/

/-- The commutator in an associative ring of operators. -/
def commutator {A : Type*} [Ring A] (x y : A) : A := x * y - y * x

theorem commutator_jacobi {A : Type*} [Ring A] (x y z : A) :
    commutator x (commutator y z) +
      commutator y (commutator z x) +
      commutator z (commutator x y) = 0 := by
  unfold commutator
  noncomm_ring

/-- Curvature of a family of covariant differential operators. -/
def operatorCurvature {A : Type*} [Ring A]
    (D : Fin 3 → A) (i j : Fin 3) : A :=
  commutator (D i) (D j)

theorem operator_bianchi_identity {A : Type*} [Ring A]
    (D : Fin 3 → A) :
    commutator (D 0) (operatorCurvature D 1 2) +
      commutator (D 1) (operatorCurvature D 2 0) +
      commutator (D 2) (operatorCurvature D 0 1) = 0 := by
  simpa [operatorCurvature] using commutator_jacobi (D 0) (D 1) (D 2)

/-! ### H. Regge deficit and anisotropic Yang--Mills curvature energy -/

/-- Regge deficit angle at a hinge. -/
def reggeDeficit (incidentDihedralAngles : List ℝ) : ℝ :=
  2 * Real.pi - incidentDihedralAngles.sum

def reggeHingeTerm (G area : ℝ) (angles : List ℝ) : ℝ :=
  area * reggeDeficit angles / (8 * Real.pi * G)

def reggeAction (G : ℝ) (hinges : List (ℝ × List ℝ)) : ℝ :=
  (hinges.map fun h => reggeHingeTerm G h.1 h.2).sum

theorem reggeAction_additive (G : ℝ)
    (left right : List (ℝ × List ℝ)) :
    reggeAction G (left ++ right) = reggeAction G left + reggeAction G right := by
  simp [reggeAction, List.map_append]

/-- Three transverse and three mixed curvature components. -/
def transverseEnergy (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (F 1 2) ^ 2 + (F 1 3) ^ 2 + (F 2 3) ^ 2

def mixedEnergy (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (F 0 1) ^ 2 + (F 0 2) ^ 2 + (F 0 3) ^ 2

def anisotropicYangMillsEnergy (gMix gPerp : ℝ)
    (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / 2) * ((gPerp⁻¹) ^ 2 * transverseEnergy F +
    (gMix⁻¹) ^ 2 * mixedEnergy F)

def isotropicYangMillsEnergy (g : ℝ) (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / 2) * (g⁻¹) ^ 2 * (transverseEnergy F + mixedEnergy F)

theorem anisotropic_action_isotropic_limit (g : ℝ)
    (F : Fin 4 → Fin 4 → ℝ) :
    anisotropicYangMillsEnergy g g F = isotropicYangMillsEnergy g F := by
  simp [anisotropicYangMillsEnergy, isotropicYangMillsEnergy]
  ring

/-! ### I. Three-family spectral invariants and exact cubic factorization -/

def spectralP1 (a b c : ℝ) : ℝ := a + b + c

def spectralP2 (a b c : ℝ) : ℝ := a * b + a * c + b * c

def spectralP3 (a b c : ℝ) : ℝ := a * b * c

def spectralCubic (a b c s : ℝ) : ℝ :=
  s ^ 3 - spectralP1 a b c * s ^ 2 +
    spectralP2 a b c * s - spectralP3 a b c

theorem three_mode_spectral_cubic (a b c s : ℝ) :
    spectralCubic a b c s = (s - a) * (s - b) * (s - c) := by
  unfold spectralCubic spectralP1 spectralP2 spectralP3
  ring

/-! ### I. Exceptional-point eigenvectors -/

/-- Eigenvector `(1,η)` for the doublet normal form when `η² = lam`. -/
def exceptionalEigenvector {K : Type*} (η : K) [Zero K] [One K] : Fin 2 → K :=
  fun i => if i.val = 0 then 1 else η

theorem exceptional_doublet_eigenvector {K : Type*} [CommRing K]
    (lam η : K) (hη : η ^ 2 = lam) :
    exceptionalDoublet lam (exceptionalEigenvector η) =
      fun i => η * exceptionalEigenvector η i := by
  funext i
  fin_cases i
  · simp [exceptionalDoublet, exceptionalEigenvector]
  · simpa [exceptionalDoublet, exceptionalEigenvector, pow_two] using hη.symm

/-! ### J. Three-family simultaneous diagonalization and spectral invariants -/

/-- A diagonal operator in a fixed family basis. -/
def diagonalFamilyAction {K : Type*} [Mul K]
    (eigenvalue : Fin 3 → K) (v : Fin 3 → K) : Fin 3 → K :=
  fun i => eigenvalue i * v i

theorem diagonal_family_actions_commute {K : Type*} [CommSemiring K]
    (a b v : Fin 3 → K) :
    diagonalFamilyAction a (diagonalFamilyAction b v) =
      diagonalFamilyAction b (diagonalFamilyAction a v) := by
  funext i
  simp [diagonalFamilyAction, mul_comm, mul_left_comm, mul_assoc]

/-! ### K. Exact Spin(10) even-subset branching and hypercharge multiplicities -/

/-- The five exterior-algebra modes, with the first three in `V₃` and last two in `V₂`. -/
abbrev Mode := Fin 5
abbrev ModeSet := Finset Mode

def modeHypercharge (i : Mode) : ℚ :=
  if i.val < 3 then -(1 / 3) else 1 / 2

def subsetHypercharge (s : ModeSet) : ℚ :=
  ∑ i ∈ s, modeHypercharge i

def chargeFiber (degree : ℕ) (charge : ℚ) : Finset ModeSet :=
  Finset.univ.filter fun s => s.card = degree ∧ subsetHypercharge s = charge

theorem even_five_mode_subsets_have_card_16 :
    (Finset.univ.filter fun s : ModeSet => s.card % 2 = 0).card = 16 := by
  decide

theorem spin10_su5_branching_dimensions :
    (Finset.univ.filter fun s : ModeSet => s.card = 0).card = 1 ∧
    (Finset.univ.filter fun s : ModeSet => s.card = 2).card = 10 ∧
    (Finset.univ.filter fun s : ModeSet => s.card = 4).card = 5 := by
  decide

theorem spin10_standard_model_hypercharge_multiplicities :
    (chargeFiber 0 0).card = 1 ∧
    (chargeFiber 2 (-2 / 3)).card = 3 ∧
    (chargeFiber 2 (1 / 6)).card = 6 ∧
    (chargeFiber 2 1).card = 1 ∧
    (chargeFiber 4 (1 / 3)).card = 3 ∧
    (chargeFiber 4 (-1 / 2)).card = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : chargeFiber 0 0 = {(∅ : ModeSet)} := by
      ext s
      simp only [chargeFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        subsetHypercharge, modeHypercharge]
      fin_cases s <;> simp <;> norm_num <;> decide
    rw [h]
    rfl
  · have h : chargeFiber 2 (-2 / 3) = {{0, 1}, {0, 2}, {1, 2}} := by
      ext s
      simp only [chargeFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        subsetHypercharge, modeHypercharge]
      fin_cases s <;> simp <;> norm_num <;> decide
    rw [h]
    rfl
  · have h : chargeFiber 2 (1 / 6) =
        {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}} := by
      ext s
      simp only [chargeFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        subsetHypercharge, modeHypercharge]
      fin_cases s <;> simp <;> norm_num <;> decide
    rw [h]
    rfl
  · have h : chargeFiber 2 1 = {{3, 4}} := by
      ext s
      simp only [chargeFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        subsetHypercharge, modeHypercharge]
      fin_cases s <;> simp <;> norm_num <;> decide
    rw [h]
    rfl
  · have h : chargeFiber 4 (1 / 3) =
        {Finset.univ \ {0}, Finset.univ \ {1}, Finset.univ \ {2}} := by
      ext s
      simp only [chargeFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        subsetHypercharge, modeHypercharge]
      fin_cases s <;> simp <;> norm_num <;> decide
    rw [h]
    rfl
  · have h : chargeFiber 4 (-1 / 2) =
        {Finset.univ \ {3}, Finset.univ \ {4}} := by
      ext s
      simp only [chargeFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        subsetHypercharge, modeHypercharge]
      fin_cases s <;> simp <;> norm_num <;> decide
    rw [h]
    rfl

end

/-! ### L. Refinement thermodynamics: exact multiplicity of support fibers -/

namespace Refinement

/-- A length-`n` configuration in the four-state support core. -/
abbrev CoreConfig (n : ℕ) := Fin n → BoolCore

/-- A length-`n` configuration in the full sixteen-state carrier. -/
abbrev FullConfig (n : ℕ) := Fin n → TrilatticeState

/-- The number of realization choices above one support pair.
    Each active positive or negative support has three realizations. -/
def localMultiplicity (c : BoolCore) : ℕ :=
  (if c.1 then 3 else 1) * (if c.2 then 3 else 1)

def bitWeight (b : Bool) : ℕ := if b then 1 else 0

def coreWeight (c : BoolCore) : ℕ := bitWeight c.1 + bitWeight c.2

def supportWeight {n : ℕ} (c : CoreConfig n) : ℕ :=
  ∑ i : Fin n, coreWeight (c i)

theorem localMultiplicity_eq_three_pow (c : BoolCore) :
    localMultiplicity c = 3 ^ coreWeight c := by
  rcases c with ⟨p, q⟩
  cases p <;> cases q <;> norm_num [localMultiplicity, coreWeight, bitWeight]

theorem supportFiber_card_formula (c : BoolCore) :
    Fintype.card (SupportFiber c) = localMultiplicity c := by
  rcases c with ⟨p, q⟩
  cases p <;> cases q
  · simpa [localMultiplicity] using support_fiber_N
  · simpa [localMultiplicity] using support_fiber_F
  · simpa [localMultiplicity] using support_fiber_T
  · simpa [localMultiplicity] using support_fiber_B

/-- All full-carrier refinements of a fixed length-`n` support pattern. -/
abbrev SupportFiberN {n : ℕ} (c : CoreConfig n) :=
  {x : FullConfig n // ∀ i, support (x i) = c i}

/-- A refinement above a fixed support pattern is independently specified
    by choosing one local realization in each support fiber. -/
def supportFiberNEquiv {n : ℕ} (c : CoreConfig n) :
    SupportFiberN c ≃ ((i : Fin n) → SupportFiber (c i)) where
  toFun x i := ⟨x.1 i, x.2 i⟩
  invFun x := ⟨fun i => (x i).1, fun i => (x i).2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    rfl
  right_inv := by
    intro x
    funext i
    apply Subtype.ext
    rfl

theorem supportFiberN_card_product {n : ℕ} (c : CoreConfig n) :
    Fintype.card (SupportFiberN c) =
      ∏ i : Fin n, localMultiplicity (c i) := by
  classical
  calc
    Fintype.card (SupportFiberN c) =
        Fintype.card ((i : Fin n) → SupportFiber (c i)) :=
      Fintype.card_congr (supportFiberNEquiv c)
    _ = ∏ i : Fin n, Fintype.card (SupportFiber (c i)) := by simp
    _ = ∏ i : Fin n, localMultiplicity (c i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact supportFiber_card_formula (c i)

/-- Product-of-powers identity used for the exact support multiplicity. -/
private theorem prod_three_pow_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, 3 ^ f i) = 3 ^ (∑ i : Fin n, f i) := by
  classical
  have h : ∀ s : Finset (Fin n),
      (∏ i ∈ s, 3 ^ f i) = 3 ^ (∑ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
  simpa using h Finset.univ

/-- The exact `3^w` multiplicity law for an arbitrary support pattern. -/
theorem supportFiberN_card_three_pow {n : ℕ} (c : CoreConfig n) :
    Fintype.card (SupportFiberN c) = 3 ^ supportWeight c := by
  rw [supportFiberN_card_product]
  have hprod :
      (∏ i : Fin n, localMultiplicity (c i)) =
        ∏ i : Fin n, 3 ^ coreWeight (c i) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact localMultiplicity_eq_three_pow (c i)
  rw [hprod]
  exact prod_three_pow_eq_sum (fun i => coreWeight (c i))

/-- The canonical projection from the full refined carrier to the support core. -/
def supportProjectionN {n : ℕ} (x : FullConfig n) : CoreConfig n :=
  fun i => support (x i)

/-- Every full configuration belongs to exactly one support fiber. -/
def supportFiberPartitionEquiv (n : ℕ) :
    (Σ c : CoreConfig n, SupportFiberN c) ≃ FullConfig n where
  toFun x := x.2.1
  invFun x := ⟨supportProjectionN x, ⟨x, by intro i; rfl⟩⟩
  left_inv := by
    rintro ⟨c, ⟨x, hx⟩⟩
    have hc : supportProjectionN x = c := by
      funext i
      exact hx i
    subst c
    rfl
  right_inv := by
    intro x
    rfl

theorem sixteen_state_tensor_refinement_card (n : ℕ) :
    Fintype.card (FullConfig n) = 16 ^ n := by
  classical
  have hstate : Fintype.card TrilatticeState = 16 := by decide
  simp [FullConfig, hstate]

/-- The four independent aggregate occupation coordinates at refinement depth `n`.
    Each coordinate records one of `n+1` possible occupation counts. -/
abbrev PrimitiveGrid (n : ℕ) :=
  Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)

theorem primitive_aggregate_grid_card (n : ℕ) :
    Fintype.card (PrimitiveGrid n) = (n + 1) ^ 4 := by
  simp [PrimitiveGrid, pow_succ, Nat.succ_eq_add_one]
  ring

/-- The source's entropy stationarity factor for the multiplicity
    `Ωₙ(k) = choose(2n,k) * 3^k`. -/
noncomputable def supportEntropyStationarityFactor (p : ℝ) : ℝ :=
  Real.log (3 * (1 - p) / p)

theorem support_entropy_stationary_at_three_quarters :
    supportEntropyStationarityFactor (3 / 4) = 0 := by
  norm_num [supportEntropyStationarityFactor, Real.log_one]

end Refinement


/-! ### M. Independent macrostate counting across the four primitive coordinates -/

namespace TensorThermodynamics

abbrev BitField (n : ℕ) := Fin n → Bool
abbrev TensorCarrier (n : ℕ) := Fin n → FourBits
abbrev CoordinateFields (n : ℕ) := Fin 4 → BitField n

def bitCoordinate (x : FourBits) (a : Fin 4) : Bool :=
  if a.val = 0 then x.x0 else if a.val = 1 then x.x1 else
    if a.val = 2 then x.x2 else x.x3

def packCoordinate (x : Fin 4 → Bool) : FourBits :=
  ⟨x 0, x 1, x 2, x 3⟩

theorem bitCoordinate_pack (x : Fin 4 → Bool) (a : Fin 4) :
    bitCoordinate (packCoordinate x) a = x a := by
  fin_cases a <;> rfl

theorem pack_bitCoordinate (x : FourBits) :
    packCoordinate (fun a => bitCoordinate x a) = x := by
  cases x
  simp [packCoordinate, bitCoordinate]

/-- Reorder an `n`-tuple of four-bit states into four independent Boolean
    coordinate fields. -/
def tensorCoordinateEquiv (n : ℕ) :
    TensorCarrier n ≃ CoordinateFields n where
  toFun x a i := bitCoordinate (x i) a
  invFun x i := packCoordinate (fun a => x a i)
  left_inv := by
    intro x
    funext i
    exact pack_bitCoordinate (x i)
  right_inv := by
    intro x
    funext a
    funext i
    exact bitCoordinate_pack (fun b => x b i) a

/-- Number of occupied sites in one primitive Boolean coordinate. -/
def occupationCount {n : ℕ} (x : BitField n) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- A one-coordinate macrostate with exactly `k` occupied sites. -/
abbrev SingleCoordinateFiber {n : ℕ} (k : ℕ) :=
  {x : BitField n // occupationCount x = k}


/-- Occupied-site subset associated with a Boolean coordinate field. -/
def occupationSupport {n : ℕ} (x : BitField n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

private theorem occupationSupport_of_finset {n : ℕ} (s : Finset (Fin n)) :
    occupationSupport (fun i => decide (i ∈ s)) = s := by
  ext i
  simp [occupationSupport]

/-- A Boolean occupation field is equivalent to its occupied-site subset. -/
def singleCoordinateFinsetEquiv {n : ℕ} (k : ℕ) :
    SingleCoordinateFiber (n := n) k ≃ Set.powersetCard (Fin n) k where
  toFun x := ⟨occupationSupport x.1, by
    rw [Set.powersetCard.mem_iff]
    simpa [occupationCount, occupationSupport] using x.2⟩
  invFun x := ⟨fun i => decide (i ∈ (x : Finset (Fin n))), by
    have hx := x.2
    rw [Set.powersetCard.mem_iff] at hx
    change (occupationSupport (fun i => decide (i ∈ (x : Finset (Fin n))))).card = k
    rw [occupationSupport_of_finset]
    exact hx⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    cases h : x.1 i <;> simp [occupationSupport, h]
  right_inv := by
    intro x
    apply Subtype.ext
    exact occupationSupport_of_finset (x : Finset (Fin n))

theorem single_coordinate_occupation_count_is_binomial {n : ℕ} (k : ℕ) :
    Fintype.card (SingleCoordinateFiber (n := n) k) = Nat.choose n k := by
  calc
    Fintype.card (SingleCoordinateFiber (n := n) k) =
        Fintype.card (Set.powersetCard (Fin n) k) :=
      Fintype.card_congr (singleCoordinateFinsetEquiv k)
    _ = Nat.card (Set.powersetCard (Fin n) k) := by
      rw [Fintype.card_eq_nat_card]
    _ = (Nat.card (Fin n)).choose k := Set.powersetCard.card (Fin n) k
    _ = Nat.choose n k := by simp

/-- The four-coordinate macrostate fiber with prescribed occupation counts. -/
abbrev MacrostateFiber {n : ℕ} (k : Fin 4 → ℕ) :=
  {x : TensorCarrier n //
    ∀ a : Fin 4, occupationCount (fun i => bitCoordinate (x i) a) = k a}

/-- Fixed aggregate occupations are independent across the four primitive
    coordinates; this is the exact finite factorization behind the product
    of four binomial multiplicities. -/
def macrostateFiberEquiv {n : ℕ} (k : Fin 4 → ℕ) :
    MacrostateFiber (n := n) k ≃
      ((a : Fin 4) → SingleCoordinateFiber (n := n) (k a)) where
  toFun x a := ⟨fun i => bitCoordinate (x.1 i) a, x.2 a⟩
  invFun x := ⟨fun i => packCoordinate (fun a => (x a).1 i), by
    intro a
    have hfields :
        (fun i => bitCoordinate (packCoordinate (fun b => (x b).1 i)) a) =
          (x a).1 := by
      funext i
      exact bitCoordinate_pack (fun b => (x b).1 i) a
    simpa [hfields] using (x a).2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    exact pack_bitCoordinate (x.1 i)
  right_inv := by
    intro x
    funext a
    apply Subtype.ext
    funext i
    exact bitCoordinate_pack (fun b => (x b).1 i) a

theorem macrostate_fiber_card_factorization {n : ℕ} (k : Fin 4 → ℕ) :
    Fintype.card (MacrostateFiber (n := n) k) =
      ∏ a : Fin 4, Fintype.card (SingleCoordinateFiber (n := n) (k a)) := by
  classical
  calc
    Fintype.card (MacrostateFiber k) =
        Fintype.card ((a : Fin 4) → SingleCoordinateFiber (k a)) :=
      Fintype.card_congr (macrostateFiberEquiv k)
    _ = ∏ a : Fin 4, Fintype.card (SingleCoordinateFiber (k a)) := by simp


theorem macrostate_fiber_card_binomial_product {n : ℕ} (k : Fin 4 → ℕ) :
    Fintype.card (MacrostateFiber (n := n) k) =
      ∏ a : Fin 4, Nat.choose n (k a) := by
  rw [macrostate_fiber_card_factorization]
  apply Finset.prod_congr rfl
  intro a ha
  exact single_coordinate_occupation_count_is_binomial (n := n) (k a)

/-- Binary Shannon entropy, on the open probability interval. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p) - ((1 - p) * Real.log (1 - p))

/-- The limiting four-coordinate entropy in filtration-independent primitive
    coordinates. -/
noncomputable def primitiveMacrostateEntropy (p : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, binaryEntropy (p a)

theorem binary_entropy_le_log_two (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    binaryEntropy p ≤ Real.log 2 := by
  have hq : 0 < 1 - p := by linarith
  have hlogp : Real.log ((2 * p)⁻¹) = -(Real.log 2 + Real.log p) := by
    rw [Real.log_inv, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
  have hlogq : Real.log ((2 * (1 - p))⁻¹) =
      -(Real.log 2 + Real.log (1 - p)) := by
    rw [Real.log_inv, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hq.ne']
  have hA := Real.log_le_sub_one_of_pos (show 0 < (2 * p)⁻¹ by positivity)
  have hB := Real.log_le_sub_one_of_pos
    (show 0 < (2 * (1 - p))⁻¹ by positivity)
  have hAp := mul_le_mul_of_nonneg_left hA hp.le
  have hBq := mul_le_mul_of_nonneg_left hB hq.le
  have hAalg : p * ((2 * p)⁻¹ - 1) = 1 / 2 - p := by
    field_simp [hp.ne']
    <;> ring
  have hBalg : (1 - p) * ((2 * (1 - p))⁻¹ - 1) = 1 / 2 - (1 - p) := by
    field_simp [hq.ne']
    <;> ring
  have hsum : p * Real.log ((2 * p)⁻¹) +
      (1 - p) * Real.log ((2 * (1 - p))⁻¹) ≤ 0 := by
    calc
      _ ≤ p * ((2 * p)⁻¹ - 1) +
          (1 - p) * ((2 * (1 - p))⁻¹ - 1) := add_le_add hAp hBq
      _ = 0 := by rw [hAalg, hBalg]; ring
  have hidentity : binaryEntropy p - Real.log 2 =
      p * Real.log ((2 * p)⁻¹) +
        (1 - p) * Real.log ((2 * (1 - p))⁻¹) := by
    unfold binaryEntropy
    rw [hlogp, hlogq]
    ring
  linarith

theorem binary_entropy_half : binaryEntropy (1 / 2) = Real.log 2 := by
  unfold binaryEntropy
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hhalf, hlog]
  ring

theorem four_coordinate_entropy_le_log_sixteen (p : Fin 4 → ℝ)
    (hp : ∀ a, 0 < p a ∧ p a < 1) :
    primitiveMacrostateEntropy p ≤ 4 * Real.log 2 := by
  unfold primitiveMacrostateEntropy
  calc
    _ ≤ ∑ a : Fin 4, Real.log 2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact binary_entropy_le_log_two (p a) (hp a).1 (hp a).2
    _ = 4 * Real.log 2 := by simp

theorem four_coordinate_entropy_at_center :
    primitiveMacrostateEntropy (fun _ : Fin 4 => (1 / 2 : ℝ)) =
      4 * Real.log 2 := by
  show (∑ _a : Fin 4, binaryEntropy (1 / 2 : ℝ)) = 4 * Real.log 2
  rw [binary_entropy_half]
  simp

/-- Entropy of the support-retraction multiplicity law
    `Ωₙ(k) = choose(2n,k) * 3^k`, per support slot. -/
noncomputable def supportMultiplicityEntropy (p : ℝ) : ℝ :=
  binaryEntropy p + p * Real.log 3

theorem support_entropy_defect_identity (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    supportMultiplicityEntropy p - Real.log 4 =
      (1 - p) * Real.log ((4 * (1 - p))⁻¹) +
        p * Real.log ((4 * p / 3)⁻¹) := by
  have hq : 0 < 1 - p := by linarith
  have hlogq : Real.log ((4 * (1 - p))⁻¹) =
      -(Real.log 4 + Real.log (1 - p)) := by
    rw [Real.log_inv, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hq.ne']
  have hlogp : Real.log ((4 * p / 3)⁻¹) =
      -(Real.log 4 + Real.log p - Real.log 3) := by
    rw [Real.log_inv, Real.log_div (by positivity : 4 * p ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hp.ne']
  unfold supportMultiplicityEntropy binaryEntropy
  rw [hlogq, hlogp]
  ring

theorem support_multiplicity_entropy_le_log_four (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    supportMultiplicityEntropy p ≤ Real.log 4 := by
  have hq : 0 < 1 - p := by linarith
  have hA := Real.log_le_sub_one_of_pos
    (show 0 < (4 * (1 - p))⁻¹ by positivity)
  have hB := Real.log_le_sub_one_of_pos
    (show 0 < (4 * p / 3)⁻¹ by positivity)
  have hA' := mul_le_mul_of_nonneg_left hA hq.le
  have hB' := mul_le_mul_of_nonneg_left hB hp.le
  have hAalg : (1 - p) * ((4 * (1 - p))⁻¹ - 1) = 1 / 4 - (1 - p) := by
    field_simp [hq.ne']
    <;> ring
  have hBalg : p * ((4 * p / 3)⁻¹ - 1) = 3 / 4 - p := by
    field_simp [hp.ne']
    <;> ring
  have hsum : (1 - p) * Real.log ((4 * (1 - p))⁻¹) +
      p * Real.log ((4 * p / 3)⁻¹) ≤ 0 := by
    calc
      _ ≤ (1 - p) * ((4 * (1 - p))⁻¹ - 1) +
          p * ((4 * p / 3)⁻¹ - 1) := add_le_add hA' hB'
      _ = 0 := by rw [hAalg, hBalg]; ring
  have hdefect := support_entropy_defect_identity p hp hp1
  linarith

theorem support_multiplicity_entropy_maximum :
    supportMultiplicityEntropy (3 / 4) = Real.log 4 := by
  have h := support_entropy_defect_identity (3 / 4)
    (by norm_num) (by norm_num)
  norm_num [Real.log_one] at h
  linarith

theorem tensor_carrier_card (n : ℕ) :
    Fintype.card (TensorCarrier n) = 16 ^ n := by
  classical
  have hbits : Fintype.card FourBits = 16 := by decide
  simp [TensorCarrier, hbits]


end TensorThermodynamics

/-! ### N. Lorentzian filtration geometry: metric operator and eigenspaces -/

namespace Lorentzian

/-- The linear operator associated with `ηq = (1/2)J₄ - I₄`. -/
noncomputable def filtrationMetricOperator (q : Coord4) : Coord4 :=
  let s := coordinateSum4 q / 2
  ⟨s - q.x0, s - q.x1, s - q.x2, s - q.x3⟩

def dot4 (x y : Coord4) : ℝ :=
  x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3

theorem filtration_form_is_metric_pairing (q : Coord4) :
    filtrationLorentz4 q = dot4 q (filtrationMetricOperator q) := by
  simp [filtrationLorentz4, dot4, filtrationMetricOperator,
    coordinateSum4, euclideanSq4]
  ring

/-- The common mode is the `+1` eigenspace of the filtration metric operator. -/
theorem common_mode_metric_eigenvalue (a : ℝ) :
    filtrationMetricOperator ⟨a, a, a, a⟩ = ⟨a, a, a, a⟩ := by
  simp [filtrationMetricOperator, coordinateSum4]
  ring

/-- Every vector in the sum-zero difference space is a `-1` eigenvector. -/
theorem difference_mode_metric_eigenvalue (q : Coord4)
    (h : coordinateSum4 q = 0) :
    filtrationMetricOperator q = ⟨-q.x0, -q.x1, -q.x2, -q.x3⟩ := by
  simp only [filtrationMetricOperator, coordinateSum4] at h ⊢
  rw [h]
  simp

theorem common_mode_timelike (a : ℝ) :
    filtrationLorentz4 ⟨a, a, a, a⟩ = 4 * a ^ 2 := by
  simp [filtrationLorentz4, coordinateSum4, euclideanSq4]
  ring

theorem difference_space_negative_definite (q : Coord4)
    (h : coordinateSum4 q = 0) :
    filtrationLorentz4 q = -euclideanSq4 q := by
  simp [filtrationLorentz4, h]

def futureCausal (x : Coord4) : Prop :=
  0 ≤ x.x0 ∧ 0 ≤ minkowski4 x

theorem future_cone_characterization (x : Coord4) :
    futureCausal x ↔
      0 ≤ x.x0 ∧ x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 ≤ x.x0 ^ 2 := by
  unfold futureCausal minkowski4
  constructor <;> rintro ⟨ht, hq⟩ <;> constructor
  · exact ht
  · nlinarith
  · exact ht
  · nlinarith

theorem all_three_positive_null_directions :
    minkowski4 ⟨1, 1, 0, 0⟩ = 0 ∧
    minkowski4 ⟨1, 0, 1, 0⟩ = 0 ∧
    minkowski4 ⟨1, 0, 0, 1⟩ = 0 := by
  norm_num [minkowski4]

/-- A boost in the first spatial direction, parameterized by a hyperbolic
    pair `(c,s)` satisfying `c²-s²=1`. -/
def lorentzBoost4 (c s : ℝ) (x : Coord4) : Coord4 :=
  ⟨c * x.x0 - s * x.x1, c * x.x1 - s * x.x0, x.x2, x.x3⟩

def minkowskiPair4 (x y : Coord4) : ℝ :=
  x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3

theorem lorentz_boost_preserves_quadratic_form (c s : ℝ)
    (hcs : c ^ 2 - s ^ 2 = 1) (x : Coord4) :
    minkowski4 (lorentzBoost4 c s x) = minkowski4 x := by
  unfold minkowski4 lorentzBoost4
  calc
    (c * x.x0 - s * x.x1) ^ 2 -
        (c * x.x1 - s * x.x0) ^ 2 - x.x2 ^ 2 - x.x3 ^ 2 =
      (c ^ 2 - s ^ 2) * (x.x0 ^ 2 - x.x1 ^ 2) -
        x.x2 ^ 2 - x.x3 ^ 2 := by ring
    _ = x.x0 ^ 2 - x.x1 ^ 2 - x.x2 ^ 2 - x.x3 ^ 2 := by
      rw [hcs]
      ring

theorem lorentz_boost_preserves_bilinear_form (c s : ℝ)
    (hcs : c ^ 2 - s ^ 2 = 1) (x y : Coord4) :
    minkowskiPair4 (lorentzBoost4 c s x) (lorentzBoost4 c s y) =
      minkowskiPair4 x y := by
  unfold minkowskiPair4 lorentzBoost4
  calc
    (c * x.x0 - s * x.x1) * (c * y.x0 - s * y.x1) -
        (c * x.x1 - s * x.x0) * (c * y.x1 - s * y.x0) -
        x.x2 * y.x2 - x.x3 * y.x3 =
      (c ^ 2 - s ^ 2) * (x.x0 * y.x0 - x.x1 * y.x1) -
        x.x2 * y.x2 - x.x3 * y.x3 := by ring
    _ = x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3 := by
      rw [hcs]
      ring

theorem lorentz_boost_preserves_nullity (c s : ℝ)
    (hcs : c ^ 2 - s ^ 2 = 1) (x : Coord4) :
    minkowski4 (lorentzBoost4 c s x) = 0 ↔ minkowski4 x = 0 := by
  rw [lorentz_boost_preserves_quadratic_form c s hcs x]

end Lorentzian

/-! ### O. Variational identities for the discrete gravitational and gauge actions -/

namespace Variational

/-- Exact finite variation of a Regge hinge term under an area increment.
    The coefficient is the hinge deficit divided by `8πG`. -/
theorem regge_hinge_area_variation (G area increment : ℝ)
    (angles : List ℝ) :
    reggeHingeTerm G (area + increment) angles -
        reggeHingeTerm G area angles =
      increment * reggeDeficit angles / (8 * Real.pi * G) := by
  unfold reggeHingeTerm
  ring

/-- Finite-dimensional Schläfli cancellation in the first variation of the
    Regge action: the area-weighted deficit variation drops out when its sum
    vanishes, leaving only deficit times area variation. -/
theorem regge_schlaefli_first_variation_reduction {n : ℕ} (G : ℝ)
    (area areaDot deficit deficitDot : Fin n → ℝ)
    (hSchlaefli : (∑ i : Fin n, area i * deficitDot i) = 0) :
    (∑ i : Fin n,
      (areaDot i * deficit i + area i * deficitDot i) / (8 * Real.pi * G)) =
      ∑ i : Fin n, (areaDot i * deficit i) / (8 * Real.pi * G) := by
  have hvanish :
      (∑ i : Fin n, (area i * deficitDot i) / (8 * Real.pi * G)) = 0 := by
    rw [← Finset.sum_div]
    simp [hSchlaefli]
  calc
    (∑ i : Fin n,
      (areaDot i * deficit i + area i * deficitDot i) / (8 * Real.pi * G)) =
      (∑ i : Fin n, (areaDot i * deficit i) / (8 * Real.pi * G)) +
        ∑ i : Fin n, (area i * deficitDot i) / (8 * Real.pi * G) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i : Fin n, (areaDot i * deficit i) / (8 * Real.pi * G) := by
      rw [hvanish]
      ring

/-- A quadratic curvature component and its exact finite variation. -/
noncomputable def quadraticGaugeDensity (weight curvature : ℝ) : ℝ :=
  weight * curvature ^ 2 / 2

theorem quadratic_gauge_first_variation (weight curvature increment : ℝ) :
    quadraticGaugeDensity weight (curvature + increment) -
        quadraticGaugeDensity weight curvature =
      weight * curvature * increment +
        weight * increment ^ 2 / 2 := by
  unfold quadraticGaugeDensity
  ring

/-- The first-order coefficient in the gauge-action variation. -/
def gaugeEulerCoefficient (weight curvature variation : ℝ) : ℝ :=
  weight * curvature * variation

theorem quadratic_gauge_variation_remainder (weight curvature increment : ℝ) :
    quadraticGaugeDensity weight (curvature + increment) -
      quadraticGaugeDensity weight curvature -
      gaugeEulerCoefficient weight curvature increment =
        weight * increment ^ 2 / 2 := by
  unfold quadraticGaugeDensity gaugeEulerCoefficient
  ring

end Variational

/-! ### P. Fermionic CAR imply the ten-dimensional Clifford anticommutators -/

namespace Fermions

/-- Kronecker delta interpreted in an arbitrary coefficient ring. -/
def operatorDelta {A : Type*} [Ring A] (i j : Fin 5) : A :=
  if i = j then 1 else 0

/-- Algebraic CAR data, including a central square root of `-1` for the
    complex Majorana convention. The anticommutation relations are hypotheses
    on the represented creation and annihilation operators, not extra axioms. -/
structure CARSystem (A : Type*) [Ring A] where
  creation : Fin 5 → A
  annihilation : Fin 5 → A
  imaginary : A
  imaginary_sq : imaginary * imaginary = -1
  imaginary_central : ∀ x : A, imaginary * x = x * imaginary
  creation_creation : ∀ i j,
    creation i * creation j + creation j * creation i = 0
  annihilation_annihilation : ∀ i j,
    annihilation i * annihilation j + annihilation j * annihilation i = 0
  creation_annihilation : ∀ i j,
    creation i * annihilation j + annihilation j * creation i =
      operatorDelta i j

/-- First set of five Majorana generators: `a† + a`. -/
def majoranaX {A : Type*} [Ring A] (C : CARSystem A) (i : Fin 5) : A :=
  C.creation i + C.annihilation i

/-- Second set of five Majorana generators: `i(a† - a)`. -/
def majoranaY {A : Type*} [Ring A] (C : CARSystem A) (i : Fin 5) : A :=
  C.imaginary * (C.creation i - C.annihilation i)

private lemma central_coefficient_pair_mul {A : Type*} [Ring A]
    (z x y : A) (hz : ∀ a : A, z * a = a * z) :
    (z * x) * (z * y) = (z * z) * (x * y) := by
  calc
    (z * x) * (z * y) = z * (x * z) * y := by noncomm_ring
    _ = z * (z * x) * y := by rw [(hz x).symm]
    _ = (z * z) * (x * y) := by noncomm_ring

private lemma central_coefficient_move_left {A : Type*} [Ring A]
    (z x y : A) (hz : ∀ a : A, z * a = a * z) :
    x * (z * y) = z * x * y := by
  calc
    x * (z * y) = x * z * y := by noncomm_ring
    _ = z * x * y := by rw [(hz x).symm]

theorem majoranaX_clifford_relation {A : Type*} [Ring A]
    (C : CARSystem A) (i j : Fin 5) :
    majoranaX C i * majoranaX C j + majoranaX C j * majoranaX C i =
      2 * operatorDelta i j := by
  have hac : C.annihilation i * C.creation j +
      C.creation j * C.annihilation i = operatorDelta i j := by
    calc
      _ = C.creation j * C.annihilation i +
          C.annihilation i * C.creation j := by rw [add_comm]
      _ = operatorDelta j i := C.creation_annihilation j i
      _ = operatorDelta i j := by simp [operatorDelta, eq_comm]
  calc
    _ = (C.creation i * C.creation j + C.creation j * C.creation i) +
        (C.creation i * C.annihilation j + C.annihilation j * C.creation i) +
        (C.annihilation i * C.creation j + C.creation j * C.annihilation i) +
        (C.annihilation i * C.annihilation j + C.annihilation j * C.annihilation i) := by
          simp only [majoranaX]
          noncomm_ring
    _ = operatorDelta i j + operatorDelta i j := by
          rw [C.creation_creation, C.creation_annihilation,
            hac, C.annihilation_annihilation]
          simp
    _ = 2 * operatorDelta i j := by noncomm_ring

private lemma difference_anticommutator {A : Type*} [Ring A]
    (C : CARSystem A) (i j : Fin 5) :
    (C.creation i - C.annihilation i) *
        (C.creation j - C.annihilation j) +
      (C.creation j - C.annihilation j) *
        (C.creation i - C.annihilation i) =
      -(2 * operatorDelta i j) := by
  have hac := C.creation_annihilation i j
  have haa : C.annihilation i * C.creation j +
      C.creation j * C.annihilation i = operatorDelta i j := by
    calc
      _ = C.creation j * C.annihilation i +
          C.annihilation i * C.creation j := by rw [add_comm]
      _ = operatorDelta j i := C.creation_annihilation j i
      _ = operatorDelta i j := by simp [operatorDelta, eq_comm]
  calc
    _ = (C.creation i * C.creation j + C.creation j * C.creation i) -
        (C.creation i * C.annihilation j + C.annihilation j * C.creation i) -
        (C.annihilation i * C.creation j + C.creation j * C.annihilation i) +
        (C.annihilation i * C.annihilation j + C.annihilation j * C.annihilation i) := by
          noncomm_ring
    _ = 0 - operatorDelta i j - operatorDelta i j + 0 := by
          rw [C.creation_creation, hac, haa, C.annihilation_annihilation]
    _ = -(2 * operatorDelta i j) := by noncomm_ring

theorem majoranaY_clifford_relation {A : Type*} [Ring A]
    (C : CARSystem A) (i j : Fin 5) :
    majoranaY C i * majoranaY C j + majoranaY C j * majoranaY C i =
      2 * operatorDelta i j := by
  have h1 := central_coefficient_pair_mul C.imaginary
    (C.creation i - C.annihilation i)
    (C.creation j - C.annihilation j) C.imaginary_central
  have h2 := central_coefficient_pair_mul C.imaginary
    (C.creation j - C.annihilation j)
    (C.creation i - C.annihilation i) C.imaginary_central
  have hdiff := difference_anticommutator C i j
  calc
    _ = (C.imaginary * C.imaginary) *
        ((C.creation i - C.annihilation i) *
          (C.creation j - C.annihilation j) +
         (C.creation j - C.annihilation j) *
          (C.creation i - C.annihilation i)) := by
          simp only [majoranaY]
          rw [h1, h2]
          noncomm_ring
    _ = (-1) * (-(2 * operatorDelta i j)) := by
          rw [C.imaginary_sq, hdiff]
    _ = 2 * operatorDelta i j := by noncomm_ring

private lemma sum_mixed_anticommutator_zero {A : Type*} [Ring A]
    (C : CARSystem A) (i j : Fin 5) :
    (C.creation i + C.annihilation i) *
        (C.creation j - C.annihilation j) +
      (C.creation j - C.annihilation j) *
        (C.creation i + C.annihilation i) = 0 := by
  have hca := C.creation_annihilation i j
  have hac : C.annihilation i * C.creation j +
      C.creation j * C.annihilation i = operatorDelta i j := by
    calc
      _ = C.creation j * C.annihilation i +
          C.annihilation i * C.creation j := by rw [add_comm]
      _ = operatorDelta j i := C.creation_annihilation j i
      _ = operatorDelta i j := by simp [operatorDelta, eq_comm]
  calc
    _ = (C.creation i * C.creation j + C.creation j * C.creation i) -
        (C.creation i * C.annihilation j + C.annihilation j * C.creation i) +
        (C.annihilation i * C.creation j + C.creation j * C.annihilation i) -
        (C.annihilation i * C.annihilation j + C.annihilation j * C.annihilation i) := by
          noncomm_ring
    _ = 0 - operatorDelta i j + operatorDelta i j - 0 := by
          rw [C.creation_creation, hca, hac, C.annihilation_annihilation]
    _ = 0 := by noncomm_ring

theorem mixed_majorana_clifford_relation {A : Type*} [Ring A]
    (C : CARSystem A) (i j : Fin 5) :
    majoranaX C i * majoranaY C j + majoranaY C j * majoranaX C i = 0 := by
  have hmove := central_coefficient_move_left C.imaginary
    (C.creation i + C.annihilation i)
    (C.creation j - C.annihilation j) C.imaginary_central
  have hzero := sum_mixed_anticommutator_zero C i j
  calc
    _ = C.imaginary *
        ((C.creation i + C.annihilation i) *
          (C.creation j - C.annihilation j) +
         (C.creation j - C.annihilation j) *
          (C.creation i + C.annihilation i)) := by
          simp only [majoranaX, majoranaY]
          rw [hmove]
          noncomm_ring
    _ = 0 := by rw [hzero]; simp

end Fermions

/-! ### Q. Canonical five-mode Fock representation and the CAR algebra -/

namespace CanonicalFock

/-- An occupation basis vector is the finite set of occupied modes. -/
abbrev Basis := Finset Mode

/-- A Fock vector is a complex coefficient function on occupation states. -/
abbrev State := Basis → ℂ

/-- Even occupation configurations, i.e. the positive-chirality sector. -/
abbrev EvenBasis := {s : Basis // s.card % 2 = 0}

theorem full_fock_basis_card : Fintype.card Basis = 32 := by
  decide

theorem even_fock_basis_card : Fintype.card EvenBasis = 16 := by
  decide

/-- Read the occupation bit associated with one of the five ordered modes. -/
def bitAt (x : Uroboraeus.FiveBits) (i : Mode) : Bool :=
  if i.val = 0 then x.x0 else
  if i.val = 1 then x.x1 else
  if i.val = 2 then x.x2 else
  if i.val = 3 then x.x3 else x.x4

/-- Encode a five-bit configuration as its occupied-mode finite subset. -/
def bitsToBasis (x : Uroboraeus.FiveBits) : Basis :=
  Finset.univ.filter (fun i => bitAt x i = true)

/-- Decode an occupation subset into its five Boolean mode bits. -/
def basisToBits (s : Basis) : Uroboraeus.FiveBits :=
  ⟨decide ((⟨0, by omega⟩ : Mode) ∈ s),
   decide ((⟨1, by omega⟩ : Mode) ∈ s),
   decide ((⟨2, by omega⟩ : Mode) ∈ s),
   decide ((⟨3, by omega⟩ : Mode) ∈ s),
   decide ((⟨4, by omega⟩ : Mode) ∈ s)⟩

theorem basisToBits_bitsToBasis (x : Uroboraeus.FiveBits) :
    basisToBits (bitsToBasis x) = x := by
  cases x with
  | mk a b c d e =>
      simp [basisToBits, bitsToBasis, bitAt]

theorem bitsToBasis_basisToBits (s : Basis) :
    bitsToBasis (basisToBits s) = s := by
  ext i
  fin_cases i <;> simp [bitsToBasis, basisToBits, bitAt]

/-- The parity-completed five-bit carrier is exactly the even occupation
    subset basis of the canonical five-mode Fock space. -/
def evenFiveToBasis (x : Uroboraeus.EvenFive) : EvenBasis :=
  ⟨bitsToBasis x.1, by
    rcases x with ⟨⟨a, b, c, d, e⟩, h⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      (simp only [Uroboraeus.parity4, Uroboraeus.bxor, Uroboraeus.forgetFifth] at h
       try simp at h
       try norm_num [bitsToBasis, bitAt] at *
       try decide)⟩

theorem evenBasisToBits_has_parity (s : EvenBasis) :
    (basisToBits s.1).x4 =
      Uroboraeus.parity4 (Uroboraeus.forgetFifth (basisToBits s.1)) := by
  classical
  rcases s with ⟨s, hs⟩
  fin_cases s <;>
    (simp [basisToBits, Uroboraeus.parity4, Uroboraeus.bxor, Uroboraeus.forgetFifth] at *;
     try decide;
     try exact absurd hs (by decide))

/-- Decode an even occupation subset as a parity-completed five-bit state. -/
def basisToEvenFive (s : EvenBasis) : Uroboraeus.EvenFive :=
  ⟨basisToBits s.1, evenBasisToBits_has_parity s⟩

/-- Canonical basis equivalence between the source's sixteen parity-completed
    states and the even sector of `Λ• ℂ⁵`. -/
def evenFiveFockEquiv : Uroboraeus.EvenFive ≃ EvenBasis where
  toFun := evenFiveToBasis
  invFun := basisToEvenFive
  left_inv := by
    intro x
    apply Subtype.ext
    exact basisToBits_bitsToBasis x.1
  right_inv := by
    intro s
    apply Subtype.ext
    exact bitsToBasis_basisToBits s.1

/-- The original four-bit register identifies canonically with even Fock
    occupation subsets after adjoining its fifth parity-closure bit. -/
def fourBitsFockEquiv : Uroboraeus.FourBits ≃ EvenBasis :=
  Uroboraeus.parityCompletion.trans evenFiveFockEquiv


/-- Identify the native four-coordinate trilattice state with its four-bit
    occupation record. -/
def trilatticeFourBitsEquiv : Uroboraeus.TrilatticeState ≃ Uroboraeus.FourBits where
  toFun s := ⟨s.T, s.F, s.t, s.f⟩
  invFun s := ⟨s.x0, s.x1, s.x2, s.x3⟩
  left_inv := by intro s; cases s; rfl
  right_inv := by intro s; cases s; rfl

/-- The explicit native-state bijection to the positive-chirality Fock basis. -/
def trilatticeFockEquiv : Uroboraeus.TrilatticeState ≃ EvenBasis :=
  trilatticeFourBitsEquiv.trans fourBitsFockEquiv

/-- Jordan--Wigner sign: one minus sign for every occupied mode below `i`. -/
def sign (i : Mode) (s : Basis) : ℂ :=
  (-1 : ℂ) ^ (s.filter (fun j => j < i)).card

/-- Creation on coefficient functions, with the canonical ordered-mode sign. -/
def create (i : Mode) (ψ : State) : State := fun s =>
  if i ∈ s then sign i (s.erase i) * ψ (s.erase i) else 0

/-- Annihilation on coefficient functions, with the canonical ordered-mode sign. -/
def annihilate (i : Mode) (ψ : State) : State := fun s =>
  if i ∉ s then sign i s * ψ (insert i s) else 0

/-- Creation as a complex-linear endomorphism of the full Fock space. -/
def createEnd (i : Mode) : Module.End ℂ State where
  toFun := create i
  map_add' := by
    intro ψ φ
    funext s
    by_cases h : i ∈ s
    · simp [create, h, mul_add]
    · simp [create, h, mul_add]
  map_smul' := by
    intro c ψ
    funext s
    simp [create, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

/-- Annihilation as a complex-linear endomorphism of the full Fock space. -/
def annihilateEnd (i : Mode) : Module.End ℂ State where
  toFun := annihilate i
  map_add' := by
    intro ψ φ
    funext s
    by_cases h : i ∈ s
    · simp [annihilate, h, mul_add]
    · simp [annihilate, h, mul_add]
  map_smul' := by
    intro c ψ
    funext s
    simp [annihilate, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

/-- The coercion out of `createEnd` is the raw creation function. -/
@[simp] lemma coe_createEnd (i : Mode) : ⇑(createEnd i) = create i := rfl

/-- The coercion out of `annihilateEnd` is the raw annihilation function. -/
@[simp] lemma coe_annihilateEnd (i : Mode) : ⇑(annihilateEnd i) = annihilate i := rfl

private theorem negOne_succ (m : ℕ) : (-1 : ℂ) ^ (m + 1) = -(-1 : ℂ) ^ m := by
  rw [pow_succ]
  ring

private theorem negOne_sub_one (n : ℕ) (h : 1 ≤ n) :
    (-1 : ℂ) ^ (n - 1) = -(-1 : ℂ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m from by omega, negOne_succ]
  ring

private theorem sign_sq (i : Mode) (s : Basis) : sign i s * sign i s = 1 := by
  unfold sign
  rw [← pow_add (-1 : ℂ), ← Nat.two_mul, pow_mul,
    show ((-1 : ℂ) ^ 2) = 1 from by norm_num, one_pow]

/-- Sign bookkeeping for two creation operators acting left of `i < j`. -/
private theorem sign_cancel_create_lt (i j : Mode) (s : Basis) (hij : i < j)
    (hi : i ∈ s) (hj : j ∈ s) :
    sign i (s.erase i) * sign j ((s.erase i).erase j) +
      sign j (s.erase j) * sign i ((s.erase j).erase i) = 0 := by
  unfold sign
  have hiFi : i ∉ s.filter (fun k => k < i) :=
    fun h => lt_irrefl i (Finset.mem_filter.mp h).2
  have hjFj : j ∉ s.filter (fun k => k < j) :=
    fun h => lt_irrefl j (Finset.mem_filter.mp h).2
  have hjFi : j ∉ s.filter (fun k => k < i) :=
    fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.2 (le_of_lt hij))
  have hiFj : i ∈ s.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hB1 : 1 ≤ (s.filter (fun k => k < j)).card :=
    Finset.Nonempty.card_pos ⟨i, hiFj⟩
  have e1 : (s.erase i).filter (fun k => k < i) = s.filter (fun k => k < i) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hiFi]
  have e2 : ((s.erase i).erase j).filter (fun k => k < j) =
      (s.filter (fun k => k < j)).erase i := by
    rw [Finset.filter_erase, Finset.filter_erase,
      Finset.erase_eq_of_notMem (a := j)
        (show j ∉ (s.filter (fun k => k < j)).erase i from
          fun h => hjFj (Finset.mem_erase.mp h).2)]
  have e3 : (s.erase j).filter (fun k => k < j) = s.filter (fun k => k < j) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hjFj]
  have e4 : ((s.erase j).erase i).filter (fun k => k < i) = s.filter (fun k => k < i) := by
    rw [Finset.filter_erase, Finset.filter_erase,
      Finset.erase_eq_of_notMem hjFi, Finset.erase_eq_of_notMem hiFi]
  rw [e1, e2, e3, e4, Finset.card_erase_of_mem hiFj]
  rw [negOne_sub_one _ hB1]
  ring

private theorem sign_cancel_create (i j : Mode) (s : Basis) (hij : i ≠ j) (hi : i ∈ s)
    (hj : j ∈ s) :
    sign i (s.erase i) * sign j ((s.erase i).erase j) +
      sign j (s.erase j) * sign i ((s.erase j).erase i) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact sign_cancel_create_lt i j s hlt hi hj
  · have h := sign_cancel_create_lt j i s hgt hj hi
    rwa [add_comm] at h

private theorem sign_cancel_annihilate_lt (i j : Mode) (s : Basis) (hij : i < j)
    (hiN : i ∉ s) (hjN : j ∉ s) :
    sign i s * sign j (insert i s) + sign j s * sign i (insert j s) = 0 := by
  unfold sign
  have e1 : (insert i s).filter (fun k => k < j) =
      insert i (s.filter (fun k => k < j)) := by
    rw [Finset.filter_insert,
      if_pos (show ((fun k => k < j) i) from hij)]
  have e2 : (insert j s).filter (fun k => k < i) = s.filter (fun k => k < i) := by
    rw [Finset.filter_insert,
      if_neg (show ¬((fun k => k < i) j) from not_lt.2 (le_of_lt hij))]
  have hinFj : i ∉ s.filter (fun k => k < j) :=
    fun h => hiN (Finset.mem_filter.mp h).1
  have e0 : s.filter (fun x => x < i) = s.filter (fun k => k < i) := rfl
  have e0' : s.filter (fun x => x < j) = s.filter (fun k => k < j) := rfl
  rw [e0, e0', e1, e2, Finset.card_insert_of_notMem hinFj, negOne_succ]
  ring

private theorem sign_cancel_annihilate (i j : Mode) (s : Basis) (hij : i ≠ j) (hiN : i ∉ s)
    (hjN : j ∉ s) :
    sign i s * sign j (insert i s) + sign j s * sign i (insert j s) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact sign_cancel_annihilate_lt i j s hlt hiN hjN
  · have h := sign_cancel_annihilate_lt j i s hgt hjN hiN
    rwa [add_comm] at h

private theorem sign_cancel_mix_lt (i j : Mode) (s : Basis) (hij : i < j) (hi : i ∈ s)
    (hjN : j ∉ s) :
    sign i (s.erase i) * sign j (s.erase i) +
      sign j s * sign i ((insert j s).erase i) = 0 := by
  unfold sign
  have hiFi : i ∉ s.filter (fun k => k < i) :=
    fun h => lt_irrefl i (Finset.mem_filter.mp h).2
  have hiFj : i ∈ s.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hB1 : 1 ≤ (s.filter (fun k => k < j)).card :=
    Finset.Nonempty.card_pos ⟨i, hiFj⟩
  have e1 : (s.erase i).filter (fun k => k < i) = s.filter (fun k => k < i) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hiFi]
  have e2 : (s.erase i).filter (fun k => k < j) = (s.filter (fun k => k < j)).erase i := by
    rw [Finset.filter_erase]
  have e3 : ((insert j s).erase i).filter (fun k => k < i) = s.filter (fun k => k < i) := by
    rw [Finset.filter_erase, Finset.filter_insert,
      if_neg (show ¬((fun k => k < i) j) from not_lt.2 (le_of_lt hij)),
      Finset.erase_eq_of_notMem hiFi]
  rw [e1, e2, e3, Finset.card_erase_of_mem hiFj]
  rw [negOne_sub_one _ hB1]
  ring

private theorem sign_cancel_mix_gt (i j : Mode) (s : Basis) (hij : j < i) (hi : i ∈ s)
    (hjN : j ∉ s) :
    sign i (s.erase i) * sign j (s.erase i) +
      sign j s * sign i ((insert j s).erase i) = 0 := by
  unfold sign
  have hiFi : i ∉ s.filter (fun k => k < i) :=
    fun h => lt_irrefl i (Finset.mem_filter.mp h).2
  have hiFjN : i ∉ s.filter (fun k => k < j) :=
    fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.2 (le_of_lt hij))
  have hjFiN : j ∉ s.filter (fun k => k < i) :=
    fun h => hjN (Finset.mem_filter.mp h).1
  have e0 : s.filter (fun x => x < j) = s.filter (fun k => k < j) := rfl
  have e1 : (s.erase i).filter (fun k => k < i) = s.filter (fun k => k < i) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hiFi]
  have e2 : (s.erase i).filter (fun k => k < j) = s.filter (fun k => k < j) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hiFjN]
  have e3 : ((insert j s).erase i).filter (fun k => k < i) =
      insert j (s.filter (fun k => k < i)) := by
    rw [Finset.filter_erase, Finset.filter_insert,
      if_pos (show ((fun k => k < i) j) from hij),
      Finset.erase_eq_of_notMem (a := i)
        (show i ∉ insert j (s.filter (fun k => k < i)) from by
          intro hmem
          rcases Finset.mem_insert.mp hmem with he | hm
          · exact lt_irrefl i (he ▸ hij)
          · exact hiFi hm)]
  rw [e0, e1, e2, e3, Finset.card_insert_of_notMem hjFiN, negOne_succ]
  ring

private theorem sign_cancel_mix (i j : Mode) (s : Basis) (hij : i ≠ j) (hi : i ∈ s)
    (hjN : j ∉ s) :
    sign i (s.erase i) * sign j (s.erase i) +
      sign j s * sign i ((insert j s).erase i) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact sign_cancel_mix_lt i j s hlt hi hjN
  · exact sign_cancel_mix_gt i j s hgt hi hjN

/-- Diagonal CAR identity: `aᵢ aᵢ†` acts on a basis vector as its occupation. -/
theorem create_annihilate_same (i : Mode) (ψ : State) (s : Basis) :
    (createEnd i * annihilateEnd i) ψ s = if i ∈ s then ψ s else 0 := by
  by_cases h : i ∈ s
  · rw [if_pos h]
    show create i (annihilate i ψ) s = ψ s
    rw [show create i (annihilate i ψ) s =
          if i ∈ s then sign i (s.erase i) * annihilate i ψ (s.erase i) else 0 from rfl,
      if_pos h,
      show annihilate i ψ (s.erase i) =
          if i ∉ s.erase i then sign i (s.erase i) * ψ (insert i (s.erase i)) else 0 from rfl,
      if_pos (show i ∉ s.erase i from by simp), Finset.insert_erase h]
    linear_combination (ψ s) * sign_sq i (s.erase i)
  · rw [if_neg h]
    show create i (annihilate i ψ) s = 0
    rw [show create i (annihilate i ψ) s =
          if i ∈ s then sign i (s.erase i) * annihilate i ψ (s.erase i) else 0 from rfl,
      if_neg h]

/-- Diagonal CAR identity: `aᵢ† aᵢ` acts on a basis vector as the complement. -/
theorem annihilate_create_same (i : Mode) (ψ : State) (s : Basis) :
    (annihilateEnd i * createEnd i) ψ s = if i ∈ s then 0 else ψ s := by
  by_cases h : i ∈ s
  · rw [if_pos h]
    show annihilate i (create i ψ) s = 0
    rw [show annihilate i (create i ψ) s =
          if i ∉ s then sign i s * create i ψ (insert i s) else 0 from rfl,
      if_neg (not_not.2 h)]
  · rw [if_neg h]
    show annihilate i (create i ψ) s = ψ s
    rw [show annihilate i (create i ψ) s =
          if i ∉ s then sign i s * create i ψ (insert i s) else 0 from rfl,
      if_pos h,
      show create i ψ (insert i s) =
          if i ∈ insert i s then
            sign i ((insert i s).erase i) * ψ ((insert i s).erase i)
          else 0 from rfl,
      if_pos (Finset.mem_insert_self i s), Finset.erase_insert h]
    linear_combination (ψ s) * sign_sq i s

/-- Creation operators anticommute. The proof is a structural case analysis on
    the occupation of the two modes and does not assume the CAR relations. -/
theorem create_create_CAR (i j : Mode) :
    createEnd i * createEnd j + createEnd j * createEnd i = 0 := by
  by_cases hij : i = j
  · subst hij
    apply LinearMap.ext
    intro ψ
    funext s
    by_cases hi : i ∈ s <;>
      simp [Module.End.mul_apply, coe_createEnd, create, hi]
  · apply LinearMap.ext
    intro ψ
    funext s
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [Module.End.mul_apply, coe_createEnd, create, hi, hj, hij, Ne.symm hij]
        have hT : (s.erase i).erase j = (s.erase j).erase i := by
          ext x
          simp only [Finset.mem_erase]
          constructor <;> exact fun h => ⟨h.2.1, h.1, h.2.2⟩
        have hc := sign_cancel_create i j s hij hi hj
        rw [hT] at hc
        rw [hT]
        linear_combination (ψ ((s.erase j).erase i)) * hc
      · simp [Module.End.mul_apply, coe_createEnd, create, hi, hj, hij, Ne.symm hij]
    · by_cases hj : j ∈ s
      · simp [Module.End.mul_apply, coe_createEnd, create, hi, hj, hij, Ne.symm hij]
      · simp [Module.End.mul_apply, coe_createEnd, create, hi, hj, hij, Ne.symm hij]

/-- Annihilation operators anticommute. -/
theorem annihilate_annihilate_CAR (i j : Mode) :
    annihilateEnd i * annihilateEnd j +
      annihilateEnd j * annihilateEnd i = 0 := by
  by_cases hij : i = j
  · subst hij
    apply LinearMap.ext
    intro ψ
    funext s
    by_cases hi : i ∈ s <;>
      simp [Module.End.mul_apply, coe_annihilateEnd, annihilate, hi]
  · apply LinearMap.ext
    intro ψ
    funext s
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [Module.End.mul_apply, coe_annihilateEnd, annihilate, hi, hj, hij, Ne.symm hij]
      · simp [Module.End.mul_apply, coe_annihilateEnd, annihilate, hi, hj, hij, Ne.symm hij]
    · by_cases hj : j ∈ s
      · simp [Module.End.mul_apply, coe_annihilateEnd, annihilate, hi, hj, hij, Ne.symm hij]
      · simp [Module.End.mul_apply, coe_annihilateEnd, annihilate, hi, hj, hij, Ne.symm hij]
        rw [Finset.insert_comm j i s]
        linear_combination (ψ (insert i (insert j s))) *
          sign_cancel_annihilate i j s hij hi hj

/-- The mixed canonical anticommutation relation. -/
theorem create_annihilate_CAR (i j : Mode) :
    createEnd i * annihilateEnd j + annihilateEnd j * createEnd i =
      (if i = j then 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    apply LinearMap.ext
    intro ψ
    funext s
    by_cases h : i ∈ s
    · rw [if_pos rfl, LinearMap.add_apply, Pi.add_apply, create_annihilate_same i ψ s,
        if_pos h, annihilate_create_same i ψ s, if_pos h, Module.End.one_apply]
      ring
    · rw [if_pos rfl, LinearMap.add_apply, Pi.add_apply, create_annihilate_same i ψ s,
        if_neg h, annihilate_create_same i ψ s, if_neg h, Module.End.one_apply]
      ring
  · apply LinearMap.ext
    intro ψ
    funext s
    rw [if_neg hij, LinearMap.zero_apply]
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [Module.End.mul_apply, coe_createEnd, coe_annihilateEnd, create, annihilate,
          hi, hj, hij, Ne.symm hij]
      · simp [Module.End.mul_apply, coe_createEnd, coe_annihilateEnd, create, annihilate,
          hi, hj, hij, Ne.symm hij]
        have hT : insert j (s.erase i) = (insert j s).erase i := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro (hje | ⟨hni, hmem⟩)
            · exact ⟨fun h => hij (h ▸ hje), Or.inl hje⟩
            · exact ⟨hni, Or.inr hmem⟩
          · rintro ⟨hni, hje | hmem⟩
            · exact Or.inl hje
            · exact Or.inr ⟨hni, hmem⟩
        rw [hT]
        linear_combination (ψ ((insert j s).erase i)) * sign_cancel_mix i j s hij hi hj
    · by_cases hj : j ∈ s
      · simp [Module.End.mul_apply, coe_createEnd, coe_annihilateEnd, create, annihilate,
          hi, hj, hij, Ne.symm hij]
      · simp [Module.End.mul_apply, coe_createEnd, coe_annihilateEnd, create, annihilate,
          hi, hj, hij, Ne.symm hij]


/-- The occupation-number observable for mode `i`, namely `aᵢ† aᵢ`. -/
def numberOperator (i : Mode) : Module.End ℂ State :=
  createEnd i * annihilateEnd i

theorem numberOperator_basis_action (i : Mode) (ψ : State) (s : Basis) :
    numberOperator i ψ s = if i ∈ s then ψ s else 0 :=
  create_annihilate_same i ψ s

/-- Each mode occupation operator is an idempotent projection. -/
theorem numberOperator_idempotent (i : Mode) :
    numberOperator i * numberOperator i = numberOperator i := by
  apply LinearMap.ext
  intro ψ
  funext s
  simp only [Module.End.mul_apply, numberOperator_basis_action]
  by_cases hi : i ∈ s <;> simp [hi]

/-- Occupation operators of distinct modes commute (in fact, all occupation
    operators commute, including the equal-index case). -/
theorem numberOperator_commute (i j : Mode) :
    numberOperator i * numberOperator j = numberOperator j * numberOperator i := by
  apply LinearMap.ext
  intro ψ
  funext s
  simp only [Module.End.mul_apply, numberOperator_basis_action]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]

/-- The scalar imaginary unit acting centrally on the Fock endomorphism ring. -/
noncomputable def imaginaryUnit : Module.End ℂ State :=
  Complex.I • (1 : Module.End ℂ State)

theorem imaginaryUnit_sq : imaginaryUnit * imaginaryUnit = (-1 : Module.End ℂ State) := by
  apply LinearMap.ext
  intro ψ
  funext s
  simp only [imaginaryUnit, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [smul_smul]
  have hII : (Complex.I : ℂ) * Complex.I = -1 := by
    rw [← pow_two]; exact Complex.I_sq
  rw [hII]
  simp

theorem imaginaryUnit_central (x : Module.End ℂ State) :
    imaginaryUnit * x = x * imaginaryUnit := by
  apply LinearMap.ext
  intro ψ
  simp only [imaginaryUnit, Module.End.mul_apply, LinearMap.smul_apply]
  exact (map_smul x Complex.I ψ).symm

/-- The concrete five-mode Fock representation supplies the CAR structure used
    by the Clifford derivation above. -/
noncomputable def carSystem : Fermions.CARSystem (Module.End ℂ State) where
  creation := createEnd
  annihilation := annihilateEnd
  imaginary := imaginaryUnit
  imaginary_sq := imaginaryUnit_sq
  imaginary_central := imaginaryUnit_central
  creation_creation := create_create_CAR
  annihilation_annihilation := annihilate_annihilate_CAR
  creation_annihilation := create_annihilate_CAR

/-- Consequently the canonical Fock realization has ten Majorana generators
    satisfying the ten-dimensional Clifford anticommutator relations. -/
theorem fock_majorana_X_clifford (i j : Mode) :
    Fermions.majoranaX carSystem i * Fermions.majoranaX carSystem j +
      Fermions.majoranaX carSystem j * Fermions.majoranaX carSystem i =
        2 * Fermions.operatorDelta i j := by
  exact Fermions.majoranaX_clifford_relation carSystem i j

theorem fock_majorana_Y_clifford (i j : Mode) :
    Fermions.majoranaY carSystem i * Fermions.majoranaY carSystem j +
      Fermions.majoranaY carSystem j * Fermions.majoranaY carSystem i =
        2 * Fermions.operatorDelta i j := by
  exact Fermions.majoranaY_clifford_relation carSystem i j

theorem fock_mixed_majorana_clifford (i j : Mode) :
    Fermions.majoranaX carSystem i * Fermions.majoranaY carSystem j +
      Fermions.majoranaY carSystem j * Fermions.majoranaX carSystem i = 0 := by
  exact Fermions.mixed_majorana_clifford_relation carSystem i j


/-- The occupation-number parity operator on the full Fock space. -/
def paritySign (s : Basis) : ℂ :=
  if s.card % 2 = 0 then 1 else -1

def parityEnd : Module.End ℂ State where
  toFun := fun ψ s => paritySign s * ψ s
  map_add' := by
    intro ψ φ
    funext s
    simp [mul_add]
  map_smul' := by
    intro c ψ
    funext s
    simp [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

theorem parity_involutive : parityEnd * parityEnd = 1 := by
  classical
  ext ψ s
  fin_cases s <;> norm_num [parityEnd, paritySign]


/-- The even-parity eigenspace of the fermion-parity operator. -/
def evenSubmodule : Submodule ℂ State where
  carrier := {ψ | parityEnd ψ = ψ}
  zero_mem' := by simp
  add_mem' := by
    intro ψ φ hψ hφ
    simp only [Set.mem_setOf_eq] at hψ hφ ⊢
    rw [map_add, hψ, hφ]
  smul_mem' := by
    intro c ψ hψ
    simp only [Set.mem_setOf_eq] at hψ ⊢
    rw [map_smul, hψ]

/-- Extend coefficients on the even occupation basis by zero on odd states. -/
def evenExtend (v : EvenBasis → ℂ) : State := fun s =>
  if h : s.card % 2 = 0 then v ⟨s, h⟩ else 0

theorem evenExtend_fixed (v : EvenBasis → ℂ) :
    parityEnd (evenExtend v) = evenExtend v := by
  funext s
  by_cases h : s.card % 2 = 0 <;>
    simp [parityEnd, paritySign, evenExtend, h]

/-- The positive-chirality subspace is exactly the coefficient space on even
    five-mode occupation configurations. -/
def evenSectorEquiv : (EvenBasis → ℂ) ≃ₗ[ℂ] evenSubmodule where
  toFun v := ⟨evenExtend v, evenExtend_fixed v⟩
  invFun ψ := fun s => ψ.1 s.1
  left_inv := by
    intro v
    funext s
    simp only [evenExtend, dif_pos s.2]
  right_inv := by
    intro ψ
    apply Subtype.ext
    funext s
    by_cases h : s.card % 2 = 0
    · simp [evenExtend, h]
    · have hfix := congrFun ψ.2 s
      simp [parityEnd, paritySign, h] at hfix
      have hzero : ψ.1 s = 0 := by
        have htwo : (2 : ℂ) * ψ.1 s = 0 := by
          calc (2 : ℂ) * ψ.1 s = ψ.1 s + ψ.1 s := two_mul _
            _ = -ψ.1 s + ψ.1 s := by rw [hfix]
            _ = 0 := by exact neg_add_cancel _
        rcases mul_eq_zero.mp htwo with h2 | hz
        · norm_num at h2
        · exact hz
      simp [evenExtend, h, hzero]
  map_add' := by
    intro v w
    apply Subtype.ext
    funext s
    by_cases h : s.card % 2 = 0 <;> simp [evenExtend, h]
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext s
    by_cases h : s.card % 2 = 0 <;>
      simp [evenExtend, h, smul_eq_mul]

/-- Every single creation operator reverses fermion parity. -/
theorem parity_anticommutes_creation (i : Mode) :
    parityEnd * createEnd i + createEnd i * parityEnd = 0 := by
  classical
  ext ψ s
  fin_cases i <;> fin_cases s <;>
    simp [parityEnd, paritySign, createEnd, create, sign] <;> ring

/-- Every single annihilation operator reverses fermion parity. -/
theorem parity_anticommutes_annihilation (i : Mode) :
    parityEnd * annihilateEnd i + annihilateEnd i * parityEnd = 0 := by
  classical
  ext ψ s
  fin_cases i <;> fin_cases s <;>
    simp [parityEnd, paritySign, annihilateEnd, annihilate, sign] <;> ring

/-- Fermion parity anticommutes with each of the ten Majorana generators. -/
theorem parity_anticommutes_majoranaX (i : Mode) :
    parityEnd * Fermions.majoranaX carSystem i +
      Fermions.majoranaX carSystem i * parityEnd = 0 := by
  have hC := parity_anticommutes_creation i
  have hA := parity_anticommutes_annihilation i
  change parityEnd * (createEnd i + annihilateEnd i) +
    (createEnd i + annihilateEnd i) * parityEnd = 0
  calc
    _ = (parityEnd * createEnd i + createEnd i * parityEnd) +
        (parityEnd * annihilateEnd i + annihilateEnd i * parityEnd) := by
          noncomm_ring
    _ = 0 := by rw [hC, hA]; simp

theorem parity_anticommutes_majoranaY (i : Mode) :
    parityEnd * Fermions.majoranaY carSystem i +
      Fermions.majoranaY carSystem i * parityEnd = 0 := by
  have hC := parity_anticommutes_creation i
  have hA := parity_anticommutes_annihilation i
  have hD : parityEnd * (createEnd i - annihilateEnd i) +
      (createEnd i - annihilateEnd i) * parityEnd = 0 := by
    calc
      _ = (parityEnd * createEnd i + createEnd i * parityEnd) -
          (parityEnd * annihilateEnd i + annihilateEnd i * parityEnd) := by
            simp only [mul_sub, sub_mul, mul_assoc]
            abel
      _ = 0 := by rw [hC, hA]; simp
  have hPI : parityEnd * imaginaryUnit = imaginaryUnit * parityEnd :=
    (imaginaryUnit_central parityEnd).symm
  change parityEnd * (imaginaryUnit * (createEnd i - annihilateEnd i)) +
    (imaginaryUnit * (createEnd i - annihilateEnd i)) * parityEnd = 0
  calc
    _ = (parityEnd * imaginaryUnit) * (createEnd i - annihilateEnd i) +
        imaginaryUnit * ((createEnd i - annihilateEnd i) * parityEnd) := by
          noncomm_ring
    _ = (imaginaryUnit * parityEnd) * (createEnd i - annihilateEnd i) +
        imaginaryUnit * ((createEnd i - annihilateEnd i) * parityEnd) := by
          rw [hPI]
    _ = imaginaryUnit * (parityEnd * (createEnd i - annihilateEnd i) +
        (createEnd i - annihilateEnd i) * parityEnd) := by
          noncomm_ring
    _ = 0 := by rw [hD]; simp

/-- General algebraic fact: an operator commuting with the product of two
    parity-odd operators preserves the parity grading. -/
theorem parity_commutes_with_product {A : Type*} [Ring A]
    (P a b : A) (ha : P * a + a * P = 0)
    (hb : P * b + b * P = 0) :
    P * (a * b) = (a * b) * P := by
  have h1 : P * a = -(a * P) := by
    calc
      P * a = (P * a + a * P) - a * P := by noncomm_ring
      _ = -(a * P) := by rw [ha]; noncomm_ring
  have h2 : P * b = -(b * P) := by
    calc
      P * b = (P * b + b * P) - b * P := by noncomm_ring
      _ = -(b * P) := by rw [hb]; noncomm_ring
  calc
    P * (a * b) = (P * a) * b := by rw [← mul_assoc]
    _ = (-(a * P)) * b := by rw [h1]
    _ = -(a * (P * b)) := by noncomm_ring
    _ = -(a * (-(b * P))) := by rw [h2]
    _ = (a * b) * P := by noncomm_ring


/-- The ten Majorana generators, with indices `0..4` for X and `5..9` for Y. -/
noncomputable def majorana (a : Fin 10) : Module.End ℂ State :=
  if h : a.val < 5 then
    Fermions.majoranaX carSystem ⟨a.val, h⟩
  else
    Fermions.majoranaY carSystem ⟨a.val - 5, by omega⟩

theorem parity_anticommutes_majorana (a : Fin 10) :
    parityEnd * majorana a + majorana a * parityEnd = 0 := by
  by_cases h : a.val < 5
  · simp [majorana, h]
    exact parity_anticommutes_majoranaX ⟨a.val, h⟩
  · have h' : 5 ≤ a.val := Nat.le_of_not_gt h
    simp [majorana, h]
    exact parity_anticommutes_majoranaY ⟨a.val - 5, by omega⟩

/-- Every product of two Majorana generators commutes with fermion parity. -/
theorem parity_commutes_with_majorana_bivector (a b : Fin 10) :
    parityEnd * (majorana a * majorana b) =
      (majorana a * majorana b) * parityEnd := by
  exact parity_commutes_with_product parityEnd (majorana a) (majorana b)
    (parity_anticommutes_majorana a) (parity_anticommutes_majorana b)


/-- Every Clifford bivector preserves the positive-chirality/even-parity sector. -/
theorem majorana_bivector_preserves_evenSector (a b : Fin 10)
    (ψ : State) (hψ : parityEnd ψ = ψ) :
    parityEnd ((majorana a * majorana b) ψ) =
      (majorana a * majorana b) ψ := by
  have h := congrArg (fun T : Module.End ℂ State => T ψ)
    (parity_commutes_with_majorana_bivector a b)
  simpa [hψ] using h

/-- In submodule form, the even Clifford generators act internally on the
    sixteen-mode positive-chirality sector. -/
theorem majorana_bivector_stable (a b : Fin 10) (ψ : State)
    (hψ : ψ ∈ evenSubmodule) :
    (majorana a * majorana b) ψ ∈ evenSubmodule := by
  change parityEnd ψ = ψ at hψ
  change parityEnd ((majorana a * majorana b) ψ) =
    (majorana a * majorana b) ψ
  exact majorana_bivector_preserves_evenSector a b ψ hψ


/-! ## The complete ten-generator Clifford algebra and its Spin brackets -/

/-- The represented Clifford bivector `Σₐᵦ = (1/4)[γₐ,γᵦ]`. -/
noncomputable def spinBivector (a b : Fin 10) : Module.End ℂ State :=
  (1 / 4 : ℂ) • commutator (majorana a) (majorana b)

/-- Kronecker delta on the ten real Clifford directions, represented as a
    complex scalar. -/
def cliffordDelta (a b : Fin 10) : ℂ := if a = b then 1 else 0

theorem cliffordDelta_comm (a b : Fin 10) :
    cliffordDelta a b = cliffordDelta b a := by simp [cliffordDelta, eq_comm]

/-- The natural-number two in the endomorphism ring coincides with the
    complex two acting by scalar multiplication. -/
theorem natCast_two_eq_smul :
    ((2 : ℕ) : Module.End ℂ State) =
      ((2 : ℂ)) • (1 : Module.End ℂ State) := by
  apply LinearMap.ext
  intro ψ
  funext s
  simp

/-- The ten concrete Majorana operators satisfy the full Clifford relation,
    including the mixed `X/Y` directions. -/
theorem majorana_clifford_relation (a b : Fin 10) :
    majorana a * majorana b + majorana b * majorana a =
      (2 * cliffordDelta a b) • (1 : Module.End ℂ State) := by
  by_cases ha : a.val < 5
  · by_cases hb : b.val < 5
    · have hA : majorana a = Fermions.majoranaX carSystem ⟨a.val, ha⟩ := by
        simp [majorana, ha]
      have hB : majorana b = Fermions.majoranaX carSystem ⟨b.val, hb⟩ := by
        simp [majorana, hb]
      by_cases hab : a = b
      · subst hab
        rw [hA, fock_majorana_X_clifford ⟨a.val, ha⟩ ⟨a.val, ha⟩]
        simp [Fermions.operatorDelta, cliffordDelta]
        exact natCast_two_eq_smul
      · have hne : (⟨a.val, ha⟩ : Fin 5) ≠ ⟨b.val, hb⟩ := by
          intro h
          injection h with hval
          exact hab (Fin.ext hval)
        rw [hA, hB, fock_majorana_X_clifford ⟨a.val, ha⟩ ⟨b.val, hb⟩]
        simp [Fermions.operatorDelta, cliffordDelta, hab, hne]
    · have hA : majorana a = Fermions.majoranaX carSystem ⟨a.val, ha⟩ := by
        simp [majorana, ha]
      have hB : majorana b = Fermions.majoranaY carSystem ⟨b.val - 5, by omega⟩ := by
        simp [majorana, hb]
      have hne : a ≠ b := by
        intro h
        have hv := congrArg Fin.val h
        omega
      rw [hA, hB, show cliffordDelta a b = 0 from if_neg hne]
      simp only [mul_zero, zero_smul]
      exact fock_mixed_majorana_clifford ⟨a.val, ha⟩ ⟨b.val - 5, by omega⟩
  · by_cases hb : b.val < 5
    · have hA : majorana a = Fermions.majoranaY carSystem ⟨a.val - 5, by omega⟩ := by
        simp [majorana, ha]
      have hB : majorana b = Fermions.majoranaX carSystem ⟨b.val, hb⟩ := by
        simp [majorana, hb]
      have hne : a ≠ b := by
        intro h
        have hv := congrArg Fin.val h
        omega
      have h := fock_mixed_majorana_clifford ⟨b.val, hb⟩ ⟨a.val - 5, by omega⟩
      rw [hA, hB, show cliffordDelta a b = 0 from if_neg hne]
      simp only [mul_zero, zero_smul]
      rw [add_comm]
      exact h
    · have hA : majorana a = Fermions.majoranaY carSystem ⟨a.val - 5, by omega⟩ := by
        simp [majorana, ha]
      have hB : majorana b = Fermions.majoranaY carSystem ⟨b.val - 5, by omega⟩ := by
        simp [majorana, hb]
      by_cases hab : a = b
      · subst hab
        rw [hA, fock_majorana_Y_clifford ⟨a.val - 5, by omega⟩ ⟨a.val - 5, by omega⟩]
        simp [Fermions.operatorDelta, cliffordDelta]
        exact natCast_two_eq_smul
      · have hne : (⟨a.val - 5, by omega⟩ : Fin 5) ≠ ⟨b.val - 5, by omega⟩ := by
          intro h
          have hv : a.val - 5 = b.val - 5 := congrArg Fin.val h
          omega
        rw [hA, hB, fock_majorana_Y_clifford ⟨a.val - 5, by omega⟩ ⟨b.val - 5, by omega⟩]
        simp [Fermions.operatorDelta, cliffordDelta, hab, hne]

/-- Ten-dimensional Clifford index of the `X` Majorana generator of mode `i`. -/
def gammaXIndex (i : Mode) : Fin 10 := ⟨i.val, by omega⟩

/-- Ten-dimensional Clifford index of the `Y` Majorana generator of mode `i`. -/
def gammaYIndex (i : Mode) : Fin 10 := ⟨i.val + 5, by omega⟩

/-- Majorana operator `aᵢ + aᵢ†` at its ten-dimensional Clifford index. -/
noncomputable def gammaXMode (i : Mode) : Module.End ℂ State := majorana (gammaXIndex i)

/-- Majorana operator `i(aᵢ† - aᵢ)` at its ten-dimensional Clifford index. -/
noncomputable def gammaYMode (i : Mode) : Module.End ℂ State := majorana (gammaYIndex i)

theorem gammaXMode_eq (i : Mode) :
    gammaXMode i = createEnd i + annihilateEnd i := by
  simp [gammaXMode, gammaXIndex, majorana, Fermions.majoranaX, carSystem]

theorem gammaYMode_eq (i : Mode) :
    gammaYMode i = Complex.I • (createEnd i - annihilateEnd i) := by
  simp [gammaYMode, gammaYIndex, majorana, Fermions.majoranaY, carSystem,
    imaginaryUnit, smul_mul_assoc]

/-- Creation is the positive-frequency linear combination of the two
    Majorana coordinates. -/
theorem createEnd_gamma_formula (i : Mode) :
    createEnd i = (1 / 2 : ℂ) •
      (gammaXMode i - Complex.I • gammaYMode i) := by
  rw [gammaXMode_eq, gammaYMode_eq]
  rw [smul_smul, show ((Complex.I : ℂ) * Complex.I) = -1 from by
    rw [← pow_two]; exact Complex.I_sq]
  simp only [neg_smul, smul_sub, smul_add]
  module

/-- Annihilation is the conjugate linear combination of the same two
    Majorana coordinates. -/
theorem annihilateEnd_gamma_formula (i : Mode) :
    annihilateEnd i = (1 / 2 : ℂ) •
      (gammaXMode i + Complex.I • gammaYMode i) := by
  rw [gammaXMode_eq, gammaYMode_eq]
  rw [smul_smul, show ((Complex.I : ℂ) * Complex.I) = -1 from by
    rw [← pow_two]; exact Complex.I_sq]
  simp only [neg_smul, smul_sub, smul_add]
  module

/-- The `X` and `Y` Clifford indices of every mode are distinct. -/
theorem gammaXIndex_ne_gammaYIndex (i j : Mode) :
    gammaXIndex i ≠ gammaYIndex j := by
  intro h
  have hv := congrArg Fin.val h
  simp [gammaXIndex, gammaYIndex] at hv
  omega

theorem gammaXIndex_injective : Function.Injective gammaXIndex := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [gammaXIndex] at hv
  omega

theorem gammaYIndex_injective : Function.Injective gammaYIndex := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [gammaYIndex] at hv
  omega

/-- Reversing a pair of Majorana generators is exactly the Clifford swap
    relation. -/
theorem majorana_swap (a b : Fin 10) :
    majorana b * majorana a =
      (2 * cliffordDelta a b) • (1 : Module.End ℂ State) -
        majorana a * majorana b := by
  have h := majorana_clifford_relation a b
  calc
    majorana b * majorana a =
        (majorana a * majorana b + majorana b * majorana a) -
          majorana a * majorana b := by noncomm_ring
    _ = (2 * cliffordDelta a b) • (1 : Module.End ℂ State) -
          majorana a * majorana b := by rw [h]

/-- The represented spin generator is one half of the ordered Clifford
    product after removing its scalar part. -/
theorem spinBivector_eq_half_clifford_product (a b : Fin 10) :
    spinBivector a b = (1 / 2 : ℂ) •
      (majorana a * majorana b -
        (cliffordDelta a b) • (1 : Module.End ℂ State)) := by
  unfold spinBivector commutator
  rw [majorana_swap a b]
  module

/-- For distinct Clifford directions, an ordered Majorana product is twice
    the corresponding normalized bivector. -/
theorem majorana_product_eq_two_spinBivector (a b : Fin 10) (hne : a ≠ b) :
    majorana a * majorana b = (2 : ℂ) • spinBivector a b := by
  rw [spinBivector_eq_half_clifford_product]
  have hδ : cliffordDelta a b = 0 := by simp [cliffordDelta, hne]
  rw [hδ]
  simp [smul_smul]

/-- A commutator is a derivation in its second argument. -/
theorem commutator_mul_right_canonical
    (x y z : Module.End ℂ State) :
    commutator x (y * z) =
      commutator x y * z + y * commutator x z := by
  unfold commutator
  simp only [sub_mul, mul_sub, mul_assoc]
  try abel

/-- Scalar factors can be pulled out of either commutator argument. -/
theorem commutator_smul_left_canonical (c : ℂ)
    (x y : Module.End ℂ State) :
    commutator (c • x) y = c • commutator x y := by
  unfold commutator
  calc
    (c • x) * y - y * (c • x) =
        c • (x * y) - c • (y * x) := by
          simp [smul_mul_assoc, mul_smul_comm]
    _ = c • (x * y - y * x) := by rw [smul_sub]

theorem commutator_smul_right_canonical (c : ℂ)
    (x y : Module.End ℂ State) :
    commutator x (c • y) = c • commutator x y := by
  unfold commutator
  calc
    x * (c • y) - (c • y) * x =
        c • (x * y) - c • (y * x) := by
          simp [mul_smul_comm, smul_mul_assoc]
    _ = c • (x * y - y * x) := by rw [smul_sub]

/-- Commutators are additive in the first argument, including subtraction. -/
theorem commutator_sub_left_canonical
    (x y z : Module.End ℂ State) :
    commutator (x - y) z = commutator x z - commutator y z := by
  unfold commutator
  simp only [sub_mul, mul_sub, mul_assoc]
  try abel

/-- Scalar multiples of the identity are central in the endomorphism algebra. -/
theorem commutator_scalar_identity_canonical (c : ℂ)
    (x : Module.End ℂ State) :
    commutator (c • (1 : Module.End ℂ State)) x = 0 := by
  unfold commutator
  simp [smul_mul_assoc, mul_smul_comm]

/-- The identity endomorphism has zero commutator with every operator. -/
theorem commutator_identity_canonical (x : Module.End ℂ State) :
    commutator x (1 : Module.End ℂ State) = 0 := by
  unfold commutator
  simp

/-- Commutators are additive in the second argument, including subtraction. -/
theorem commutator_sub_right_canonical
    (x y z : Module.End ℂ State) :
    commutator x (y - z) = commutator x y - commutator x z := by
  unfold commutator
  simp only [sub_mul, mul_sub, mul_assoc]
  try abel

/-- The commutator of an ordered pair product with a Majorana generator. -/
theorem commutator_majoranaProduct (a b c : Fin 10) :
    commutator (majorana a * majorana b) (majorana c) =
      (2 * cliffordDelta b c) • majorana a -
        (2 * cliffordDelta a c) • majorana b := by
  have hbc : majorana b * majorana c =
      (2 * cliffordDelta b c) • (1 : Module.End ℂ State) -
        majorana c * majorana b := by
    have h := majorana_swap c b
    simpa [cliffordDelta, eq_comm] using h
  have hac : majorana c * majorana a =
      (2 * cliffordDelta a c) • (1 : Module.End ℂ State) -
        majorana a * majorana c := majorana_swap a c
  unfold commutator
  calc
    majorana a * majorana b * majorana c -
        majorana c * (majorana a * majorana b) =
        majorana a * (majorana b * majorana c) -
          (majorana c * majorana a) * majorana b := by noncomm_ring
    _ = majorana a *
          ((2 * cliffordDelta b c) • (1 : Module.End ℂ State) -
            majorana c * majorana b) -
          ((2 * cliffordDelta a c) • (1 : Module.End ℂ State) -
            majorana a * majorana c) * majorana b := by
          rw [hbc, hac]
    _ = (2 * cliffordDelta b c) • majorana a -
          (2 * cliffordDelta a c) • majorana b := by
          simp only [mul_sub, sub_mul, mul_smul_comm,
            smul_mul_assoc, one_mul]
          noncomm_ring

/-- Infinitesimal spin rotations act on the vector representation by the
    standard skew-generator formula. -/
theorem spinBivector_action_majorana (a b c : Fin 10) :
    commutator (spinBivector a b) (majorana c) =
      (cliffordDelta b c) • majorana a -
        (cliffordDelta a c) • majorana b := by
  rw [spinBivector_eq_half_clifford_product]
  rw [commutator_smul_left_canonical, commutator_sub_left_canonical]
  rw [commutator_scalar_identity_canonical]
  rw [commutator_majoranaProduct]
  simp only [smul_sub, smul_smul]
  module

/-- The represented bivectors satisfy the `so(10)` Lie-bracket relations.

    This is the infinitesimal Spin(10) representation on the full Fock space;
    the parity-commutation theorem above restricts it to positive chirality. -/
theorem spinBivector_commutator (a b c d : Fin 10) :
    commutator (spinBivector a b) (spinBivector c d) =
      (cliffordDelta b c) • spinBivector a d -
      (cliffordDelta a c) • spinBivector b d -
      (cliffordDelta b d) • spinBivector a c +
      (cliffordDelta a d) • spinBivector b c := by
  rw [spinBivector_eq_half_clifford_product c d]
  rw [commutator_smul_right_canonical, commutator_sub_right_canonical]
  rw [commutator_smul_right_canonical, commutator_identity_canonical]
  rw [commutator_mul_right_canonical]
  rw [spinBivector_action_majorana a b c,
    spinBivector_action_majorana a b d]
  rw [spinBivector_eq_half_clifford_product a d,
    spinBivector_eq_half_clifford_product b d,
    spinBivector_eq_half_clifford_product a c,
    spinBivector_eq_half_clifford_product b c]
  simp only [smul_sub, smul_add, smul_smul, sub_mul, mul_sub,
    mul_smul_comm, smul_mul_assoc, one_mul, zero_mul, zero_smul,
    smul_zero, neg_smul]
  rw [majorana_swap c a, majorana_swap c b,
    cliffordDelta_comm c a, cliffordDelta_comm c b]
  simp only [smul_sub, smul_smul, sub_mul, mul_sub, mul_smul_comm,
    smul_mul_assoc, one_mul]
  module <;> ring

/-! ## Clifford bivectors as the infinitesimal Spin(10) generators -/

/-- Clifford bivectors are antisymmetric in their mode indices. -/
theorem spinBivector_swap (a b : Fin 10) :
    spinBivector a b = -spinBivector b a := by
  unfold spinBivector commutator
  module

/-- The diagonal bivector generators vanish. -/
theorem spinBivector_self (a : Fin 10) : spinBivector a a = 0 := by
  simp [spinBivector, commutator]

/-- Fermion parity commutes with every represented Clifford bivector. -/
theorem parity_commutes_spinBivector (a b : Fin 10) :
    parityEnd * spinBivector a b = spinBivector a b * parityEnd := by
  have hAB := parity_commutes_with_majorana_bivector a b
  have hBA := parity_commutes_with_majorana_bivector b a
  have hComm :
      parityEnd * commutator (majorana a) (majorana b) =
        commutator (majorana a) (majorana b) * parityEnd := by
    unfold commutator
    calc
      parityEnd * (majorana a * majorana b - majorana b * majorana a) =
          parityEnd * (majorana a * majorana b) -
            parityEnd * (majorana b * majorana a) := by rw [mul_sub]
      _ = (majorana a * majorana b) * parityEnd -
            (majorana b * majorana a) * parityEnd := by rw [hAB, hBA]
      _ = (majorana a * majorana b - majorana b * majorana a) * parityEnd := by
            rw [sub_mul]
  unfold spinBivector
  calc
    parityEnd * ((1 / 4 : ℂ) •
        commutator (majorana a) (majorana b)) =
        (1 / 4 : ℂ) •
          (parityEnd * commutator (majorana a) (majorana b)) := by
            rw [mul_smul_comm]
    _ = (1 / 4 : ℂ) •
          (commutator (majorana a) (majorana b) * parityEnd) := by
            rw [hComm]
    _ = ((1 / 4 : ℂ) • commutator (majorana a) (majorana b)) * parityEnd := by
          rw [smul_mul_assoc]

/-! ## Finite exponential approximants and chiral preservation -/

/-- Taylor polynomial for the operator exponential, truncated after degree
    `n`.  This is an algebraic approximant; no convergence assertion is built
    into its definition. -/
noncomputable def exponentialApprox : ℕ → Module.End ℂ State → Module.End ℂ State
  | 0, _ => 1
  | n + 1, B => exponentialApprox n B +
      ((Nat.factorial (n + 1) : ℂ)⁻¹) • B ^ (n + 1)

/-- If two elements commute, the first commutes with every natural power of
    the second. -/
theorem commutes_with_power {A : Type*} [Monoid A]
    (P B : A) (hPB : P * B = B * P) (n : ℕ) :
    P * B ^ n = B ^ n * P := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ]
      calc
        P * (B ^ n * B) = (P * B ^ n) * B := by rw [mul_assoc]
        _ = (B ^ n * P) * B := by rw [ih]
        _ = B ^ n * (P * B) := by rw [mul_assoc]
        _ = B ^ n * (B * P) := by rw [hPB]
        _ = (B ^ n * B) * P := by rw [mul_assoc]

/-- Commutation with a generator implies commutation with each finite Taylor
    polynomial in that generator. -/
theorem commutes_with_exponentialApprox
    (P B : Module.End ℂ State) (hPB : P * B = B * P) (n : ℕ) :
    P * exponentialApprox n B = exponentialApprox n B * P := by
  induction n with
  | zero => simp [exponentialApprox]
  | succ n ih =>
      have hpow := commutes_with_power P B hPB (n + 1)
      simp only [exponentialApprox]
      rw [mul_add, add_mul, ih, mul_smul_comm, hpow, smul_mul_assoc]

/-- Fermion parity commutes with every finite Taylor approximant generated by
    a Clifford bivector. -/
theorem parity_commutes_bivector_exponentialApprox
    (n : ℕ) (a b : Fin 10) :
    parityEnd * exponentialApprox n (spinBivector a b) =
      exponentialApprox n (spinBivector a b) * parityEnd := by
  exact commutes_with_exponentialApprox parityEnd
    (spinBivector a b)
    (parity_commutes_spinBivector a b) n

/-- A bivector exponential approximant preserves the positive-chirality
    subspace. -/
theorem bivector_exponentialApprox_preserves_evenSector
    (n : ℕ) (a b : Fin 10) (ψ : State)
    (hψ : parityEnd ψ = ψ) :
    parityEnd (exponentialApprox n (spinBivector a b) ψ) =
      exponentialApprox n (spinBivector a b) ψ := by
  have h := congrArg (fun T : Module.End ℂ State => T ψ)
    (parity_commutes_bivector_exponentialApprox n a b)
  simpa [hψ] using h

/-- A finite product of operators commuting with parity also commutes with
    parity. -/
theorem parity_commutes_with_mul_of_commuting_factors
    (A B : Module.End ℂ State)
    (hA : parityEnd * A = A * parityEnd)
    (hB : parityEnd * B = B * parityEnd) :
    parityEnd * (A * B) = (A * B) * parityEnd := by
  calc
    parityEnd * (A * B) = (parityEnd * A) * B := by rw [mul_assoc]
    _ = (A * parityEnd) * B := by rw [hA]
    _ = A * (parityEnd * B) := by rw [mul_assoc]
    _ = A * (B * parityEnd) := by rw [hB]
    _ = (A * B) * parityEnd := by rw [mul_assoc]

/-- A formal infinitesimal rotation specified by a pair of Majorana modes and
    a complex parameter. -/
structure BivectorRotation where
  leftMode : Fin 10
  rightMode : Fin 10
  parameter : ℂ

/-- The finite Taylor approximant to the exponential of a scaled Clifford
    bivector. -/
noncomputable def bivectorRotationApprox (n : ℕ) (g : BivectorRotation) :
    Module.End ℂ State :=
  exponentialApprox n
    (g.parameter • spinBivector g.leftMode g.rightMode)

/-- Every scaled Clifford bivector commutes with fermion parity. -/
theorem parity_commutes_scaled_bivector (c : ℂ) (a b : Fin 10) :
    parityEnd * (c • spinBivector a b) =
      (c • spinBivector a b) * parityEnd := by
  have h := parity_commutes_spinBivector a b
  calc
    parityEnd * (c • spinBivector a b) =
        c • (parityEnd * spinBivector a b) := by
          rw [mul_smul_comm]
    _ = c • (spinBivector a b * parityEnd) := by rw [h]
    _ = (c • spinBivector a b) * parityEnd := by
          rw [smul_mul_assoc]

/-- Each scaled-bivector exponential approximant preserves chirality. -/
theorem parity_commutes_bivectorRotationApprox
    (n : ℕ) (g : BivectorRotation) :
    parityEnd * bivectorRotationApprox n g =
      bivectorRotationApprox n g * parityEnd := by
  exact commutes_with_exponentialApprox parityEnd
    (g.parameter • spinBivector g.leftMode g.rightMode)
    (parity_commutes_scaled_bivector g.parameter g.leftMode g.rightMode) n

/-- The finite ordered product of bivector exponential approximants. -/
noncomputable def spinWordApprox : List BivectorRotation → ℕ → Module.End ℂ State
  | [], _ => 1
  | g :: gs, n => bivectorRotationApprox n g * spinWordApprox gs n

/-- Every finite word of bivector exponential approximants commutes with
    fermion parity, so it acts within the even chiral sector. -/
theorem parity_commutes_spinWordApprox (word : List BivectorRotation) (n : ℕ) :
    parityEnd * spinWordApprox word n = spinWordApprox word n * parityEnd := by
  induction word with
  | nil => simp [spinWordApprox]
  | cons g gs ih =>
      exact parity_commutes_with_mul_of_commuting_factors
        (bivectorRotationApprox n g) (spinWordApprox gs n)
        (parity_commutes_bivectorRotationApprox n g) ih

/-- The finite bivector word preserves the sixteen-dimensional even sector. -/
theorem spinWordApprox_preserves_evenSector
    (word : List BivectorRotation) (n : ℕ) (ψ : State)
    (hψ : parityEnd ψ = ψ) :
    parityEnd (spinWordApprox word n ψ) = spinWordApprox word n ψ := by
  have h := congrArg (fun T : Module.End ℂ State => T ψ)
    (parity_commutes_spinWordApprox word n)
  simpa [hψ] using h

#print axioms windIter_four
#print axioms wind_fixed_iff
#print axioms work_decreases
#print axioms wind_held_commute
#print axioms wind_eq_held_iff
#print axioms liftNeg_involutive
#print axioms wind_liftNeg_comm_iff
#print axioms native_register_card
#print axioms support_coreSection
#print axioms supportRetract_idempotent
#print axioms support_fiber_N
#print axioms support_fiber_T
#print axioms support_fiber_F
#print axioms support_fiber_B
#print axioms familyRotate_order_three
#print axioms familyReflect_order_two
#print axioms family_dihedral_relation
#print axioms family_carrier_card
#print axioms family_weyl_relation
#print axioms frobenius_reconstruction
#print axioms exceptional_doublet_square
#print axioms exceptional_doublet_zero_nilpotent
#print axioms four_bit_carrier_card
#print axioms even_five_mode_card
#print axioms even_exterior_dimension
#print axioms one_generation_has_sixteen_components
#print axioms hypercharge_trace_zero
#print axioms hypercharge_cubic_anomaly_zero
#print axioms color_cubic_anomaly_zero
#print axioms mixed_color_hypercharge_zero
#print axioms mixed_weak_hypercharge_zero
#print axioms weak_doublet_count_even
#print axioms three_generations_have_48_components
#print axioms five_mode_hypercharge_trace_zero
#print axioms five_mode_hypercharge_square_trace
#print axioms transverse_weight_sum_zero
#print axioms transverse_weight_table
#print axioms transverse_weights_are_A2_weights
#print axioms primitive_raising_transitions_commute
#print axioms primitive_Chevalley12_forces_zero
#print axioms hadamard4_preserves_euclidean_sq
#print axioms hadamard4_common_mode
#print axioms filtrationLorentz_hadamard
#print axioms time_axis_timelike
#print axioms each_spatial_axis_spacelike
#print axioms unit_time_plus_unit_space_is_null
#print axioms spherical_flux_reconstruction
#print axioms radial_flux_is_inverse_square
#print axioms pairStrength_symmetric
#print axioms pairForce_antisymmetric
#print axioms cross3_scale_self
#print axioms pairForce_is_central
#print axioms pair_force_torque_cancels
#print axioms pairwise_internal_force_cancels
#print axioms self_pair_force_zero
#print axioms total_internal_force_zero
#print axioms trajectoryOperator_initial_state
#print axioms global_history_has_initial_data
#print axioms center_of_mass_acceleration_zero
#print axioms sicGramEntry_decomposition
#print axioms sic_gram_reconstruction
#print axioms sic_normalized_coefficients_total
#print axioms sic_normalized_reconstruction
#print axioms sic_probability_normalization_correction
#print axioms sic_trace_coefficients_total
#print axioms sic_trace_reconstruction_normalized
#print axioms sic_trace_gram_reconstruction
#print axioms general_sic_gram_diagonal
#print axioms general_sic_gram_off_diagonal
#print axioms general_sic_coefficients_total
#print axioms general_sic_normalized_reconstruction
#print axioms plaquette_holonomy_gauge_covariant
#print axioms plaquette_holonomy_conjugacy_invariant
#print axioms commutator_jacobi
#print axioms operator_bianchi_identity
#print axioms reggeAction_additive
#print axioms anisotropic_action_isotropic_limit
#print axioms three_mode_spectral_cubic
#print axioms exceptional_doublet_eigenvector
#print axioms diagonal_family_actions_commute
#print axioms even_five_mode_subsets_have_card_16
#print axioms spin10_su5_branching_dimensions
#print axioms spin10_standard_model_hypercharge_multiplicities
#print axioms full_fock_basis_card
#print axioms even_fock_basis_card
#print axioms basisToBits_bitsToBasis
#print axioms bitsToBasis_basisToBits
#print axioms evenBasisToBits_has_parity
#print axioms negOne_succ
#print axioms negOne_sub_one
#print axioms sign_sq
#print axioms sign_cancel_create_lt
#print axioms sign_cancel_create
#print axioms sign_cancel_annihilate_lt
#print axioms sign_cancel_annihilate
#print axioms sign_cancel_mix_lt
#print axioms sign_cancel_mix_gt
#print axioms sign_cancel_mix
#print axioms create_annihilate_same
#print axioms annihilate_create_same
#print axioms create_create_CAR
#print axioms annihilate_annihilate_CAR
#print axioms create_annihilate_CAR
#print axioms numberOperator_basis_action
#print axioms numberOperator_idempotent
#print axioms numberOperator_commute
#print axioms imaginaryUnit_sq
#print axioms imaginaryUnit_central
#print axioms fock_majorana_X_clifford
#print axioms fock_majorana_Y_clifford
#print axioms fock_mixed_majorana_clifford
#print axioms parity_involutive
#print axioms evenExtend_fixed
#print axioms parity_anticommutes_creation
#print axioms parity_anticommutes_annihilation
#print axioms parity_anticommutes_majoranaX
#print axioms parity_anticommutes_majoranaY
#print axioms parity_commutes_with_product
#print axioms parity_anticommutes_majorana
#print axioms parity_commutes_with_majorana_bivector
#print axioms majorana_bivector_preserves_evenSector
#print axioms majorana_bivector_stable
#print axioms cliffordDelta_comm
#print axioms natCast_two_eq_smul
#print axioms majorana_clifford_relation
#print axioms gammaXMode_eq
#print axioms gammaYMode_eq
#print axioms createEnd_gamma_formula
#print axioms annihilateEnd_gamma_formula
#print axioms gammaXIndex_ne_gammaYIndex
#print axioms gammaXIndex_injective
#print axioms gammaYIndex_injective
#print axioms majorana_swap
#print axioms spinBivector_eq_half_clifford_product
#print axioms majorana_product_eq_two_spinBivector
#print axioms commutator_mul_right_canonical
#print axioms commutator_smul_left_canonical
#print axioms commutator_smul_right_canonical
#print axioms commutator_sub_left_canonical
#print axioms commutator_scalar_identity_canonical
#print axioms commutator_identity_canonical
#print axioms commutator_sub_right_canonical
#print axioms commutator_majoranaProduct
#print axioms spinBivector_action_majorana
#print axioms spinBivector_commutator
#print axioms spinBivector_swap
#print axioms spinBivector_self
#print axioms parity_commutes_spinBivector
#print axioms commutes_with_power
#print axioms commutes_with_exponentialApprox
#print axioms parity_commutes_bivector_exponentialApprox
#print axioms bivector_exponentialApprox_preserves_evenSector
#print axioms parity_commutes_with_mul_of_commuting_factors
#print axioms parity_commutes_scaled_bivector
#print axioms parity_commutes_bivectorRotationApprox
#print axioms parity_commutes_spinWordApprox
#print axioms spinWordApprox_preserves_evenSector

end CanonicalFock

end Uroboraeus.Physics
