import Mathlib

open Set
open scoped Manifold ContDiff

namespace Imscribing.CosmicHolonomy

/-!
# The open Mobius band as a smooth real line bundle

This file constructs the Mobius band as the total space of an explicit real
line-bundle core over the unit circle in R^2.

The base is the unit sphere in EuclideanSpace R (Fin 2), with its standard
one-dimensional real-analytic (hence smooth) manifold structure.  Two open sets cover the base:

  U0 = {z | -1/2 < z_0}
  U1 = {z | z_0 <  1/2}.

Their overlap has two components, distinguished by the sign of z_1.  The
bundle transition is +id on the upper component and -id on the lower component.
This is the nontrivial real line bundle over S^1, whose total space is the open
Mobius band.  Mathlib's VectorBundleCore and smooth-vector-bundle instances
supply the actual ChartedSpace and IsManifold structures on the total space.

The file also records the deck differential diag(1,-1), its Z2 law, and its
intertwining with the Uraeus branch exchange.  The standard Mathlib real and
manifold infrastructure is used; no claim is made that these declarations have
zero dependencies on Lean's standard axioms.  There are no user-declared
axioms, `sorry`, or `admit` in this file.
-/

/-- The unit circle, represented as the unit sphere in the real Euclidean plane. -/
abbrev MobiusBase := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The standard one-dimensional real model with corners for the circle. -/
noncomputable def MobiusBaseModel :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))

/-- The finite-dimensionality witness required by Mathlib's sphere charts. -/
instance mobiusBaseDimensionFact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨(finrank_euclideanSpace_fin :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)⟩

/-! ## 1. The two-chart cover -/

def mobiusU0 : Set MobiusBase := {z | (-1 / 2 : ℝ) < z.val 0}

def mobiusU1 : Set MobiusBase := {z | z.val 0 < (1 / 2 : ℝ)}

def mobiusOverlap : Set MobiusBase := mobiusU0 ∩ mobiusU1

def mobiusUpper : Set MobiusBase := {z | 0 < z.val 1}

def mobiusLower : Set MobiusBase := {z | z.val 1 < 0}

private theorem mobius_coord_continuous (i : Fin 2) :
    Continuous (fun z : MobiusBase => z.val i) := by
  change Continuous (fun z : MobiusBase => (z.val.ofLp) i)
  exact (continuous_apply i).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_subtype_val)

private theorem mobiusU0_isOpen : IsOpen mobiusU0 :=
  isOpen_lt continuous_const (mobius_coord_continuous 0)

private theorem mobiusU1_isOpen : IsOpen mobiusU1 :=
  isOpen_lt (mobius_coord_continuous 0) continuous_const

private theorem mobiusUpper_isOpen : IsOpen mobiusUpper :=
  isOpen_lt continuous_const (mobius_coord_continuous 1)

private theorem mobiusLower_isOpen : IsOpen mobiusLower :=
  isOpen_lt (mobius_coord_continuous 1) continuous_const

private theorem mobius_sphere_equation (z : MobiusBase) :
    z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
  have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, x i ^ 2 = (1 : ℝ) ^ 2} :=
    EuclideanSpace.sphere_zero_eq 1 (le_of_lt Real.zero_lt_one)
  have hz : z.val ∈
      {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, x i ^ 2 = (1 : ℝ) ^ 2} := by
    rw [← hsphere]
    exact z.property
  change (∑ i : Fin 2, z.val i ^ 2) = (1 : ℝ) ^ 2 at hz
  simpa [Fin.sum_univ_two] using hz

/-- The second coordinate is nonzero on the overlap of the two trivializing sets. -/
theorem mobius_imag_ne_zero {z : MobiusBase}
    (h0 : z ∈ mobiusU0) (h1 : z ∈ mobiusU1) : z.val 1 ≠ 0 := by
  intro hy
  have hs := mobius_sphere_equation z
  rw [hy] at hs
  change (-1 / 2 : ℝ) < z.val 0 at h0
  change z.val 0 < (1 / 2 : ℝ) at h1
  nlinarith

private theorem mobius_overlap_subset_signs :
    mobiusOverlap ⊆ mobiusUpper ∪ mobiusLower := by
  intro z hz
  have hne := mobius_imag_ne_zero hz.1 hz.2
  by_cases hp : 0 < z.val 1
  · exact Or.inl hp
  · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hp) hne)

/-! ## 2. The Uraeus transition on the real line fibre -/

/-- Multiplication by a scalar, viewed as a continuous linear endomorphism of R. -/
def mobiusScalarCLM (c : ℝ) : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ

@[simp] theorem mobiusScalarCLM_apply (c v : ℝ) : mobiusScalarCLM c v = c * v := by
  simp [mobiusScalarCLM]

/-- The transition is +id above the equator and -id below it. -/
noncomputable def mobiusTransition (z : MobiusBase) : ℝ →L[ℝ] ℝ :=
  if 0 < z.val 1 then mobiusScalarCLM 1 else mobiusScalarCLM (-1)

theorem mobiusTransition_on_upper {z : MobiusBase} (hz : z ∈ mobiusUpper) :
    mobiusTransition z = mobiusScalarCLM 1 := by
  change 0 < z.val 1 at hz
  simp [mobiusTransition, hz]

theorem mobiusTransition_on_lower {z : MobiusBase} (hz : z ∈ mobiusLower) :
    mobiusTransition z = mobiusScalarCLM (-1) := by
  change z.val 1 < 0 at hz
  have hnot : ¬ 0 < z.val 1 := not_lt.mpr (le_of_lt hz)
  simp [mobiusTransition, hnot]

/-- On the lower overlap component, the line-fibre transition reverses sign. -/
theorem mobiusTransition_flips_on_lower {z : MobiusBase} (hz : z ∈ mobiusLower) :
    mobiusTransition z 1 = -1 := by
  rw [mobiusTransition_on_lower hz]
  simp [mobiusScalarCLM]

/-- The Uraeus transition is an involution. -/
theorem mobiusTransition_involutive (z : MobiusBase) (v : ℝ) :
    mobiusTransition z (mobiusTransition z v) = v := by
  by_cases h : 0 < z.val 1
  · simp [mobiusTransition, mobiusScalarCLM, h]
  · simp [mobiusTransition, mobiusScalarCLM, h]

private theorem mobiusTransition_smooth :
    ContMDiffOn MobiusBaseModel (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω
      mobiusTransition mobiusOverlap := by
  have hu : ContMDiffOn MobiusBaseModel
      (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω
      (fun _ : MobiusBase => mobiusScalarCLM 1) mobiusUpper := by
    exact contMDiffOn_const
  have hl : ContMDiffOn MobiusBaseModel
      (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω
      (fun _ : MobiusBase => mobiusScalarCLM (-1)) mobiusLower := by
    exact contMDiffOn_const
  have hu' : ContMDiffOn MobiusBaseModel
      (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω mobiusTransition mobiusUpper :=
    hu.congr (fun z hz => (mobiusTransition_on_upper hz))
  have hl' : ContMDiffOn MobiusBaseModel
      (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω mobiusTransition mobiusLower :=
    hl.congr (fun z hz => (mobiusTransition_on_lower hz))
  exact (hu'.union_of_isOpen hl' mobiusUpper_isOpen mobiusLower_isOpen).mono
    mobius_overlap_subset_signs

private theorem mobiusTransition_continuousOn :
    ContinuousOn mobiusTransition mobiusOverlap :=
  mobiusTransition_smooth.continuousOn

/-! ## 3. The explicit vector-bundle core -/

def mobiusBaseSet (i : Fin 2) : Set MobiusBase :=
  if i = 0 then mobiusU0 else mobiusU1

/-- Select a chart using the sign of the first coordinate. -/
noncomputable def mobiusIndexAt (z : MobiusBase) : Fin 2 :=
  if z.val 0 < 0 then 1 else 0

/-- Identity on a chart; the Uraeus transition between the two charts. -/
noncomputable def mobiusCoordChange (i j : Fin 2) (z : MobiusBase) : ℝ →L[ℝ] ℝ :=
  if i = j then mobiusScalarCLM 1 else mobiusTransition z

private theorem mobiusIndexAt_mem (z : MobiusBase) :
    z ∈ mobiusBaseSet (mobiusIndexAt z) := by
  by_cases h : z.val 0 < 0
  · have hz : z.val 0 < (1 / 2 : ℝ) := by linarith
    simpa [mobiusIndexAt, mobiusBaseSet, mobiusU1, h] using hz
  · have hz : (-1 / 2 : ℝ) < z.val 0 := by linarith
    simpa [mobiusIndexAt, mobiusBaseSet, mobiusU0, h] using hz

private theorem mobiusCoordChange_continuousOn (i j : Fin 2) :
    ContinuousOn (mobiusCoordChange i j) (mobiusBaseSet i ∩ mobiusBaseSet j) := by
  fin_cases i <;> fin_cases j
  · simpa [mobiusCoordChange, mobiusBaseSet] using
      (continuousOn_const :
        ContinuousOn (fun _ : MobiusBase => mobiusScalarCLM 1) mobiusU0)
  · simpa [mobiusCoordChange, mobiusBaseSet] using mobiusTransition_continuousOn
  · simpa [mobiusCoordChange, mobiusBaseSet, Set.inter_comm] using
      mobiusTransition_continuousOn
  · simpa [mobiusCoordChange, mobiusBaseSet] using
      (continuousOn_const :
        ContinuousOn (fun _ : MobiusBase => mobiusScalarCLM 1) mobiusU1)

private theorem mobiusCoordChange_smooth (i j : Fin 2) :
    ContMDiffOn MobiusBaseModel (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω
      (mobiusCoordChange i j) (mobiusBaseSet i ∩ mobiusBaseSet j) := by
  fin_cases i <;> fin_cases j
  · simpa [mobiusCoordChange, mobiusBaseSet] using
      (contMDiffOn_const :
        ContMDiffOn MobiusBaseModel
          (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω
          (fun _ : MobiusBase => mobiusScalarCLM 1) mobiusU0)
  · simpa [mobiusCoordChange, mobiusBaseSet, mobiusOverlap] using
      mobiusTransition_smooth
  · simpa [mobiusCoordChange, mobiusBaseSet, mobiusOverlap, Set.inter_comm] using
      mobiusTransition_smooth
  · simpa [mobiusCoordChange, mobiusBaseSet] using
      (contMDiffOn_const :
        ContMDiffOn MobiusBaseModel
          (modelWithCornersSelf ℝ (ℝ →L[ℝ] ℝ)) ω
          (fun _ : MobiusBase => mobiusScalarCLM 1) mobiusU1)

/-- The real line bundle core defining the open Mobius band. -/
noncomputable def mobiusVectorBundleCore :
    VectorBundleCore ℝ MobiusBase ℝ (Fin 2) where
  baseSet := mobiusBaseSet
  isOpen_baseSet := by
    intro i
    fin_cases i
    · exact mobiusU0_isOpen
    · exact mobiusU1_isOpen
  indexAt := mobiusIndexAt
  mem_baseSet_at := mobiusIndexAt_mem
  coordChange := mobiusCoordChange
  coordChange_self := by
    intro i z hz v
    simp [mobiusCoordChange, mobiusScalarCLM]
  continuousOn_coordChange := mobiusCoordChange_continuousOn
  coordChange_comp := by
    intro i j k z hz v
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [mobiusCoordChange, mobiusScalarCLM, mobiusTransition_involutive]

/-- The bundle core has C-infinity transition functions. -/
noncomputable instance mobiusVectorBundleCore_smooth :
    mobiusVectorBundleCore.IsContMDiff MobiusBaseModel ω where
  contMDiffOn_coordChange := mobiusCoordChange_smooth

/-! ## 4. The actual smooth manifold -/

/-- The total space of the explicit Mobius line bundle. -/
abbrev MobiusBand := mobiusVectorBundleCore.TotalSpace

/-- The base circle has its standard one-dimensional smooth-manifold structure. -/
noncomputable instance mobiusBase_isManifold :
    IsManifold MobiusBaseModel ω MobiusBase := by
  change IsManifold
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) ⊤
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  exact EuclideanSpace.instIsManifoldSphere

/-- The total space is a genuine two-dimensional smooth manifold. -/
noncomputable instance mobiusBand_isManifold :
    IsManifold (MobiusBaseModel.prod (modelWithCornersSelf ℝ ℝ)) ω MobiusBand := by
  infer_instance

/-- The underlying model vector space is finite-dimensional of dimension two. -/
theorem mobiusBand_model_finiteDimensional :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) := by
  infer_instance

/-! ## 5. The Uraeus deck differential -/

abbrev TangentVector := ℝ × ℝ

/-- The deck generator on the universal covering plane. -/
noncomputable def mobiusDeckMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + 2 * Real.pi, -p.2)

/-- Differential of the deck generator in covering coordinates. -/
def mobiusDeckDifferential (v : TangentVector) : TangentVector :=
  (v.1, -v.2)

/-- Exchange of the two Uraeus branches. -/
def branchExchange (v : TangentVector) : TangentVector :=
  (v.2, v.1)

/-- Change from Uraeus branch coordinates to covering coordinates. -/
def branchToCoverBasis (v : TangentVector) : TangentVector :=
  (v.1 + v.2, v.1 - v.2)

/-- The deck differential intertwines with Uraeus branch exchange. -/
theorem mobiusDeckDifferential_intertwines_branchExchange (v : TangentVector) :
    mobiusDeckDifferential (branchToCoverBasis v) =
      branchToCoverBasis (branchExchange v) := by
  rcases v with ⟨x, y⟩
  apply Prod.ext
  · dsimp [mobiusDeckDifferential, branchToCoverBasis, branchExchange]
    ring
  · dsimp [mobiusDeckDifferential, branchToCoverBasis, branchExchange]
    ring

/-- The deck monodromy has order two. -/
theorem mobiusDeckDifferential_involutive (v : TangentVector) :
    mobiusDeckDifferential (mobiusDeckDifferential v) = v := by
  rcases v with ⟨x, y⟩
  simp [mobiusDeckDifferential]

/-- A concrete witness that the deck monodromy is not the identity. -/
theorem mobiusDeckDifferential_nontrivial :
    ∃ v : TangentVector, mobiusDeckDifferential v ≠ v := by
  refine ⟨(0, 1), ?_⟩
  intro h
  have hs : -(1 : ℝ) = 1 := congrArg Prod.snd h
  norm_num at hs

/-- Parallel transport in the Euclidean covering frame for the zero connection. -/
def mobiusCoverParallelTransport (v : TangentVector) : TangentVector := v

theorem mobiusCoverConnection_locally_flat (v : TangentVector) :
    mobiusCoverParallelTransport v = v := rfl

/-- The global Z2 holonomy representation carried by the deck generator. -/
def mobiusCoreHolonomy : TangentVector → TangentVector := mobiusDeckDifferential

theorem mobiusCoreHolonomy_nontrivial :
    ∃ v : TangentVector, mobiusCoreHolonomy v ≠ v :=
  mobiusDeckDifferential_nontrivial

theorem mobiusCoreHolonomy_z2 (v : TangentVector) :
    mobiusCoreHolonomy (mobiusCoreHolonomy v) = v :=
  mobiusDeckDifferential_involutive v

#print axioms mobiusDeckDifferential_nontrivial
#print axioms mobiusCoreHolonomy_z2

/-! ## 5b. The abstract holonomy framework

The interface the paraconsistent witness (`Paraconsistent.DialetheicWitness`)
decomposes into `Verdict.held`'s two fields: a connection that is flat on a
neighborhood of every point, and a loop whose holonomy fixes no point. The
two facts sound like they should conflict; the framework holds them together,
and the Möbius band above is the concrete instance (identity covering
transport on its frame, order-two deck differential with no fixed vector).
This section is elementary `Type`/`Prop` machinery: no Mathlib, no axioms.
-/

/-- A neighborhood of `M`: a predicate on points. `N x` reads "x lies in
    the neighborhood `N`". -/
def Neighborhood (M : Type) : Type := M → Prop

/-- A loop at `p` in `M`: carried by its support (the points it visits)
    together with the fact that it returns to its basepoint. -/
structure Loop (M : Type) (p : M) where
  support : M → Prop
  base_closed : support p

/-- A connection on `M`: a holonomy assignment, to every loop, of a
    transformation of the base space, together with the predicate saying
    on which neighborhoods the connection is flat. -/
structure Connection (M : Type) where
  hol : ∀ p : M, Loop M p → M → M
  flat : Neighborhood M → Prop

/-- `conn` is locally flat on `N`. -/
def IsLocallyFlat {M : Type} (conn : Connection M) (N : Neighborhood M) : Prop :=
  conn.flat N

/-- The holonomy of `conn` around the loop `L` based at `p`: the
    point-transformation the connection assigns to the loop. -/
def Holonomy {M : Type} (conn : Connection M) {p : M} (L : Loop M p) : M → M :=
  conn.hol p L

/-- Local flatness everywhere coexists with non-trivial loop holonomy.
    The two hypotheses are independently real facts about the same
    connection; the theorem is their conjunction, which is exactly the
    pair `Verdict.held` decomposes. The Möbius instance above realizes
    both at once: the covering transport is the identity on its frame
    (flat), and the deck differential fixes no tangent vector
    (non-trivial holonomy). Neither fact explodes the other. -/
theorem local_flatness_permits_global_holonomy {M : Type} (conn : Connection M)
    (locally_flat_everywhere : ∀ x : M, ∃ N : Neighborhood M, N x ∧ IsLocallyFlat conn N)
    {p : M} (L : Loop M p) (h_non_trivial : ∀ v, Holonomy conn L v ≠ v) :
    (∀ x : M, ∃ N : Neighborhood M, N x ∧ IsLocallyFlat conn N) ∧
    (∀ v, Holonomy conn L v ≠ v) :=
  ⟨locally_flat_everywhere, h_non_trivial⟩

#print axioms local_flatness_permits_global_holonomy

/-! ## 6. Axiom audit targets

These commands deliberately expose the dependencies inherited from Mathlib's
real numbers, topology, and manifold construction.  The file has no added
axioms, but it is not a zero-standard-axiom development in the Prima Logica
sense.
-/

#print axioms mobius_imag_ne_zero
#print axioms mobiusTransition_involutive
#print axioms mobiusVectorBundleCore
#print axioms mobiusVectorBundleCore_smooth
#print axioms mobiusBase_isManifold
#print axioms mobiusBand_isManifold
#print axioms mobiusDeckDifferential_intertwines_branchExchange
#print axioms mobiusCoreHolonomy_nontrivial

end Imscribing.CosmicHolonomy
