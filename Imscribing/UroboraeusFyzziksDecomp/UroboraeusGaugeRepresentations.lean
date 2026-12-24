import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMathematicalPhysics

/-!
# Uroboraeus: represented gauge Lie algebra and matter branching

This file extends the canonical five-mode Fock construction.  The number-
conserving bilinears `aᵢ† aⱼ` are shown to satisfy the matrix-unit relations
of `gl(5)`.  The block-diagonal `gl(3) ⊕ gl(2)` generators preserve the
simultaneous color/weak occupation eigenspaces.  These eigenspaces give the
actual invariant-subspace form of the `3+2` exterior-power branching, rather
than only a table of cardinalities.

The results here are Lie-algebra representation statements.  They include
the explicit expression of every off-diagonal number-conserving matrix unit
as a linear combination of the represented `so(10)` Clifford bivectors, as
well as the `A₂` color and `A₁` weak Chevalley/Serre relations.  They do not
assert the still separate construction of the global compact groups or the
native trilattice intertwiner.
-/

namespace Uroboraeus.Physics.CanonicalFock

/-- The represented matrix unit `Eᵢⱼ`, acting as creation in mode `i`
    followed by annihilation in mode `j`. -/
def matrixUnit (i j : Mode) : Module.End ℂ State :=
  createEnd i * annihilateEnd j

private theorem endSmulMulAssoc (r : ℂ) (x y : Module.End ℂ State) :
    (r • x) * y = r • (x * y) := rfl

private theorem endMulSmulComm (r : ℂ) (x y : Module.End ℂ State) :
    x * (r • y) = r • (x * y) := by
  ext z
  simp

private theorem endNegOneSmul (x : Module.End ℂ State) :
    (-1 : ℂ) • x = -x := by
  ext z
  simp

/-- The number-conserving `gl(5)` matrix units are quadratic in the ten
    Majorana generators.  This is the explicit Fock-space bridge from the
    number-conserving action to the even Clifford algebra. -/
theorem matrixUnit_clifford_expression (i j : Mode) :
    matrixUnit i j = (1 / 4 : ℂ) •
      ((gammaXMode i - Complex.I • gammaYMode i) *
        (gammaXMode j + Complex.I • gammaYMode j)) := by
  unfold matrixUnit
  rw [createEnd_gamma_formula, annihilateEnd_gamma_formula,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num

/-- For distinct modes, each off-diagonal `gl(5)` generator is a linear
    combination of four represented `so(10)` bivectors. -/
theorem matrixUnit_offdiagonal_spinBivector_span (i j : Mode) (hij : i ≠ j) :
    matrixUnit i j = (1 / 2 : ℂ) •
      (spinBivector (gammaXIndex i) (gammaXIndex j) +
        Complex.I • spinBivector (gammaXIndex i) (gammaYIndex j) -
        Complex.I • spinBivector (gammaYIndex i) (gammaXIndex j) +
        spinBivector (gammaYIndex i) (gammaYIndex j)) := by
  have hXX : gammaXIndex i ≠ gammaXIndex j := by
    intro h
    exact hij (gammaXIndex_injective h)
  have hXY : gammaXIndex i ≠ gammaYIndex j :=
    gammaXIndex_ne_gammaYIndex i j
  have hYX : gammaYIndex i ≠ gammaXIndex j :=
    Ne.symm (gammaXIndex_ne_gammaYIndex j i)
  have hYY : gammaYIndex i ≠ gammaYIndex j := by
    intro h
    exact hij (gammaYIndex_injective h)
  rw [matrixUnit_clifford_expression]
  simp only [gammaXMode, gammaYMode, sub_mul, mul_add,
    mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [majorana_product_eq_two_spinBivector _ _ hXX,
    majorana_product_eq_two_spinBivector _ _ hXY,
    majorana_product_eq_two_spinBivector _ _ hYX,
    majorana_product_eq_two_spinBivector _ _ hYY]
  simp only [smul_add, smul_sub, smul_smul, Complex.I_sq,
    neg_smul, smul_mul_assoc, mul_smul_comm]
  simp only [← mul_assoc, Complex.I_mul_I]
  norm_num
  module

/-- Move an annihilation operator past a creation operator. -/
private theorem annihilate_create_reorder (i j : Mode) :
    annihilateEnd i * createEnd j =
      (if i = j then (1 : Module.End ℂ State) else 0) -
        createEnd j * annihilateEnd i := by
  calc
    annihilateEnd i * createEnd j =
        (createEnd j * annihilateEnd i + annihilateEnd i * createEnd j) -
          createEnd j * annihilateEnd i := by noncomm_ring
    _ = (if i = j then (1 : Module.End ℂ State) else 0) -
          createEnd j * annihilateEnd i := by
      rw [create_annihilate_CAR j i]
      simp [eq_comm]

/-- The bilinears `aᵢ†aⱼ` represent the standard matrix-unit Lie algebra:

    `[Eᵢⱼ,Eₖₗ] = δⱼₖ Eᵢₗ - δₗᵢ Eₖⱼ`.

    This is the number-conserving `gl(5)` action on fermionic Fock space. -/
theorem matrixUnit_commutator (i j k l : Mode) :
    commutator (matrixUnit i j) (matrixUnit k l) =
      (if j = k then matrixUnit i l else 0) -
        (if l = i then matrixUnit k j else 0) := by
  have hjk := annihilate_create_reorder j k
  have hli := annihilate_create_reorder l i
  calc
    commutator (matrixUnit i j) (matrixUnit k l) =
        createEnd i * (annihilateEnd j * createEnd k) * annihilateEnd l -
          createEnd k * (annihilateEnd l * createEnd i) * annihilateEnd j := by
      simp only [commutator, matrixUnit]
      noncomm_ring
    _ = createEnd i *
          ((if j = k then (1 : Module.End ℂ State) else 0) -
            createEnd k * annihilateEnd j) * annihilateEnd l -
          createEnd k *
          ((if l = i then (1 : Module.End ℂ State) else 0) -
            createEnd i * annihilateEnd l) * annihilateEnd j := by
      rw [hjk, hli]
    _ = (if j = k then matrixUnit i l else 0) -
          (if l = i then matrixUnit k j else 0) := by
      have hCreate : createEnd i * createEnd k =
          -(createEnd k * createEnd i) := by
        calc
          createEnd i * createEnd k =
              (createEnd i * createEnd k + createEnd k * createEnd i) -
                createEnd k * createEnd i := by noncomm_ring
          _ = -(createEnd k * createEnd i) := by
            rw [create_create_CAR]
            noncomm_ring
      have hAnnihilate : annihilateEnd l * annihilateEnd j =
          -(annihilateEnd j * annihilateEnd l) := by
        calc
          annihilateEnd l * annihilateEnd j =
              (annihilateEnd j * annihilateEnd l +
                annihilateEnd l * annihilateEnd j) -
                  annihilateEnd j * annihilateEnd l := by noncomm_ring
          _ = -(annihilateEnd j * annihilateEnd l) := by
            rw [annihilate_annihilate_CAR]
            noncomm_ring
      have hCancel :
          -(createEnd i * createEnd k * annihilateEnd j * annihilateEnd l) +
            createEnd k * createEnd i * annihilateEnd l * annihilateEnd j = 0 := by
        rw [hCreate]
        have h2 : createEnd k * createEnd i * annihilateEnd l * annihilateEnd j
            = createEnd k * createEnd i * (annihilateEnd l * annihilateEnd j) :=
          mul_assoc _ _ _
        rw [h2, hAnnihilate]
        refine LinearMap.ext fun z => ?_
        simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply,
          LinearMap.map_neg, LinearMap.zero_apply, neg_neg]
        ring
      have hExpansion :
          createEnd i *
              ((if j = k then (1 : Module.End ℂ State) else 0) -
                createEnd k * annihilateEnd j) * annihilateEnd l -
            createEnd k *
              ((if l = i then (1 : Module.End ℂ State) else 0) -
                createEnd i * annihilateEnd l) * annihilateEnd j =
            ((if j = k then matrixUnit i l else 0) -
              (if l = i then matrixUnit k j else 0)) +
              (-(createEnd i * createEnd k * annihilateEnd j * annihilateEnd l) +
                createEnd k * createEnd i * annihilateEnd l * annihilateEnd j) := by
        by_cases hjk' : j = k <;> by_cases hli' : l = i <;>
          simp [matrixUnit, hjk', hli'] <;>
          (try simp only [sub_eq_add_neg, ← endNegOneSmul]) <;>
          (try simp only [add_mul, mul_add, one_mul, smul_add, endSmulMulAssoc,
            endMulSmulComm]) <;>
          (try simp only [endNegOneSmul, neg_neg, mul_assoc, add_neg_cancel]) <;>
          first
          | rfl
          | (refine LinearMap.ext fun z => ?_
             simp only [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
               LinearMap.neg_apply, LinearMap.map_sub]
             ring)
          | noncomm_ring
      calc
        _ = ((if j = k then matrixUnit i l else 0) -
              (if l = i then matrixUnit k j else 0)) +
              (-(createEnd i * createEnd k * annihilateEnd j * annihilateEnd l) +
                createEnd k * createEnd i * annihilateEnd l * annihilateEnd j) := hExpansion
        _ = (if j = k then matrixUnit i l else 0) -
              (if l = i then matrixUnit k j else 0) := by
          rw [hCancel]
          simp


/-- The color number operator, counting occupied modes `0,1,2`. -/
noncomputable def colorNumber : Module.End ℂ State :=
  numberOperator 0 + numberOperator 1 + numberOperator 2

/-- The weak number operator, counting occupied modes `3,4`. -/
noncomputable def weakNumber : Module.End ℂ State :=
  numberOperator 3 + numberOperator 4

/-- Total particle number, the central grading operator of the full `gl(5)` action. -/
noncomputable def totalNumber : Module.End ℂ State := colorNumber + weakNumber

/-- Integer color occupation of a basis configuration. -/
def colorCount (s : Basis) : ℕ :=
  (if (0 : Mode) ∈ s then 1 else 0) +
  (if (1 : Mode) ∈ s then 1 else 0) +
  (if (2 : Mode) ∈ s then 1 else 0)

/-- Integer weak occupation of a basis configuration. -/
def weakCount (s : Basis) : ℕ :=
  (if (3 : Mode) ∈ s then 1 else 0) +
  (if (4 : Mode) ∈ s then 1 else 0)

/-- Color and weak number operators are diagonal in the occupation basis. -/
theorem colorNumber_basis_action (ψ : State) (s : Basis) :
    colorNumber ψ s =
      ((if (0 : Mode) ∈ s then (1 : ℂ) else 0) +
       (if (1 : Mode) ∈ s then (1 : ℂ) else 0) +
       (if (2 : Mode) ∈ s then (1 : ℂ) else 0)) * ψ s := by
  simp only [colorNumber, LinearMap.add_apply, numberOperator_basis_action]
  by_cases h0 : (0 : Mode) ∈ s <;>
    by_cases h1 : (1 : Mode) ∈ s <;>
    by_cases h2 : (2 : Mode) ∈ s <;>
    simp [numberOperator_basis_action, h0, h1, h2] <;> ring

theorem weakNumber_basis_action (ψ : State) (s : Basis) :
    weakNumber ψ s =
      ((if (3 : Mode) ∈ s then (1 : ℂ) else 0) +
       (if (4 : Mode) ∈ s then (1 : ℂ) else 0)) * ψ s := by
  simp only [weakNumber, LinearMap.add_apply, numberOperator_basis_action]
  by_cases h3 : (3 : Mode) ∈ s <;>
    by_cases h4 : (4 : Mode) ∈ s <;>
    simp [numberOperator_basis_action, h3, h4] <;> ring

/-- A simultaneous color/weak weight space.  It is the joint eigenspace of
    the two central block-number operators in the `gl(3) ⊕ gl(2)` action. -/
def blockWeightSpace (p q : ℕ) : Submodule ℂ State where
  carrier := {ψ | colorNumber ψ = (p : ℂ) • ψ ∧ weakNumber ψ = (q : ℂ) • ψ}
  zero_mem' := by simp
  add_mem' := by
    intro ψ φ hψ hφ
    change colorNumber ψ = (p : ℂ) • ψ ∧ weakNumber ψ = (q : ℂ) • ψ at hψ
    change colorNumber φ = (p : ℂ) • φ ∧ weakNumber φ = (q : ℂ) • φ at hφ
    constructor
    · rw [map_add, hψ.1, hφ.1]
      simp [smul_add]
    · rw [map_add, hψ.2, hφ.2]
      simp [smul_add]
  smul_mem' := by
    intro c ψ hψ
    change colorNumber ψ = (p : ℂ) • ψ ∧ weakNumber ψ = (q : ℂ) • ψ at hψ
    constructor
    · rw [map_smul, hψ.1]
      simp [smul_smul, mul_comm]
    · rw [map_smul, hψ.2]
      simp [smul_smul, mul_comm]

/-- A block-diagonal matrix unit commutes with color number. -/
theorem commutator_add_left {A : Type*} [Ring A] (x y z : A) :
    commutator (x + y) z = commutator x z + commutator y z := by
  unfold commutator
  noncomm_ring

/-- The commutator is additive in its second argument. -/
theorem commutator_add_right {A : Type*} [Ring A] (x y z : A) :
    commutator x (y + z) = commutator x y + commutator x z := by
  unfold commutator
  noncomm_ring

/-- The commutator is additive with a minus sign in its first argument. -/
theorem commutator_sub_left {A : Type*} [Ring A] (x y z : A) :
    commutator (x - y) z = commutator x z - commutator y z := by
  unfold commutator
  noncomm_ring

/-- The commutator is additive with a minus sign in its second argument. -/
theorem commutator_sub_right {A : Type*} [Ring A] (x y z : A) :
    commutator x (y - z) = commutator x y - commutator x z := by
  unfold commutator
  noncomm_ring

/-- Scalar multiplication factors through a commutator in the represented
    complex endomorphism algebra. -/
theorem commutator_smul_left (c : ℂ)
    (x y : Module.End ℂ State) :
    commutator (c • x) y = c • commutator x y := by
  simp [commutator, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem colorNumber_commutes_block_matrixUnit (i j : Mode)
    (hblock : (i.val < 3) = (j.val < 3)) :
    commutator colorNumber (matrixUnit i j) = 0 := by
  change commutator
    (matrixUnit 0 0 + matrixUnit 1 1 + matrixUnit 2 2)
    (matrixUnit i j) = 0
  simp only [commutator_add_left, matrixUnit_commutator]
  fin_cases i <;> fin_cases j <;> simp_all [matrixUnit]

/-- A block-diagonal matrix unit commutes with weak number. -/
theorem weakNumber_commutes_block_matrixUnit (i j : Mode)
    (hblock : (i.val < 3) = (j.val < 3)) :
    commutator weakNumber (matrixUnit i j) = 0 := by
  change commutator (matrixUnit 3 3 + matrixUnit 4 4) (matrixUnit i j) = 0
  simp only [commutator_add_left, matrixUnit_commutator]
  fin_cases i <;> fin_cases j <;> simp_all [matrixUnit]

/-- Every number-conserving matrix unit preserves total particle number,
    hence each exterior-degree sector. -/
theorem totalNumber_commutes_matrixUnit (i j : Mode) :
    commutator totalNumber (matrixUnit i j) = 0 := by
  change commutator
    (((matrixUnit 0 0 + matrixUnit 1 1) + matrixUnit 2 2) +
      (matrixUnit 3 3 + matrixUnit 4 4)) (matrixUnit i j) = 0
  simp only [commutator_add_left, matrixUnit_commutator]
  fin_cases i <;> fin_cases j <;> simp [matrixUnit] <;> ring

/-- The `gl(3) ⊕ gl(2)` matrix-unit generators preserve every joint
    color/weak occupation eigenspace. -/
theorem block_matrixUnit_preserves_weightSpace
    (i j : Mode) (hblock : (i.val < 3) = (j.val < 3))
    (p q : ℕ) (ψ : blockWeightSpace p q) :
    matrixUnit i j ψ.1 ∈ blockWeightSpace p q := by
  have hColor := colorNumber_commutes_block_matrixUnit i j hblock
  have hWeak := weakNumber_commutes_block_matrixUnit i j hblock
  have hColorComm : colorNumber * matrixUnit i j =
      matrixUnit i j * colorNumber := by
    exact sub_eq_zero.mp hColor
  have hWeakComm : weakNumber * matrixUnit i j =
      matrixUnit i j * weakNumber := by
    exact sub_eq_zero.mp hWeak
  constructor
  · calc
      colorNumber (matrixUnit i j ψ.1) =
          matrixUnit i j (colorNumber ψ.1) := by
            change (colorNumber * matrixUnit i j) ψ.1 =
              (matrixUnit i j * colorNumber) ψ.1
            rw [hColorComm]
      _ = matrixUnit i j ((p : ℂ) • ψ.1) := by rw [ψ.2.1]
      _ = (p : ℂ) • matrixUnit i j ψ.1 := by simp
  · calc
      weakNumber (matrixUnit i j ψ.1) =
          matrixUnit i j (weakNumber ψ.1) := by
            change (weakNumber * matrixUnit i j) ψ.1 =
              (matrixUnit i j * weakNumber) ψ.1
            rw [hWeakComm]
      _ = matrixUnit i j ((q : ℂ) • ψ.1) := by rw [ψ.2.2]
      _ = (q : ℂ) • matrixUnit i j ψ.1 := by simp

/-- The hypercharge generator induced by the determinant-balanced `3+2`
    splitting, acting on the five-mode Fock space. -/
noncomputable def hyperchargeOperator : Module.End ℂ State :=
  (-(1 / 3 : ℂ)) • colorNumber + (1 / 2 : ℂ) • weakNumber

/-- Hypercharge is scalar on each block-weight space, with eigenvalue
    `-p/3 + q/2` for color occupation `p` and weak occupation `q`. -/
theorem hypercharge_eigenvalue (p q : ℕ) (ψ : blockWeightSpace p q) :
    hyperchargeOperator ψ.1 =
      (-(p : ℂ) / 3 + (q : ℂ) / 2) • ψ.1 := by
  change ((-(1 / 3 : ℂ)) • colorNumber +
      (1 / 2 : ℂ) • weakNumber) ψ.1 = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ψ.2.1, ψ.2.2]
  simp only [smul_smul]
  rw [← add_smul]
  congr 1
  ring

/-- Occupation-basis vectors are eigenvectors of both block-number operators. -/
def basisKet (s : Basis) : State := fun t => if t = s then 1 else 0

theorem colorNumber_basisKet (s : Basis) :
    colorNumber (basisKet s) = (colorCount s : ℂ) • basisKet s := by
  ext t
  by_cases h : t = s
  · subst t
    simp [colorNumber_basis_action, basisKet, colorCount]
  · simp [colorNumber_basis_action, basisKet, h]

theorem weakNumber_basisKet (s : Basis) :
    weakNumber (basisKet s) = (weakCount s : ℂ) • basisKet s := by
  ext t
  by_cases h : t = s
  · subst t
    simp [weakNumber_basis_action, basisKet, weakCount]
  · simp [weakNumber_basis_action, basisKet, h]

theorem basisKet_mem_blockWeightSpace (s : Basis) :
    basisKet s ∈ blockWeightSpace (colorCount s) (weakCount s) := by
  exact ⟨colorNumber_basisKet s, weakNumber_basisKet s⟩

/-- Occupation configurations in a fixed `3+2` block-weight sector. -/
abbrev BlockOccupation (p q : ℕ) :=
  {s : Basis // colorCount s = p ∧ weakCount s = q}

/-- Extend coefficients on a fixed block-occupation basis by zero to the
    full Fock occupation basis. -/
def blockExtend (p q : ℕ) (v : BlockOccupation p q → ℂ) : State :=
  fun s => if h : colorCount s = p ∧ weakCount s = q then v ⟨s, h⟩ else 0

/-- A joint number-eigenvector is supported only on occupations with its
    prescribed color and weak counts. -/
theorem blockWeightSpace_support (p q : ℕ)
    (ψ : blockWeightSpace p q) (s : Basis)
    (hbad : ¬ (colorCount s = p ∧ weakCount s = q)) :
    ψ.1 s = 0 := by
  by_cases hc : colorCount s = p
  · have hw : weakCount s ≠ q := by
      intro hq
      exact hbad ⟨hc, hq⟩
    have heq := congrArg (fun f : State => f s) ψ.2.2
    change weakNumber ψ.1 s = ((q : ℂ) • ψ.1) s at heq
    rw [weakNumber_basis_action] at heq
    simp only [Pi.smul_apply, smul_eq_mul] at heq
    have hwc : ((if (3 : Mode) ∈ s then (1 : ℂ) else 0) +
        (if (4 : Mode) ∈ s then (1 : ℂ) else 0)) = (weakCount s : ℂ) := by
      simp [weakCount]
    rw [hwc] at heq
    have hcast : (weakCount s : ℂ) ≠ (q : ℂ) := by
      intro h
      apply hw
      exact_mod_cast h
    have hmul : ((weakCount s : ℂ) - (q : ℂ)) * ψ.1 s = 0 := by
      calc
        _ = (weakCount s : ℂ) * ψ.1 s - (q : ℂ) * ψ.1 s := by ring
        _ = 0 := by rw [heq]; ring
    rcases mul_eq_zero.mp hmul with hz | hv
    · exact (hcast (sub_eq_zero.mp hz)).elim
    · exact hv
  · have heq := congrArg (fun f : State => f s) ψ.2.1
    change colorNumber ψ.1 s = ((p : ℂ) • ψ.1) s at heq
    rw [colorNumber_basis_action] at heq
    simp only [Pi.smul_apply, smul_eq_mul] at heq
    have hcc : ((if (0 : Mode) ∈ s then (1 : ℂ) else 0) +
        (if (1 : Mode) ∈ s then (1 : ℂ) else 0) +
        (if (2 : Mode) ∈ s then (1 : ℂ) else 0)) = (colorCount s : ℂ) := by
      simp [colorCount]
    rw [hcc] at heq
    have hcast : (colorCount s : ℂ) ≠ (p : ℂ) := by
      intro h
      apply hc
      exact_mod_cast h
    have hmul : ((colorCount s : ℂ) - (p : ℂ)) * ψ.1 s = 0 := by
      calc
        _ = (colorCount s : ℂ) * ψ.1 s - (p : ℂ) * ψ.1 s := by ring
        _ = 0 := by rw [heq]; ring
    rcases mul_eq_zero.mp hmul with hz | hv
    · exact (hcast (sub_eq_zero.mp hz)).elim
    · exact hv

/-- Extension by zero lands in the simultaneous color/weak eigenspace. -/
theorem blockExtend_mem (p q : ℕ) (v : BlockOccupation p q → ℂ) :
    blockExtend p q v ∈ blockWeightSpace p q := by
  constructor
  · ext s
    rw [colorNumber_basis_action]
    by_cases h : colorCount s = p ∧ weakCount s = q
    · have hcc : ((if (0 : Mode) ∈ s then (1 : ℂ) else 0) +
        (if (1 : Mode) ∈ s then (1 : ℂ) else 0) +
        (if (2 : Mode) ∈ s then (1 : ℂ) else 0)) = (colorCount s : ℂ) := by
        simp [colorCount]
      rw [hcc, h.1]
      simp [blockExtend, h, smul_eq_mul]
    · simp [blockExtend, h, smul_eq_mul]
  · ext s
    rw [weakNumber_basis_action]
    by_cases h : colorCount s = p ∧ weakCount s = q
    · have hwc : ((if (3 : Mode) ∈ s then (1 : ℂ) else 0) +
        (if (4 : Mode) ∈ s then (1 : ℂ) else 0)) = (weakCount s : ℂ) := by
        simp [weakCount]
      rw [hwc, h.2]
      simp [blockExtend, h, smul_eq_mul]
    · simp [blockExtend, h, smul_eq_mul]

/-- The weight eigenspace is exactly the coefficient-function space on its
    occupation basis.  This identifies the invariant submodules themselves,
    not only their dimensions. -/
def blockWeightEquiv (p q : ℕ) :
    (BlockOccupation p q → ℂ) ≃ₗ[ℂ] blockWeightSpace p q where
  toFun v := ⟨blockExtend p q v, blockExtend_mem p q v⟩
  invFun ψ := fun s => ψ.1 s.1
  left_inv := by
    intro v
    funext s
    simp [blockExtend, s.2]
  right_inv := by
    intro ψ
    apply Subtype.ext
    funext s
    by_cases h : colorCount s = p ∧ weakCount s = q
    · simp [blockExtend, h]
    · have hzero : ψ.1 s = 0 := blockWeightSpace_support p q ψ s h
      simp [blockExtend, h, hzero]
  map_add' := by
    intro v w
    apply Subtype.ext
    funext s
    by_cases h : colorCount s = p ∧ weakCount s = q <;>
      simp [blockExtend, h]
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext s
    by_cases h : colorCount s = p ∧ weakCount s = q <;>
      simp [blockExtend, h, smul_eq_mul]

/-- The fixed exterior-degree subspace `Λⁿ ℂ⁵`, represented as the
    eigenspace of total particle number. -/
def degreeSpace (n : ℕ) : Submodule ℂ State where
  carrier := {ψ | totalNumber ψ = (n : ℂ) • ψ}
  zero_mem' := by simp
  add_mem' := by
    intro ψ φ hψ hφ
    simp only [Set.mem_setOf_eq] at hψ hφ ⊢
    rw [map_add, hψ, hφ]
    simp [smul_add]
  smul_mem' := by
    intro c ψ hψ
    simp only [Set.mem_setOf_eq] at hψ ⊢
    rw [map_smul, hψ]
    simp [smul_smul, mul_comm]

/-- Each matrix unit `aᵢ†aⱼ` preserves total particle number and every
    exterior-degree submodule. -/
theorem matrixUnit_preserves_degree (i j : Mode) (n : ℕ)
    (ψ : degreeSpace n) :
    matrixUnit i j ψ.1 ∈ degreeSpace n := by
  have hcomm := totalNumber_commutes_matrixUnit i j
  have hcomm' : totalNumber * matrixUnit i j = matrixUnit i j * totalNumber :=
    sub_eq_zero.mp hcomm
  change totalNumber (matrixUnit i j ψ.1) =
    (n : ℂ) • matrixUnit i j ψ.1
  calc
    totalNumber (matrixUnit i j ψ.1) = matrixUnit i j (totalNumber ψ.1) := by
      change (totalNumber * matrixUnit i j) ψ.1 =
        (matrixUnit i j * totalNumber) ψ.1
      rw [hcomm']
    _ = matrixUnit i j ((n : ℂ) • ψ.1) := by rw [ψ.2]
    _ = (n : ℂ) • matrixUnit i j ψ.1 := by simp

/-- Each `3+2` block-weight sector lies in the corresponding exterior degree. -/
theorem blockWeightSpace_le_degreeSpace (p q : ℕ) :
    blockWeightSpace p q ≤ degreeSpace (p + q) := by
  intro ψ hψ
  change totalNumber ψ = ((p + q : ℕ) : ℂ) • ψ
  change colorNumber ψ = (p : ℂ) • ψ ∧
    weakNumber ψ = (q : ℂ) • ψ at hψ
  change colorNumber ψ + weakNumber ψ =
    ((p + q : ℕ) : ℂ) • ψ
  rw [hψ.1, hψ.2]
  simp [Nat.cast_add, add_smul]

/-- The color and weak occupation counts add to the total number of
    occupied modes on every canonical basis configuration. -/
theorem basis_card_eq_color_add_weak (s : Basis) :
    s.card = colorCount s + weakCount s := by
  classical
  fin_cases s <;> simp [colorCount, weakCount]

/-- Every joint block-weight space with even total occupation lies inside the
    positive-chirality/even-parity Fock submodule. -/
theorem blockWeightSpace_le_evenSubmodule (p q : ℕ)
    (hEven : (p + q) % 2 = 0) :
    blockWeightSpace p q ≤ evenSubmodule := by
  intro ψ hψ
  change parityEnd ψ = ψ
  funext s
  by_cases h : colorCount s = p ∧ weakCount s = q
  · have hcard := basis_card_eq_color_add_weak s
    have hParity : s.card % 2 = 0 := by
      rw [hcard, h.1, h.2]
      exact hEven
    simp [parityEnd, paritySign, hParity]
  · have hzero : ψ s = 0 :=
      blockWeightSpace_support p q ⟨ψ, hψ⟩ s h
    simp [parityEnd, paritySign, hzero]

/-- A number-conserving bilinear preserves the chiral/even Fock sector. -/
theorem matrixUnit_preserves_evenSubmodule (i j : Mode)
    (ψ : State) (hψ : ψ ∈ evenSubmodule) :
    matrixUnit i j ψ ∈ evenSubmodule := by
  have hcomm := parity_commutes_with_product parityEnd
    (createEnd i) (annihilateEnd j)
    (parity_anticommutes_creation i) (parity_anticommutes_annihilation j)
  change parityEnd ψ = ψ at hψ
  change parityEnd (matrixUnit i j ψ) = matrixUnit i j ψ
  calc
    parityEnd (matrixUnit i j ψ) = matrixUnit i j (parityEnd ψ) := by
      have h := congrArg (fun T : Module.End ℂ State => T ψ) hcomm
      simpa [matrixUnit] using h
    _ = matrixUnit i j ψ := by rw [hψ]

/-- The exterior-degree two-form branching: `3 + 6 + 1 = 10`. -/
theorem two_form_block_branching_dimensions :
    Fintype.card (BlockOccupation 2 0) = 3 ∧
    Fintype.card (BlockOccupation 1 1) = 6 ∧
    Fintype.card (BlockOccupation 0 2) = 1 := by
  decide

/-- The exterior-degree four-form branching: `3 + 2 = 5`. -/
theorem four_form_block_branching_dimensions :
    Fintype.card (BlockOccupation 2 2) = 3 ∧
    Fintype.card (BlockOccupation 3 1) = 2 := by
  decide

/-- The degree-zero sector is the invariant vacuum singlet. -/
theorem vacuum_block_branching_dimension :
    Fintype.card (BlockOccupation 0 0) = 1 := by
  decide

/-- Every even five-mode occupation belongs to exactly one of the six
    `3+2` block sectors appearing in the one-generation branching. -/
theorem even_basis_block_classification (s : EvenBasis) :
    (colorCount s.1 = 0 ∧ weakCount s.1 = 0) ∨
    (colorCount s.1 = 2 ∧ weakCount s.1 = 0) ∨
    (colorCount s.1 = 1 ∧ weakCount s.1 = 1) ∨
    (colorCount s.1 = 0 ∧ weakCount s.1 = 2) ∨
    (colorCount s.1 = 2 ∧ weakCount s.1 = 2) ∨
    (colorCount s.1 = 3 ∧ weakCount s.1 = 1) := by
  rcases s with ⟨s, hs⟩
  fin_cases s <;>
    simp [colorCount, weakCount] at hs ⊢

/-- All six one-generation matter blocks are subspaces of the chiral
    sixteen-dimensional sector. -/
theorem one_generation_blocks_are_chiral :
    blockWeightSpace 0 0 ≤ evenSubmodule ∧
    blockWeightSpace 2 0 ≤ evenSubmodule ∧
    blockWeightSpace 1 1 ≤ evenSubmodule ∧
    blockWeightSpace 0 2 ≤ evenSubmodule ∧
    blockWeightSpace 2 2 ≤ evenSubmodule ∧
    blockWeightSpace 3 1 ≤ evenSubmodule := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact blockWeightSpace_le_evenSubmodule _ _ (by norm_num)

/-- The exact five-sector hypercharge table from `Y = -N₃/3 + N₂/2`. -/
theorem hypercharge_branching_table :
    (-(0 : ℚ) / 3 + 0 / 2) = 0 ∧
    (-(2 : ℚ) / 3 + 0 / 2) = -(2 / 3 : ℚ) ∧
    (-(1 : ℚ) / 3 + 1 / 2) = 1 / 6 ∧
    (-(0 : ℚ) / 3 + 2 / 2) = 1 ∧
    (-(2 : ℚ) / 3 + 2 / 2) = 1 / 3 ∧
    (-(3 : ℚ) / 3 + 1 / 2) = -(1 / 2 : ℚ) := by
  norm_num

/-- The six blocks have dimensions summing to the 16-dimensional chiral
    Fock sector: `1 + 3 + 6 + 1 + 3 + 2 = 16`. -/
theorem one_generation_block_dimension_sum :
    1 + Fintype.card (BlockOccupation 2 0) +
      Fintype.card (BlockOccupation 1 1) +
      Fintype.card (BlockOccupation 0 2) +
      Fintype.card (BlockOccupation 2 2) +
      Fintype.card (BlockOccupation 3 1) = 16 := by
  rw [two_form_block_branching_dimensions.1,
      two_form_block_branching_dimensions.2.1,
      two_form_block_branching_dimensions.2.2,
      four_form_block_branching_dimensions.1,
      four_form_block_branching_dimensions.2]


/-! ## Electroweak charge and the central hypercharge direction -/

/-- The third weak-isospin generator on the five-mode Fock space.
    Modes `3` and `4` form the weak doublet, with weights `+1/2` and `-1/2`. -/
noncomputable def weakIsospin3Operator : Module.End ℂ State :=
  (1 / 2 : ℂ) • (numberOperator 3 - numberOperator 4)

/-- The weak-isospin weight of an occupation basis vector. -/
def weakIsospinWeight (s : Basis) : ℚ :=
  (if (3 : Mode) ∈ s then 1 / 2 else 0) -
    (if (4 : Mode) ∈ s then 1 / 2 else 0)

/-- Electromagnetic charge, `Q = T₃ + Y`, represented on Fock space. -/
noncomputable def electricChargeOperator : Module.End ℂ State :=
  weakIsospin3Operator + hyperchargeOperator

/-- The electric charge of an occupation basis vector. -/
def electricChargeWeight (s : Basis) : ℚ :=
  weakIsospinWeight s - (colorCount s : ℚ) / 3 +
    (weakCount s : ℚ) / 2

/-- The represented hypercharge commutes with every block-diagonal matrix
    unit.  Thus its `u(1)` direction is central relative to the represented
    `gl(3) ⊕ gl(2)` action. -/
theorem hypercharge_commutes_block_matrixUnit (i j : Mode)
    (hblock : (i.val < 3) = (j.val < 3)) :
    commutator hyperchargeOperator (matrixUnit i j) = 0 := by
  have hColor := colorNumber_commutes_block_matrixUnit i j hblock
  have hWeak := weakNumber_commutes_block_matrixUnit i j hblock
  unfold hyperchargeOperator
  rw [commutator_add_left]
  have hScaleColor :
      commutator ((-(1 / 3 : ℂ)) • colorNumber) (matrixUnit i j) =
        (-(1 / 3 : ℂ)) • commutator colorNumber (matrixUnit i j) := by
    simp [commutator, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hScaleWeak :
      commutator ((1 / 2 : ℂ) • weakNumber) (matrixUnit i j) =
        (1 / 2 : ℂ) • commutator weakNumber (matrixUnit i j) := by
    simp [commutator, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hScaleColor, hScaleWeak, hColor, hWeak]
  simp

/-- Hypercharge is central relative to every represented color Cartan
    generator. -/
theorem hypercharge_commutes_colorCartan01 :
    commutator hyperchargeOperator
      (matrixUnit 0 0 - matrixUnit 1 1) = 0 := by
  have h0 := hypercharge_commutes_block_matrixUnit 0 0 (by rfl)
  have h1 := hypercharge_commutes_block_matrixUnit 1 1 (by rfl)
  rw [commutator_sub_right, h0, h1]
  simp

/-- The second independent color Cartan generator also commutes with
    hypercharge. -/
theorem hypercharge_commutes_colorCartan12 :
    commutator hyperchargeOperator
      (matrixUnit 1 1 - matrixUnit 2 2) = 0 := by
  have h1 := hypercharge_commutes_block_matrixUnit 1 1 (by rfl)
  have h2 := hypercharge_commutes_block_matrixUnit 2 2 (by rfl)
  rw [commutator_sub_right, h1, h2]
  simp

/-- The weak Cartan generator commutes with hypercharge. -/
theorem hypercharge_commutes_weakCartan :
    commutator hyperchargeOperator
      (matrixUnit 3 3 - matrixUnit 4 4) = 0 := by
  have h3 := hypercharge_commutes_block_matrixUnit 3 3 (by rfl)
  have h4 := hypercharge_commutes_block_matrixUnit 4 4 (by rfl)
  rw [commutator_sub_right, h3, h4]
  simp

/-- The weak Cartan operator is diagonal in the occupation basis. -/
theorem weakIsospin3_basisKet (s : Basis) :
    weakIsospin3Operator (basisKet s) =
      (weakIsospinWeight s : ℂ) • basisKet s := by
  ext t
  by_cases h : t = s
  · subst t
    by_cases h3 : (3 : Mode) ∈ s <;> by_cases h4 : (4 : Mode) ∈ s <;>
      simp [weakIsospin3Operator, weakIsospinWeight, h3, h4,
        numberOperator_basis_action, basisKet, smul_eq_mul] <;>
      first | norm_num | (push_cast <;> norm_num)
  · simp [weakIsospin3Operator, weakIsospinWeight,
      numberOperator_basis_action, basisKet, h, smul_eq_mul] <;> ring

/-- The complete electric-charge operator is diagonal on every occupation
    basis vector, with eigenvalue `T₃ + Y`. -/
theorem electricCharge_basisKet (s : Basis) :
    electricChargeOperator (basisKet s) =
      (electricChargeWeight s : ℂ) • basisKet s := by
  change weakIsospin3Operator (basisKet s) +
    hyperchargeOperator (basisKet s) = _
  rw [weakIsospin3_basisKet s]
  rw [hypercharge_eigenvalue (colorCount s) (weakCount s)
    ⟨basisKet s, basisKet_mem_blockWeightSpace s⟩]
  rw [← add_smul]
  congr 1
  rw [electricChargeWeight]
  push_cast
  ring

/-! ### Charges of the six left-handed Weyl sectors -/

/-- Up-type component of the quark doublet has electric charge `+2/3`. -/
theorem electric_charge_up_component (s : Basis)
    (hc : colorCount s = 1) (h3 : (3 : Mode) ∈ s)
    (h4 : (4 : Mode) ∉ s) :
    electricChargeWeight s = 2 / 3 := by
  have hw : weakCount s = 1 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- Down-type component of the quark doublet has electric charge `-1/3`. -/
theorem electric_charge_down_component (s : Basis)
    (hc : colorCount s = 1) (h3 : (3 : Mode) ∉ s)
    (h4 : (4 : Mode) ∈ s) :
    electricChargeWeight s = -(1 / 3 : ℚ) := by
  have hw : weakCount s = 1 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- Neutrino component of the lepton doublet has electric charge zero. -/
theorem electric_charge_neutrino_component (s : Basis)
    (hc : colorCount s = 3) (h3 : (3 : Mode) ∈ s)
    (h4 : (4 : Mode) ∉ s) :
    electricChargeWeight s = 0 := by
  have hw : weakCount s = 1 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- Charged-lepton component of the lepton doublet has electric charge `-1`. -/
theorem electric_charge_lepton_component (s : Basis)
    (hc : colorCount s = 3) (h3 : (3 : Mode) ∉ s)
    (h4 : (4 : Mode) ∈ s) :
    electricChargeWeight s = -1 := by
  have hw : weakCount s = 1 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- The left-handed conjugate up-quark singlet has charge `-2/3`. -/
theorem electric_charge_up_conjugate (s : Basis)
    (hc : colorCount s = 2) (h3 : (3 : Mode) ∉ s)
    (h4 : (4 : Mode) ∉ s) :
    electricChargeWeight s = -(2 / 3 : ℚ) := by
  have hw : weakCount s = 0 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- The left-handed conjugate down-quark singlet has charge `+1/3`. -/
theorem electric_charge_down_conjugate (s : Basis)
    (hc : colorCount s = 2) (h3 : (3 : Mode) ∈ s)
    (h4 : (4 : Mode) ∈ s) :
    electricChargeWeight s = 1 / 3 := by
  have hw : weakCount s = 2 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- The left-handed charged-lepton conjugate has charge `+1`. -/
theorem electric_charge_charged_lepton_conjugate (s : Basis)
    (hc : colorCount s = 0) (h3 : (3 : Mode) ∈ s)
    (h4 : (4 : Mode) ∈ s) :
    electricChargeWeight s = 1 := by
  have hw : weakCount s = 2 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- The neutral conjugate-neutrino singlet has charge zero. -/
theorem electric_charge_neutrino_conjugate (s : Basis)
    (hc : colorCount s = 0) (h3 : (3 : Mode) ∉ s)
    (h4 : (4 : Mode) ∉ s) :
    electricChargeWeight s = 0 := by
  have hw : weakCount s = 0 := by simp [weakCount, h3, h4]
  simp [electricChargeWeight, weakIsospinWeight, hc, hw, h3, h4] <;> norm_num

/-- The conventional unified normalization converts the fundamental
    hypercharge trace norm `5/6` to `1/2`. -/
theorem normalized_hypercharge_trace_norm :
    (3 / 5 : ℚ) * (5 / 6) = 1 / 2 := by
  norm_num


/-! ## Explicit `sl(3) ⊕ sl(2)` Chevalley generators -/

/-- Positive simple-root generator for the first color root. -/
def colorE1 : Module.End ℂ State := matrixUnit 0 1
/-- Negative simple-root generator for the first color root. -/
def colorF1 : Module.End ℂ State := matrixUnit 1 0
/-- Positive simple-root generator for the second color root. -/
def colorE2 : Module.End ℂ State := matrixUnit 1 2
/-- Negative simple-root generator for the second color root. -/
def colorF2 : Module.End ℂ State := matrixUnit 2 1
/-- First color Cartan generator. -/
def colorH1 : Module.End ℂ State := matrixUnit 0 0 - matrixUnit 1 1
/-- Second color Cartan generator. -/
def colorH2 : Module.End ℂ State := matrixUnit 1 1 - matrixUnit 2 2
/-- The highest positive color-root generator. -/
def colorE12 : Module.End ℂ State := matrixUnit 0 2
/-- The highest negative color-root generator. -/
def colorF12 : Module.End ℂ State := matrixUnit 2 0

/-- `[h₁,e₁] = 2e₁`. -/
theorem color_chevalley_h1_e1 :
    commutator colorH1 colorE1 = 2 • colorE1 := by
  simp [colorH1, colorE1, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

/-- `[h₁,f₁] = -2f₁`. -/
theorem color_chevalley_h1_f1 :
    commutator colorH1 colorF1 = (-2 : ℂ) • colorF1 := by
  simp [colorH1, colorF1, commutator_sub_left, matrixUnit_commutator]
  all_goals module

/-- `[h₂,e₂] = 2e₂`. -/
theorem color_chevalley_h2_e2 :
    commutator colorH2 colorE2 = 2 • colorE2 := by
  simp [colorH2, colorE2, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

/-- `[h₂,f₂] = -2f₂`. -/
theorem color_chevalley_h2_f2 :
    commutator colorH2 colorF2 = (-2 : ℂ) • colorF2 := by
  simp [colorH2, colorF2, commutator_sub_left, matrixUnit_commutator]
  all_goals module

/-- The off-diagonal Cartan entries are the `A₂` Cartan matrix entries. -/
theorem color_chevalley_h1_e2 :
    commutator colorH1 colorE2 = -colorE2 := by
  simp [colorH1, colorE2, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

theorem color_chevalley_h2_e1 :
    commutator colorH2 colorE1 = -colorE1 := by
  simp [colorH2, colorE1, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

theorem color_chevalley_h1_f2 :
    commutator colorH1 colorF2 = colorF2 := by
  simp [colorH1, colorF2, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

theorem color_chevalley_h2_f1 :
    commutator colorH2 colorF1 = colorF1 := by
  simp [colorH2, colorF1, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

/-- Opposite simple roots recover the two Cartan generators. -/
theorem color_chevalley_e1_f1 :
    commutator colorE1 colorF1 = colorH1 := by
  simp [colorE1, colorF1, colorH1, matrixUnit_commutator]
  <;> noncomm_ring

theorem color_chevalley_e2_f2 :
    commutator colorE2 colorF2 = colorH2 := by
  simp [colorE2, colorF2, colorH2, matrixUnit_commutator]
  <;> noncomm_ring

/-- The two simple positive roots generate the highest positive root. -/
theorem color_chevalley_e1_e2 :
    commutator colorE1 colorE2 = colorE12 := by
  simp [colorE1, colorE2, colorE12, matrixUnit_commutator]
  <;> noncomm_ring

/-- The two simple negative roots generate the highest negative root,
    with the standard Chevalley ordering. -/
theorem color_chevalley_f2_f1 :
    commutator colorF2 colorF1 = colorF12 := by
  simp [colorF2, colorF1, colorF12, matrixUnit_commutator]
  <;> noncomm_ring

/-- The two color Cartan generators commute. -/
theorem color_chevalley_cartan_commute :
    commutator colorH1 colorH2 = 0 := by
  simp [colorH1, colorH2, commutator_sub_left,
    commutator_sub_right, matrixUnit_commutator]
  <;> noncomm_ring

/-- The nonadjacent color root generators commute. -/
theorem color_chevalley_e1_f2 :
    commutator colorE1 colorF2 = 0 := by
  simp [colorE1, colorF2, matrixUnit_commutator]
  <;> noncomm_ring

theorem color_chevalley_e2_f1 :
    commutator colorE2 colorF1 = 0 := by
  simp [colorE2, colorF1, matrixUnit_commutator]
  <;> noncomm_ring

/-- Commutator with a negated element picks up a sign. -/
private theorem commutator_neg_right {A : Type*} [Ring A] (x y : A) :
    commutator x (-y) = -commutator x y := by
  unfold commutator
  noncomm_ring

/-- The positive `A₂` Serre relation for the first simple root. -/
theorem color_serre_e1_e2 :
    commutator colorE1 (commutator colorE1 colorE2) = 0 := by
  rw [color_chevalley_e1_e2]
  simp [colorE1, colorE12, matrixUnit_commutator]
  <;> noncomm_ring

/-- The positive `A₂` Serre relation for the second simple root. -/
theorem color_serre_e2_e1 :
    commutator colorE2 (commutator colorE2 colorE1) = 0 := by
  have h : commutator colorE2 colorE1 = -colorE12 := by
    simp [colorE2, colorE1, colorE12, matrixUnit_commutator]
    <;> noncomm_ring
  rw [h]
  simp [colorE2, colorE12, matrixUnit_commutator, commutator_neg_right]

/-- The negative `A₂` Serre relation for the first simple root. -/
theorem color_serre_f1_f2 :
    commutator colorF1 (commutator colorF1 colorF2) = 0 := by
  have h : commutator colorF1 colorF2 = -colorF12 := by
    simp [colorF1, colorF2, colorF12, matrixUnit_commutator]
    <;> noncomm_ring
  rw [h]
  simp [colorF1, colorF12, matrixUnit_commutator, commutator_neg_right]

/-- The negative `A₂` Serre relation for the second simple root. -/
theorem color_serre_f2_f1 :
    commutator colorF2 (commutator colorF2 colorF1) = 0 := by
  rw [color_chevalley_f2_f1]
  simp [colorF2, colorF12, matrixUnit_commutator]
  <;> noncomm_ring

/-! ### The represented weak `sl(2)` Chevalley triple -/

/-- Weak-isospin raising generator. -/
def weakE : Module.End ℂ State := matrixUnit 3 4
/-- Weak-isospin lowering generator. -/
def weakF : Module.End ℂ State := matrixUnit 4 3
/-- Weak-isospin Cartan generator, normalized as `2 T₃`. -/
def weakH : Module.End ℂ State := matrixUnit 3 3 - matrixUnit 4 4

theorem weak_chevalley_h_e :
    commutator weakH weakE = 2 • weakE := by
  simp [weakH, weakE, commutator_sub_left, matrixUnit_commutator]
  <;> noncomm_ring

theorem weak_chevalley_h_f :
    commutator weakH weakF = (-2 : ℂ) • weakF := by
  simp [weakH, weakF, commutator_sub_left, matrixUnit_commutator]
  all_goals module

theorem weak_chevalley_e_f :
    commutator weakE weakF = weakH := by
  simp [weakE, weakF, weakH, matrixUnit_commutator]
  <;> noncomm_ring

/-! ### Commutation of the two nonabelian factors -/

/-- A color matrix unit commutes with a weak matrix unit. -/
theorem color_weak_matrixUnits_commute (i j k l : Mode)
    (hi : i.val < 3) (hj : j.val < 3)
    (hk : 3 ≤ k.val) (hl : 3 ≤ l.val) :
    commutator (matrixUnit i j) (matrixUnit k l) = 0 := by
  rw [matrixUnit_commutator]
  have hjk : j ≠ k := by
    intro h
    have : j.val = k.val := congrArg Fin.val h
    omega
  have hli : l ≠ i := by
    intro h
    have : l.val = i.val := congrArg Fin.val h
    omega
  simp [hjk, hli]

/-- The electric charge operator commutes with the color matrix-unit action. -/
theorem electricCharge_commutes_color_matrixUnit (i j : Mode)
    (hi : i.val < 3) (hj : j.val < 3) :
    commutator electricChargeOperator (matrixUnit i j) = 0 := by
  have h3 : commutator (numberOperator 3) (matrixUnit i j) = 0 := by
    change commutator (matrixUnit 3 3) (matrixUnit i j) = 0
    rw [matrixUnit_commutator]
    have hji : j ≠ 3 := by
      intro h
      have : j.val = 3 := congrArg Fin.val h
      omega
    have hii : i ≠ 3 := by
      intro h
      have : i.val = 3 := congrArg Fin.val h
      omega
    simp [hji, Ne.symm hii]
  have h4 : commutator (numberOperator 4) (matrixUnit i j) = 0 := by
    change commutator (matrixUnit 4 4) (matrixUnit i j) = 0
    rw [matrixUnit_commutator]
    have hji : j ≠ 4 := by
      intro h
      have : j.val = 4 := congrArg Fin.val h
      omega
    have hii : i ≠ 4 := by
      intro h
      have : i.val = 4 := congrArg Fin.val h
      omega
    simp [hji, Ne.symm hii]
  have hT : commutator weakIsospin3Operator (matrixUnit i j) = 0 := by
    unfold weakIsospin3Operator
    rw [commutator_smul_left, commutator_sub_left, h3, h4]
    simp
  have hY := hypercharge_commutes_block_matrixUnit i j (by simp [hi, hj])
  unfold electricChargeOperator
  rw [commutator_add_left, hT, hY]
  simp

/-! ### Electric charge of the weak ladder transitions -/

/-- The weak raising operator increases the `T₃` weight by one. -/
theorem weakIsospin3_raising_commutator :
    commutator weakIsospin3Operator weakE = weakE := by
  have h3 : commutator (numberOperator 3) weakE = weakE := by
    change commutator (matrixUnit 3 3) (matrixUnit 3 4) = _
    simp [weakE, matrixUnit_commutator]
    <;> noncomm_ring
  have h4 : commutator (numberOperator 4) weakE = -weakE := by
    change commutator (matrixUnit 4 4) (matrixUnit 3 4) = _
    simp [weakE, matrixUnit_commutator]
    <;> noncomm_ring
  unfold weakIsospin3Operator
  rw [commutator_smul_left, commutator_sub_left, h3, h4]
  calc
    (1 / 2 : ℂ) • (weakE - -weakE) =
        (1 / 2 : ℂ) • ((2 : ℂ) • weakE) := by
          congr 1
          simp [two_smul]
    _ = (((1 / 2 : ℂ) * 2) • weakE) := by rw [smul_smul]
    _ = weakE := by norm_num

/-- The weak lowering operator decreases the `T₃` weight by one. -/
theorem weakIsospin3_lowering_commutator :
    commutator weakIsospin3Operator weakF = -weakF := by
  have h3 : commutator (numberOperator 3) weakF = -weakF := by
    change commutator (matrixUnit 3 3) (matrixUnit 4 3) = _
    simp [weakF, matrixUnit_commutator]
  have h4 : commutator (numberOperator 4) weakF = weakF := by
    change commutator (matrixUnit 4 4) (matrixUnit 4 3) = _
    simp [weakF, matrixUnit_commutator]
  unfold weakIsospin3Operator
  rw [commutator_smul_left, commutator_sub_left, h3, h4]
  calc
    (1 / 2 : ℂ) • (-weakF - weakF) =
        (1 / 2 : ℂ) • ((-2 : ℂ) • weakF) := by
          congr 1
          module
    _ = (((1 / 2 : ℂ) * (-2)) • weakF) := by rw [smul_smul]
    _ = -weakF := by module

/-- Since hypercharge is central on the weak block, the electromagnetic
    charge commutator with the weak raising operator is exactly `+W⁺`. -/
theorem electricCharge_raising_commutator :
    commutator electricChargeOperator weakE = weakE := by
  have hY : commutator hyperchargeOperator weakE = 0 :=
    hypercharge_commutes_block_matrixUnit 3 4 (by simp)
  unfold electricChargeOperator
  rw [commutator_add_left, weakIsospin3_raising_commutator, hY]
  simp

/-- The electromagnetic charge commutator with the weak lowering operator is
    exactly `-W⁻`. -/
theorem electricCharge_lowering_commutator :
    commutator electricChargeOperator weakF = -weakF := by
  have hY : commutator hyperchargeOperator weakF = 0 :=
    hypercharge_commutes_block_matrixUnit 4 3 (by simp)
  unfold electricChargeOperator
  rw [commutator_add_left, weakIsospin3_lowering_commutator, hY]
  simp

end Uroboraeus.Physics.CanonicalFock

#print axioms Uroboraeus.Physics.CanonicalFock.endSmulMulAssoc
#print axioms Uroboraeus.Physics.CanonicalFock.endMulSmulComm
#print axioms Uroboraeus.Physics.CanonicalFock.endNegOneSmul
#print axioms Uroboraeus.Physics.CanonicalFock.matrixUnit_clifford_expression
#print axioms Uroboraeus.Physics.CanonicalFock.matrixUnit_offdiagonal_spinBivector_span
#print axioms Uroboraeus.Physics.CanonicalFock.annihilate_create_reorder
#print axioms Uroboraeus.Physics.CanonicalFock.matrixUnit_commutator
#print axioms Uroboraeus.Physics.CanonicalFock.colorNumber_basis_action
#print axioms Uroboraeus.Physics.CanonicalFock.weakNumber_basis_action
#print axioms Uroboraeus.Physics.CanonicalFock.commutator_add_left
#print axioms Uroboraeus.Physics.CanonicalFock.commutator_add_right
#print axioms Uroboraeus.Physics.CanonicalFock.commutator_sub_left
#print axioms Uroboraeus.Physics.CanonicalFock.commutator_sub_right
#print axioms Uroboraeus.Physics.CanonicalFock.commutator_smul_left
#print axioms Uroboraeus.Physics.CanonicalFock.colorNumber_commutes_block_matrixUnit
#print axioms Uroboraeus.Physics.CanonicalFock.weakNumber_commutes_block_matrixUnit
#print axioms Uroboraeus.Physics.CanonicalFock.totalNumber_commutes_matrixUnit
#print axioms Uroboraeus.Physics.CanonicalFock.block_matrixUnit_preserves_weightSpace
#print axioms Uroboraeus.Physics.CanonicalFock.hypercharge_eigenvalue
#print axioms Uroboraeus.Physics.CanonicalFock.colorNumber_basisKet
#print axioms Uroboraeus.Physics.CanonicalFock.weakNumber_basisKet
#print axioms Uroboraeus.Physics.CanonicalFock.basisKet_mem_blockWeightSpace
#print axioms Uroboraeus.Physics.CanonicalFock.blockWeightSpace_support
#print axioms Uroboraeus.Physics.CanonicalFock.blockExtend_mem
#print axioms Uroboraeus.Physics.CanonicalFock.matrixUnit_preserves_degree
#print axioms Uroboraeus.Physics.CanonicalFock.blockWeightSpace_le_degreeSpace
#print axioms Uroboraeus.Physics.CanonicalFock.basis_card_eq_color_add_weak
#print axioms Uroboraeus.Physics.CanonicalFock.blockWeightSpace_le_evenSubmodule
#print axioms Uroboraeus.Physics.CanonicalFock.matrixUnit_preserves_evenSubmodule
#print axioms Uroboraeus.Physics.CanonicalFock.two_form_block_branching_dimensions
#print axioms Uroboraeus.Physics.CanonicalFock.four_form_block_branching_dimensions
#print axioms Uroboraeus.Physics.CanonicalFock.vacuum_block_branching_dimension
#print axioms Uroboraeus.Physics.CanonicalFock.even_basis_block_classification
#print axioms Uroboraeus.Physics.CanonicalFock.one_generation_blocks_are_chiral
#print axioms Uroboraeus.Physics.CanonicalFock.hypercharge_branching_table
#print axioms Uroboraeus.Physics.CanonicalFock.one_generation_block_dimension_sum
#print axioms Uroboraeus.Physics.CanonicalFock.hypercharge_commutes_block_matrixUnit
#print axioms Uroboraeus.Physics.CanonicalFock.hypercharge_commutes_colorCartan01
#print axioms Uroboraeus.Physics.CanonicalFock.hypercharge_commutes_colorCartan12
#print axioms Uroboraeus.Physics.CanonicalFock.hypercharge_commutes_weakCartan
#print axioms Uroboraeus.Physics.CanonicalFock.weakIsospin3_basisKet
#print axioms Uroboraeus.Physics.CanonicalFock.electricCharge_basisKet
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_up_component
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_down_component
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_neutrino_component
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_lepton_component
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_up_conjugate
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_down_conjugate
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_charged_lepton_conjugate
#print axioms Uroboraeus.Physics.CanonicalFock.electric_charge_neutrino_conjugate
#print axioms Uroboraeus.Physics.CanonicalFock.normalized_hypercharge_trace_norm
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h1_e1
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h1_f1
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h2_e2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h2_f2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h1_e2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h2_e1
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h1_f2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_h2_f1
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_e1_f1
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_e2_f2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_e1_e2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_f2_f1
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_cartan_commute
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_e1_f2
#print axioms Uroboraeus.Physics.CanonicalFock.color_chevalley_e2_f1
#print axioms Uroboraeus.Physics.CanonicalFock.commutator_neg_right
#print axioms Uroboraeus.Physics.CanonicalFock.color_serre_e1_e2
#print axioms Uroboraeus.Physics.CanonicalFock.color_serre_e2_e1
#print axioms Uroboraeus.Physics.CanonicalFock.color_serre_f1_f2
#print axioms Uroboraeus.Physics.CanonicalFock.color_serre_f2_f1
#print axioms Uroboraeus.Physics.CanonicalFock.weak_chevalley_h_e
#print axioms Uroboraeus.Physics.CanonicalFock.weak_chevalley_h_f
#print axioms Uroboraeus.Physics.CanonicalFock.weak_chevalley_e_f
#print axioms Uroboraeus.Physics.CanonicalFock.color_weak_matrixUnits_commute
#print axioms Uroboraeus.Physics.CanonicalFock.electricCharge_commutes_color_matrixUnit
#print axioms Uroboraeus.Physics.CanonicalFock.weakIsospin3_raising_commutator
#print axioms Uroboraeus.Physics.CanonicalFock.weakIsospin3_lowering_commutator
#print axioms Uroboraeus.Physics.CanonicalFock.electricCharge_raising_commutator
#print axioms Uroboraeus.Physics.CanonicalFock.electricCharge_lowering_commutator