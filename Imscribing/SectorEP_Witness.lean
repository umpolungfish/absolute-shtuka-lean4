import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Imscribing.PericyclicSemioticFrobenoids

/-!
# Explicit 2×2 Non-Hermitian Jordan-Block Witness for `Sector_EP` (`CL9NK`)
Imports `Imscribing.PericyclicSemioticFrobenoids` and proves `Nonempty Sector_EP`
using concrete 2×2 complex matrices with zero `sorry`s.
-/

namespace Imscribing.PericyclicSemioticFrobenoids.MatrixWitness

/-- 2×2 complex operator carrier `Mat₂(ℂ)` over `Fin 2`. -/
abbrev Op2 := Fin 2 → Fin 2 → ℂ

/-- Explicit 2×2 matrix constructor `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℂ) : Op2
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

/-- Matrix addition. -/
def addOp (A B : Op2) : Op2 := fun i j => A i j + B i j

/-- Matrix subtraction. -/
def subOp (A B : Op2) : Op2 := fun i j => A i j - B i j

/-- Scalar multiplication. -/
def smulOp (c : ℂ) (A : Op2) : Op2 := fun i j => c * A i j

/-- 2×2 matrix multiplication `(A * B)ᵢⱼ = Aᵢ₀ B₀ⱼ + Aᵢ₁ B₁ⱼ`. -/
def mulOp (A B : Op2) : Op2 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- Conjugate transpose (Hermitian adjoint) `(A†)ᵢⱼ = star (Aⱼᵢ)`. -/
def adjointOp (A : Op2) : Op2 := fun i j => star (A j i)

/-- Zero operator `0`. -/
def zeroOp : Op2 := mat2 0 0 0 0

/-- Identity operator `I₂`. -/
def idOp : Op2 := mat2 1 0 0 1

/-- Jordan nilpotent bridge `J = [[0, 1], [0, 0]]` (`J² = 0`, `Tr(J) = 0`). -/
def jordanNil : Op2 := mat2 0 1 0 0

/-- Non-Hermitian Exceptional-Point Hamiltonian `H_ep(λ) = [[λ, 1], [0, λ]]`. -/
def H_witness (lam : ℂ) : Op2 := mat2 lam 1 0 lam

/-- Witness operator `X = [[1, 0], [0, 0]]` (rank-1 ground projector). -/
def X_witness : Op2 := mat2 1 0 0 0

/-- Witness operator `Y = [[0, 1], [1, 0]]` (Pauli-X crossing operator). -/
def Y_witness : Op2 := mat2 0 1 1 0

/-- Witness conjugate operator `P = [[0, i], [0, 0]]` (with `ℏ = 1`). -/
def P_witness : Op2 := mat2 0 Complex.I 0 0

/-- Witness asymptotic scale operator `ξ = [[10, 0], [0, 10]]`. -/
def xi_witness : Op2 := mat2 10 0 0 10

/-- Ground-state expectation functional `rank(A) := A₀₀ = ⟨0 | A | 0⟩`. -/
def groundRank (A : Op2) : ℂ := A 0 0

/-- Commutator bracket `[A, B] = AB - BA`. -/
def comm (A B : Op2) : Op2 := subOp (mulOp A B) (mulOp B A)

/-- Exceptional-Point canonical bridge constant `iℏ J` (traceless, nilpotent of index 2). -/
def ihbarBridge : Op2 := smulOp Complex.I jordanNil

/-- Non-Hermitian predicate `A† ≠ A`. -/
def IsNonHermitian (A : Op2) : Prop := adjointOp A ≠ A

/-- Spectral proximity `‖z - w‖ ≤ 1` (reusing the `SpectralSim` definition from the main module). -/
abbrev SpectralSim2 := Imscribing.PericyclicSemioticFrobenoids.SpectralSim

/-- Frobenius comultiplication `δ(A) = (A, A)` and multiplication `μ(A, B) = A`. -/
def frobDelta (A : Op2) : Op2 × Op2 := (A, A)
def frobMu (p : Op2 × Op2) : Op2 := p.1

/-! ### Promoted `CL9NK` (`EP`) Primitives -/

/-- `⊣` (`MOAT_CROSS`): `[X, Y] ≠ 0`. -/
def Prim_Cotail (X Y : Op2) : Prop := comm X Y ≠ zeroOp ∧ ¬(comm X Y = zeroOp)

/-- `⋈` (`BRIDGE_COMM`): `⟨0 | X | 0⟩ ≠ 0` and `[X, P] = iℏ J`. -/
def Prim_Bowtie_EP (X P : Op2) : Prop := groundRank X ≠ 0 ∧ comm X P = ihbarBridge

/-- `∈` (`BRIDGE_EXIST`): existence of a rank-adjacent sub-operator `Z`. -/
def Prim_In (X : Op2) : Prop :=
  ∃ Z : Op2, SpectralSim2 (groundRank Z) (groundRank X)

/-- `∋` (`STITCH_3`): triadic stitch across three operator predicates. -/
def Prim_Ni (f g h : Op2 → Prop) (X : Op2) : Prop := f X ∧ g X ∧ h X

/-- `⊙` (`PHI_C`): threshold saturation (`‖⟨0 | ξ | 0⟩‖ ≥ 10`) & Frobenius closure `μ(δ(X)) = X`. -/
def Prim_Sun (ξ X : Op2) : Prop :=
  (10 : ℝ) ≤ ‖groundRank ξ‖ ∧ frobMu (frobDelta X) = X

/-- Exceptional-Point Sector (`Sector_EP` / `CL9NK`). -/
structure Sector_EP where
  H_ep : Op2
  X    : Op2
  Y    : Op2
  P    : Op2
  ξ    : Op2
  f    : Op2 → Prop
  g    : Op2 → Prop
  h    : Op2 → Prop
  nonHermitianEP : IsNonHermitian H_ep
  moatCross      : Prim_Cotail X Y
  bridgeComm     : Prim_Bowtie_EP X P
  bridgeExist    : Prim_In X
  stitch3        : Prim_Ni f g h X
  phiClosure     : Prim_Sun ξ X

/-! ### Explicit Algebraic Verification Lemmas -/

/-- 1. `H_witness λ` is strictly non-Hermitian (`H† ≠ H`) because `(H†)₁₀ = 1 ≠ 0 = H₁₀`. -/
theorem H_witness_nonHermitian (lam : ℂ) : IsNonHermitian (H_witness lam) := by
  intro hEq
  have hEntry : adjointOp (H_witness lam) 1 0 = (H_witness lam) 1 0 :=
    congrFun (congrFun hEq 1) 0
  simp [adjointOp, H_witness, mat2] at hEntry

/-- 2. `X_witness` and `Y_witness` fail to commute: `[X, Y] = [[0, 1], [-1, 0]] ≠ 0`. -/
theorem XY_moatCross : Prim_Cotail X_witness Y_witness := by
  have hNe : comm X_witness Y_witness ≠ zeroOp := by
    intro hZero
    have h01 : comm X_witness Y_witness 0 1 = zeroOp 0 1 :=
      congrFun (congrFun hZero 0) 1
    simp [comm, subOp, mulOp, X_witness, Y_witness, zeroOp, mat2] at h01
  exact ⟨hNe, hNe⟩

/-- 3. `X_witness` and `P_witness` satisfy the EP canonical bridge `[X, P] = iℏ J`. -/
theorem XP_bridgeComm : Prim_Bowtie_EP X_witness P_witness := by
  refine ⟨?_, ?_⟩
  · simp [groundRank, X_witness, mat2]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [comm, subOp, mulOp, X_witness, P_witness, ihbarBridge, smulOp, jordanNil, mat2]

/-- 4. `X_witness` admits `zeroOp` as a rank-adjacent sub-operator (`‖0 - 1‖ = 1 ≤ 1`). -/
theorem X_bridgeExist : Prim_In X_witness := by
  refine ⟨zeroOp, ?_⟩
  simp [SpectralSim2, Imscribing.PericyclicSemioticFrobenoids.SpectralSim,
    groundRank, zeroOp, X_witness, mat2]

/-- 5. `xi_witness` and `X_witness` satisfy `PHI_C` (`‖10‖ ≥ 10` and `μ(δ(X)) = X`). -/
theorem xiX_phiClosure : Prim_Sun xi_witness X_witness := by
  refine ⟨?_, rfl⟩
  simp [groundRank, xi_witness, mat2]

/-- 6. Jordan nilpotency: `J² = 0`, confirming the coalesced 2-state EP degeneracy. -/
theorem jordan_nilpotent : mulOp jordanNil jordanNil = zeroOp := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulOp, jordanNil, zeroOp, mat2]

/-! ### Main Non-Vacuity Theorem -/

/-- Concrete, constructive witness proving `Sector_EP` (`CL9NK`) is inhabited (`Nonempty Sector_EP`). -/
def concreteEPWitness (lam : ℂ) : Sector_EP where
  H_ep := H_witness lam
  X    := X_witness
  Y    := Y_witness
  P    := P_witness
  ξ    := xi_witness
  f    := fun A => groundRank A = 1
  g    := fun A => mulOp A A = A
  h    := fun A => A 1 1 = 0
  nonHermitianEP := H_witness_nonHermitian lam
  moatCross      := XY_moatCross
  bridgeComm     := XP_bridgeComm
  bridgeExist    := X_bridgeExist
  stitch3        := by
    refine ⟨?_, ?_, ?_⟩
    · simp [groundRank, X_witness, mat2]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [mulOp, X_witness, mat2]
    · simp [X_witness, mat2]
  phiClosure     := xiX_phiClosure

theorem sector_EP_nonempty : Nonempty Sector_EP :=
  ⟨concreteEPWitness 0⟩

#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.H_witness_nonHermitian
#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.XY_moatCross
#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.XP_bridgeComm
#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.X_bridgeExist
#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.xiX_phiClosure
#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.jordan_nilpotent
#print axioms Imscribing.PericyclicSemioticFrobenoids.MatrixWitness.sector_EP_nonempty

end Imscribing.PericyclicSemioticFrobenoids.MatrixWitness
