import Mathlib
import Imscribing.IUTT

open Matrix

namespace Imscribing.ThetaOperatorTheory

/-- 2x2 complex matrix carrier realizing ⊢ (dimension = 2). -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Pauli Z = diag(1,-1): parity involution / phase flip (≺ axis). -/
def Z : Mat := !![1, 0; 0, -1]
/-- Pauli X = [[0,1],[1,0]]: bit flip / successor (≻ axis). -/
def X : Mat := !![0, 1; 1, 0]
/-- N = [[0,1],[0,0]]: nilpotent, the bridge commutator carrier. -/
def N : Mat := !![0, 1; 0, 0]
/-- P = [[1,0],[0,0]]: projector onto the first coordinate (⋈ axis). -/
def P : Mat := !![1, 0; 0, 0]

/-- Z self-adjoint: Zᴴ = Z. -/
theorem Z_selfadjoint : Zᴴ = Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z]

/-- X self-adjoint: Xᴴ = X. -/
theorem X_selfadjoint : Xᴴ = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X]

/-- Z² = 1: parity involution. -/
theorem Z_sq_one : Z * Z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- X² = 1: successor involution. -/
theorem X_sq_one : X * X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Pauli anticommutation XZ = -(ZX): the graded obstruction witnessing
   MOAT_BRIDGE_TYPE across the ⊢↔⊣ pair. -/
theorem XZ_anti : X * Z = -(Z * X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

/-- X does not commute with Z (parity fails on the EP face). -/
theorem X_not_commute_Z : X * Z ≠ Z * X := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [X, Z, Matrix.mul_apply, Matrix.of_apply] at h01
  norm_num at h01

/-- [P,N] = N: the explicit bridge commutator (BRIDGE_COMM). -/
theorem PN_comm : P * N - N * P = N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]

/-- [P,N] ≠ 0: bridge commutator non-vanishing. -/
theorem PN_comm_ne_zero : P * N - N * P ≠ 0 := by
  intro h
  have e := congrFun (congrFun h 0) 1
  simp only [P, N, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
    Matrix.of_apply] at e
  norm_num at e

/-- Conjugation by Z sends X to -X, so parity is broken on the EP face. -/
theorem ZXZ_eq_negX : Z * X * Z = -X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

/-- Corollary: Z X Z ≠ X. -/
theorem ZXZ_ne_X : Z * X * Z ≠ X := by
  rw [ZXZ_eq_negX]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [X, Matrix.neg_apply, Matrix.of_apply] at h01
  norm_num at h01

/-- Frobenius split/fuse pair: δ(T) = (T,T), μ(A,B) = A*B. Size-polymorphic
   so the infinite stitch tower (rank n+2) lives in the same frame. -/
def fsplit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ := (T, T)
noncomputable def ffuse {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := p.1 * p.2

/-- μ∘δ = id on the identity (the frame closed at ground). -/
theorem mu_delta_id_one : ffuse (fsplit (1 : Mat)) = 1 := by
  simp [fsplit, ffuse]

/-- μ∘δ = id on any idempotent: μ(δ P) = P * P = P. -/
theorem frobenius_idempotent {Q : Mat} (hQ : Q * Q = Q) :
    ffuse (fsplit Q) = Q := by
  simp [fsplit, ffuse, hQ]

/-- Matrices commuting with Z are diagonal: off-diagonal entries vanish. -/
theorem commute_Z_iff {T : Mat} (h : T * Z = Z * T) :
    T 0 1 = 0 ∧ T 1 0 = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01 h10
  simp only [Z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
  refine ⟨?_, ?_⟩
  · have h2 : (2 : ℂ) * T 0 1 = 0 := by linear_combination -h01
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3
  · have h2 : (2 : ℂ) * T 1 0 = 0 := by linear_combination h10
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3

/-- FP face: parity holds internally (commuting with Z implies diagonal). -/
theorem fp_parity_holds {T : Mat} (hT : T * Z = Z * T) :
    T 0 1 = 0 ∧ T 1 0 = 0 := commute_Z_iff hT

/-- The FP↔EP divergence, keyed to the promoted atoms:
    EP face breaks parity (ZXZ ≠ X) while bridge commutator is non-vanishing. -/
theorem fp_ep_divergence_key :
    (Z * X * Z ≠ X) ∧ (P * N - N * P ≠ 0) :=
  ⟨ZXZ_ne_X, PN_comm_ne_zero⟩

/-- Infinite stitch (CL9NK/EP at ⊥): for every n an (n+2)x(n+2) identity is an
   idempotent fixed by μ∘δ, so the rank tower is unbounded. -/
theorem infinite_stitch_rank_unbounded (n : ℕ) :
    ∃ A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ,
      A * A = A ∧ ffuse (fsplit A) = A := by
  refine ⟨1, Matrix.one_mul 1, by simp [fsplit, ffuse]⟩

/-- Eternal fixed point (CL8NK/FP at ⊥): the identity is fixed internally. -/
theorem eternal_fixed_one : ffuse (fsplit (1 : Mat)) = 1 := mu_delta_id_one

/-- Criticality (⊙ axis): ξ = i has non-zero imaginary part. -/
theorem xi_imag_ne_zero : (Complex.I : ℂ).im ≠ 0 := by
  simp

/-- Dimension witness (⊢ axis): dim_ℂ ℂ² = 2. -/
theorem dim_two : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp

/-- Projector fidelity (⋈ axis): P*P = P (a genuine idempotent projector). -/
theorem projector_idem : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- det P = 0: P is a rank-one projector, not invertible (the moat coordinate). -/
theorem projector_det_zero : P.det = 0 := by
  simp [P, Matrix.det_fin_two]

/-- Winding (⊡ axis): the trace of the commutator vanishes (∮ dx = 0). -/
theorem winding_trace_zero : Matrix.trace (P * N - N * P) = 0 := by
  simp [Matrix.trace, Matrix.diag, P, N, Matrix.mul_apply, Matrix.sub_apply,
    Fin.sum_univ_two]

/-- Link back to the IUTT state carrier: binary positive/negative recovery
   (the log-link move δ_log), stated with `State.union` as in `IUTT.lean`. -/
theorem log_link_binary_recovery (x : Imscribing.IUTT.State) :
    (Imscribing.IUTT.positive x).union (Imscribing.IUTT.negative x) = x :=
  Imscribing.IUTT.binary_recovery x

/-- Ternary recovery of the theta-link branches (δ_θ). -/
theorem ternary_recovery_op (x : Imscribing.IUTT.State) :
    ((Imscribing.IUTT.truthPart x).union (Imscribing.IUTT.infoPart x)).union
      (Imscribing.IUTT.falsePart x) = x :=
  Imscribing.IUTT.ternary_recovery x

/-- Erasure idempotent. -/
theorem erasure_idempotent_op (x : Imscribing.IUTT.State) :
    Imscribing.IUTT.eraseInformation (Imscribing.IUTT.eraseInformation x) =
      Imscribing.IUTT.eraseInformation x :=
  Imscribing.IUTT.erasure_idempotent x

/-- No decoder: the moat is genuine (erasure is not invertible). -/
theorem no_decoder_op :
    ¬ ∃ decode : Imscribing.IUTT.State → Imscribing.IUTT.State,
      ∀ x, decode (Imscribing.IUTT.eraseInformation x) = x :=
  Imscribing.IUTT.no_erasure_decoder

/-- Identity theta-link transport closes. -/
theorem theta_link_identity (x : Imscribing.IUTT.State) :
    Imscribing.IUTT.transport id id id x = x :=
  Imscribing.IUTT.identity_transport x

/-- Positive/negative parts are disjoint. -/
theorem positive_part_disjoint (x : Imscribing.IUTT.State) :
    Imscribing.IUTT.intersect (Imscribing.IUTT.positive x)
      (Imscribing.IUTT.negative x) = Imscribing.IUTT.empty :=
  Imscribing.IUTT.binary_disjoint x

end Imscribing.ThetaOperatorTheory

#check Imscribing.ThetaOperatorTheory.fp_ep_divergence_key
#check Imscribing.ThetaOperatorTheory.mu_delta_id_one
#check Imscribing.ThetaOperatorTheory.dim_two