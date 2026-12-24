import Mathlib
import Imscribing.IUTT
import Imscribing.ThetaLatticeOperatorTheory

open Matrix Imscribing.ThetaOperatorTheory

namespace Imscribing.IUTTRingTheory

/-- Matrix ring carrier M₂(ℂ), the alien-ring substrate (⊢ axis). -/
abbrev MRing := Matrix (Fin 2) (Fin 2) ℂ

/-- Frobenius endomorphism of the prime field `ZMod p`, `a ↦ a ^ p`, bundled
as a ring homomorphism. This is the δ/μ frame in ring theory: Frobenius is
the split (δ) and ring multiplication the fuse (μ) for the frobenioid
entries, whose ⊙ axis is self-modeling criticality at ξ ∈ ℂ. -/
def frob {p : ℕ} [Fact p.Prime] : ZMod p →+* ZMod p where
  toFun a := a ^ p
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p
  map_zero' := zero_pow (Fact.out : p.Prime).pos.ne'
  map_add' a b := by rw [add_pow_char]

theorem frob_apply {p : ℕ} [Fact p.Prime] (a : ZMod p) : frob a = a ^ p := rfl

/-- FP face: Frobenius is the identity on the prime field (Fermat's little
theorem), so μ∘δ = id holds on the nose in `ZMod p`. -/
theorem frob_id_prime {p : ℕ} [Fact p.Prime] (a : ZMod p) : frob a = a := by
  rw [frob_apply]
  exact ZMod.pow_card a

/-- Freshman's dream, pasted: Frobenius additivity over the frame. -/
theorem frob_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    frob (a + b) = frob a + frob b := map_add _ _ _

/-- Frobenius multiplicativity over the frame. -/
theorem frob_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    frob (a * b) = frob a * frob b := map_mul _ _ _

/-- Frobenius commutes with every ring homomorphism (θ-link pasting:
transport along a ring map respects the Frobenius split). -/
theorem frob_comm_ringHom {p : ℕ} [Fact p.Prime] (g : ZMod p →+* ZMod p) (a : ZMod p) :
    g (frob a) = frob (g a) := by
  simp [frob_apply, map_pow]

/-- ℤ is the initial ring: every ring hom out of ℤ is the cast, hence any
two ring homs out of ℤ agree. This is δ_log in ring theory: a log-structure
is pinned by its ℤ-point. -/
theorem int_ringHom_unique {R : Type*} [Ring R] (f g : ℤ →+* R) : f = g := by
  ext n
  have key : ∀ h : ℤ →+* R, h n = (n : R) := by
    intro h
    have hh := AddMonoidHom.eq_intCastAddHom h.toAddMonoidHom (by simp)
    have hn := DFunLike.congr_fun hh n
    simpa using hn
  rw [key f, key g]

/-- Transpose is an anti-automorphism of the matrix ring: the LR_DUAL atom
(≻=𐑾, bidirectional) of alien_rings, realized as (AB)ᵀ = BᵀAᵀ. -/
theorem transpose_mul_realize (A B : MRing) : (A * B)ᵀ = Bᵀ * Aᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- Transpose is idempotent as a map (double dual returns). -/
theorem transpose_transpose_realize (A : MRing) : Aᵀᵀ = A := by
  ext i j
  simp [Matrix.transpose_apply]

/-- CRT decomposition of alien rings: for coprime moduli, `ZMod (m*n)` is
ring-isomorphic to the product `ZMod m × ZMod n` (the ⊞=𐑕 many-identical
ring product of alien_rings, glued along the sequential ∋=𐑠 axis). -/
theorem alien_crt {m n : ℕ} (h : m.Coprime n) :
    Nonempty (ZMod (m * n) ≃+* ZMod m × ZMod n) :=
  ⟨ZMod.chineseRemainder h⟩

/-- CRT preserves cardinality. -/
theorem alien_crt_card {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    Fintype.card (ZMod (m * n)) = Fintype.card (ZMod m × ZMod n) :=
  Fintype.card_congr (ZMod.chineseRemainder h).toEquiv

/-- Determinant of the parity involution Z = diag(1,-1) is -1. -/
theorem det_Z : Z.det = -1 := by
  simp [Z, Matrix.det_fin_two]

/-- Determinant of the bit-flip X is -1. -/
theorem det_X : X.det = -1 := by
  simp [X, Matrix.det_fin_two]

/-- Trace of X vanishes. -/
theorem trace_X_zero : Matrix.trace X = 0 := by
  simp [Matrix.trace, Matrix.diag, X, Fin.sum_univ_two]

/-- Trace of Z vanishes. -/
theorem trace_Z_zero : Matrix.trace Z = 0 := by
  simp [Matrix.trace, Matrix.diag, Z, Fin.sum_univ_two]

/-- frobenioids ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑝⊙𐑫𐑳𐑭⟩ in ring theory: the Frobenioid is the
δ/μ frame itself: Frobenius split is additive and multiplicative, and on
the prime field μ∘δ = id (Fermat). -/
theorem frobenioids_ring {p : ℕ} [Fact p.Prime] :
    (∀ a : ZMod p, frob a = a) ∧ (∀ a b : ZMod p, frob (a + b) = frob a + frob b) ∧
    (∀ a b : ZMod p, frob (a * b) = frob a * frob b) ∧ (Z.det = -1) :=
  ⟨fun a => frob_id_prime a, fun a b => frob_add a b, fun a b => frob_mul a b, det_Z⟩

/-- diophantine_equations ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑝⊙𐑫𐑳𐑭⟩ in ring theory: a genuine
Diophantine solution (3²+4²=5²), Frobenius fixing the prime field, and the
CRT cardinality glue. -/
theorem diophantine_ring {p : ℕ} [Fact p.Prime] {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    (∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x * x + y * y = z * z) ∧
    (∀ a : ZMod p, frob a = a) ∧
    (Fintype.card (ZMod (m * n)) = Fintype.card (ZMod m × ZMod n)) :=
  ⟨⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   fun a => frob_id_prime a, alien_crt_card h⟩

/-- hodge_theaters ⟨𐑦𐑸𐑽𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩ in ring theory: ≻=𐑽 adjoint coupling
becomes determinant multiplicativity and transpose of Z, ⊤=𐑧
near-equilibrium is the vanishing trace of the commutator, ∋=𐑠 sequential
is det of a product. -/
theorem hodge_theaters_ring :
    ((P * P).det = P.det * P.det) ∧ (Matrix.trace (P * N - N * P) = 0) ∧
    ((Zᵀ).det = -1) ∧ (Z * Z = 1) := by
  refine ⟨Matrix.det_mul P P, winding_trace_zero, ?_, Z_sq_one⟩
  simp [Z, Matrix.det_fin_two]

/-- log_theta_lattice ⟨𐑦𐑸𐑽𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in ring theory: the lattice is the
complete lattice of submodules of ℤ (meet/join with ⊥ and ⊤), with det X
and the bridge commutator [P,N]=N as the theta-lattice coupling. -/
theorem log_theta_lattice_ring :
    (((⊥ : Submodule ℤ ℤ) ⊓ ⊤) = ⊥) ∧ (((⊥ : Submodule ℤ ℤ) ⊔ ⊤) = ⊤) ∧
    (X.det = -1) ∧ (Matrix.trace X = 0) ∧ (P * N - N * P = N) :=
  ⟨by simp, by simp, det_X, trace_X_zero, PN_comm⟩

/-- theta_link ⟨𐑦𐑸𐑽𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in ring theory: Frobenius pasting across a
ring homomorphism (δ_θ respects transport), linked back to the IUTT
ternary recovery on the state carrier. -/
theorem theta_link_ring {p : ℕ} [Fact p.Prime] (g : ZMod p →+* ZMod p) (a : ZMod p)
    (x : Imscribing.IUTT.State) :
    (g (frob a) = frob (g a)) ∧
    (((Imscribing.IUTT.truthPart x).union (Imscribing.IUTT.infoPart x)).union
      (Imscribing.IUTT.falsePart x) = x) ∧ (∀ b : ZMod p, frob b = b) :=
  ⟨frob_comm_ringHom g a, ternary_recovery_op x, fun b => frob_id_prime b⟩

/-- log_link ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in ring theory: δ_log is initiality of ℤ
(unique ring hom out), linked back to binary recovery and disjointness on
the IUTT state carrier. -/
theorem log_link_ring {R : Type*} [Ring R] (x : Imscribing.IUTT.State) :
    (∀ f g : ℤ →+* R, f = g) ∧
    ((Imscribing.IUTT.positive x).union (Imscribing.IUTT.negative x) = x) ∧
    (Imscribing.IUTT.intersect (Imscribing.IUTT.positive x) (Imscribing.IUTT.negative x)
      = Imscribing.IUTT.empty) :=
  ⟨fun f g => int_ringHom_unique f g, log_link_binary_recovery x, positive_part_disjoint x⟩

/-- anabelian_geometry ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑝⊙𐑫𐑳𐑟⟩ in ring theory: the distinguishing
⊡=𐑟 non-Abelian winding is the transpose anti-automorphism together with
genuine noncommutativity of the matrix ring (XZ ≠ ZX, XZ = -(ZX)). -/
theorem anabelian_geometry_ring :
    ((X * Z)ᵀ = Zᵀ * Xᵀ) ∧ (X * Z ≠ Z * X) ∧ (X * Z = -(Z * X)) ∧ (Xᵀᵀ = X) :=
  ⟨transpose_mul_realize X Z, X_not_commute_Z, XZ_anti, transpose_transpose_realize X⟩

/-- iutt_naive_composite ⟨𐑦𐑸𐑑𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩ in ring theory: ⊤=𐑧
near-equilibrium trace vanishes while categorical ≻=𐑑 order still
obstructs (XZ ≠ ZX) and Frobenius fixes the prime field. -/
theorem iutt_naive_composite_ring {p : ℕ} [Fact p.Prime] :
    (Matrix.trace (P * N - N * P) = 0) ∧ (X * Z ≠ Z * X) ∧
    (∀ a : ZMod p, frob a = a) ∧ (P.det = 0) :=
  ⟨winding_trace_zero, X_not_commute_Z, fun a => frob_id_prime a, projector_det_zero⟩

/-- alien_rings ⟨𐑦𐑸𐑾𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑕𐑭⟩ in ring theory: ≻=𐑾 bidirectional LR_DUAL
is the transpose anti-automorphism, ⊞=𐑕 many-identical rings are the CRT
product decomposition, and the matrix ring is genuinely noncommutative. -/
theorem alien_rings_ring {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    Nonempty (ZMod (m * n) ≃+* ZMod m × ZMod n) ∧
    (Fintype.card (ZMod (m * n)) = Fintype.card (ZMod m × ZMod n)) ∧
    (X * Z ≠ Z * X) ∧ (∀ A B : MRing, (A * B)ᵀ = Bᵀ * Aᵀ) :=
  ⟨alien_crt h, alien_crt_card h, X_not_commute_Z, fun A B => transpose_mul_realize A B⟩

/-- Nine-entry reconstruction in ring theory: Frobenius fixing (FP:
μ∘δ=id on the prime field), ℤ-initiality, transpose anti-automorphism,
CRT glue, noncommutativity (EP: parity and order break), det and winding
invariants, all simultaneously. -/
theorem nine_entry_reconstruction_ring :
    (∀ a : ZMod 5, a ^ 5 = a) ∧ (∀ f g : ℤ →+* ℂ, f = g) ∧
    (∀ A B : MRing, (A * B)ᵀ = Bᵀ * Aᵀ) ∧
    (Fintype.card (ZMod (2 * 3)) = Fintype.card (ZMod 2 × ZMod 3)) ∧
    (X * Z ≠ Z * X) ∧ (Z.det = -1) ∧ (Matrix.trace (P * N - N * P) = 0) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨fun a => ZMod.pow_card a, fun f g => int_ringHom_unique f g,
    fun A B => transpose_mul_realize A B, ?_, X_not_commute_Z, det_Z, winding_trace_zero⟩
  exact alien_crt_card (show Nat.Coprime 2 3 by norm_num)

end Imscribing.IUTTRingTheory

#print axioms Imscribing.IUTTRingTheory.frob_apply
#print axioms Imscribing.IUTTRingTheory.frob_id_prime
#print axioms Imscribing.IUTTRingTheory.frob_add
#print axioms Imscribing.IUTTRingTheory.frob_mul
#print axioms Imscribing.IUTTRingTheory.frob_comm_ringHom
#print axioms Imscribing.IUTTRingTheory.int_ringHom_unique
#print axioms Imscribing.IUTTRingTheory.transpose_mul_realize
#print axioms Imscribing.IUTTRingTheory.transpose_transpose_realize
#print axioms Imscribing.IUTTRingTheory.alien_crt
#print axioms Imscribing.IUTTRingTheory.alien_crt_card
#print axioms Imscribing.IUTTRingTheory.det_Z
#print axioms Imscribing.IUTTRingTheory.det_X
#print axioms Imscribing.IUTTRingTheory.trace_X_zero
#print axioms Imscribing.IUTTRingTheory.trace_Z_zero
#print axioms Imscribing.IUTTRingTheory.frobenioids_ring
#print axioms Imscribing.IUTTRingTheory.diophantine_ring
#print axioms Imscribing.IUTTRingTheory.hodge_theaters_ring
#print axioms Imscribing.IUTTRingTheory.log_theta_lattice_ring
#print axioms Imscribing.IUTTRingTheory.theta_link_ring
#print axioms Imscribing.IUTTRingTheory.log_link_ring
#print axioms Imscribing.IUTTRingTheory.anabelian_geometry_ring
#print axioms Imscribing.IUTTRingTheory.iutt_naive_composite_ring
#print axioms Imscribing.IUTTRingTheory.alien_rings_ring
#print axioms Imscribing.IUTTRingTheory.nine_entry_reconstruction_ring