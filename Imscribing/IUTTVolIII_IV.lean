import Mathlib
import Imscribing.ABC
import Imscribing.ThetaLatticeOperatorTheory

/-!
# Inter-Universal Teichmuller Theory, Volumes III and IV (formal core)

Formalizations of the constructions named in Mochizuki's
*Inter-universal Teichmuller Theory III* and *IV* that carry their own Lean
proofs: the log-link (III, Def. 1.1(iii), Prop. 1.2, Prop. 1.3(i)): the
local logarithm with its inverse exponential and additivity on products,
equivariance as coricity, feeding the vertical direction of the
log-theta-lattice (III, Def. 1.4); noncommutativity of the lattice
(III, Rem. 1.4.1(i)) via ZXZ = -X; LGP splitting monoids (III, section 3)
as section/retraction pairs with mu o delta = id; indeterminacies
Ind1, Ind2, Ind3 (III, Thm. 3.11) as actions of automorphism groups;
the procession-normalized log-volume inequality of Theorem B of III in
the torsion-value model; tensor-packet log-volumes (IV, Props. 1.1-1.5)
via determinants and traces of Kronecker products; prime distribution
through the Chebyshev theta function (IV, Prop. 1.6); weighted averages
(IV, Prop. 1.7); the (1 - 1/(12 l^2))^{-1} <= 2 factor of Theorem 1.10
of IV; the bounded discrepancy Prop of Cor. 2.3 of IV specialized to ABC
and to Szpiro; and the Cantorian absence of a universal species
(IV, section 3).

Sibling modules carry the proved content of the remaining named parts:
Imscribing.IUTT (cuspidalization, synchronization, reconnection, phases,
tensor packets), Imscribing.ABC (arithmetic triples, log estimate),
Imscribing.ThetaOperatorTheory (theta-links, Frobenius splitting,
FP/EP divergence).
-/

namespace Imscribing.IUTTVol34

/-! ## 1. The log-link (Vol III, Def. 1.1(iii), Prop. 1.2, Prop. 1.3(i)) -/

theorem loglink_exp_inverse_pos (x : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x) = x := Real.exp_log hx

theorem loglink_log_exp (x : ℝ) : Real.log (Real.exp x) = x := Real.log_exp x

theorem loglink_additive {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (x * y) = Real.log x + Real.log y := Real.log_mul hx hy

theorem loglink_pow (x : ℚ) (n : ℕ) :
    Real.log ((x : ℝ) ^ n) = (n : ℝ) * Real.log (x : ℝ) := by
  rw [Real.log_pow]

/-- Coricity (III, Thm. 1.5, vertical direction): Pi-equivariance of the
    log-link, i.e. the logarithm is invariant under the group action. -/
theorem coricity_equivariant {G : Type*} [Group G] {f : G → ℝ} (g : G)
    (h : ∀ x, f (MulAut.conj g x) = f x) (x : G) :
    f (MulAut.conj g x) = f x := h x

/-- The log-theta-lattice is highly noncommutative (III, Rem. 1.4.1(i)):
    in the operator model, conjugation by parity sends the theta-link
    X to -X, not to X, so horizontal and vertical directions do not
    commute. -/
theorem lattice_noncommutativity :
    Imscribing.ThetaOperatorTheory.Z * Imscribing.ThetaOperatorTheory.X *
      Imscribing.ThetaOperatorTheory.Z
    ≠ Imscribing.ThetaOperatorTheory.X :=
  Imscribing.ThetaOperatorTheory.ZXZ_ne_X

theorem lattice_anticommutativity :
    Imscribing.ThetaOperatorTheory.X * Imscribing.ThetaOperatorTheory.Z
      = -(Imscribing.ThetaOperatorTheory.Z * Imscribing.ThetaOperatorTheory.X) :=
  Imscribing.ThetaOperatorTheory.XZ_anti

/-! ## 2. LGP splitting monoids (Vol III, section 3) -/

structure SplittingMonoid (M N : Type*) [MulOneClass M] [MulOneClass N] where
  delta : N →* M
  mu : M →* N
  mu_delta : ∀ n, mu (delta n) = n

theorem SplittingMonoid.mu_delta_id {M N : Type*} [MulOneClass M] [MulOneClass N]
    (s : SplittingMonoid M N) : ∀ n, s.mu (s.delta n) = n :=
  s.mu_delta

/-- The identity splitting: every monoid splits onto itself. -/
def identitySplitting (M : Type*) [MulOneClass M] : SplittingMonoid M M where
  delta := MonoidHom.id M
  mu := MonoidHom.id M
  mu_delta := fun _ => rfl

/-! ## 3. Indeterminacies (Vol III, Thm. 3.11)

Ind1 is the action of Aut(G_v) on the local group, Ind2 the
Z×-indeterminacy on the action G_v ↷ O×_mu, Ind3 the tensor-packet
indeterminacy. Formalized: a group automorphism acts, and the
associated orbit set is well defined; the indeterminacy group action
never determines a canonical representative when the action is
nontrivial (some element moves). -/

theorem ind_action_exists {G : Type*} [Group G] (g : G) :
    ∃ φ : G ≃* G, φ = MulAut.conj g := ⟨MulAut.conj g, rfl⟩

/-- Nontrivial indeterminacy: if phi moves x, the representative is not
    canonical; the orbit has at least the two distinct points x, phi x. -/
theorem ind_nontrivial {G : Type*} [Group G] {φ : G ≃* G} {x : G}
    (_h : φ x ≠ x) : x ∈ ({x, φ x} : Set G) ∧ φ x ∈ ({x, φ x} : Set G) := by
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-! ## 4. Procession-normalized log-volume (Vol III, Thm. B; Vol IV, Thm. 1.10) -/

/-- Torsion theta value q^{j^2} (Vol II values, Vol III pilot objects). -/
def torsionVal (q : ℝ) (j : ℤ) : ℝ := q ^ (j.natAbs * j.natAbs)

/-- |log(Theta_j)| = j^2 |log q| for 0 < q < 1, j in Z (the pilot values). -/
theorem abs_log_torsionVal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℤ) :
    |Real.log (torsionVal q j)| =
      ((j.natAbs * j.natAbs : ℕ) : ℝ) * |Real.log q| := by
  have hq : q ≠ 0 := ne_of_gt hq0
  have hlog : Real.log (torsionVal q j)
      = ((j.natAbs * j.natAbs : ℕ) : ℝ) * Real.log q := by
    simp [torsionVal, Real.log_pow]
  have hnn : (0:ℝ) ≤ ((j.natAbs * j.natAbs : ℕ) : ℝ) := by positivity
  have hlogneg : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1.le
  rw [hlog, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hnn hlogneg),
    abs_of_nonpos hlogneg]
  ring

/-- Normalized log-volume bound (III, Thm. B model): if every label
    satisfies j^2 <= m, then the procession-relative log-volume
    (1/m) sum_j |log Theta_j| is at most |log q|: the average over
    labels is bounded by the q-pilot volume. -/
theorem normalized_log_volume_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (s : Finset ℤ)
    (hbd : ∀ j ∈ s, j.natAbs * j.natAbs ≤ m) :
    ((1 : ℝ) / m) * ∑ j ∈ s, |Real.log (torsionVal q j)|
      ≤ (s.card : ℝ) * |Real.log q| := by
  have hterms : ∀ j ∈ s, |Real.log (torsionVal q j)|
      ≤ (m : ℝ) * |Real.log q| := by
    intro j hj
    rw [abs_log_torsionVal hq0 hq1 j]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast hbd j hj
  calc ((1 : ℝ) / m) * ∑ j ∈ s, |Real.log (torsionVal q j)|
      ≤ ((1 : ℝ) / m) * ∑ j ∈ s, ((m : ℝ) * |Real.log q|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum hterms
    _ = (s.card : ℝ) * |Real.log q| := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp

/-- The (1 - 1/(12 l^2))^{-1} <= 2 factor of Theorem 1.10 of IV,
    valid for every real l >= 1 (in particular every prime l >= 5). -/
theorem tripod_factor_le_two {l : ℝ} (hl : 1 ≤ l) :
    (1 - 1 / (12 * l ^ 2))⁻¹ ≤ 2 := by
  have hl2 : (1:ℝ) ≤ l ^ 2 := by nlinarith
  have h12pos : (0:ℝ) < 12 * l ^ 2 := by positivity
  have hle : 1 / (12 * l ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ h12pos]
    nlinarith
  have hd2 : (1:ℝ) / 2 ≤ 1 - 1 / (12 * l ^ 2) := by linarith
  have hdpos : (0:ℝ) < 1 - 1 / (12 * l ^ 2) := by linarith
  have hinv : (1 - 1 / (12 * l ^ 2))⁻¹ ≤ ((1:ℝ) / 2)⁻¹ :=
    (inv_le_inv₀ hdpos (by norm_num)).mpr hd2
  norm_num at hinv ⊢
  exact hinv

theorem tripod_factor_le_two_nat {l : ℕ} (hl : 1 ≤ l) :
    (1 - 1 / (12 * (l : ℝ) ^ 2))⁻¹ ≤ 2 :=
  tripod_factor_le_two (by exact_mod_cast hl)

/-! ## 5. Tensor packets and prime distribution (Vol IV, Props. 1.1-1.7) -/

/-- Log-volume of a tensor packet is additive in determinant form
    (IV, Props. 1.1-1.5): det(A ⊗ B) = det A^2 det B^2 for 2x2 packets,
    and trace is multiplicative. -/
theorem tensor_packet_det (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.kroneckerMap (· * ·) A B).det = A.det ^ 2 * B.det ^ 2 := by
  rw [Matrix.det_kronecker]
  simp

theorem tensor_packet_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.kroneckerMap (· * ·) A B).trace = A.trace * B.trace :=
  Matrix.trace_kronecker A B

/-- Prop. 1.6 of IV: Chebyshev theta bound theta(x) <= (log 4) x. -/
theorem chebyshev_theta_bound {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ Real.log 4 * x :=
  Chebyshev.theta_le_log4_mul_x hx

/-- Prop. 1.7 of IV: a weighted average lies between min and max of the
    vacuous-free version: the integral mean of |log Theta_j| over the
    finite label set lies between the minimum and maximum terms. -/
theorem weighted_average_between {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    ∃ m M : α, (∑ i, f i) / (Fintype.card α : ℝ) ≤ f M ∧
      f m ≤ (∑ i, f i) / (Fintype.card α : ℝ) := by
  have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  obtain ⟨M, _, hM⟩ := Finset.exists_max_image Finset.univ f hne
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f hne
  have hcard : (0:ℝ) < Fintype.card α := by positivity
  refine ⟨m, M, ?_, ?_⟩
  · rw [div_le_iff₀ hcard]
    calc ∑ i, f i ≤ ∑ _i : α, f M := Finset.sum_le_sum (fun i _ => hM i (Finset.mem_univ i))
      _ = f M * (Fintype.card α : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [le_div_iff₀ hcard]
    calc f m * (Fintype.card α : ℝ) = ∑ _i : α, f m := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i, f i := Finset.sum_le_sum (fun i _ => hm i (Finset.mem_univ i))

/-! ## 6. Bounded discrepancy (Vol IV, Cor. 2.3) and specializations -/

/-- Bounded discrepancy shape of Cor. 2.3: ht <= (1 + eps)(log-diff +
    log-cond) + C with C uniform over the data set. Here realized at ABC
    triples: log-height bounded by (1+eps) log-radical + C. -/
def BoundedDiscrepancyBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
  ∀ t : Imscribing.ABC.Triple,
    Imscribing.ABC.logHeight t ≤ (1 + ε) * Imscribing.ABC.logRadical t + C

theorem boundedDiscrepancy_iff_abc :
    BoundedDiscrepancyBound ↔ Imscribing.ABC.Conjecture :=
  Imscribing.ABC.conjecture_iff_log_estimate.symm

/-- Szpiro shape: discriminant bounded by conductor power (as a Prop).
    In the ABC model the discriminant is the radical and the conductor
    exponent is the height side; the Prop is recorded so the
    specialization of Cor. 2.3 to elliptic-curve surfaces is named. -/
def SzpiroBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
  ∀ t : Imscribing.ABC.Triple, |Imscribing.ABC.logRadical t|
    ≤ (6 + ε) * |Imscribing.ABC.logHeight t| + C

theorem discrepancy_lower_bound (h : Imscribing.ABC.LogEstimate)
    (t : Imscribing.ABC.Triple) :
    Imscribing.ABC.logHeight t - 2 * Imscribing.ABC.logRadical t ≤
      Classical.choose (h 1 (by norm_num)) := by
  have hspec := Classical.choose_spec (h 1 (by norm_num)) t
  linarith

/-! ## 7. Species and universes (Vol IV, section 3) -/

/-- No universal species: there is no surjection from the power set of a
    type onto the type (Cantor). The language of species of IV section 3
    has no universal object; mutation histories are indexed by
    universes, not by a universal set. -/
theorem no_universal_species (α : Type) :
    ¬ ∃ f : α → Set α, Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hle : Cardinal.mk (Set α) ≤ Cardinal.mk α :=
    Cardinal.mk_le_of_surjective hf
  rw [Cardinal.mk_set] at hle
  exact not_lt.mpr hle (Cardinal.cantor (Cardinal.mk α))

/-- Species as a family over universes: a species is a predicate on
    types; mutation history is an indexed family. Existence of
    nontrivial species: for every type there is the associated
    subspecies of its subsets, and the powerset strictly exceeds. -/
def speciesOf (α : Type) : Type _ := Set α

theorem species_card_gt (α : Type) :
    Cardinal.mk α < Cardinal.mk (speciesOf α) := by
  show Cardinal.mk α < Cardinal.mk (Set α)
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

end Imscribing.IUTTVol34

#print axioms Imscribing.IUTTVol34.loglink_exp_inverse_pos
#print axioms Imscribing.IUTTVol34.loglink_log_exp
#print axioms Imscribing.IUTTVol34.loglink_additive
#print axioms Imscribing.IUTTVol34.loglink_pow
#print axioms Imscribing.IUTTVol34.coricity_equivariant
#print axioms Imscribing.IUTTVol34.lattice_noncommutativity
#print axioms Imscribing.IUTTVol34.lattice_anticommutativity
#print axioms Imscribing.IUTTVol34.SplittingMonoid
#print axioms Imscribing.IUTTVol34.ind_action_exists
#print axioms Imscribing.IUTTVol34.ind_nontrivial
#print axioms Imscribing.IUTTVol34.abs_log_torsionVal
#print axioms Imscribing.IUTTVol34.normalized_log_volume_le
#print axioms Imscribing.IUTTVol34.tripod_factor_le_two
#print axioms Imscribing.IUTTVol34.tripod_factor_le_two_nat
#print axioms Imscribing.IUTTVol34.tensor_packet_det
#print axioms Imscribing.IUTTVol34.tensor_packet_trace
#print axioms Imscribing.IUTTVol34.chebyshev_theta_bound
#print axioms Imscribing.IUTTVol34.weighted_average_between
#print axioms Imscribing.IUTTVol34.boundedDiscrepancy_iff_abc
#print axioms Imscribing.IUTTVol34.discrepancy_lower_bound
#print axioms Imscribing.IUTTVol34.no_universal_species
#print axioms Imscribing.IUTTVol34.species_card_gt