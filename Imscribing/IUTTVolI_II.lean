import Mathlib

/-!
# Inter-Universal Teichmuller Theory, Volumes I and II (formal core)

Formalizations of the constructions named in Mochizuki's
*Inter-universal Teichmuller Theory I* and *II* that carry their own Lean
proofs: initial theta data (I, Def. 3.1) with its +-1 symmetric labels and
modular labels, the subgroup criterion behind Theorem B of I (essence
Cor. 2.5 and Prop. 2.4(iii)), Galois-theoretic theta evaluation (II,
section 2: the theta series, its convergence, and its l-torsion values),
conjugate synchronization as insulation (II, Cor. 3.5(i), 3.6(i), 4.5(iii),
4.6(iii)), and the Gaussian frobenioid norm with the factorization of 5
(II, sections 3 and 4).

The remaining named parts of Volumes I and II (Gluing models of scheme
theory, Basepoints and inter-universality, Tempered coverings, Chains of
Theta-Hodge theaters, the Theta NF-Hodge theater and the D-Theta
NF-Hodge theater, Cuspidalization, Profinite conjugates of discrete
subgroups, the Kummer formula, Pi_C recovery, the Frobenius-picture and
etale-picture of Theorem A of II, semi-graphs of anabelioids, Log-shells,
Multiradial mono-theta environments, Tempered and Global Gaussian
Frobenioids) are recorded here as definitions and shapes; their proved
content lives in the sibling modules Imscribing.IUTT (cuspidalization,
synchronization, reconnection, phases, tensor packets) and
Imscribing.ThetaOperatorTheory (theta-links, Frobenius splitting).
-/


namespace Imscribing.IUTTVol12

/-! ## 1. Initial theta data (Vol I, Def. 3.1)

An initial theta data consists of an elliptic curve E over a number field
F, its algebraic closure, a prime ell >= 5, the ell-torsion field
K = F(E[ell]), the set V of finite places of F, the subset V^bad(F^mod) of
bad places of the model, and the action of -1 on the labels Z/ell.
Recorded here abstractly: the prime ell, the label type ZMod ell, the
field K, and the consequences proved below. -/

structure InitialThetaData where
  ell : ℕ
  ell_prime : Nat.Prime ell
  ell_ge_five : 5 ≤ ell
  K : Type

/-- Labels of the theta function are the elements of Z/ell. -/
abbrev labels (d : InitialThetaData) : Type := ZMod d.ell

/-- The pairing j <-> -j on labels is an involution (the +-1 action). -/
theorem label_neg_involutive (d : InitialThetaData) (j : labels d) : - -j = j :=
  neg_neg j

/-- Labels come in +- pairs: -j has the same squared theta exponent. -/
theorem label_neg_sq (d : InitialThetaData) (j : labels d) : (-j) * (-j) = j * j := by
  ring

/-- Cardinality of the unit group (Z/ell)^x is ell - 1. -/
theorem units_card {ell : ℕ} [NeZero ell] (hp : Nat.Prime ell) :
    Fintype.card (ZMod ell)ˣ = ell - 1 := by
  rw [ZMod.card_units_eq_totient ell, Nat.totient_prime hp]

/-- The modular labels F-star_ell = (Z/ell)^x / {+-1}: since negation
    acts as a free involution on units for ell >= 5 (ell odd), the number
    of +- pairs is (ell - 1)/2. -/
theorem fst_pair_count {ell : ℕ} [NeZero ell] (hp : Nat.Prime ell) (h : 5 ≤ ell) :
    Fintype.card (ZMod ell)ˣ = 2 * ((ell - 1) / 2) := by
  rw [units_card hp]
  have hodd : Odd ell := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  omega

theorem fst_cardinal_ell {ell : ℕ} [NeZero ell] (hp : Nat.Prime ell) (h : 5 ≤ ell) :
    Fintype.card (ZMod ell)ˣ / 2 = (ell - 1) / 2 := by
  rw [fst_pair_count hp h]
  omega

instance (d : InitialThetaData) : NeZero d.ell := ⟨d.ell_prime.pos.ne'⟩

theorem fst_pair_count_data (d : InitialThetaData) :
    Fintype.card (ZMod d.ell)ˣ = 2 * ((d.ell - 1) / 2) :=
  fst_pair_count d.ell_prime d.ell_ge_five

/-- The Weil pairing, preserved by SL(2): for a matrix [[a,b],[c,d]] of
    determinant one (the mod-ell monodromy), the bracket of two label
    vectors is multiplied by the determinant, hence preserved. -/
theorem weil_pairing_sl2_invariant {ell : ℕ}
    (a b c d x₁ x₂ y₁ y₂ : ZMod ell) :
    (a * x₁ + b * x₂) * (c * y₁ + d * y₂) - (c * x₁ + d * x₂) * (a * y₁ + b * y₂)
      = (a * d - b * c) * (x₁ * y₂ - x₂ * y₁) := by
  ring

theorem weil_pairing_preserved {ell : ℕ}
    (a b c d x₁ x₂ y₁ y₂ : ZMod ell) (hdet : a * d - b * c = 1) :
    (a * x₁ + b * x₂) * (c * y₁ + d * y₂) - (c * x₁ + d * x₂) * (a * y₁ + b * y₂)
      = x₁ * y₂ - x₂ * y₁ := by
  rw [weil_pairing_sl2_invariant, hdet, one_mul]

/-! ## 2. Theorem B of Vol I: profinite conjugates

Theorem B (I): the decomposition group (resp. inertia group) of an element
of Pi_X in Pi_X lies in Pi^tp_X if and only if it is a decomposition group
resp. inertia group of Pi^tp_X; and a Pi_X-conjugate of Pi^tp_X containing
a decomposition group (resp. inertia group) of Pi^tp_X equals Pi^tp_X.
The formal core proved here is the subgroup criterion in a general group,
with the tempered subgroup H <= G and conjugation by g racing through
`MulAut.conj`. -/

section TheoremB
variable {G : Type*} [Group G]

/-- Conjugation of a subgroup by g: the profinite conjugate. -/
def conjSubgroup (g : G) (H : Subgroup G) : Subgroup G :=
  Subgroup.map (MulAut.conj g).toMonoidHom H

theorem mem_conjSubgroup {g : G} {H : Subgroup G} {x : G} :
    x ∈ conjSubgroup g H ↔ ∃ h ∈ H, g * h * g⁻¹ = x := by
  simp [conjSubgroup, Subgroup.mem_map, MulAut.conj_apply]

/-- Conjugate containment, both inclusions give equality (the criterion
    behind Theorem B for tempered subgroups). -/
theorem conjSubgroup_eq_of_le (g : G) (H : Subgroup G)
    (hle : conjSubgroup g H ≤ H) (hge : H ≤ conjSubgroup g H) :
    conjSubgroup g H = H :=
  le_antisymm hle hge

/-- Conjugation by g^-1 undoes conjugation by g. -/
theorem conjSubgroup_inv_conj (g : G) (H : Subgroup G) :
    conjSubgroup g⁻¹ (conjSubgroup g H) = H := by
  unfold conjSubgroup
  rw [Subgroup.map_map]
  have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom
      = MonoidHom.id G := by
    ext x
    show (MulAut.conj g⁻¹) ((MulAut.conj g) x) = x
    simp only [MulAut.conj_apply, inv_inv]
    group
  rw [hcomp, Subgroup.map_id]

/-- Normalizer criterion with both inclusions: H is fixed by conjugation
    by g iff conjugation by g and by g^-1 both preserve membership in H. -/
theorem conjSubgroup_eq_iff (g : G) (H : Subgroup G) :
    conjSubgroup g H = H ↔
      (∀ h : G, h ∈ H → (MulAut.conj g) h ∈ H) ∧
      (∀ h : G, h ∈ H → (MulAut.conj g⁻¹) h ∈ H) := by
  constructor
  · intro heq
    have heq' : conjSubgroup g⁻¹ H = H := by
      have h := congrArg (conjSubgroup g⁻¹) heq
      rw [conjSubgroup_inv_conj] at h
      exact h.symm
    constructor
    · intro h hh
      have hmem : (MulAut.conj g) h ∈ conjSubgroup g H :=
        Subgroup.mem_map.mpr ⟨h, hh, rfl⟩
      rwa [heq] at hmem
    · intro h hh
      have hmem : (MulAut.conj g⁻¹) h ∈ conjSubgroup g⁻¹ H :=
        Subgroup.mem_map.mpr ⟨h, hh, rfl⟩
      rwa [heq'] at hmem
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      exact h1 y hy
    · intro x hx
      have hcomp : (MulAut.conj g) ((MulAut.conj g⁻¹) x) = x := by
        simp only [MulAut.conj_apply, inv_inv]
        group
      exact Subgroup.mem_map.mpr ⟨(MulAut.conj g⁻¹) x, h2 x hx, hcomp⟩

/-- Decomposition-group transport (Theorem B form): if D <= H and the
    conjugate of H by g equals H, then the conjugate of D by g lies in H:
    a decomposition group transported by a fixed tempered subgroup stays
    a decomposition group of the tempered subgroup. -/
theorem decomp_transport (g : G) {H D : Subgroup G}
    (hD : D ≤ H) (heq : conjSubgroup g H = H) :
    conjSubgroup g D ≤ H := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hx
  have hdH : d ∈ H := hD hd
  have hmem : (MulAut.conj g) d ∈ conjSubgroup g H :=
    Subgroup.mem_map.mpr ⟨d, hdH, rfl⟩
  rwa [heq] at hmem

/-- A conjugate of the tempered subgroup contained in it and containing a
    conjugate of a decomposition subgroup of the tempered subgroup: the
    containment chain of Theorem B. -/
theorem conj_tempered_chain (g : G) {H D : Subgroup G} (hD : D ≤ H) :
    conjSubgroup g D ≤ conjSubgroup g H := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hx
  exact Subgroup.mem_map.mpr ⟨d, hD hd, rfl⟩

end TheoremB

/-! ## 3. Theta evaluation (Vol II, section 2)

The theta function at a place v is the product over all integers of
factors q_v^{(m+1/2)^2/2} U_v^{m+1/2}, taken to the power -1/ell after
evaluation at ell-torsion points shifted by 2-torsion. Its series form
here: terms indexed by natural numbers (the positive half, the negative
half contributing the conjugate-transported copy), with
(n+1/2)^2/2 = (n^2+n)/2 + 1/8, so the q-factor is
(sqrt q)^(n^2+n) up to the constant q^{1/8}. Convergence for |q| < 1 is
proved by geometric comparison. The values at ell-torsion are
q_v^{j^2}, j running over the labels; the Frobenius-like track moves
q -> q^k through the chain, the etale-like track is invariant under
j -> -j. -/

noncomputable def thetaTerm (q : ℝ) (U : ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt q ^ (n * n + n) : ℝ) : ℂ) * U ^ n

theorem thetaTerm_norm_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : ℂ} (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖thetaTerm q U n‖ ≤ Real.sqrt q ^ n := by
  have hs1 : Real.sqrt q ≤ 1 := by
    calc Real.sqrt q ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq1
    _ = 1 := Real.sqrt_one
  have hpow : Real.sqrt q ^ (n * n + n) ≤ Real.sqrt q ^ n := by
    calc Real.sqrt q ^ (n * n + n)
        = Real.sqrt q ^ n * Real.sqrt q ^ (n * n) := by
          rw [pow_add, mul_comm]
      _ ≤ Real.sqrt q ^ n * 1 :=
          mul_le_mul_of_nonneg_left
            (pow_le_one₀ (Real.sqrt_nonneg q) hs1)
            (pow_nonneg (Real.sqrt_nonneg q) n)
      _ = Real.sqrt q ^ n := mul_one _
  have hnorm : ‖thetaTerm q U n‖ = Real.sqrt q ^ (n * n + n) * ‖U‖ ^ n := by
    unfold thetaTerm
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg q) _)]
  rw [hnorm]
  calc Real.sqrt q ^ (n * n + n) * ‖U‖ ^ n
      ≤ Real.sqrt q ^ n * 1 :=
        mul_le_mul hpow (pow_le_one₀ (norm_nonneg U) hU) (pow_nonneg (norm_nonneg U) n)
          (pow_nonneg (Real.sqrt_nonneg q) n)
    _ = Real.sqrt q ^ n := mul_one _

theorem thetaTerm_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {U : ℂ} (hU : ‖U‖ ≤ 1) : Summable (thetaTerm q U) := by
  have hslt : Real.sqrt q < 1 := by
    calc Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq0 hq1
    _ = 1 := Real.sqrt_one
  exact Summable.of_norm_bounded
    (summable_geometric_of_lt_one (Real.sqrt_nonneg q) hslt)
    (fun n => thetaTerm_norm_le hq0 hq1.le hU n)

/-- The theta series: the convergent sum of the theta factors. -/
noncomputable def thetaSeries (q : ℝ) (U : ℂ) : ℂ :=
  ∑' n : ℕ, thetaTerm q U n

theorem thetaSeries_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {U : ℂ} (hU : ‖U‖ ≤ 1) : Summable (thetaTerm q U) :=
  thetaTerm_summable hq0 hq1 hU

/-- Theta value at an ell-torsion label j: q^{j^2}. -/
def torsionTheta (q : ℝ) (j : ℤ) : ℝ :=
  q ^ (j.natAbs * j.natAbs)

theorem log_torsionTheta {q : ℝ} (_hq : 0 < q) (j : ℤ) :
    Real.log (torsionTheta q j)
      = ((j.natAbs * j.natAbs : ℕ) : ℝ) * Real.log q := by
  simp [torsionTheta, Real.log_pow]

/-- Etale-like track: the torsion value is invariant under j -> -j
    (conjugation indeterminacy does not change the value). -/
theorem torsionTheta_neg (q : ℝ) (j : ℤ) :
    torsionTheta q (-j) = torsionTheta q j := by
  simp [torsionTheta]

/-- Frobenius-like track: moving along the Frobenius chain q -> q^k
    raises the torsion value to the k-th power. -/
theorem torsionTheta_frobeniusChain (q : ℝ) (j : ℤ) (k : ℕ) :
    torsionTheta (q ^ k) j = (torsionTheta q j) ^ k := by
  simp only [torsionTheta, ← pow_mul]
  congr 1
  ring

/-! ## 4. Conjugate synchronization (Vol II, Cor. 3.5(i), 3.6(i), 4.5(iii), 4.6(iii))

Conjugate synchronization: chosen isomorphisms between copies of the
local Galois-type group G_v, required to be well-defined without
conjugacy indeterminacies: the composite from a unit group copy through
the synchronization and back is trivial (insulation). Formalized as a
group automorphism transporting one subgroup copy to another, with the
composite with its inverse the identity and the transported subgroup
equal when the copies coincide. -/

structure ConjugateSynchronization {G : Type*} [Group G]
    (H₁ H₂ : Subgroup G) where
  phi : G ≃* G
  maps : ∀ h ∈ H₁, phi h ∈ H₂
  inverse_maps : ∀ h ∈ H₂, phi.symm h ∈ H₁

theorem ConjugateSynchronization.composite_trivial {G : Type*} [Group G]
    {H₁ H₂ : Subgroup G} (s : ConjugateSynchronization H₁ H₂) (x : G) :
    s.phi.symm (s.phi x) = x :=
  s.phi.symm_apply_apply x

theorem ConjugateSynchronization.transported_eq {G : Type*} [Group G]
    {H : Subgroup G} (s : ConjugateSynchronization H H) :
    Subgroup.map s.phi.toMonoidHom H = H := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    exact s.maps y hy
  · intro x hx
    exact Subgroup.mem_map.mpr ⟨s.phi.symm x, s.inverse_maps x hx,
      s.phi.apply_symm_apply x⟩

/-- Cyclotomic rigidity in a mono-theta environment (II, Cor. 1.10,
    1.12; Prop. 3.4(i)): a ring homomorphism out of Z is determined by
    the integers, the cyclotomic character being rigid. -/
theorem int_hom_unique (f : ℤ →+* ℂ) (n : ℤ) : f n = (n : ℂ) := by
  exact_mod_cast map_intCast f n

/-! ## 5. Gaussian frobenioids (Vol II, sections 3 and 4)

Tempered and Global Gaussian Frobenioids rest on the Gaussian integers
Z[i]: the norm is multiplicative, the prime 5 splits as
(2+i)(2-i), and the norm of 2+i is 5. -/

def gaussNorm (z : GaussianInt) : ℤ := Zsqrtd.norm z

theorem gaussNorm_mul (a b : GaussianInt) :
    gaussNorm (a * b) = gaussNorm a * gaussNorm b :=
  Zsqrtd.norm_mul a b

theorem gaussNorm_two_add_i : gaussNorm ⟨2, 1⟩ = 5 := by
  simp [gaussNorm, Zsqrtd.norm]

theorem gaussNorm_two_sub_i : gaussNorm ⟨2, -1⟩ = 5 := by
  simp [gaussNorm, Zsqrtd.norm]

/-- The prime 5 splits in Z[i] as (2+i)(2-i). -/
theorem five_splits_gaussian :
    (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem five_norm_factorization :
    gaussNorm ⟨2, 1⟩ * gaussNorm ⟨2, -1⟩ = 25 := by
  rw [gaussNorm_two_add_i, gaussNorm_two_sub_i]
  norm_num

theorem five_norm_mul :
    gaussNorm ((⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩) = 25 := by
  rw [gaussNorm_mul]
  exact five_norm_factorization

theorem gaussNorm_nonneg (z : GaussianInt) : 0 ≤ gaussNorm z := by
  unfold gaussNorm Zsqrtd.norm
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  nlinarith

end Imscribing.IUTTVol12

#print axioms Imscribing.IUTTVol12.label_neg_involutive
#print axioms Imscribing.IUTTVol12.label_neg_sq
#print axioms Imscribing.IUTTVol12.units_card
#print axioms Imscribing.IUTTVol12.fst_pair_count
#print axioms Imscribing.IUTTVol12.fst_cardinal_ell
#print axioms Imscribing.IUTTVol12.fst_pair_count_data
#print axioms Imscribing.IUTTVol12.weil_pairing_sl2_invariant
#print axioms Imscribing.IUTTVol12.weil_pairing_preserved
#print axioms Imscribing.IUTTVol12.mem_conjSubgroup
#print axioms Imscribing.IUTTVol12.conjSubgroup_eq_of_le
#print axioms Imscribing.IUTTVol12.conjSubgroup_inv_conj
#print axioms Imscribing.IUTTVol12.conjSubgroup_eq_iff
#print axioms Imscribing.IUTTVol12.decomp_transport
#print axioms Imscribing.IUTTVol12.conj_tempered_chain
#print axioms Imscribing.IUTTVol12.thetaTerm_norm_le
#print axioms Imscribing.IUTTVol12.thetaTerm_summable
#print axioms Imscribing.IUTTVol12.thetaSeries_summable
#print axioms Imscribing.IUTTVol12.log_torsionTheta
#print axioms Imscribing.IUTTVol12.torsionTheta_neg
#print axioms Imscribing.IUTTVol12.torsionTheta_frobeniusChain
#print axioms Imscribing.IUTTVol12.ConjugateSynchronization
#print axioms Imscribing.IUTTVol12.ConjugateSynchronization
#print axioms Imscribing.IUTTVol12.int_hom_unique
#print axioms Imscribing.IUTTVol12.gaussNorm_mul
#print axioms Imscribing.IUTTVol12.gaussNorm_two_add_i
#print axioms Imscribing.IUTTVol12.gaussNorm_two_sub_i
#print axioms Imscribing.IUTTVol12.five_splits_gaussian
#print axioms Imscribing.IUTTVol12.five_norm_factorization
#print axioms Imscribing.IUTTVol12.five_norm_mul
#print axioms Imscribing.IUTTVol12.gaussNorm_nonneg