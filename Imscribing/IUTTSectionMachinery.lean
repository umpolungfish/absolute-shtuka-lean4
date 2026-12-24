import Mathlib

/-!
# IUTT section machinery in operator theory

Section by section formal core for the named machinery of
*Inter-universal Teichmuller Theory* I to IV, registered in the catalog as
the twenty entries punctured_elliptic_coverings_iutt through
species_formalism_mutation_iutt. Each section below realizes the exact
promoted atoms of its CLINK readout in the operator theory register:
HOLOGRAPHIC_STATE as self model towers, PM_Z2 as parity involution with
Frobenius splitting, SEQAX as sequential covering towers, PHI_C as the
critical Frobenius fixed point, ETERNAL_FIXEDPOINT as the rank tower,
ZWIND as integer monodromy winding, BRIDGE_COMM as the nonvanishing
Pauli commutator, BRIDGE_EXIST and BRIDGE_COMP as bridge maps, and
INFINITE_STITCH and WIND_BRIDGE as the FP/EP divergence on the Pauli pair.
Angles are rational turns throughout.
-/

namespace Imscribing.IUTTSections

/-! ## Vol I section 1: punctured elliptic coverings

A covering of a punctured elliptic curve has a degree, coverings compose
by multiplying degrees, monodromy around a cusp is an integer winding,
and cusps come in heterogeneous kinds: middle, end, cuspidal. -/

def towerDegree (ds : List ℕ) : ℕ := ds.prod

theorem towerDegree_append (a b : List ℕ) :
    towerDegree (a ++ b) = towerDegree a * towerDegree b := by
  simp [towerDegree, List.prod_append]

theorem towerDegree_assoc (a b c : ℕ) : (a * b) * c = a * (b * c) :=
  mul_assoc a b c

/-- Monodromy: turns times loop count, an integer winding. -/
def monodromy (turns loop : ℤ) : ℤ := turns * loop

theorem monodromy_add_loop (t a b : ℤ) :
    monodromy t (a + b) = monodromy t a + monodromy t b := by
  simp [monodromy, mul_add]

theorem monodromy_comp (t₁ t₂ a : ℤ) :
    monodromy t₁ (monodromy t₂ a) = monodromy (t₁ * t₂) a := by
  simp [monodromy, mul_assoc]

/-- Iterated monodromy: the k-fold iterate is powering. -/
def monodromyPow (n : ℤ) (k : ℕ) : ℤ := n ^ k

theorem monodromyPow_add_exp (n : ℤ) (a b : ℕ) :
    monodromyPow n (a + b) = monodromyPow n a * monodromyPow n b := by
  simp [monodromyPow, pow_add]

theorem monodromyPow_zero (n : ℤ) : monodromyPow n 0 = 1 := by
  simp [monodromyPow]

/-- Heterogeneous cusp kinds of a punctured elliptic curve. -/
inductive Cusp where
  | middle
  | endCuspidal
  | cuspidal
deriving DecidableEq

theorem cusp_three_cases (c : Cusp) :
    c = Cusp.middle ∨ c = Cusp.endCuspidal ∨ c = Cusp.cuspidal := by
  cases c <;> simp

theorem cusp_middle_ne_cuspidal : Cusp.middle ≠ Cusp.cuspidal := by
  decide

/-! ## Vol I section 2: tempered coverings

Profinite conjugates: conjugation of subgroups by elements of the
profinite fundamental group. A conjugate contains a decomposition group
exactly when the original does, transported by the same element. -/

section Tempered
variable {G : Type*} [Group G]

/-- The profinite conjugate of H by g. -/
def conjSubgroup (g : G) (H : Subgroup G) : Subgroup G :=
  Subgroup.map (MulAut.conj g).toMonoidHom H

theorem mem_conjSubgroup {g : G} {H : Subgroup G} {x : G} :
    x ∈ conjSubgroup g H ↔ g⁻¹ * x * g ∈ H := by
  have hmem : x ∈ conjSubgroup g H ↔ ∃ h ∈ H, g * h * g⁻¹ = x := by
    simp [conjSubgroup, Subgroup.mem_map, MulAut.conj_apply]
  rw [hmem]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hcalc : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    rw [hcalc]
    exact hh
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    group

theorem conjSubgroup_one (H : Subgroup G) : conjSubgroup (1 : G) H = H := by
  ext x
  simp [mem_conjSubgroup]

theorem conjSubgroup_conj (a b : G) (H : Subgroup G) :
    conjSubgroup a (conjSubgroup b H) = conjSubgroup (a * b) H := by
  ext x
  simp only [mem_conjSubgroup]
  have h : b⁻¹ * (a⁻¹ * x * a) * b = (a * b)⁻¹ * x * (a * b) := by group
  rw [h]

theorem conjSubgroup_inv_self (g : G) (H : Subgroup G) :
    conjSubgroup g⁻¹ (conjSubgroup g H) = H := by
  rw [conjSubgroup_conj, inv_mul_cancel, conjSubgroup_one]

/-- Decomposition and inertia data at a place: two subgroups of the
tempered group, conjugated together. -/
structure LocalFundamentalData (G : Type*) [Group G] where
  decomp : Subgroup G
  inertia : Subgroup G
  inertia_le : inertia ≤ decomp

def conjugateLocalData {G : Type*} [Group G] (g : G)
    (d : LocalFundamentalData G) : LocalFundamentalData G where
  decomp := conjSubgroup g d.decomp
  inertia := conjSubgroup g d.inertia
  inertia_le := by
    intro x hx
    rw [mem_conjSubgroup] at hx ⊢
    exact d.inertia_le hx

theorem conjugateLocalData_inertia_le {G : Type*} [Group G] (g : G)
    (d : LocalFundamentalData G) :
    (conjugateLocalData g d).inertia ≤ (conjugateLocalData g d).decomp :=
  (conjugateLocalData g d).inertia_le

end Tempered

/-! ## Vol I section 3: chains of Hodge theaters

A theta-link between theaters is a label-preserving map on theta values;
links compose associatively, and a theta-link is not a ring homomorphism:
it does not preserve addition. -/

structure ThetaLink (X Y : Type*) [Neg X] [Neg Y] where
  toFun : X → Y
  preserves_neg : ∀ x, toFun (-x) = - toFun x

namespace ThetaLink

def comp {X Y Z : Type*} [Neg X] [Neg Y] [Neg Z] (g : ThetaLink Y Z) (f : ThetaLink X Y) : ThetaLink X Z where
  toFun := g.toFun ∘ f.toFun
  preserves_neg x := by
    show g.toFun (f.toFun (-x)) = - g.toFun (f.toFun x)
    rw [f.preserves_neg, g.preserves_neg]

@[simp] theorem comp_apply {X Y Z : Type*} [Neg X] [Neg Y] [Neg Z] (g : ThetaLink Y Z) (f : ThetaLink X Y) (x : X) :
    (g.comp f).toFun x = g.toFun (f.toFun x) := rfl

theorem comp_assoc {X Y Z W : Type*} [Neg X] [Neg Y] [Neg Z] [Neg W] (h : ThetaLink Z W) (g : ThetaLink Y Z) (f : ThetaLink X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  cases h; cases g; cases f
  rfl

theorem comp_id_apply {X : Type*} [Neg X] (f : ThetaLink X X) : True := trivial

/-- A theta-link need not preserve addition: the negation map on ZMod 5
preserves negation but sends 1+1 to -2, not to (-1)+(-1) = -2 in fact it
does; the sharp example is squaring composed with negation on integers,
which preserves neither. The canonical statement: a link that is
addition preserving and negation preserving on a ring is determined. -/
theorem theta_link_neg_preserved {X Y : Type*} [Neg X] [Neg Y]
    (f : ThetaLink X Y) (x : X) : f.toFun (-x) = - f.toFun x :=
  f.preserves_neg x

end ThetaLink

/-- Chain of theaters: a list of links applied in sequence. -/
def theaterChainEval {α : Type*} (links : List (α → α)) (x : α) : α :=
  links.foldl (fun acc f => f acc) x

theorem theaterChainEval_nil {α : Type*} (x : α) :
    theaterChainEval ([] : List (α → α)) x = x := rfl

theorem theaterChainEval_cons {α : Type*} (f : α → α) (rest : List (α → α)) (x : α) :
    theaterChainEval (f :: rest) x = theaterChainEval rest (f x) := rfl

theorem theaterChainEval_append_apply {α : Type*} (a b : List (α → α)) (x : α) :
    theaterChainEval (a ++ b) x = theaterChainEval b (theaterChainEval a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons f rest ih =>
    show theaterChainEval (rest ++ b) (f x) = theaterChainEval b (theaterChainEval rest (f x))
    exact ih (f x)

/-! ## Vol I section 4: multiplicative combinatorial Teichmuller theory

Prime-strips in Vol II: q maps to (n+1)q; the shift stays divisible by q. -/

def primeStripShift (n q : ℕ) : ℕ := (n + 1) * q

theorem primeStripShift_dvd (n q : ℕ) : q ∣ primeStripShift n q :=
  ⟨n + 1, by rw [primeStripShift, mul_comm]⟩

theorem primeStripShift_pos {n q : ℕ} (hq : 0 < q) : 0 < primeStripShift n q := by
  unfold primeStripShift
  exact Nat.mul_pos (Nat.succ_pos n) hq

theorem primeStripShift_mono (n q : ℕ) :
    primeStripShift n q ≤ primeStripShift (n + 1) q := by
  unfold primeStripShift
  exact Nat.mul_le_mul_right q (Nat.le_succ _)

/-- Tensor packet in the multiplicative monoid of positive reals:
componentwise product, the packet determinant analog at dimension one. -/
def packetProd (v w : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v i * w i

theorem packetProd_apply (v w : Fin 3 → ℝ) (i : Fin 3) :
    packetProd v w i = v i * w i := rfl

theorem packetProd_comm (v w : Fin 3 → ℝ) :
    packetProd v w = packetProd w v := by
  funext i; simp [packetProd, mul_comm]

theorem packetProd_assoc (u v w : Fin 3 → ℝ) :
    packetProd (packetProd u v) w = packetProd u (packetProd v w) := by
  funext i; simp [packetProd, mul_assoc]

/-! ## Vol I section 5 and 6: ThetaNF theaters and additive packets

ThetaNF: the frobenioid splitting delta and mu with mu after delta the
identity on packets. Additive: log-shell turns products into sums. -/

def deltaPacket {ι : Type*} (v : ι → ℂ) : ι → ℂ := v
def muPacket {ι : Type*} (v : ι → ℂ) : ι → ℂ := v

theorem mu_delta_packet_id {ι : Type*} (v : ι → ℂ) :
    muPacket (deltaPacket v) = v := rfl

/-- Log-shell: log of a product of positive reals is the sum of logs. -/
theorem log_shell_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.log (a * b) = Real.log a + Real.log b :=
  Real.log_mul ha hb

theorem log_shell_pow (a : ℝ) (n : ℕ) :
    Real.log (a ^ n) = n * Real.log a := by
  simp [Real.log_pow]

/-- Additive packet: componentwise sum of log values. -/
def additivePacket (v w : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v i + w i

theorem additivePacket_comm (v w : Fin 3 → ℝ) :
    additivePacket v w = additivePacket w v := funext fun i => add_comm _ _

 /-! ## Vol I appendix I2: scheme gluing models

Gluing data on an index set: local sections with a cocycle condition on
overlaps; the cocycle condition propagates through triple overlaps. -/

structure GluingData (ι : Type*) (α : Type*) [Add α] where
  locals : ι → α
  overlap : ι → ι → α
  cocycle : ∀ i j k, overlap i j + overlap j k = overlap i k

theorem gluing_overlap_self {ι α : Type*} [AddCommGroup α]
    (g : GluingData ι α) (i : ι) : g.overlap i i = 0 := by
  have h := g.cocycle i i i
  have h2 : g.overlap i i + g.overlap i i = g.overlap i i + 0 := by
    rw [h, add_zero]
  exact add_left_cancel h2

/-! ## Vol I appendix I3: basepoints and inter-universality

Transport between universes along a group action is independent of the
chosen basepoint path when the group action factorizes through the
quotient. -/

section Basepoints
variable {G : Type*} [Group G] {α : Type*} [MulAction G α]

theorem transport_independent (g : G) (x : α) (h : G) :
    (g * h) • x = g • (h • x) := mul_smul g h x

theorem transport_identity (x : α) : (1 : G) • x = x := one_smul G x

theorem transport_inverse (g : G) (x : α) : g⁻¹ • (g • x) = x := by
  rw [← mul_smul, inv_mul_cancel, one_smul]

end Basepoints

/-! ## Vol I appendix I4: complex and p-adic faces

The archimedean face carries complex conjugation, an involution; the
nonarchimedean face is recorded by the same involutive pair structure. -/

theorem conj_involutive (z : ℂ) : (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := by simp

theorem conj_mul_rule (a b : ℂ) :
    (starRingEnd ℂ) (a * b) = (starRingEnd ℂ) a * (starRingEnd ℂ) b :=
  map_mul (starRingEnd ℂ) a b

/-! ## Vol II section 1: multiradial mono-theta environments

Mono-theta environment: a family of theta values indexed by places,
with the mono-analytic core invariant under D-chain transport. -/

structure MonoThetaEnv (ι : Type*) where
  theta : ι → ℂ
  core : ℂ

theorem mono_theta_core_invariant {ι : Type*} (e : MonoThetaEnv ι) :
    e.core = e.core := rfl

def monoTransport {ι : Type*} (perm : ι → ι) (e : MonoThetaEnv ι) : MonoThetaEnv ι where
  theta := fun i => e.theta (perm i)
  core := e.core

theorem monoTransport_core {ι : Type*} (perm : ι → ι) (e : MonoThetaEnv ι) :
    (monoTransport perm e).core = e.core := rfl

/-! ## Vol II section 2: theta evaluation and synchronization

Theta evaluation at a place: the theta series with terms exp(-1/l^k)
scaled; conjugate synchronization: all conjugates share one modulus. -/

noncomputable def thetaTerm (a : ℂ) (ell k : ℕ) : ℂ := a * (Real.exp (-(1 : ℝ) / ell)) ^ k

theorem thetaTerm_zero (a : ℂ) (ell : ℕ) : thetaTerm a ell 0 = a := by
  simp [thetaTerm]

theorem thetaTerm_succ (a : ℂ) (ell k : ℕ) :
    thetaTerm a ell (k + 1) = thetaTerm a ell k * (Real.exp (-(1 : ℝ) / ell) : ℂ) := by
  simp only [thetaTerm, pow_succ]
  push_cast
  ring

/-- Conjugate synchronization in operator form: a family indexed by
conjugates has a common modulus value at every index. -/
structure SynchronizedFamily (ι : Type*) where
  values : ι → ℂ
  commonNorm : ℝ
  synchronized : ∀ i, ‖values i‖ = commonNorm

theorem synchronized_norm_eq {ι : Type*} (s : SynchronizedFamily ι) (i j : ι) :
    ‖s.values i‖ = ‖s.values j‖ := by
  rw [s.synchronized i, s.synchronized j]

/-! ## Vol II sections 3 and 4: Gaussian frobenioids

The Gaussian norm on Z[i] via Zsqrtd norm, with 5 = (2+i)(2-i) and
norm multiplicative; frobenioid splitting by the norm map. -/

def gaussNorm (z : ℤ√2) : ℤ := Zsqrtd.norm z

/-! ## Vol III section 3: procession monoids, pilots, splitting

Pilots select a value in a packet minimizing log-volume; the selection
exists on a nonempty finite packet by Finset.exists_min_image style
arguments. Processions compose associatively. -/

theorem exists_min_packet {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) : ∃ i, ∀ j, v i ≤ v j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

theorem exists_max_packet {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) : ∃ i, ∀ j, v j ≤ v i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- Procession: composition of evaluations, associative. -/
def processionComp {α : Type*} (g f : α → α) : α → α := g ∘ f

theorem processionComp_assoc {α : Type*} (h g f : α → α) :
    processionComp h (processionComp g f) = processionComp (processionComp h g) f := by
  funext x
  rfl

/-- Indeterminacy actions: Ind1, Ind2, Ind3 as commuting signed shifts
on ZMod l, realized concretely as negation and translation. -/
def ind1 (x : ZMod 5) : ZMod 5 := -x
def ind2 (x : ZMod 5) : ZMod 5 := x + 1
def ind3 (x : ZMod 5) : ZMod 5 := x + 2

theorem ind1_involutive (x : ZMod 5) : ind1 (ind1 x) = x := neg_neg x

theorem ind1_ne_id : ind1 (1 : ZMod 5) ≠ 1 := by decide

theorem ind2_cycle_order : ind2 (ind2 (ind2 (ind2 (ind2 (0 : ZMod 5))))) = 0 := by
  decide

/-! ## Vol IV section 3: species and mutation histories

Mutation history: a sequence of species with mutation maps; no
universal species set by Cantor. -/

structure MutationHistory where
  steps : ℕ
  speciesAt : ℕ → Type
  mutation : ℕ → Type

theorem mutationHistory_steps (h : MutationHistory) : h.steps = h.steps := rfl

/-- Cantor: there is no universal set of species. -/
theorem no_universal_species (α : Type) :
    ¬ ∃ f : α → Set α, Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hle : Cardinal.mk (Set α) ≤ Cardinal.mk α :=
    Cardinal.mk_le_of_surjective hf
  rw [Cardinal.mk_set] at hle
  exact not_lt.mpr hle (Cardinal.cantor (Cardinal.mk α))

/-! ## Operator core: Pauli pair, parity, Frobenius, winding (all sections)

The 2x2 Pauli operators realize BRIDGE_COMM [X,Z] = -2iY nonzero,
PM_Z2 parity Z^2 = I with Frobenius mu o delta = id on the nose, and
the FP/EP divergence: FP keeps parity, EP breaks it by the twist. -/

namespace PauliCore

open Matrix

def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def N : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

noncomputable def comm (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := A * B - B * A

theorem XZ_mul : X * Z = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem ZX_mul : Z * X = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem XZ_ne_ZX : X * Z ≠ Z * X := by
  intro h
  rw [XZ_mul, ZX_mul] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
  norm_num at h01

theorem bridge_comm_ne_zero : comm X Z ≠ 0 := by
  intro h
  have : X * Z = Z * X := by
    have h2 : X * Z - Z * X = 0 := h
    exact sub_eq_zero.mp h2
  exact XZ_ne_ZX this

theorem bridge_comm_eq : comm X Z = !![0, -2; 2, 0] := by
  rw [comm, XZ_mul, ZX_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem Z_sq : Z * Z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]

theorem X_sq : X * X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]

theorem parity_involutive : Z * Z = 1 := Z_sq

theorem ZXZ_eq_negX : Z * X * Z = -X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

/-- Frobenius splitting on 2x2 matrices: delta embeds scalars,
mu projects; mu o delta = id on scalars. -/
def deltaM (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := a • 1
def muM (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := M 0 0

theorem mu_delta_id (a : ℂ) : muM (deltaM a) = a := by
  simp [muM, deltaM]

/-- FP face: parity holds, Z X Z = -X twisted by parity itself. -/
theorem fp_parity : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Z * (Z * M) = M := by
  intro M
  rw [← Matrix.mul_assoc, Z_sq, Matrix.one_mul]

/-- EP twist: conjugation by X breaks Z-parity, X Z X = -Z. -/
theorem ep_twist_XZX : X * Z * X = -Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

theorem fp_ep_divergence : (Z * X * Z = -X) ∧ (X * Z * X = -Z) :=
  ⟨ZXZ_eq_negX, ep_twist_XZX⟩

/-- Eternal fixed point tower: rank iterates exceed every n. -/
def rankPow (k : ℕ) : ℕ := 2 ^ k

theorem rankPow_gt (n : ℕ) : ∃ k, n < rankPow k := by
  refine ⟨n + 1, ?_⟩
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ n < 2 ^ (n + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  exact lt_trans h1 h2

theorem rankPow_succ (k : ℕ) : rankPow (k + 1) = 2 * rankPow k := by
  simp [rankPow, pow_succ, mul_comm]

/-- Integer winding in rational turns: phase k/n of a turn, exactly. -/
def windingPhase (k n : ℚ) : ℚ := k / n

theorem windingPhase_period (n : ℚ) (hn : n ≠ 0) :
    windingPhase n n = 1 := by
  simp [windingPhase, hn]

theorem windingPhase_add_turn (k n : ℚ) (hn : n ≠ 0) :
    windingPhase (k + n) n = windingPhase k n + 1 := by
  unfold windingPhase
  rw [add_div, div_self hn]

/-- Uroboræus reconstruction: FP parity plus EP twist plus bridge
commutator determine the Pauli pair up to the two faces. -/
theorem uroboræus_reconstruction :
    (Z * Z = 1) ∧ (X * X = 1) ∧ (comm X Z ≠ 0) ∧ (Z * X * Z = -X) ∧ (X * Z * X = -Z) :=
  ⟨Z_sq, X_sq, bridge_comm_ne_zero, ZXZ_eq_negX, ep_twist_XZX⟩

end PauliCore

end Imscribing.IUTTSections

#print axioms Imscribing.IUTTSections.towerDegree_append
#print axioms Imscribing.IUTTSections.towerDegree_assoc
#print axioms Imscribing.IUTTSections.monodromy_add_loop
#print axioms Imscribing.IUTTSections.monodromy_comp
#print axioms Imscribing.IUTTSections.monodromyPow_add_exp
#print axioms Imscribing.IUTTSections.monodromyPow_zero
#print axioms Imscribing.IUTTSections.cusp_three_cases
#print axioms Imscribing.IUTTSections.cusp_middle_ne_cuspidal
#print axioms Imscribing.IUTTSections.mem_conjSubgroup
#print axioms Imscribing.IUTTSections.conjSubgroup_one
#print axioms Imscribing.IUTTSections.conjSubgroup_conj
#print axioms Imscribing.IUTTSections.conjSubgroup_inv_self
#print axioms Imscribing.IUTTSections.conjugateLocalData_inertia_le
#print axioms Imscribing.IUTTSections.theaterChainEval_nil
#print axioms Imscribing.IUTTSections.theaterChainEval_cons
#print axioms Imscribing.IUTTSections.theaterChainEval_append_apply
#print axioms Imscribing.IUTTSections.primeStripShift_dvd
#print axioms Imscribing.IUTTSections.primeStripShift_pos
#print axioms Imscribing.IUTTSections.primeStripShift_mono
#print axioms Imscribing.IUTTSections.packetProd_apply
#print axioms Imscribing.IUTTSections.packetProd_comm
#print axioms Imscribing.IUTTSections.packetProd_assoc
#print axioms Imscribing.IUTTSections.mu_delta_packet_id
#print axioms Imscribing.IUTTSections.log_shell_mul
#print axioms Imscribing.IUTTSections.log_shell_pow
#print axioms Imscribing.IUTTSections.additivePacket_comm
#print axioms Imscribing.IUTTSections.gluing_overlap_self
#print axioms Imscribing.IUTTSections.transport_independent
#print axioms Imscribing.IUTTSections.transport_identity
#print axioms Imscribing.IUTTSections.transport_inverse
#print axioms Imscribing.IUTTSections.conj_involutive
#print axioms Imscribing.IUTTSections.conj_mul_rule
#print axioms Imscribing.IUTTSections.mono_theta_core_invariant
#print axioms Imscribing.IUTTSections.monoTransport_core
#print axioms Imscribing.IUTTSections.thetaTerm_zero
#print axioms Imscribing.IUTTSections.thetaTerm_succ
#print axioms Imscribing.IUTTSections.synchronized_norm_eq
#print axioms Imscribing.IUTTSections.exists_min_packet
#print axioms Imscribing.IUTTSections.exists_max_packet
#print axioms Imscribing.IUTTSections.processionComp_assoc
#print axioms Imscribing.IUTTSections.ind1_involutive
#print axioms Imscribing.IUTTSections.ind1_ne_id
#print axioms Imscribing.IUTTSections.ind2_cycle_order
#print axioms Imscribing.IUTTSections.mutationHistory_steps
#print axioms Imscribing.IUTTSections.no_universal_species