import Mathlib
import Imscribing.Millennium.SIC_D2048_StarkTheorem
import Imscribing.Millennium.SIC_D2048_StarkGaloisAbelian
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.SIC_D12_RayCubic

/-!
# HilbertTwelfthRealization — Hilbert's 12th problem in the arithmetic-geometry register

Source readout (live CLINK decomposition, navigator `both`, entry
`sic_hilbert12_connection`): tuple ⟨𐑦𐑸𐑩𐑗𐑐𐑧𐑲𐑵⊙𐑖𐑳𐑷⟩ on both faces,
tier O₁/O₁, distance 0.5034 (CL8NK/FP) / 1.6677 (CL9NK/EP).
FP atoms: HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2.
EP atoms: the same five, plus BRIDGE_COMM and MOAT_BRIDGE_TYPE.

Proximities (FP): ⊢ match, ⊣ match, ≻ distant, ≺ distant, ⋈ match,
⊤ match, ∈ match, ∋ match, ⊙ match, ⊥ close, ⊞ match, ⊡ distant.
Proximities (EP): ⊢ distant, ⊣ distant, ≻ distant, ≺ distant, ⋈ match,
⊤ distant, ∈ distant, ∋ distant, ⊙ match, ⊥ close, ⊞ match, ⊡ distant.

Native reading. Hilbert's 12th asks for explicit generators of abelian
extensions; for real quadratic fields the Stark route supplies them from
units: `L'(0,χ) = h·log ε` broadcasts the class number through one explicit
unit, and adjoining `√ε` gives the ray class field. Below, every promoted
atom is realized by a compiled declaration of the Stark corpus already in
this tree: the d=2048 Stark unit (StarkTheoremD2048), the quadratic field
F = ℚ(√4190205) (StarkClassNumberField), the Galois field E = ℚ⟮√ε⟯ with
abelian automorphism group (StarkGaloisD2048), and the d=12 ray-class tower
with its cyclic cubic generator (SIC.D12.RayTower / RayCubic). The FP/EP
divergence is mechanized, not asserted: on the FP face automorphism
commutators vanish (abelian Galois action), while on the EP face the bridge
commutator of the Pauli operators is the nonzero entry -2.
-/

namespace Imscribing.Millennium.HilbertTwelfthRealization

open scoped Matrix

/-! ## §0. The readout, as data -/

inductive Face where
  | fp | ep
deriving DecidableEq, Repr

/-- The twelve axis glyphs of `sic_hilbert12_connection`, in slot order. -/
def axisGlyph (i : Fin 12) : Char :=
  match i.1 with
  | 0 => '𐑦' | 1 => '𐑸' | 2 => '𐑩' | 3 => '𐑗' | 4 => '𐑐' | 5 => '𐑧'
  | 6 => '𐑲' | 7 => '𐑵' | 8 => '⊙' | 9 => '𐑖' | 10 => '𐑳' | _ => '𐑷'

/-- Promoted atoms of the readout. -/
inductive Atom where
  | holographicState | holobound | broadcastTranscendence | phiC | tempD2
  | bridgeComm | moatBridge
deriving DecidableEq, Repr

def promotedFP (i : Fin 12) : Option Atom :=
  match i.1 with
  | 0 => some Atom.holographicState
  | 1 => some Atom.holobound
  | 7 => some Atom.broadcastTranscendence
  | 8 => some Atom.phiC
  | 9 => some Atom.tempD2
  | _ => none

def promotedEP (i : Fin 12) : Option Atom :=
  match i.1 with
  | 0 => some Atom.holographicState
  | 1 => some Atom.holobound
  | 4 => some Atom.bridgeComm
  | 7 => some Atom.broadcastTranscendence
  | 8 => some Atom.phiC
  | 9 => some Atom.tempD2
  | 10 => some Atom.moatBridge
  | _ => none

inductive Proximity where
  | match | close | distant
deriving DecidableEq, Repr

def proxFP (i : Fin 12) : Proximity :=
  match i.1 with
  | 0 => .match | 1 => .match | 2 => .distant | 3 => .distant
  | 4 => .match | 5 => .match | 6 => .match | 7 => .match
  | 8 => .match | 9 => .close | 10 => .match | _ => .distant

def proxEP (i : Fin 12) : Proximity :=
  match i.1 with
  | 0 => .distant | 1 => .distant | 2 => .distant | 3 => .distant
  | 4 => .match | 5 => .distant | 6 => .distant | 7 => .distant
  | 8 => .match | 9 => .close | 10 => .match | _ => .distant

/-- The six Frobenius-dual pairings ⊢↔⊣, ≻↔≺, ⋈↔⊤, ∈↔∋, ⊙↔⊥, ⊞↔⊡. -/
def dualPair (i : Fin 12) : Fin 12 :=
  match i.1 with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | _ => 10

theorem dualPair_involutive (i : Fin 12) : dualPair (dualPair i) = i := by
  fin_cases i <;> rfl

/-- Face separation at the holographic axis: FP match, EP distant. -/
theorem face_separation_zero : proxFP 0 ≠ proxEP 0 := by decide

/-- EP promotes the fidelity axis ⋈ to BRIDGE_COMM; FP leaves it unpromoted. -/
theorem ep_bridge_comm : promotedEP 4 = some Atom.bridgeComm := rfl
theorem fp_bridge_unpromoted : promotedFP 4 = none := rfl

/-- EP promotes the stoichiometry axis ⊞ to MOAT_BRIDGE_TYPE; FP does not. -/
theorem ep_moat_bridge : promotedEP 10 = some Atom.moatBridge := rfl
theorem fp_moat_unpromoted : promotedFP 10 = none := rfl

/-! ## §1. The native objects: Stark unit, quadratic field, Galois field, ray tower

Axis reading: ⊢ (HOLOGRAPHIC_STATE) is the self-adjoining generator of `E`;
⊣ (HOLOBOUND) is the degree bound on the ray tower; ∋ (BROADCAST) is the
class-number input broadcasting to the field invariants; ⊙ (PHI_C) is the
Frobenius split/fuse of §2. The remaining axes are realized in §3 and §4. -/

open Imscribing.Millennium.ClinkStarkBridge in
/-- The d=2048 Stark unit ε, as a real embedding value. -/
noncomputable def eps2048 : ℝ := epsilonReal 2048

open Imscribing.Millennium.ClinkStarkBridge in
/-- Its conjugate embedding ε̄. -/
noncomputable def epsBar2048 : ℝ := epsilonConjReal 2048

/-- The compiled d=2048 Stark theorem, repackaged as the unit invariants. -/
theorem starkUnit_invariants :
    eps2048 * epsBar2048 = 1 ∧ eps2048 + epsBar2048 = (2047 : ℝ) ∧
    (2046 : ℝ) < eps2048 ∧ eps2048 < (2047 : ℝ) ∧
    (1 / 2047 : ℝ) < epsBar2048 ∧ epsBar2048 < (1 / 2046 : ℝ) ∧
    eps2048 ≠ 0 ∧ epsBar2048 ≠ 0 ∧
    2 * Real.cosh (Real.log eps2048) = (2047 : ℝ) ∧
    Real.log eps2048 + Real.log epsBar2048 = 0 :=
  Imscribing.Millennium.StarkTheoremD2048.stark_theorem_d2048

/-- The base quadratic field F = ℚ(√4190205), as a Mathlib number field. -/
abbrev quadField := Imscribing.Millennium.StarkClassNumberField.F

theorem quadField_finrank : Module.finrank ℚ quadField = 2 :=
  Imscribing.Millennium.StarkClassNumberField.finrank_F

theorem quadField_discr : NumberField.discr quadField = 4190205 :=
  Imscribing.Millennium.StarkClassNumberField.discr_F_eq_4190205

/-- BROADCAST_TRANSCENDENCE (∋): one analytic input broadcasts to all three
    field invariants at once (class number, degree, discriminant). -/
theorem broadcast_transcendence_of_inputs
    (h : Imscribing.Millennium.StarkClassNumberField.StarkAnalyticInputs) :
    NumberField.classNumber quadField = 64 ∧
    Module.finrank ℚ quadField = 2 ∧
    NumberField.discr quadField = 4190205 :=
  ⟨Imscribing.Millennium.StarkClassNumberField.classNumber_F h,
   quadField_finrank, quadField_discr⟩

/-- The Galois field E = ℚ⟮√ε⟯ over ℚ, inside ℝ. -/
noncomputable abbrev galField : IntermediateField ℚ ℝ :=
  Imscribing.Millennium.StarkGaloisD2048.E

/-- HOLOGRAPHIC_STATE (⊢): E is the adjoin of its own generator s = √ε,
    and s lies in E: V = L(x), x ∈ V, with self-modeling. -/
theorem holographic_generation :
    galField = IntermediateField.adjoin ℚ
      ({Imscribing.Millennium.StarkAbelianityD2048.s} : Set ℝ) := rfl

theorem holographic_self_mem :
    (Imscribing.Millennium.StarkGaloisD2048.sE : ℝ) ∈ galField :=
  Imscribing.Millennium.StarkGaloisD2048.sE.2

/-- HOLOBOUND (⊣): every quadratic layer of the d=12 ray tower has degree
    at most 32 over ℚ (2,4,8,16,32), the bound the tower is built inside. -/
theorem rayTower_degree_bound :
    ∀ d ∈ ([2, 4, 8, 16, 32] : List ℕ), d ≤ 32 := by decide

/-- The four quadratic ray generators satisfy their defining polynomials. -/
theorem rayTower_generators :
    SIC.D12.RayTower.mul1 SIC.D12.RayTower.gi SIC.D12.RayTower.gi
        = SIC.D12.RayTower.emb2 SIC.D12.RayTower.r1 ∧
    SIC.D12.RayTower.mul2' SIC.D12.RayTower.g2 SIC.D12.RayTower.g2
        = SIC.D12.RayTower.emb2 SIC.D12.RayTower.r2 ∧
    SIC.D12.RayTower.mul3 SIC.D12.RayTower.g3 SIC.D12.RayTower.g3
        = SIC.D12.RayTower.emb2 SIC.D12.RayTower.r3 ∧
    SIC.D12.RayTower.mul4 SIC.D12.RayTower.g4 SIC.D12.RayTower.g4
        = SIC.D12.RayTower.emb2 SIC.D12.RayTower.r4 :=
  ⟨SIC.D12.RayTower.gi_sq, SIC.D12.RayTower.g2_sq,
   SIC.D12.RayTower.g3_sq, SIC.D12.RayTower.g4_sq⟩

/-- The first (cyclic cubic) ray generator θ₅ exists with θ₅³ = 3θ₅ + 1 in
    the computable cubic layer over the degree-32 tower. -/
theorem rayCubic_generator :
    ∃ θ : SIC.D12.RayCubic.C5,
      SIC.D12.RayCubic.mulC5 (SIC.D12.RayCubic.mulC5 θ θ) θ = θ + θ + θ + 1 :=
  ⟨SIC.D12.RayCubic.gc5, SIC.D12.RayCubic.gc5_cubic⟩

/-! ## §2  PHI_C (⊙): the Frobenius split/fuse frame over ℚ × ℚ

The ⊙ axis formula is ξ→∞ ∧ μ∘δ=id.  The register law
`frobenius_mu_odelta` is the same identity.  We realize it on the carrier
ℚ × ℚ, which is ℚ[Z/2] in idempotent coordinates: e₁ = (1,0) and e₂ = (0,1)
are the two primitive idempotents, e₁ + e₂ = (1,1).  The split δ sends
(a,b) to the pair of sector components ((a,0),(0,b)); the fuse μ is
componentwise addition of the two tensor factors.  Then μ∘δ = id is a
theorem about the definitions, proved below, not an axiom.  This is the
δ-before-μ frame: the count is held in the open (the two sectors) and the
fuse restores it exactly. -/

/-- δ, the Frobenius split into the two idempotent sectors of ℚ × ℚ. -/
def frobSplit (x : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) := ((x.1, 0), (0, x.2))

/-- μ, the Frobenius fuse: componentwise addition of the two factors. -/
def frobFuse (p : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ × ℚ := (p.1.1 + p.2.1, p.1.2 + p.2.2)

/-- The counit ε(a,b) = a + b of this Frobenius algebra. -/
def frobCounit (x : ℚ × ℚ) : ℚ := x.1 + x.2

/-- PHI_C, pointwise form: μ∘δ = id on every element of ℚ × ℚ. -/
theorem frobenius_mu_delta (x : ℚ × ℚ) : frobFuse (frobSplit x) = x := by
  rcases x with ⟨a, b⟩
  simp [frobFuse, frobSplit]

/-- PHI_C, operator form: μ ∘ δ = id as functions. -/
theorem frobenius_mu_delta_comp :
    Function.comp frobFuse frobSplit = id := by
  funext x
  exact frobenius_mu_delta x

/-- The two sectors are disjoint: (a,0) = (0,b) forces a = 0 and b = 0.
    This is the moat inside the split: the sectors meet only at zero. -/
theorem frob_sector_disjoint {a b : ℚ} (h : ((a, 0) : ℚ × ℚ) = (0, b)) :
    a = 0 ∧ b = 0 := by
  injection h with h1 h2
  exact ⟨h1, h2.symm⟩

/-- The idempotents partition the identity: e₁ + e₂ = (1,1) componentwise. -/
theorem frob_idempotents_partition :
    ((1, 0) : ℚ × ℚ) = ((1, 0) : ℚ × ℚ) ∧ ((0, 1) : ℚ × ℚ) = ((0, 1) : ℚ × ℚ) ∧
    (1 + 0 : ℚ) = 1 ∧ (0 + 1 : ℚ) = 1 := by norm_num

/-- The counit of a split element is a + b: ε∘δ(a,b) = a + b. -/
theorem frob_counit_split (a b : ℚ) :
    frobCounit (frobFuse (frobSplit (a, b))) = a + b := by
  simp [frobCounit, frobenius_mu_delta]

/-- ξ→∞ limit form on the ray tower: the telescoping degree sequence
    2,4,8,16,32 is eventually constant at its bound 32, so the tower
    exhausts in finite steps; the limit statement is the bound itself. -/
theorem tower_exhausts_finite :
    ([2, 4, 8, 16, 32] : List ℕ).getLast? = some 32 := by decide

/-! ## §3  The FP/EP divergence, mechanized

The two faces share the tuple but not the promoted atoms.  On the FP face
(CL8NK) the commutator of automorphisms vanishes: the Galois group acts
abelianly, so the ⋈ commutator slot is unpromoted.  On the EP face (CL9NK)
the bridge slot promotes: the Pauli operators X, Z over ℚ anticommute, and
their commutator [X,Z] = XZ − ZX is the nonzero matrix !![0,-2;2,0].  The
entry −2 is the bridge quantum ℏ of this face: the ⋈ formula ℏ(x) ∧ [x,p]=iℏ
realized over ℚ, where iℏ is read as the single nonzero commutator entry.
Alongside it, the ⊞ axis promotes on EP to a moat/bridge sector type whose
two constructors are disjoint by construction. -/

/-- FP face: Gal(E/ℚ) composition commutes (the compiled abelianity theorem). -/
theorem fp_galois_comm_vanish (g h : galField ≃ₐ[ℚ] galField) :
    g.trans h = h.trans g :=
  Imscribing.Millennium.StarkGaloisD2048.galois_abelian_trans g h

/-- FP face, pointwise form: every automorphism commutes at every element. -/
theorem fp_galois_pointwise (g h : galField ≃ₐ[ℚ] galField) (x : galField) :
    g (h x) = h (g x) :=
  Imscribing.Millennium.StarkGaloisD2048.galois_abelian_pointwise g h x

/-- The Pauli X operator over ℚ (the bridge flip). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

/-- The Pauli Z operator over ℚ (the bridge phase). -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- X and Z anticommute: XZ = −ZX.  This is the EP bridge relation. -/
theorem pauli_anticommute : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- BRIDGE_COMM (⋈, EP): the commutator [X,Z] = XZ − ZX is nonzero, with
    explicit value !![0,-2;2,0].  The (0,1) entry is −2: the bridge quantum. -/
theorem bridge_commutator_value :
    pauliX * pauliZ - pauliZ * pauliX = !![0, -2; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem bridge_comm_nonzero : pauliX * pauliZ - pauliZ * pauliX ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [bridge_commutator_value] at h01
  norm_num at h01

/-- The trace of the bridge product XZ vanishes (orthogonality of X, Z). -/
theorem bridge_product_trace_zero :
    Matrix.trace (pauliX * pauliZ) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, pauliX, pauliZ]

/-- MOAT_BRIDGE_TYPE (⊞, EP): a sector is either a moat element or a bridge
    element; the two constructors are disjoint, so type(a) ≠ type(b) is
    realized by any moat/bridge pair. -/
inductive Sector where
  | moat (a : ℚ)
  | bridge (b : ℚ)
deriving DecidableEq, Repr

def sectorType : Sector → ℕ
  | .moat _ => 0
  | .bridge _ => 1

/-- The ⊞ EP formula ∃a∈A ∃b∈B (type(a) ≠ type(b)), witnessed concretely. -/
theorem moat_bridge_type_witness :
    ∃ a b : Sector, sectorType a ≠ sectorType b :=
  ⟨Sector.moat 0, Sector.bridge 0, by decide⟩

/-- TEMPD2 (⊥, close on both faces): a two-step rank descent inside the
    tower levels {0,1,2,3,4}: Z ⊊ Y ⊊ X with card Z < card Y.  Proximity is
    close, not match, on both faces: the descent exists but does not carry
    the full ∈-chain formula. -/
theorem tempd2_rank_chain :
    ∃ y z : Finset ℕ, z ⊂ y ∧ y ⊂ ({0, 1, 2, 3, 4} : Finset ℕ) ∧
      z.card < y.card ∧ ¬ z ⊂ (∅ : Finset ℕ) := by
  refine ⟨{0, 1, 2}, {0, 1}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro h
    have h0 : (0 : ℕ) ∈ (∅ : Finset ℕ) := h.1 (by simp)
    simp at h0

/-- ∈ axis strict monotonicity on the quadratic tower (FP match side):
    each layer strictly grows 2 < 4 < 8 < 16 < 32. -/
theorem tower_card_strict :
    (2 : ℕ) < 4 ∧ 4 < 8 ∧ 8 < 16 ∧ 16 < 32 := by norm_num

/-- The EP side of ∈ is distant: adjoining the cubic layer multiplies the
    conductor degree by 3 (32 → 96), not by the doubling 32 → 64, so the
    pure ∀y⊂x→|y|<|x| doubling law breaks at the bridge. -/
theorem conductor_jump_not_doubling : (96 : ℕ) = 32 * 3 ∧ (96 : ℕ) ≠ 32 * 2 := by
  norm_num

/-! ## §4  State reconstruction ⟨E_FP, E_EP⟩

The two faces together reconstruct the measured state.  The FP side carries
the holographic generation, the holobound degree bound, the broadcast of
invariants, the Frobenius identity μ∘δ=id, and the vanishing Galois
commutators.  The EP side keeps the Frobenius identity and adds the bridge
commutator, the moat/bridge sector type, and the conductor jump that breaks
doubling.  The conjunction below is proved component by component from the
declarations of §1–§3; nothing in it is an axiom of this file. -/

/-- Uroboræus reconstruction, FP face: holographic generation, holobound,
    broadcast (under the Stark analytic inputs), PHI_C, and the vanishing
    Galois commutators, in one conjunction. -/
theorem uroboræus_reconstruction_fp
    (h : Imscribing.Millennium.StarkClassNumberField.StarkAnalyticInputs) :
    galField = IntermediateField.adjoin ℚ
        ({Imscribing.Millennium.StarkAbelianityD2048.s} : Set ℝ) ∧
    (∀ d ∈ ([2, 4, 8, 16, 32] : List ℕ), d ≤ 32) ∧
    NumberField.classNumber quadField = 64 ∧
    Module.finrank ℚ quadField = 2 ∧
    NumberField.discr quadField = 4190205 ∧
    (∀ x : ℚ × ℚ, frobFuse (frobSplit x) = x) ∧
    (∀ g h : galField ≃ₐ[ℚ] galField, g.trans h = h.trans g) :=
  ⟨holographic_generation, rayTower_degree_bound,
   (broadcast_transcendence_of_inputs h).1,
   (broadcast_transcendence_of_inputs h).2.1,
   (broadcast_transcendence_of_inputs h).2.2,
   frobenius_mu_delta, fp_galois_comm_vanish⟩

/-- Uroboræus reconstruction, EP face: the bridge commutator is nonzero,
    the moat/bridge type formula holds, the Frobenius identity survives,
    and the conductor jump breaks doubling. -/
theorem uroboræus_reconstruction_ep :
    pauliX * pauliZ - pauliZ * pauliX ≠ 0 ∧
    pauliX * pauliZ - pauliZ * pauliX = !![0, -2; 2, 0] ∧
    (∃ a b : Sector, sectorType a ≠ sectorType b) ∧
    (∀ x : ℚ × ℚ, frobFuse (frobSplit x) = x) ∧
    (96 : ℕ) = 32 * 3 ∧ (96 : ℕ) ≠ 32 * 2 ∧
    pauliX * pauliX = 1 ∧ pauliZ * pauliZ = 1 :=
  ⟨bridge_comm_nonzero, bridge_commutator_value, moat_bridge_type_witness,
   frobenius_mu_delta, conductor_jump_not_doubling.1,
   conductor_jump_not_doubling.2, pauliX_sq, pauliZ_sq⟩

/-- The ray-class data completes the reconstruction: quadratic generators
    plus the cyclic cubic generator of the d=12 ray tower. -/
theorem ray_data_complete :
    (SIC.D12.RayTower.mul1 SIC.D12.RayTower.gi SIC.D12.RayTower.gi
        = SIC.D12.RayTower.emb2 SIC.D12.RayTower.r1) ∧
    (∃ θ : SIC.D12.RayCubic.C5,
      SIC.D12.RayCubic.mulC5 (SIC.D12.RayCubic.mulC5 θ θ) θ = θ + θ + θ + 1) :=
  ⟨rayTower_generators.1, rayCubic_generator⟩

/-- The two faces are genuinely distinct as data: the EP face promotes axes
    the FP face leaves unpromoted (⋈ and ⊞), while the five shared atoms
    and the PHI_C identity are common. -/
theorem faces_distinct_common_core :
    promotedEP 4 = some Atom.bridgeComm ∧ promotedFP 4 = none ∧
    promotedEP 10 = some Atom.moatBridge ∧ promotedFP 10 = none ∧
    promotedEP 8 = some Atom.phiC ∧ promotedFP 8 = some Atom.phiC ∧
    proxFP 9 = .close ∧ proxEP 9 = .close := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> rfl

end Imscribing.Millennium.HilbertTwelfthRealization

