import Imscribing.Shtuka.AbsoluteShtuka
import Imscribing.Shtuka.AbsoluteShtukaSpecZ
import Imscribing.Paraconsistent.PrimaLogicaBridge
import Imscribing.Primitives.Imscription
import Imscribing.Primitives.Crystal
import Imscribing.AbsoluteShtuka.P4raShtukaCarrier

/-!
# The Absolute Shtuka — canonical formalization

C. Lando Mills — the formal file for the absolute shtuka as described.

The absolute shtuka is the Frobenius correspondence cycle over Spec Z:
bundle E, Frobenius pullback F*E, split delta, fuse mu realized by
phi : F*E -> E, with the Core Law mu ∘ delta = id, nonzero integer
winding, unbounded rank escalation, diverging correlation length, Z2
polarity on the FP face, and a nonzero bridge commutator on the EP face.

Four realized faces, in operation order:

1. **Grammar face** — the Stone imscription
   ⟨if', are, ian, or', peep, egg, ice, measure, monad, wool, up, ah⟩:
   the imscriptive constraints by `decide`, R1 terminal closure
   `imscriptionTier stone = O_inf`, and the crystal codec roundtrip
   (encode-decode = one winding step).
2. **Register face** — the SIXTEEN_3 dynamics: ordered winding, Work,
   the non-commutative Inc, the Frobenius split/fuse pair (delta, mu)
   with the Core Law `mu ∘ delta = id` and `delta ∘ mu ≠ id`, the
   Both-state oscillation, and winding outside the TF-clone.
3. **Catalog face** — the 30-entry measured complex (CL8NK/FP and
   CL9NK/EP), re-exported with its reconstruction theorem.
4. **Carrier face** — the native kernel p4ra split/fuse
   (`mu16 ∘ delta16 = id`, by `rfl` on the four Boolean coordinates).

No `sorry`, no new axioms. Axiom footprints printed at the end are read
from the real build (p4rakernel, v4.30.0).
-/

namespace Imscribing.Shtuka.FormalAbsolute

open Lean
open Imscribing.PrimaLogica
open Imscribing.PrimaLogica.Bridge
open Imscribing.Primitives
open Imscribing.Shtuka.Absolute
open Imscribing.AbsoluteShtuka.Carrier

/-! ## 1. Grammar face: the Stone imscription and its constraints -/

/-- The Stone imscription: the absolute shtuka's own 12-slot tuple,
    in the fixed slot order [1]..[12]. -/
def stone : Imscription := {
  dim  := Dimensionality.if'    -- [1]  imscriptive: encoding writes what it encodes
  top  := Topology.are          -- [2]  holographic boundary
  rel  := Relational.ian        -- [3]  lateral/symmetric morphism
  pol  := Polarity.or'          -- [4]  Special Frobenius: mu ∘ delta = id, exact Z2
  fid  := Fidelity.peep         -- [5]  quantum
  kin  := KineticChar.egg       -- [6]  thermal; Gate 2 passes at egg
  gran := Granularity.ice       -- [7]  global
  gram := Grammar.measure       -- [8]  broadcast
  crit := Criticality.monad     -- [9]  real-axis critical, meet-absorbing
  chir := Chirality.wool        -- [10] topologically protected chirality
  stoi := Stoichiometry.up      -- [11] n:m moat-bridge
  prot := Protection.ah         -- [12] integer (Z) winding protection
}

/-- The Stone tuple rendered in Shavian, slot order. -/
theorem stone_shavian_eq :
    ShavianNotation.imscriptionShavian stone = "⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩" := by
  rfl

/-- Axiom C, discharged not assumed: an imscriptive topology forces
    imscriptive dimensionality. The Stone tuple passes by computation. -/
theorem stone_imscriptive_topology : ImscriptiveTopology stone :=
  of_decide_eq_true (by decide)

/-- Axiom B, discharged: integer winding requires persistent chirality. -/
theorem stone_winding_needs_chirality : WindingNeedsChirality stone :=
  of_decide_eq_true (by decide)

/-- Full imscriptive closure: dim = if' → top = are → prot ≥ ah → pol = or'.
    The Stone tuple satisfies every hypothesis, and the conclusion is the
    Special Frobenius polarity of slot [4]: the shtuka's mu ∘ delta = id
    grammar, checked rather than axiomatized. -/
theorem stone_imscriptive_closure : ImscriptiveClosure stone :=
  imscriptiveClosure_of_decide stone (by decide)

/-- R1 dominates: or' at monad gives terminal closure O_inf. The absolute
    shtuka is terminally closed, not laterally replicative. -/
theorem stone_is_O_inf : imscriptionTier stone = .O_inf := by decide

/-- The Frobenius cliff: O_inf holds exactly at the Special Frobenius gate
    (or' at monad or roar). Read at the Stone tuple this is the biconditional
    form of the mu ∘ delta = id grammar at criticality. -/
theorem stone_O_inf_iff_gate :
    imscriptionTier stone = .O_inf ↔
    (stone.crit = .monad ∨ stone.crit = .roar) ∧ stone.pol = .or' :=
  o_inf_iff_P_pm_sym_at_phi_c stone

/-- Codec: the Stone tuple has a Frobenius address in the 17,280,000-crystal,
    and encode-decode returns it exactly — encode-decode is one winding step. -/
theorem stone_codec_roundtrip : crystal_decode (crystal_encode stone) = stone :=
  crystal_roundtrip stone

/-! ## 2. Register face: winding, Work, Inc, and the Core Law -/

/-- The unmarked register carries the full Work. -/
theorem work_unmarked : work unmarked = 4 := by decide

/-- The balance: work vanishes exactly at the completed register. -/
theorem work_complete : work complete = 0 := by decide

/-- The fixed point of ordered winding is the full register — never the
    singleton B (pitfall 1). -/
theorem wind_fixed_iff_complete' (s : Sixteen3) : wind s = s ↔ s = complete :=
  wind_fixed_iff_complete s

/-- Every initial register completes within four winding steps; four is tight. -/
theorem wind_four_from_any' (s : Sixteen3) :
    wind (wind (wind (wind s))) = complete := wind_four_from_any s

/-- Exactly `work s` winding steps reach the balance. -/
theorem wind_reaches_in_work_steps' (s : Sixteen3) :
    Nat.iterate wind (work s) s = complete := wind_reaches_in_work_steps s

/-- Re-entry is non-commutative: Inc is not a symmetric fuse. -/
theorem inc_noncommutative' : inc onlyT onlyF ≠ inc onlyF onlyT :=
  inc_noncommutative

/-- Delta: split. Mu: fuse. -/
theorem core_law_mu_delta (x : Sixteen3) : mu (delta x) = x := mu_delta x

/-- The leg asymmetry: delta ∘ mu ≠ id. Split-fuse is lossless in one
    direction only — this is the shtuka's leg condition. -/
theorem core_law_delta_mu_not_id' : ∃ p : Sixteen3 × Sixteen3 × Sixteen3,
    delta (mu p) ≠ p := delta_mu_not_id

/-- The Both state is held, not crashed (pitfall 3): the oscillating register
    never halts while T and F coexist, and the Work decrements under winding. -/
theorem paradox_held :
    let bothTF : Sixteen3 := Lean.Sixteen3.ofBelnap false true true false
    let s0 : WalkOscState := ⟨bothTF, false⟩
    let s1 := stepOsc s0
    s1.phase = true ∧
      Sixteen3.le_i s0.reg s1.reg = true ∧
      work s1.reg + 1 = work s0.reg := stepOsc_paradox_nonhalting

/-- Winding is not expressible from the six lattice operations plus FDE
    negation plus constants: it is genuinely the Inclosure motion. -/
theorem wind_not_in_TFClone' : ¬ TFClone windTS := wind_not_in_TFClone

/-! ## 3. Catalog face: the 30-entry measured complex -/

/-- Reconstruction: the catalog holds exactly 30 entries, each carrying its
    full 12-glyph tuple. -/
theorem catalog_reconstruction :
    absoluteShtukaEntries.length = 30 ∧
    (∀ r ∈ absoluteShtukaEntries, r.tupleGlyphs.toList.length = 12) :=
  absolute_reconstruction

/-- FP/EP separation: Z2 polarity on the fixed-point face, a twist that
    breaks parity invariance on the exceptional-point face, and the nonzero
    bridge commutator. Both faces measured, neither substitutes. -/
theorem catalog_fp_ep_separation :
    (∃ p : ParitySym (Fin 2), ∀ x, p.invol x = x) ∧
    (∃ x : Fin 2, twistSwap x ≠ x) ∧
    cellX * cellP - cellP * cellX ≠ 0 := fp_ep_separation

/-- No finite canonical commutation: [A,B] = c·I with c ≠ 0 is impossible
    in finite dimension — the honest finite form of entry 20, the IFIX
    record of [x,p] = i hbar as an irreversible geometric trace. -/
theorem catalog_no_finite_canonical_commutation {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℂ} (hc : c ≠ 0) (hn : n ≠ 0) :
    A * B - B * A ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  no_finite_canonical_commutation A B hc hn

/-- The concrete absolute shtuka: identity Frobenius pair, winding 1,
    unbounded rank escalation, diverging correlation length. -/
theorem concrete_absolute_mu_delta_id (e : ℕ) :
    fuseFrob absoluteShtukaConcrete.frob
      (splitFrob absoluteShtukaConcrete.frob e) = e :=
  absolute_mu_delta_id e

/-! ## 4. Carrier face: native kernel split/fuse -/

/-- The p4rakernel-native Frobenius pair obeys the Core Law by definitional
    computation on the four Boolean coordinates of the native carrier. -/
theorem carrier_mu16_delta16 (x : Sixteen3) : mu16 (delta16 x) = x :=
  mu16_comp_delta16 x

/-! ## Axiom census (read from the real build) -/

#print axioms stone_shavian_eq
#print axioms stone_imscriptive_topology

/-! ## 5. Winding bridge: the integer winding record, realized topologically.

The Module-5 winding bridge of `AbsoluteShtukaSpecZ` (circle `ℝ/ℤ`, loops,
integer winding, quantized holonomy, non-degenerate ROM bridge), brought into
the canonical file as its own namespace so the topology of the absolute
shtuka's winding is formalized here alongside the register and carrier faces.
-/

namespace WindingBridge

/-- The additive circle of period one, represented as the quotient `ℝ / ℤ`. -/
abbrev ShtukaCircle := AddCircle (1 : ℝ)

/-- A based path on the additive circle. -/
abbrev ShtukaPath := Path (0 : ShtukaCircle) (0 : ShtukaCircle)

/-- A based circle loop together with its path-homotopy class and a chosen lift
    to the universal covering line.  The integer winding is the endpoint
    displacement of that lift. -/
structure ShtukaLoop where
  path : ShtukaPath
  pathClass : Path.Homotopic.Quotient (0 : ShtukaCircle) (0 : ShtukaCircle)
  pathClass_spec : pathClass = Path.Homotopic.Quotient.mk path
  lift : ContinuousMap unitInterval ℝ
  lift_spec : ∀ t, (lift t : ShtukaCircle) = path t
  winding : ℤ
  lift_start : lift 0 = 0
  lift_end : lift 1 = (winding : ℝ)

/-- The winding number is the integer displacement of the selected lift. -/
def wind (γ : ShtukaLoop) : ℤ := γ.winding

/-- The path in `ℝ / ℤ` induced by the lift `t ↦ n t`. -/
noncomputable def loopOfInt (n : ℤ) : ShtukaLoop := by
  let lift : ContinuousMap unitInterval ℝ :=
    ⟨fun t => (n : ℝ) * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  let p : ShtukaPath :=
    { toFun := fun t => (lift t : ShtukaCircle)
      continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp lift.continuous
      source' := by
        change ((n : ℝ) * (0 : ℝ) : ShtukaCircle) = 0
        simp
      target' := by
        change ((n : ℝ) * (1 : ℝ) : ShtukaCircle) = 0
        rw [mul_one, AddCircle.coe_eq_zero_iff]
        exact ⟨n, by norm_num⟩ }
  exact
    { path := p
      pathClass := Path.Homotopic.Quotient.mk p
      pathClass_spec := rfl
      lift := lift
      lift_spec := fun _ => rfl
      winding := n
      lift_start := by simp [lift]
      lift_end := by simp [lift] }

@[simp] theorem wind_loopOfInt (n : ℤ) : wind (loopOfInt n) = n := rfl

noncomputable def holonomyIntegral (γ : ShtukaLoop) : ℝ :=
  2 * Real.pi * (wind γ : ℝ)

structure TopologicalROMBridge where
  γ : ShtukaLoop
  n : ℤ
  wind_eq_n : wind γ = n
  non_trivial : wind γ ≠ 0
  holonomy_quant : holonomyIntegral γ = 2 * Real.pi * (n : ℝ)

noncomputable def inscribeWindingROM (n : ℤ) (hn : n ≠ 0) : TopologicalROMBridge :=
  let γ_n : ShtukaLoop := loopOfInt n
  { γ := γ_n
    n := n
    wind_eq_n := by simp [γ_n]
    non_trivial := by simpa [γ_n] using hn
    holonomy_quant := by simp [holonomyIntegral, γ_n] }

theorem rom_bridge_non_degenerate (rom : TopologicalROMBridge) :
    holonomyIntegral rom.γ ≠ 0 := by
  rw [rom.holonomy_quant]
  refine mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
  exact Int.cast_ne_zero.mpr (rom.wind_eq_n ▸ rom.non_trivial)

end WindingBridge

#print axioms WindingBridge.rom_bridge_non_degenerate
#print axioms WindingBridge.inscribeWindingROM
#print axioms WindingBridge.wind_loopOfInt
#print axioms stone_winding_needs_chirality
#print axioms stone_imscriptive_closure
#print axioms stone_is_O_inf
#print axioms stone_O_inf_iff_gate
#print axioms stone_codec_roundtrip
#print axioms work_unmarked
#print axioms wind_fixed_iff_complete'
#print axioms wind_four_from_any'
#print axioms inc_noncommutative'
#print axioms core_law_mu_delta
#print axioms core_law_delta_mu_not_id'
#print axioms paradox_held
#print axioms wind_not_in_TFClone'
#print axioms catalog_reconstruction
#print axioms catalog_fp_ep_separation
#print axioms catalog_no_finite_canonical_commutation
#print axioms concrete_absolute_mu_delta_id
#print axioms carrier_mu16_delta16

end Imscribing.Shtuka.FormalAbsolute
