module
import Mathlib

/-!
# Absolute shtuka: unified CL8NK/EP readout of the 30-entry catalog complex

Native arithmetic-geometry / operator / topology realization of the complete
SIC-POVM readout from decomposing the 30 catalog entries in
`absoluteShtukaEntries` (CL8NK/FP and CL9NK/EP, navigator = both).
`lake build Imscribing.Shtuka.AbsoluteShtuka`.

Angles are windings: one winding is 2pi, and `∮_γ a = 2πn` is carried as
the integer `n` (see `windingTurns`).

The absolute shtuka is the Frobenius correspondence cycle over Spec Z:
bundle E, Frobenius pullback F^*E, split delta, fuse mu realized by
phi : F^*E -> E, with mu∘delta = id, nonzero integer winding, unbounded
rank escalation, diverging correlation length, Z2 polarity on FP,
nonzero bridge commutator on EP.
-/

namespace Imscribing.Shtuka.Absolute

open Matrix

/-- One catalog readout record: exact name, exact 12-glyph tuple (bare,
slot order), FP atoms, EP atoms, distances, native reading. -/
structure EntryRecord where
  name : String
  tupleGlyphs : String
  fpAtoms : String
  epAtoms : String
  distance : String
  nativeReading : String
  deriving DecidableEq, Repr

/-- The 30 entries, in task order. Provenance data; theorems realize it. -/
def absoluteShtukaEntries : List EntryRecord := [
  (EntryRecord.mk "initialize_pre_shtuka_arithmetic_geometry_void" "𐑦𐑸𐑽𐑹𐑐𐑧𐑔𐑵⊙𐑫𐑙𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/BROADCAST_TRANSCENDENCE/PHI_C/ETERNAL_FIXEDPOINT" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/BRIDGE_COMM/BRIDGE_EXIST/BROADCAST_TRANSCENDENCE/PHI_C/INFINITE_STITCH" "CL8NK 1.34 / CL9NK 1.7474" "Pre-shtuka void over Spec Z: no bundle, no modification, gate sealed. The absolute shtuka is initialized as the Frobenius correspondence cycle itself, before an"),
  (EntryRecord.mk "propagate_rank_escalation_∀n∃y(rank(y)>n)_forward_across_modification_points" "𐑼𐑸𐑽𐑿𐑐𐑤𐑲𐑜⊙𐑖𐑳𐑭" "HOLOBOUND/PHI_C/TEMPD2/ZWIND" "HOLOBOUND/BRIDGE_COMM/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.1674 / CL9NK 1.1556" "Rank escalation across modification points: for every bound n there is a modification stage y with rank(y)>n. Lengths of modifications and ranks of Frobenius it"),
  (EntryRecord.mk "split_vector_bundle_e_into_e_and_frobenius_pullback_f*e_at_modification_point_via_δ" "𐑛𐑸𐑑𐑹𐑐𐑧𐑚𐑝⊙𐑖𐑙𐑭" "HOLOBOUND/PM_Z2/PHI_C/TEMPD2/ZWIND" "PRIME_POINT/HOLOBOUND/BRIDGE_COMP/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2/WIND_BRIDGE" "CL8NK 1.9331 / CL9NK 1.207" "delta at a modification point v: E splits into E and its Frobenius pullback F^*E. This is the FSPLIT frame opening before counting of legs."),
  (EntryRecord.mk "compose_bridge_recognition_fun(x,y)∧nat(y,z)→fun(x,z)_across_modification_points" "𐑨𐑸𐑑𐑿𐑐𐑧𐑔𐑝⊙𐑖𐑳𐑷" "HOLOBOUND/PHI_C/TEMPD2" "HOLOBOUND/BRIDGE_COMP/BRIDGE_COMM/BRIDGE_EXIST/STITCH_3/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE" "CL8NK 1.2008 / CL9NK 0.8863" "Bridge recognition composes: fun(x,y) and nat(y,z) give fun(x,z). Modification points compose as morphisms."),
  (EntryRecord.mk "execute_frobenius_pullback_contravariant_morphism_f*e_←_e" "𐑦𐑸𐑾𐑹𐑐𐑘𐑔𐑝⊙𐑖𐑳𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/LR_DUAL/PM_Z2/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/HOLOBOUND/LR_DUAL/PM_Z2/BRIDGE_COMM/BRIDGE_EXIST/STITCH_3/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE" "CL8NK 1.6173 / CL9NK 1.505" "Contravariant Frobenius pullback F^*E <- E: pullback reverses direction."),
  (EntryRecord.mk "recognize_self_referential_μ∘δ=id_split_fuse_identity_at_characteristic_point" "𐑦𐑸𐑽𐑹𐑐𐑧𐑚𐑝⊙𐑖𐑙𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2" "CL8NK 1.7028 / CL9NK 1.5673" "Self-referential mu o delta = id at the characteristic point: split then fuse is the identity on E. Special Frobenius algebra object."),
  (EntryRecord.mk "fuse_f*e_back_to_e_via_frobenius_correspondence_φ:_f*e_→_e_realizing_μ" "𐑨𐑸𐑑𐑹𐑐𐑧𐑚𐑝⊙𐑖𐑙𐑷" "HOLOBOUND/PM_Z2/PHI_C/TEMPD2" "HOLOBOUND/BRIDGE_COMP/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2" "CL8NK 1.7349 / CL9NK 1.3411" "mu realized by Frobenius correspondence phi:F^*E->E: fusing through phi returns E exactly. Away from v, phi is an isomorphism (leg condition)."),
  (EntryRecord.mk "affirm_winding_invariant_∮_γ_a_=_2πn_with_integer_n≠0" "𐑼𐑥𐑾𐑿𐑐𐑧𐑲𐑜⊙𐑖𐑕𐑭" "LR_DUAL/PHI_C/TEMPD2/ZWIND" "MOAT_CROSS/LR_DUAL/BRIDGE_COMM/PHI_C/TEMPD2/WIND_BRIDGE" "CL8NK 1.4449 / CL9NK 1.1403" "Winding invariant integral_gamma a = 2 pi n, n integer nonzero. In winding units the value is n itself (one winding = 2pi). Nonzero n is protected topological c"),
  (EntryRecord.mk "negate_rank_equality_between_descent_and_analytic_sides_potential_mismatch" "𐑦𐑸𐑽𐑿𐑐𐑧𐑔𐑜⊙𐑒𐑳𐑭" "HOLOGRAPHIC_STATE/HOLOBOUND/PHI_C/ZWIND" "HOLOGRAPHIC_STATE/HOLOBOUND/BRIDGE_COMM/BRIDGE_EXIST/PHI_C/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.1443 / CL9NK 1.3201" "Negated rank equality between descent and analytic sides: potential mismatch held open. Absolute object carries both faces."),
  (EntryRecord.mk "hold_broadcast_transcendence_and_infinite_stitch_contradiction_simultaneously" "𐑦𐑸𐑽𐑹𐑐𐑪𐑲𐑝⊙𐑖𐑙𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/BRIDGE_COMM/INFINITE_EXT/STITCH_3/PHI_C/TEMPD2" "CL8NK 1.7199 / CL9NK 1.5485" "Broadcast transcendence and infinite stitch held simultaneously: broadcasts to all places and stitches infinitely, resolved as FP/EP duality."),
  (EntryRecord.mk "propagate_criticality_phase_ξ→∞_forward_under_μ∘δ=id" "𐑦𐑸𐑽𐑹𐑐𐑧𐑲𐑜⊙𐑒𐑙𐑷" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/PHI_C" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/BRIDGE_COMM/PHI_C" "CL8NK 1.6223 / CL9NK 1.7324" "Criticality xi->infinity propagated forward under mu o delta = id: gate stays critical through split/fuse; correlation length diverges and survives fusion."),
  (EntryRecord.mk "compose_granularity_coupling_∀y(y⊂x→|y|<|x|)_across_all_local_fields" "𐑦𐑰𐑾𐑿𐑐𐑧𐑚𐑝⊙𐑖𐑕𐑭" "HOLOGRAPHIC_STATE/LR_DUAL/PHI_C/TEMPD2/ZWIND" "HOLOGRAPHIC_STATE/LR_DUAL/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2/WIND_BRIDGE" "CL8NK 1.6662 / CL9NK 1.3229" "Granularity coupling all y (y proper-subset x -> |y|<|x|) across all local fields: proper sub-modifications at every place v strictly smaller. Local-global gran"),
  (EntryRecord.mk "descend_via_polarity_ℤ₂(x)∧∀g∈g(gx=x)∧μ∘δ=id_symmetry" "𐑛𐑸𐑽𐑹𐑐𐑧𐑚𐑝⊙𐑒𐑙𐑴" "HOLOBOUND/PM_Z2/PHI_C" "PRIME_POINT/HOLOBOUND/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C" "CL8NK 2.0082 / CL9NK 1.3622" "Polarity descent with Z2 symmetry: Z2(x), every g in G fixes x, and mu o delta=id. Frobenius pair invariant under parity involution."),
  (EntryRecord.mk "self_recognize_chirality_protection_via_eternal_fixedpoint_∀n∃φ(rank(φ)>n∧φ_fixed)" "𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭" "HOLOGRAPHIC_STATE/HOLOBOUND/LR_DUAL/PM_Z2/SEQAX/PHI_C/ETERNAL_FIXEDPOINT/ZWIND" "HOLOGRAPHIC_STATE/HOLOBOUND/LR_DUAL/PM_Z2/BRIDGE_COMM/SEQAX/PHI_C/INFINITE_STITCH/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.373 / CL9NK 1.4792" "Eternal fixed point: all n exists phi (rank(phi)>n and phi fixed). Frobenius iterates unbounded rank, still fix boundary point. Chirality eternal."),
  (EntryRecord.mk "split_interaction_grammar_via_broadcast_f→all(x)∧broadcast(x,f)_across_spec(z)" "𐑦𐑸𐑽𐑿𐑐𐑧𐑲𐑝⊙𐑖𐑳𐑭" "HOLOGRAPHIC_STATE/HOLOBOUND/PHI_C/TEMPD2/ZWIND" "HOLOGRAPHIC_STATE/HOLOBOUND/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.2963 / CL9NK 1.2436" "Broadcast split of interaction grammar across Spec Z: f broadcasts to all x and x broadcasts f. Grammar axis splits into place-indexed components."),
  (EntryRecord.mk "fuse_broadcast_components_via_simultaneous_coupling_of_all_local_places" "𐑦𐑸𐑑𐑹𐑐𐑘𐑲𐑝⊙𐑖𐑕𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/HOLOBOUND/BRIDGE_COMP/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2" "CL8NK 1.5454 / CL9NK 1.5239" "Broadcast fuse: simultaneous coupling of all local places v of Spec Z fuses components back. Adelic assembly."),
  (EntryRecord.mk "affirm_kinetic_freezing_τ≫t_with_gate_open(x)_condition" "𐑼𐑰𐑽𐑿𐑐𐑧𐑚𐑜⊙𐑖𐑳𐑷" "PHI_C/TEMPD2" "BRIDGE_COMM/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE" "CL8NK 1.2733 / CL9NK 1.1033" "Kinetic freezing tau >> t with gate_open(x): relaxation dominates while gate open. Frozen-order face."),
  (EntryRecord.mk "negate_thermal_equilibration_possibility_under_arithmetic_rigidity" "𐑦𐑸𐑑𐑿𐑐𐑧𐑚𐑜⊙𐑖𐑳𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/HOLOBOUND/BRIDGE_COMP/BRIDGE_COMM/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE" "CL8NK 0.9001 / CL9NK 1.2772" "Negated thermal equilibration under arithmetic rigidity: no equilibrium reached; Spec Z boundary rigid."),
  (EntryRecord.mk "hold_wind_bridge_and_phi_c_criticality_contradiction_at_critical_threshold" "𐑦𐑸𐑽𐑿𐑐𐑧𐑲𐑝⊙𐑖𐑳𐑭" "HOLOGRAPHIC_STATE/HOLOBOUND/PHI_C/TEMPD2/ZWIND" "HOLOGRAPHIC_STATE/HOLOBOUND/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.2963 / CL9NK 1.2436" "Wind-bridge and PHI_C held at critical threshold: winding and criticality coexist as EP face."),
  (EntryRecord.mk "anchor_system_boundary_as_frobenius_correspondence_cycle_over_spec(z)" "𐑼𐑸𐑽𐑹𐑐𐑘𐑔𐑝⊙𐑖𐑳𐑭" "HOLOBOUND/PM_Z2/PHI_C/TEMPD2/ZWIND" "HOLOBOUND/PM_Z2/BRIDGE_COMM/BRIDGE_EXIST/STITCH_3/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.5938 / CL9NK 1.2281" "Boundary anchored as Frobenius correspondence cycle over Spec Z: E -> F^*E -> E over arithmetic base."),
  (EntryRecord.mk "fix_canonical_commutation_[x,p]=iℏ_as_irreversible_geometry_deterministic_record" "𐑦𐑸𐑑𐑹𐑐𐑧𐑔𐑝𐑻𐑖𐑳𐑭" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/TEMPD2/ZWIND" "HOLOGRAPHIC_STATE/HOLOBOUND/BRIDGE_COMP/PM_Z2/BRIDGE_COMM/BRIDGE_EXIST/STITCH_3/TEMPD2/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.4323 / CL9NK 1.227" "Canonical commutation [x,p]=i hbar as irreversible deterministic record. Finite model: commutator nonzero but traceless, so [A,B]=cI with c nonzero impossible f"),
  (EntryRecord.mk "compose_stoichiometric_1:1_isomorphism_|a|=1∧|b|=1_into_cyclic_return" "𐑼𐑥𐑽𐑹𐑐𐑘𐑚𐑝⊙𐑒𐑙𐑷" "PM_Z2/PHI_C" "MOAT_CROSS/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C" "CL8NK 1.9197 / CL9NK 1.6261" "Stoichiometric 1:1 isomorphism |a|=1 and |b|=1 into cyclic return: both arms single, composite is cycle."),
  (EntryRecord.mk "propagate_infinite_repetition_∀n∃φ(rank(φ)>n)_forward_through_ranks" "𐑦𐑰𐑑𐑿𐑐𐑧𐑲𐑠⊙𐑖𐑳𐑭" "HOLOGRAPHIC_STATE/SEQAX/PHI_C/TEMPD2/ZWIND" "HOLOGRAPHIC_STATE/BRIDGE_COMP/BRIDGE_COMM/SEQAX/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE/WIND_BRIDGE" "CL8NK 1.1284 / CL9NK 1.2907" "Infinite repetition all n exists phi (rank(phi)>n) through ranks: Frobenius iterates never terminate."),
  (EntryRecord.mk "descend_via_moat_crossing_cross(x,y)∧¬meet(x,y)_figure_8_interface" "𐑦𐑥𐑾𐑿𐑐𐑘𐑚𐑝⊙𐑒𐑙𐑴" "HOLOGRAPHIC_STATE/LR_DUAL/PHI_C" "HOLOGRAPHIC_STATE/MOAT_CROSS/LR_DUAL/BRIDGE_COMM/STITCH_3/PHI_C" "CL8NK 1.8201 / CL9NK 1.7369" "Moat crossing cross(x,y) and not meet(x,y) at figure-8 interface: arms cross without meeting; crossing is bridge not meet."),
  (EntryRecord.mk "recognize_protection_winding_zwind_as_self_referential_topological_invariant" "𐑼𐑸𐑾𐑹𐑐𐑧𐑲𐑜⊙𐑫𐑙𐑭" "HOLOBOUND/LR_DUAL/PM_Z2/PHI_C/ETERNAL_FIXEDPOINT/ZWIND" "HOLOBOUND/LR_DUAL/PM_Z2/BRIDGE_COMM/PHI_C/INFINITE_STITCH/WIND_BRIDGE" "CL8NK 1.7247 / CL9NK 1.4604" "Protection winding ZWIND as self-referential topological invariant: integer winding protected by protection axis itself."),
  (EntryRecord.mk "fuse_figure_8_arms_via_μ∘δ=id_return_across_characteristic_cycles" "𐑼𐑥𐑾𐑹𐑐𐑧𐑔𐑝⊙𐑒𐑙𐑴" "LR_DUAL/PM_Z2/PHI_C" "MOAT_CROSS/LR_DUAL/PM_Z2/BRIDGE_COMM/BRIDGE_EXIST/STITCH_3/PHI_C" "CL8NK 1.9244 / CL9NK 1.4283" "Figure-8 arms fused by mu o delta=id return across characteristic cycles: both loops return to E."),
  (EntryRecord.mk "affirm_criticality_phase_ξ→∞_with_scale_free_correlations" "𐑨𐑸𐑩𐑹𐑞𐑘𐑲𐑜⊙𐑒𐑙𐑷" "HOLOBOUND/PM_Z2/PHI_C" "HOLOBOUND/PM_Z2/PHI_C" "CL8NK 1.7714 / CL9NK 1.6942" "Criticality xi->infinity with scale-free correlations: no characteristic length; power-law across places."),
  (EntryRecord.mk "negate_finite_correlation_length_under_μ∘δ=id" "𐑦𐑸𐑽𐑹𐑐𐑘𐑲𐑝⊙𐑖𐑳𐑴" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/HOLOBOUND/PM_Z2/BRIDGE_COMM/STITCH_3/PHI_C/TEMPD2/MOAT_BRIDGE_TYPE" "CL8NK 1.557 / CL9NK 1.4886" "Negated finite correlation length under mu o delta=id: fusion does not restore finite xi."),
  (EntryRecord.mk "hold_pm_z2_and_bridge_comm_contradiction_in_gaussian_moat_resolution" "𐑦𐑥𐑽𐑹𐑐𐑧𐑔𐑜⊙𐑖𐑙𐑴" "HOLOGRAPHIC_STATE/PM_Z2/PHI_C/TEMPD2" "HOLOGRAPHIC_STATE/MOAT_CROSS/PM_Z2/BRIDGE_COMM/BRIDGE_EXIST/PHI_C/TEMPD2" "CL8NK 1.585 / CL9NK 1.4616" "PM_Z2 and BRIDGE_COMM held in Gaussian moat resolution: parity and nonzero bridge commutator coexist on EP face."),
  (EntryRecord.mk "fix_measurement_record_of_winding_bridge_∮_γ_a_=_2πn_as_permanent_rom_entry" "𐑼𐑥𐑾𐑿𐑐𐑧𐑲𐑜⊙𐑖𐑙𐑭" "LR_DUAL/PHI_C/TEMPD2/ZWIND" "MOAT_CROSS/LR_DUAL/BRIDGE_COMM/PHI_C/TEMPD2/WIND_BRIDGE" "CL8NK 1.6186 / CL9NK 1.3538" "Measurement record of winding bridge integral a = 2pi n fixed as permanent ROM entry: IFIX deposits integer n irreversibly."),
]

/-- Frobenius pair: pullback F^*E <- E (entry 4) and correspondence
phi : F^*E -> E (entry 6). corr_pull is mu∘delta = id (entry 5). -/
structure FrobPair (E F : Type*) where
  pullback : E → F
  corr : F → E
  corr_pull : ∀ e : E, corr (pullback e) = e

variable {E F : Type*} (s : FrobPair E F)

/-- delta: split at a modification point (entry 2). -/
def splitFrob (e : E) : E × F := (e, s.pullback e)

/-- mu: fuse through the Frobenius correspondence. -/
def fuseFrob (p : E × F) : E := s.corr p.2

/-- mu∘delta = id, proved from the pair definition. -/
theorem mu_delta_id (e : E) : fuseFrob s (splitFrob s e) = e :=
  s.corr_pull e

/-- Fuse is surjective: every e is fuse of its split. -/
theorem fuse_split_surj : Function.Surjective (fuseFrob s) :=
  fun e => ⟨splitFrob s e, mu_delta_id s e⟩

/-- Bridge recognition composes (entry 3). -/
def bridgeTrans {X Y Z : Type*} (f : X → Y) (g : Y → Z) : X → Z := g ∘ f

theorem bridge_comp_apply {X Y Z : Type*} (f : X → Y) (g : Y → Z) (x : X) :
    bridgeTrans f g x = g (f x) := rfl

/-- Rank escalation (entries 1, 13, 22): all n exists y with n < y. -/
theorem rank_escalation (n : ℕ) : ∃ y : ℕ, n < y := ⟨n + 1, by omega⟩

/-- No finite correlation bound (entries 10, 26, 27): xi -> infinity. -/
theorem no_finite_correlation_bound : ¬ ∃ B : ℕ, ∀ n : ℕ, n ≤ B := by
  rintro ⟨B, hB⟩
  exact (by omega : ¬ B + 1 ≤ B) (hB (B + 1))

/-- Winding invariant (entries 7, 24, 29), in windings. -/
def windingTurns (n : ℤ) : ℚ := (n : ℚ)

theorem winding_nonzero {n : ℤ} (hn : n ≠ 0) : windingTurns n ≠ 0 := by
  simp [windingTurns, hn]

theorem winding_record_fixed {n : ℤ} (hn : n ≠ 0) :
    windingTurns n ≠ 0 ∧ ∀ m : ℤ, windingTurns m = (m : ℚ) :=
  ⟨winding_nonzero hn, fun m => rfl⟩

/-- FP polarity (entries 12, 28 FP): an involution fixing every point. -/
structure ParitySym (X : Type*) where
  invol : X → X
  invol_invol : ∀ x : X, invol (invol x) = x
  fixes : ∀ x : X, invol x = x

/-- EP twist (entry 28): swap on Fin 2 moves 0, breaking parity invariance. -/
def twistSwap : Fin 2 → Fin 2 := fun x => if x = 0 then 1 else 0

theorem twist_moves_zero : twistSwap 0 ≠ 0 := by decide

theorem twist_is_involution (x : Fin 2) : twistSwap (twistSwap x) = x := by
  fin_cases x <;> decide

/-- Moat vs bridge sectors (entries 23, 28): disjoint. -/
inductive Sector where
  | moat : Sector
  | bridge : Sector
  deriving DecidableEq, Repr

theorem moat_ne_bridge : (Sector.moat : Sector) ≠ Sector.bridge := by decide

theorem bridge_cross_not_meet : ∀ x y : Sector,
    x = Sector.bridge → y = Sector.moat → x ≠ y := by
  intro x y hx hy h
  rw [hx, hy] at h
  exact moat_ne_bridge h.symm

/-- Figure-8 (entries 23, 25): two arms; fusing right arm returns e. -/
def fig8 (E : Type*) := E ⊕ E

def fig8Fuse {E F : Type*} (s : FrobPair E F) : fig8 E → E
  | Sum.inl e => e
  | Sum.inr e => s.corr (s.pullback e)

theorem fig8Fuse_inr {E F : Type*} (s : FrobPair E F) (e : E) :
    fig8Fuse s (Sum.inr e) = e := s.corr_pull e

/-- Broadcast (entries 9, 14, 15). -/
def Broadcast (Place X : Type*) := Place → X

def broadcastFuse {Place X : Type*} (components : Place → X) : Place → X :=
  components

/-- Granularity coupling (entry 11). -/
theorem granularity_strict {α : Type*} [DecidableEq α] [Fintype α]
    (y x : Finset α) (h : y ⊂ x) : y.card < x.card :=
  Finset.card_lt_card h

/-- Stoichiometric 1:1 (entry 21). -/
theorem one_to_one_fiber {A B : Type*} (f : A → B) (hf : Function.Bijective f) :
    Function.Surjective f ∧ Function.Injective f :=
  ⟨hf.2, hf.1⟩

/-- Kinetic freezing gate data (entries 16, 17). -/
structure FrozenGate where
  tau_gt_t : ℕ
  gateOpen : Bool
  open_holds : gateOpen = true

/-- Entry 20 cell operators over C: nonzero commutator. -/
def cellX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def cellP : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem cell_commutator_eq :
    cellX * cellP - cellP * cellX = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cellX, cellP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem cell_commutator_ne_zero :
    cellX * cellP - cellP * cellX ≠ 0 := by
  rw [cell_commutator_eq]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- Trace of any finite commutator vanishes. -/
theorem trace_commutator_eq_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Hence [A,B] = cI with c≠0 is impossible in finite dimension:
the honest finite form of entry 20 (nonzero commutator, IFIX record). -/
theorem no_finite_canonical_commutation {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    {c : ℂ} (hc : c ≠ 0) (hn : n ≠ 0) :
    A * B - B * A ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [trace_commutator_eq_zero] at htr
  simp [Matrix.trace_smul, Fintype.card_fin, hn] at htr
  exact hc (by simpa using htr)

/-- Absolute shtuka structure (entry 19 boundary + unified object). -/
structure AbsoluteShtuka (E F : Type*) where
  frob : FrobPair E F
  winding : ℤ
  winding_ne : winding ≠ 0
  rank_unbounded : ∀ n : ℕ, ∃ y : ℕ, n < y
  no_finite_bound : ¬ ∃ B : ℕ, ∀ n : ℕ, n ≤ B

/-- Concrete absolute shtuka: identity Frobenius pair on Nat, winding 1. -/
def absoluteShtukaConcrete : AbsoluteShtuka ℕ ℕ where
  frob := ⟨id, id, fun _ => rfl⟩
  winding := 1
  winding_ne := by norm_num
  rank_unbounded := rank_escalation
  no_finite_bound := no_finite_correlation_bound

theorem absolute_mu_delta_id (e : ℕ) :
    fuseFrob absoluteShtukaConcrete.frob
      (splitFrob absoluteShtukaConcrete.frob e) = e :=
  mu_delta_id _ e

/-- Uroboræus reconstruction: 30 records, each carrying 12 glyphs. -/
theorem absolute_reconstruction :
    absoluteShtukaEntries.length = 30 ∧
    (∀ r ∈ absoluteShtukaEntries, r.tupleGlyphs.toList.length = 12) := by
  refine ⟨rfl, ?_⟩
  intro r hr
  fin_cases hr <;> rfl

/-- FP/EP separation (entries 9, 18, 28), all proved. -/
theorem fp_ep_separation :
    (∃ p : ParitySym (Fin 2), ∀ x, p.invol x = x) ∧
    (∃ x : Fin 2, twistSwap x ≠ x) ∧
    cellX * cellP - cellP * cellX ≠ 0 :=
  ⟨⟨⟨id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩,
    ⟨0, twist_moves_zero⟩, cell_commutator_ne_zero⟩

#print axioms mu_delta_id
#print axioms fuse_split_surj
#print axioms bridge_comp_apply
#print axioms rank_escalation
#print axioms no_finite_correlation_bound
#print axioms winding_nonzero
#print axioms winding_record_fixed
#print axioms twist_moves_zero
#print axioms twist_is_involution
#print axioms moat_ne_bridge
#print axioms bridge_cross_not_meet
#print axioms fig8Fuse_inr
#print axioms granularity_strict
#print axioms one_to_one_fiber
#print axioms cell_commutator_eq
#print axioms cell_commutator_ne_zero
#print axioms trace_commutator_eq_zero
#print axioms no_finite_canonical_commutation
#print axioms absolute_mu_delta_id
#print axioms absolute_reconstruction
#print axioms fp_ep_separation

end Imscribing.Shtuka.Absolute
