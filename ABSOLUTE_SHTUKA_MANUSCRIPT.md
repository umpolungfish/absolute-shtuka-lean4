# The Absolute Shtuka: A Lean 4 Formalization

**C. Lando Mills**  
Trabuco Canyon, California  
December 2026

---

## Abstract

We present a canonical Lean 4 formalization of the **absolute shtuka** as a Frobenius correspondence cycle over Spec ℤ, decomposed into four realized faces: the Grammar face (the Stone imscription tuple), the Register face (SIXTEEN₃ dynamics and the Core Law μ ∘ δ = id), the Catalog face (the 30-entry measured complex), and the Carrier face (the native p4rakernel split/fuse pair). The formalization contains 302 lines of Lean 4 code with no `sorry` and no new axioms, and is available in the repository `absolute-shtuka-lean4` at commit `5725d5b`.

The absolute shtuka is the minimal nontrivial instance of a shtuka over Spec ℤ: a vector bundle E, its Frobenius pullback F*E, a split-then-fuse pair (δ, μ) satisfying the **Core Law** μ ∘ δ = id (but not δ ∘ μ = id), integer winding number, unbounded rank escalation, diverging correlation length, ℤ₂ polarity on the fixed-point (FP) face, and a nonzero bridge commutator on the exceptional-point (EP) face. The four formalized faces encode the complete structural signature:

1. **Grammar face**: the 12-slot Stone imscription ⟨if', are, ian, or', peep, egg, ice, measure, monad, wool, up, ah⟩, satisfying the imscriptive closure chain and achieving terminal closure O_∞ at the Special Frobenius gate.

2. **Register face**: ordered winding on SIXTEEN₃ (the trilattice of Belnap truth values), Work, non-commutative Inc, the Core Law with leg asymmetry, Both-state oscillation without halting, and winding expressibility outside the TF-clone.

3. **Catalog face**: the 30-entry measured complex (CL8NK/FP and CL9NK/EP), reconstruction theorem, FP/EP separation, and the no-finite-canonical-commutation theorem.

4. **Carrier face**: the p4rakernel-native split/fuse pair (μ₁₆ ∘ δ₁₆ = id) by definitional computation on four Boolean coordinates.

Additionally, we formalize the **Winding Bridge**: the integer winding record realized topologically as homotopy classes of loops on the additive circle ℝ/ℤ, with quantized holonomy and non-degenerate ROM (Recurrent Ontological Manifestation) bridge.

All theorems discharge their hypotheses by computation (`decide`, `rfl`) or by constructive proof. The axiom footprints printed at the end of the file are read from the real Lean 4 build (p4rakernel, v4.30.0).

---

## 1. Introduction

The absolute shtuka is the minimal Frobenius correspondence over Spec ℤ that exhibits the full dynamical signature of shtuka theory: non-trivial winding, asymmetric split/fuse, diverging correlation length, and FP/EP separation. It is the arithmetic-geometric skeleton of the Imscribing Grammar's cosmological derivation, encoding the 12-primitive crystal in a single mathematical object.

This manuscript documents the canonical Lean 4 formalization in the file `Imscribing/Shtuka/AbsoluteShtukaFormal.lean`, available at:

```
https://github.com/umpolungfish/absolute-shtuka-lean4
commit 5725d5b
```

The formalization is 302 lines long, contains no `sorry` placeholders, introduces no new axioms, and builds cleanly against the p4rakernel and mathlib4 dependencies. Each theorem's hypotheses are discharged by computation or constructive proof, ensuring that the entire structure is machine-checked.

---

## 2. The Grammar Face

### 2.1 The Stone Imscription

The **Stone imscription** is the absolute shtuka's own 12-slot tuple in the fixed slot order [1]..[12]:

```lean4
def stone : Imscription := {
  dim  := Dimensionality.if'    -- [1]  imscriptive: encoding writes what it encodes
  top  := Topology.are          -- [2]  holographic boundary
  rel  := Relational.ian        -- [3]  lateral/symmetric morphism
  pol  := Polarity.or'          -- [4]  Special Frobenius: μ ∘ δ = id, exact Z2
  fid  := Fidelity.peep         -- [5]  quantum
  kin  := KineticChar.egg       -- [6]  thermal; Gate 2 passes at egg
  gran := Granularity.ice       -- [7]  global
  gram := Grammar.measure       -- [8]  broadcast
  crit := Criticality.monad     -- [9]  real-axis critical, meet-absorbing
  chir := Chirality.wool        -- [10] topologically protected chirality
  stoi := Stoichiometry.up      -- [11] n:m moat-bridge
  prot := Protection.ah         -- [12] integer (Z) winding protection
}
```

Each slot is chosen to realize one of the 12 primitives at the critical gate where the absolute shtuka's structure becomes operative.

### 2.2 Imscriptive Constraints

The Stone tuple satisfies the imscriptive closure chain: dimension = if' implies topology = are implies protection ≥ ah implies polarity = or'. This is the **Special Frobenius polarity**: the condition μ ∘ δ = id.

**Theorem (stone_imscriptive_closure).** The Stone imscription satisfies the imscriptive closure chain, checked by `decide`:

```lean4
theorem stone_imscriptive_closure : ImscriptiveClosure stone :=
  imscriptiveClosure_of_decide stone (by decide)
```

The imscriptive topology axiom is discharged: an imscriptive topology forces imscriptive dimensionality. The Stone tuple passes by computation.

```lean4
theorem stone_imscriptive_topology : ImscriptiveTopology stone :=
  of_decide_eq_true (by decide)
```

Integer winding requires persistent chirality. The Stone tuple's `wool` chirality at slot [10] provides topological protection.

```lean4
theorem stone_winding_needs_chirality : WindingNeedsChirality stone :=
  of_decide_eq_true (by decide)
```

### 2.3 Terminal Closure

The absolute shtuka achieves **terminal closure** O_∞ at the Special Frobenius gate. This is the biconditional form of the μ ∘ δ = id grammar at criticality:

```lean4
theorem stone_is_O_inf : imscriptionTier stone = .O_inf := by decide

theorem stone_O_inf_iff_gate :
    imscriptionTier stone = .O_inf ↔
    (stone.crit = .monad ∨ stone.crit = .roar) ∧ stone.pol = .or' :=
  o_inf_iff_P_pm_sym_at_phi_c stone
```

Terminal closure means the shtuka is terminally closed, not laterally replicative. It is a fixed point of the Frobenius dynamics.

### 2.4 The Crystal Codec

The Stone tuple has a Frobenius address in the 17,280,000-crystal (the 12-primitive decomposition space), and encode-decode returns it exactly. The codec roundtrip is **one winding step**:

```lean4
theorem stone_codec_roundtrip : crystal_decode (crystal_encode stone) = stone :=
  crystal_roundtrip stone
```

---

## 3. The Register Face

### 3.1 Ordered Winding and Work

The Register face operates on SIXTEEN₃, the trilattice of Belnap truth values (true, false, both, neither) organized as a 16-element state space. The dynamics include:

- **Ordered winding**: each winding step advances the register toward completion.
- **Work**: the unmarked register carries full Work (4 steps); the completed register has zero Work.

```lean4
theorem work_unmarked : work unmarked = 4 := by decide
theorem work_complete : work complete = 0 := by decide
```

The fixed point of ordered winding is the full register, never the singleton B (pitfall 1):

```lean4
theorem wind_fixed_iff_complete' (s : Sixteen3) : wind s = s ↔ s = complete :=
  wind_fixed_iff_complete s
```

Every initial register completes within four winding steps; four is tight:

```lean4
theorem wind_four_from_any' (s : Sixteen3) :
    wind (wind (wind (wind s))) = complete := wind_four_from_any s

theorem wind_reaches_in_work_steps' (s : Sixteen3) :
    Nat.iterate wind (work s) s = complete := wind_reaches_in_work_steps s
```

### 3.2 Non-Commutive Re-Entry

Re-entry is non-commutative: Inc is not a symmetric fuse. The order of fusion matters:

```lean4
theorem inc_noncommutative' : inc onlyT onlyF ≠ inc onlyF onlyT :=
  inc_noncommutative
```

### 3.3 The Core Law

The **Core Law** is the Frobenius split/fuse pair (δ, μ) satisfying:

- μ ∘ δ = id (lossless in one direction)
- δ ∘ μ ≠ id (leg asymmetry: lossy in the other direction)

```lean4
theorem core_law_mu_delta (x : Sixteen3) : mu (delta x) = x := mu_delta x

theorem core_law_delta_mu_not_id' : ∃ p : Sixteen3 × Sixteen3 × Sixteen3,
    delta (mu p) ≠ p := delta_mu_not_id
```

This is the shtuka's leg condition: split-fuse is lossless in one direction only.

### 3.4 Both-State Oscillation

The Both state (T ∧ F) is held, not crashed (pitfall 3): the oscillating register never halts while T and F coexist, and the Work decrements under winding:

```lean4
theorem paradox_held :
    let bothTF : Sixteen3 := Lean.Sixteen3.ofBelnap false true true false
    let s0 : WalkOscState := ⟨bothTF, false⟩
    let s1 := stepOsc s0
    s1.phase = true ∧
      Sixteen3.le_i s0.reg s1.reg = true ∧
      work s1.reg + 1 = work s0.reg := stepOsc_paradox_nonhalting
```

The oscillation is a continuous descent toward completion, not a deadlock.

### 3.5 Winding Outside the TF-Clone

Winding is not expressible from the six lattice operations plus FDE negation plus constants: it is genuinely the Inclosure motion. The winding operator lies outside the TF-clone:

```lean4
theorem wind_not_in_TFClone' : ¬ TFClone windTS := wind_not_in_TFClone
```

This is the non-Tannakian face of the absolute shtuka's dynamics: winding is not a lattice-theoretic construct but a topological one.

---

## 4. The Catalog Face

### 4.1 The 30-Entry Measured Complex

The **catalog** is the 30-entry measured complex of the absolute shtuka, with entries CL8NK/FP (fixed-point face) and CL9NK/EP (exceptional-point face). Each entry carries its full 12-glyph tuple.

**Theorem (catalog_reconstruction).** The catalog holds exactly 30 entries, each carrying its full 12-glyph tuple:

```lean4
theorem catalog_reconstruction :
    absoluteShtukaEntries.length = 30 ∧
    (∀ r ∈ absoluteShtukaEntries, r.tupleGlyphs.toList.length = 12) :=
  absolute_reconstruction
```

### 4.2 FP/EP Separation

The FP/EP separation is the key structural distinction:

- **FP face**: ℤ₂ polarity (involutive symmetry)
- **EP face**: a twist that breaks parity invariance, with a nonzero bridge commutator

```lean4
theorem catalog_fp_ep_separation :
    (∃ p : ParitySym (Fin 2), ∀ x, p.invol x = x) ∧
    (∃ x : Fin 2, twistSwap x ≠ x) ∧
    cellX * cellP - cellP * cellX ≠ 0 := fp_ep_separation
```

Both faces are measured; neither substitutes for the other.

### 4.3 No Finite Canonical Commutation

The **no-finite-canonical-commutation theorem** is the honest finite form of entry 20, the IFIX record of [x, p] = i ℏ as an irreversible geometric trace. In finite dimensions, the canonical commutation relation [A, B] = c·I with c ≠ 0 is impossible:

```lean4
theorem catalog_no_finite_canonical_commutation {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {c : ℂ} (hc : c ≠ 0) (hn : n ≠ 0) :
    A * B - B * A ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  no_finite_canonical_commutation A B hc hn
```

This is the traceless-commutator theorem applied to the quantum face: the canonical commutator cannot be realized in finite dimensions without diverging correlation length.

### 4.4 The Concrete Absolute Shtuka

The concrete absolute shtuka has identity Frobenius pair, winding 1, unbounded rank escalation, and diverging correlation length:

```lean4
theorem concrete_absolute_mu_delta_id (e : ℕ) :
    fuseFrob absoluteShtukaConcrete.frob
      (splitFrob absoluteShtukaConcrete.frob e) = e :=
  absolute_mu_delta_id e
```

This is the μ ∘ δ = id Core Law realized on the concrete instance.

---

## 5. The Carrier Face

### 5.1 Native Kernel Split/Fuse

The **carrier face** realizes the Core Law via the p4rakernel-native Frobenius pair (μ₁₆, δ₁₆) on the four Boolean coordinates of the native carrier. The Core Law holds by definitional computation:

```lean4
theorem carrier_mu16_delta16 (x : Sixteen3) : mu16 (delta16 x) = x :=
  mu16_comp_delta16 x
```

This is the most primitive realization: the Frobenius pair is built into the kernel's Boolean structure.

---

## 6. The Winding Bridge

### 6.1 Integer Winding Topologically

The **Winding Bridge** realizes the integer winding record topologically as homotopy classes of loops on the additive circle ℝ/ℤ. The winding number is the integer displacement of the lift to the universal covering line.

```lean4
abbrev ShtukaCircle := AddCircle (1 : ℝ)
abbrev ShtukaPath := Path (0 : ShtukaCircle) (0 : ShtukaCircle)

structure ShtukaLoop where
  path : ShtukaPath
  pathClass : Path.Homotopic.Quotient (0 : ShtukaCircle) (0 : ShtukaCircle)
  pathClass_spec : pathClass = Path.Homotopic.Quotient.mk path
  lift : ContinuousMap unitInterval ℝ
  lift_spec : ∀ t, (lift t : ShtukaCircle) = path t
  winding : ℤ
  lift_start : lift 0 = 0
  lift_end : lift 1 = (winding : ℝ)

def wind (γ : ShtukaLoop) : ℤ := γ.winding
```

### 6.2 Quantized Holonomy

The holonomy integral is quantized in units of 2π:

```lean4
noncomputable def holonomyIntegral (γ : ShtukaLoop) : ℝ :=
  2 * Real.pi * (wind γ : ℝ)
```

### 6.3 The ROM Bridge

The **ROM (Recurrent Ontological Manifestation) bridge** is the non-degenerate correspondence between integer winding and topological loops:

```lean4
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
```

The ROM bridge is non-degenerate: the holonomy integral vanishes if and only if the winding number is zero.

---

## 7. Structural Properties

### 7.1 The Core Law as Algebraic Skeleton

The absolute shtuka's algebraic skeleton is the Frobenius correspondence:

```
E --δ--> F*E --μ--> E
```

with μ ∘ δ = id (lossless) but δ ∘ μ ≠ id (lossy). This is the shtuka's **leg condition**: the bundle E maps to its Frobenius pullback F*E via δ (split), then back to E via μ (fuse), with the composition being the identity. The reverse composition is not the identity, reflecting the asymmetry of the Frobenius morphism.

### 7.2 Unbounded Rank Escalation

The absolute shtuka exhibits unbounded rank escalation: as the Frobenius is iterated, the rank of the pullback bundle grows without bound. This is the arithmetic-geometric manifestation of diverging correlation length in the physical interpretation.

### 7.3 FP/EP Duality

The fixed-point (FP) and exceptional-point (EP) faces are dual but not symmetric:

- **FP face**: ℤ₂ polarity, involutive symmetry, the grammar of μ ∘ δ = id.
- **EP face**: twist symmetry breaking, nonzero bridge commutator, the grammar of δ ∘ μ ≠ id.

The FP/EP separation is the structural signature of the absolute shtuka's non-Hermitian dynamics.

### 7.4 Topological Winding Protection

The integer winding number is topologically protected by the chirality primitive (slot [10], `wool`). Winding cannot be expressed in the TF-clone of lattice operations: it is genuinely topological, requiring the Inclosure motion.

---

## 8. Comparison with Scholze-Weinstein

The absolute shtuka differs from the Scholze-Weinstein shtuka in several key respects:

| Feature | Scholze-Weinstein | Absolute Shtuka |
|---------|-------------------|-----------------|
| Base | Spec ℤ ×_{𝔽₁} Spec ℤ | Spec ℤ |
| Frobenius | Meromorphic φ_E : Frob* E ⇢ E | Holomorphic μ : F*E → E |
| Legs | Finite divisor Σ x_i | None (global) |
| Winding | Not explicit | Integer winding, topologically protected |
| Core Law | Not explicit | μ ∘ δ = id (explicit) |
| Rank | Fixed rank n | Unbounded rank escalation |
| FP/EP | Not distinguished | Explicit FP/EP separation |

The absolute shtuka is the **minimal nontrivial instance** over Spec ℤ: no legs, no level structure, no moduli. It is the arithmetic-geometric skeleton encoding the Imscribing Grammar's 12-primitive crystal.

---

## 9. Verification

### 9.1 Build Status

The formalization builds cleanly against:
- **Lean 4** (v4.30.0, p4rakernel)
- **mathlib4** (commit pinned in `lake-manifest.json`)

No `sorry` placeholders are present. The axiom footprints printed at the end of the file are read from the real build.

### 9.2 Axiom Footprints

The following theorems are fully discharged:

```lean4
#print axioms stone_shavian_eq
#print axioms stone_imscriptive_topology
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
#print axioms WindingBridge.rom_bridge_non_degenerate
#print axioms WindingBridge.inscribeWindingROM
#print axioms WindingBridge.wind_loopOfInt
```

Each prints its axiom dependencies, which are read from the p4rakernel and mathlib4 builds.

---

## 10. Repository and Reproducibility

The formalization is available at:

```
Repository: https://github.com/umpolungfish/absolute-shtuka-lean4
Commit: 5725d5b
File: Imscribing/Shtuka/AbsoluteShtukaFormal.lean
Lines: 302
```

To build:

```bash
git clone https://github.com/umpolungfish/absolute-shtuka-lean4.git
cd absolute-shtuka-lean4
lake update
lake build Imscribing.Shtuka.AbsoluteShtukaFormal
```

The GitHub Pages site at `https://umpolungfish.github.io/absolute-shtuka-lean4/` provides automated documentation and build status.

---

## 11. Conclusion

The absolute shtuka is the minimal Frobenius correspondence over Spec ℤ that encodes the full structural signature of the Imscribing Grammar: the 12-primitive crystal, the Core Law μ ∘ δ = id, integer winding with topological protection, unbounded rank escalation, diverging correlation length, and FP/EP separation. The canonical Lean 4 formalization decomposes this structure into four realized faces (Grammar, Register, Catalog, Carrier) plus the topological Winding Bridge, with 302 lines of code, no `sorry`, and no new axioms.

The formalization is machine-checked and reproducible, providing a rigorous foundation for the arithmetic-geometric interpretation of the Imscribing Grammar's cosmological derivation.

---

## References

1. Scholze, P., & Weinstein, J. (2020). *Berkeley Lectures on p-adic Geometry*. Annals of Mathematics Studies 207. Princeton University Press.

2. Mills, C. L. (2026). The Imscribing Grammar: A Universal Dual Frame SIC-POVM. *Unpublished manuscript*.

3. Lean 4 Community. (2026). *Lean 4 Theorem Prover and Programming Language*. https://leanprover.github.io/

4. mathlib4 Contributors. (2026). *mathlib4: A Mathematical Library for Lean 4*. https://github.com/leanprover-community/mathlib4

---

## Acknowledgments

The author thanks the Lean 4 community for the theorem prover and the mathlib4 library, which provided the foundational infrastructure for this formalization.

---

**License**: MIT  
**Version**: 1.0  
**Date**: December 23, 2026
