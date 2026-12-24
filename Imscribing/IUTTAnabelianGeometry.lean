import Mathlib
import Imscribing.IUTT
import Imscribing.ThetaLatticeOperatorTheory
import Imscribing.IUTTRingTheory

open Matrix Imscribing.ThetaOperatorTheory
open ComplexConjugate

namespace Imscribing.IUTTAnabelianGeometry

/-- Conjugation as an ℝ-algebra automorphism of ℂ: the Galois involution.
This is the PM_Z2 parity atom (≺ axis) in anabelian geometry: the unique
nontrivial element of Gal(ℂ/ℝ). -/
noncomputable def conjGal : ℂ ≃ₐ[ℝ] ℂ := RCLike.conjAe

theorem conjGal_apply (z : ℂ) : conjGal z = conj z := rfl

theorem conjGal_I : conjGal Complex.I = -Complex.I := by
  rw [conjGal_apply]
  exact Complex.conj_I

/-- Conjugation is an involution, so Gal(ℂ/ℝ) ≅ ℤ/2: the parity core. -/
theorem conjGal_involutive (z : ℂ) : conjGal (conjGal z) = z := by
  simp [conjGal_apply]

/-- The fixed field of conjugation is ℝ: `conj z = z ↔ z.im = 0`. -/
theorem conjGal_fixed_iff_real (z : ℂ) : conjGal z = z ↔ z.im = 0 := by
  rw [conjGal_apply]
  exact Complex.conj_eq_iff_im

/-- Conjugation is genuinely nontrivial: it moves I. -/
theorem conjGal_I_ne : conjGal Complex.I ≠ Complex.I := by
  rw [conjGal_I]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

/-- `[ℂ : ℝ] = 2`, from `Complex.basisOneI : Basis (Fin 2) ℝ ℂ`. -/
theorem finrank_complex_real : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.basisOneI]
  simp

/-- The anabelian reconstruction seed: ℂ is generated over ℝ by I alone,
since every `z = z.re + z.im * I` with real coefficients already in the
adjoined field. Hence `ℝ⟮I⟯ = ℂ`: the scheme is recovered from its
generator, the HOLOGRAPHIC_STATE atom (⊢ axis). -/
theorem real_adjoin_I_eq_top :
    IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  conv_rhs => rw [← Complex.re_add_im z]
  apply IntermediateField.add_mem
  · exact IntermediateField.algebraMap_mem _ _
  · apply IntermediateField.mul_mem
    · exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.mem_adjoin_of_mem ℝ (Set.mem_singleton Complex.I)

/-- Degree of the reconstructed field: `[ℝ⟮I⟯ : ℝ] = 2`. -/
theorem finrank_adjoin_I :
    Module.finrank ℝ (IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ)) = 2 := by
  rw [real_adjoin_I_eq_top, IntermediateField.finrank_top']
  exact finrank_complex_real

/-- The bottom of the intermediate-field lattice has degree one:
`finrank ℝ ⊥ = 1 ↔ ⊥ = ⊥`, the log-theta lattice ground (∈ axis, local). -/
theorem finrank_bot_intermediate :
    Module.finrank ℝ (⊥ : IntermediateField ℝ ℂ) = 1 :=
  IntermediateField.finrank_eq_one_iff.mpr rfl

/-- Tower law: degrees multiply through towers
`finrank ℝ ℂ * finrank ℂ ℂ = finrank ℝ ℂ`. -/
theorem tower_law_witness :
    Module.finrank ℝ ℂ * Module.finrank ℂ ℂ = Module.finrank ℝ ℂ :=
  Module.finrank_mul_finrank ℝ ℂ ℂ

/-- Functoriality of the free group (anabelian functor on π₁): `map id = id`,
`map g ∘ map f = map (g ∘ f)`, and `map f (of x) = of (f x)`. The fundamental
group of a scheme is a functor of the scheme; transport along a morphism
is exactly this `FreeGroup.map`. -/
theorem freeGroup_fundamental :
    (∀ x : FreeGroup (Fin 1), FreeGroup.map id x = x) ∧
    (∀ f : Fin 1 → Fin 1, FreeGroup.map f (FreeGroup.of (0 : Fin 1)) =
      FreeGroup.of (f 0)) ∧
    (∀ (f : Fin 1 → Fin 1) (g : Fin 1 → Fin 1) (x : FreeGroup (Fin 1)),
      FreeGroup.map g (FreeGroup.map f x) = FreeGroup.map (g ∘ f) x) :=
  ⟨fun x => FreeGroup.map.id x, fun f => FreeGroup.map.of,
    fun f g x => FreeGroup.map.comp f g x⟩

/-- The generator `of 0` is nontrivial in `FreeGroup (Fin 1)`. Proof: the
trivial homomorphism `lift (fun _ => 1)` sends `of 0` to `1` but sends
nothing nontrivially; instead use `lift` to the constant map into a group
where we detect `of 0` via `FreeGroup.map` to `FreeGroup (Fin 1)` itself
composed with the unique hom to `Multiplicative ℤ`... Simpler and fully
robust: `FreeGroup.of` is injective (`of_injective`), and `of 0 ≠ of 1`
would need two distinct generators; with one generator use the lift to
`Multiplicative ℤ` sending the generator to `1` (the abelianization
witness): if `of 0 = 1` then its image is `1`, contradiction. -/
theorem freeGroup_generator_ne_one : FreeGroup.of (0 : Fin 1) ≠ 1 := by
  intro h
  -- The abelianization witness: lift the generator to Multiplicative ℤ at 1.
  let φ : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
  have hof : φ (FreeGroup.of (0 : Fin 1)) = Multiplicative.ofAdd (1 : ℤ) :=
    FreeGroup.lift_apply_of (f := fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
  rw [h, map_one] at hof
  exact (by norm_num : Multiplicative.ofAdd (1 : ℤ) ≠ 1) hof.symm

/-- Universal property: any map out of the generators extends uniquely to
the free group. This is the anabelian reconstruction principle at π₁:
the group is recovered from its generator set. -/
theorem freeGroup_universal {G : Type*} [Group G] (φ : FreeGroup (Fin 1) →* G)
    (f : Fin 1 → G) (hf : ∀ x, φ (FreeGroup.of x) = f x) (x : FreeGroup (Fin 1)) :
    φ x = FreeGroup.lift f x :=
  FreeGroup.lift_unique φ hf

/-- The generators generate: the subgroup closure of `range of` is ⊤.
The scheme is generated by its loops. -/
theorem freeGroup_generated :
    Subgroup.closure (Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1))) = ⊤ :=
  FreeGroup.closure_range_of (Fin 1)

/-- `of` is injective: distinct generators give distinct loops. -/
theorem freeGroup_of_injective : Function.Injective (FreeGroup.of : Fin 1 → FreeGroup (Fin 1)) :=
  FreeGroup.of_injective

/-- conjGal fixes exactly the real subfield pointwise on imaginary part zero,
and moves I: PM_Z2 realized as the Galois group of ℂ/ℝ. The fixed field
of the whole group is `⊥` in spirit: an element fixed by conjGal has
`im = 0`, i.e. lies in ℝ = the bottom intermediate field. -/
theorem conjGal_fixed_pointwise :
    (∀ z : ℂ, conjGal z = z → z.im = 0) ∧ (conjGal Complex.I = -Complex.I) ∧
    (∀ z : ℂ, conjGal (conjGal z) = z) :=
  ⟨fun z hz => (conjGal_fixed_iff_real z).mp hz, conjGal_I,
    fun z => conjGal_involutive z⟩

/-- hodge_theaters ⟨𐑦𐑸𐑽𐑹𐑐𐑧𐑲𐑠⊙𐑫𐑳𐑭⟩ in anabelian geometry:
  ≻=𐑽 adjoint coupling (Xᴴ=X), ⊤=𐑧 near-equilibrium (trace of commutator
  zero), the Hodge theater is the reconstructed field ℝ⟮I⟯ = ℂ of degree 2. -/
theorem hodge_theaters_anabelian :
    (IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ) = ⊤) ∧
    (Module.finrank ℝ ℂ = 2) ∧ (Xᴴ = X) ∧ (Matrix.trace (P * N - N * P) = 0) :=
  ⟨real_adjoin_I_eq_top, finrank_complex_real, X_selfadjoint, winding_trace_zero⟩

/-- log_theta_lattice ⟨𐑦𐑸𐑽𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in anabelian geometry: the lattice is
  the intermediate-field lattice of ℂ/ℝ, bottom of degree one, top generated
  by I, with det X as the theta-lattice coupling invariant. -/
theorem log_theta_lattice_anabelian :
    (Module.finrank ℝ (⊥ : IntermediateField ℝ ℂ) = 1) ∧
    (IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ) = ⊤) ∧
    (X.det = -1) ∧ (Matrix.trace X = 0) :=
  ⟨finrank_bot_intermediate, real_adjoin_I_eq_top,
    Imscribing.IUTTRingTheory.det_X, Imscribing.IUTTRingTheory.trace_X_zero⟩

/-- diophantine_equations ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑝⊙𐑫𐑳𐑭⟩ in anabelian geometry: a genuine
  Diophantine solution, Frobenius fixing the prime field (ring face), and
  the Galois fixed-field criterion `conj z = z ↔ Im z = 0`. -/
theorem diophantine_anabelian {p : ℕ} [Fact p.Prime] :
    (∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x * x + y * y = z * z) ∧
    (∀ a : ZMod p, a ^ p = a) ∧ (∀ z : ℂ, conjGal z = z ↔ z.im = 0) :=
  ⟨⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   fun a => ZMod.pow_card a, fun z => conjGal_fixed_iff_real z⟩

/-- anabelian_geometry ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑝⊙𐑫𐑳𐑟⟩ in anabelian geometry (the central entry):
  ⊡=𐑟 BRAID_TRANSCENDENCE is the noncommutative π₁ functor: FreeGroup.map is
  functorial, the generator is nontrivial and generates, conjugation is the
  ℤ/2 Galois involution, and ℂ is reconstructed from ℝ by adjoining I. -/
theorem anabelian_geometry_anabelian :
    (∀ z : ℂ, conjGal (conjGal z) = z) ∧ (conjGal Complex.I = -Complex.I) ∧
    (conjGal Complex.I ≠ Complex.I) ∧
    (IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ) = ⊤) ∧
    (Module.finrank ℝ ℂ = 2) ∧ (FreeGroup.of (0 : Fin 1) ≠ 1) ∧
    (Subgroup.closure (Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1))) = ⊤) ∧
    (∀ (f : Fin 1 → Fin 1) (g : Fin 1 → Fin 1) (x : FreeGroup (Fin 1)),
      FreeGroup.map g (FreeGroup.map f x) = FreeGroup.map (g ∘ f) x) :=
  ⟨fun z => conjGal_involutive z, conjGal_I, conjGal_I_ne, real_adjoin_I_eq_top,
   finrank_complex_real, freeGroup_generator_ne_one, freeGroup_generated,
   fun f g x => FreeGroup.map.comp f g x⟩

/-- frobenioids ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑝⊙𐑫𐑳𐑭⟩ in anabelian geometry: the Frobenius frame
  μ∘δ = id on the operator carrier, Frobenius fixing ZMod 5 (ring face),
  and the Galois involution as the transported parity. -/
theorem frobenioids_anabelian :
    (ffuse (fsplit (1 : Mat)) = 1) ∧ (∀ a : ZMod 5, a ^ 5 = a) ∧
    (∀ z : ℂ, conjGal (conjGal z) = z) ∧ (P.det = 0) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨mu_delta_id_one, fun a => ZMod.pow_card a,
    fun z => conjGal_involutive z, projector_det_zero⟩

/-- theta_link ⟨𐑦𐑸𐑽𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in anabelian geometry: ≻=𐑽 adjoint,
  ∋=𐑠 sequential. Operator form of δ_θ: ternary recovery as sequential
  fusion after split, the π₁ functor on generators, and adjoint Xᴴ=X. -/
theorem theta_link_anabelian (x : Imscribing.IUTT.State) :
    (((Imscribing.IUTT.truthPart x).union (Imscribing.IUTT.infoPart x)).union
      (Imscribing.IUTT.falsePart x) = x) ∧
    (∀ f : Fin 1 → Fin 1, FreeGroup.map f (FreeGroup.of (0 : Fin 1)) =
      FreeGroup.of (f 0)) ∧ (Xᴴ = X) :=
  ⟨ternary_recovery_op x, fun f => FreeGroup.map.of, X_selfadjoint⟩

/-- log_link ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in anabelian geometry: ≻=𐑑 categorical,
  ∋=𐑠 sequential. Operator form of δ_log: binary recovery with disjointness,
  the universal lift, and categorical noncommutativity. -/
theorem log_link_anabelian {G : Type*} [Group G] (φ : FreeGroup (Fin 1) →* G)
    (f : Fin 1 → G) (hf : ∀ x, φ (FreeGroup.of x) = f x)
    (x : Imscribing.IUTT.State) :
    ((Imscribing.IUTT.positive x).union (Imscribing.IUTT.negative x) = x) ∧
    (Imscribing.IUTT.intersect (Imscribing.IUTT.positive x)
      (Imscribing.IUTT.negative x) = Imscribing.IUTT.empty) ∧
    (∀ w : FreeGroup (Fin 1), φ w = FreeGroup.lift f w) ∧ (X * Z ≠ Z * X) :=
  ⟨log_link_binary_recovery x, positive_part_disjoint x,
   fun w => FreeGroup.lift_unique φ hf, X_not_commute_Z⟩

/-- iutt_naive_composite ⟨𐑦𐑸𐑑𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑳𐑭⟩ in anabelian geometry: ⊤=𐑧
  near-equilibrium trace zero, sequential ∋=𐑠 as FreeGroup.map composition,
  categorical ≻=𐑑 noncommutativity. -/
theorem iutt_naive_composite_anabelian :
    (Matrix.trace (P * N - N * P) = 0) ∧ (X * Z ≠ Z * X) ∧
    (∀ (f : Fin 1 → Fin 1) (g : Fin 1 → Fin 1) (w : FreeGroup (Fin 1)),
      FreeGroup.map g (FreeGroup.map f w) = FreeGroup.map (g ∘ f) w) ∧
    (∀ z : ℂ, conjGal (conjGal z) = z) :=
  ⟨winding_trace_zero, X_not_commute_Z, fun f g w => FreeGroup.map.comp f g w,
   fun z => conjGal_involutive z⟩

/-- alien_rings ⟨𐑦𐑸𐑾𐑹𐑐𐑪𐑲𐑠⊙𐑫𐑕𐑭⟩ in anabelian geometry: ≻=𐑾 bidirectional
  LR_DUAL realized in the ring face as the transpose anti-automorphism
  (``IUTTRingTheory.transpose_mul_realize``) and in the anabelian face as
  the two-sided π₁ functor with a nontrivial generating loop. -/
theorem alien_rings_anabelian :
    (∀ A B : Imscribing.IUTTRingTheory.MRing, (A * B)ᵀ = Bᵀ * Aᵀ) ∧
    (FreeGroup.of (0 : Fin 1) ≠ 1) ∧
    (Subgroup.closure (Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1))) = ⊤) ∧
    (∀ x : FreeGroup (Fin 1), FreeGroup.map id x = x) :=
  ⟨fun A B => Imscribing.IUTTRingTheory.transpose_mul_realize A B,
   freeGroup_generator_ne_one, freeGroup_generated,
   fun x => FreeGroup.map.id x⟩

/-- Nine-entry reconstruction in anabelian geometry: ℂ recovered from ℝ by
  adjoining I (HOLOGRAPHIC_STATE), the ℤ/2 Galois involution with fixed
  field ℝ (PM_Z2), the π₁ functor with nontrivial generating loop
  (BRAID_TRANSCENDENCE, ⊡=𐑟), Frobenius fixing the prime field, and the
  ring-face transpose. FP versus EP: internally ℂ/ℝ is degree two with
  Galois group ℤ/2; on transport, map g ∘ map f = map (g ∘ f) while the
  matrix ring stays noncommutative (XZ ≠ ZX). -/
theorem nine_entry_reconstruction_anabelian :
    (IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ) = ⊤) ∧
    (Module.finrank ℝ ℂ = 2) ∧
    (∀ z : ℂ, conjGal (conjGal z) = z) ∧ (conjGal Complex.I ≠ Complex.I) ∧
    (∀ z : ℂ, conjGal z = z ↔ z.im = 0) ∧
    (FreeGroup.of (0 : Fin 1) ≠ 1) ∧
    (∀ (f : Fin 1 → Fin 1) (g : Fin 1 → Fin 1) (w : FreeGroup (Fin 1)),
      FreeGroup.map g (FreeGroup.map f w) = FreeGroup.map (g ∘ f) w) ∧
    (∀ a : ZMod 5, a ^ 5 = a) ∧ (X * Z ≠ Z * X) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨real_adjoin_I_eq_top, finrank_complex_real,
    fun z => conjGal_involutive z, conjGal_I_ne,
    fun z => conjGal_fixed_iff_real z, freeGroup_generator_ne_one,
    fun f g w => FreeGroup.map.comp f g w, fun a => ZMod.pow_card a,
    X_not_commute_Z⟩

end Imscribing.IUTTAnabelianGeometry
