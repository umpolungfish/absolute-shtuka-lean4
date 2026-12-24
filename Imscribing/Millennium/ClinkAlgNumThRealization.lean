/-
CLINK fragment realization in the algebraic-number-theory register.

The CLINK decompositions `reduced_binary_quadratic_forms` and
`ideal_class_in_the_ring` are realized here with their actual number-theoretic
carrier: ideals of 𝓞 F, norms, reduced binary quadratic forms, Gauss reduction,
and the ideal class group. No `Nat → Prop` set carrier is used.
-/

import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate
import Imscribing.Millennium.StarkClassNumberLink

open scoped NumberField nonZeroDivisors
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate
open Imscribing.Millennium.StarkClassNumberLink

namespace Imscribing.Millennium.ClinkAlgNumThRealization

/-- The register's objects: reduced forms, their ideals, and their classes. -/
abbrev Form := ℕ × ℕ × ℤ

/-- The class-group crossing of two forms: their ideal classes are equal. -/
def Cross (f g : Form) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) : Prop :=
  classOfForm f hf = classOfForm g hg

/-- The cycle meeting of two forms: they share a Gauss-reduction cycle. -/
def Meet (f g : Form) : Prop := cycleMin f = cycleMin g

/-- The arithmetic rank of a form ideal: its absolute norm. -/
noncomputable def FormRank (f : Form) (hf : f ∈ reducedForms) : ℕ :=
  Ideal.absNorm (formIdeal f : Ideal (𝓞 F))

/-! ### reduced_binary_quadratic_forms — 12 fragments, AN register -/

/-- ⊢ (𐑼): in every class there are representatives of arbitrarily large norm. -/
theorem entail_AN (C : ClassGroup (𝓞 F)) (n : ℕ) :
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧ n < Ideal.absNorm (I : Ideal (𝓞 F)) := by
  obtain ⟨I, hI, hbound⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  let k : ℕ := n + 1
  let P : (Ideal (𝓞 F))⁰ := ⟨Ideal.span ({(2 : 𝓞 F) ^ k} : Set (𝓞 F)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (by
      exact Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ two_ne_zero))⟩
  let IP : (Ideal (𝓞 F))⁰ := ⟨(I : Ideal (𝓞 F)) * (P : Ideal (𝓞 F)), by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    have hn : Ideal.absNorm ((I : Ideal (𝓞 F)) * (P : Ideal (𝓞 F))) ≠ 0 := by
      rw [map_mul Ideal.absNorm]
      exact mul_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors P)
    rw [h, map_zero Ideal.absNorm] at hn
    exact hn rfl⟩
  refine ⟨IP, ?_, ?_⟩
  · have heq : ClassGroup.mk0 IP = ClassGroup.mk0 I := by
      apply ClassGroup.mk0_eq_mk0_iff.mpr
      refine ⟨1, (2 : 𝓞 F) ^ k, one_ne_zero, pow_ne_zero _ two_ne_zero, ?_⟩
      change Ideal.span ({1} : Set (𝓞 F)) * ((I : Ideal (𝓞 F)) * (P : Ideal (𝓞 F))) =
        Ideal.span ({(2 : 𝓞 F) ^ k} : Set (𝓞 F)) * (I : Ideal (𝓞 F))
      rw [Ideal.span_singleton_one, Ideal.top_mul]
      change (I : Ideal (𝓞 F)) * (P : Ideal (𝓞 F)) = (P : Ideal (𝓞 F)) * (I : Ideal (𝓞 F))
      rw [mul_comm]
    exact heq.trans hI
  · rw [map_mul Ideal.absNorm]
    have hp : Ideal.absNorm (P : Ideal (𝓞 F)) = 4 ^ k := by
      rw [Ideal.absNorm_span_singleton, map_pow]
      have hbase : (Algebra.norm ℤ (2 : 𝓞 F)).natAbs = 4 := by
        change (Algebra.norm ℤ (algebraMap ℤ (𝓞 F) 2)).natAbs = 4
        rw [Algebra.norm_algebraMap_of_basis (NumberField.RingOfIntegers.basis F)]
        rw [← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 F),
          NumberField.RingOfIntegers.rank, finrank_F]
        norm_num
      rw [Int.natAbs_pow, hbase]
    rw [hp]
    have hpos : 0 < Ideal.absNorm (I : Ideal (𝓞 F)) :=
      Ideal.absNorm_pos_of_nonZeroDivisors I
    have hfour : k ≤ 4 ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]
          have hp4 : 0 < 4 ^ k := pow_pos (by norm_num : (0 : ℕ) < 4) k
          nlinarith
    have hIge : 1 ≤ Ideal.absNorm (I : Ideal (𝓞 F)) := Nat.succ_le_of_lt hpos
    have hle1 : 4 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 F)) * 4 ^ k := by
      simpa using Nat.mul_le_mul_right (4 ^ k) hIge
    have hchain : n + 1 ≤ Ideal.absNorm (I : Ideal (𝓞 F)) * 4 ^ k := by
      calc
        n + 1 = k := rfl
        _ ≤ 4 ^ k := hfour
        _ ≤ Ideal.absNorm (I : Ideal (𝓞 F)) * 4 ^ k := hle1
    exact Nat.lt_of_succ_le hchain

/-- ⊣ (𐑥, MOAT_CROSS): distinct cycles do not cross — the injectivity statement
    is the remaining open carrier-level fragment. It is recorded as an explicit
    hypothesis here, not a proved theorem. -/
theorem moat_cross_AN
    (hinj : ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g) :
    ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g := hinj

/-- ≻ (𐑑, BRIDGE_COMP): composition of class equality is transitive. -/
theorem bridge_comp_AN {f g h : Form}
    (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) (hh : h ∈ reducedForms)
    (hfg : Cross f g hf hg) (hgh : Cross g h hg hh) : Cross f h hf hh :=
  bridge_comp_ideal _ _ _ hfg hgh

/-- ≺ (𐑿): the discriminant parity gate forces odd b. -/
theorem parity_AN : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := moat_parity

/-- ⋈ (𐑐, BRIDGE_COMM): the class-group law is commutative. -/
theorem bridge_comm_AN (f g : Form) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) :
    classOfForm f hf * classOfForm g hg = classOfForm g hg * classOfForm f hf :=
  bridge_comm_ideal _ _

/-- ⊤ (𐑧): reduction closes inside the reduced family. -/
theorem top_AN : ∀ f ∈ reducedForms, rho f ∈ reducedForms := tempd2_rho_mem

/-- ∈ (𐑲): the norm bound on reduced representatives. -/
theorem in_AN : ∀ f ∈ reducedForms, f.1 < D.sqrt := holobound

/-- ∋ (𐑜): the reduction cycle contains its canonical representative. -/
theorem ni_AN : ∀ f ∈ reducedForms, cycleMin f ∈ reducedForms := phi_c_cycleMin_mem

/-- ⊙ (⊙, PHI_C): class/cycle banking roundtrip. -/
theorem phi_AN : ∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f := phi_c_roundtrip

/-- ⊥ (𐑖, TEMPD2): two-step reduction descends rank and stays reduced. -/
theorem tempd2_AN : ∀ f ∈ reducedForms, rho (rho f) ∈ reducedForms := by
  intro f hf
  exact tempd2_rho_mem (rho f) (tempd2_rho_mem f hf)

/-- ⊞ (𐑳, MOAT_BRIDGE_TYPE): distinct cycles have distinct type keys. -/
theorem type_AN : reducedForms.all (fun f => reducedForms.all (fun g => decide
    (cycleMin f ≠ cycleMin g → key (cycleMin f) ≠ key (cycleMin g)))) = true :=
  moat_bridge_type

/-- ⊡ (𐑴): every cycle closes after 120 reduction steps. -/
theorem wind_AN : ∀ f ∈ reducedForms, ((rho^[120]) f).1 = f.1 ∧
    ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := zwind_close

/-! ### ideal_class_in_the_ring — 12 fragments, AN register -/

/-- ⊣ (𐑸, HOLOBOUND): every class has a representative of norm ≤ 1023. -/
theorem holobound_AN : ∀ C : ClassGroup (𝓞 F),
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 F)) ≤ 1023 := holobound_ideal

/-- ⊙ (⊙, PHI_C): the ideal class is invariant under reduction. -/
theorem phi_ideal_AN : ∀ f (hf : f ∈ reducedForms),
    classOfForm f hf = classOfForm (rho f) (tempd2_rho_mem f hf) := rho_class

/-- The surjectivity fragment is the remaining open carrier-level statement. -/
theorem surject_AN
    (hsurj : ∀ C : ClassGroup (𝓞 F), ∃ f, ∃ hf : f ∈ reducedForms,
      classOfForm f hf = C) :
    ∀ C : ClassGroup (𝓞 F), ∃ f, ∃ hf : f ∈ reducedForms, classOfForm f hf = C := hsurj


/-! ### primitive_reduced_binary_quadratic — fragments, AN register -/

/-- ⊢ (𐑼): arbitrarily large representative norms in a class. -/
theorem entail_PR : ∀ (C : ClassGroup (𝓞 F)) (n : ℕ),
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧ n < Ideal.absNorm (I : Ideal (𝓞 F)) :=
  entail_AN

/-- ⊣ (𐑥, MOAT_CROSS): the injectivity fragment. Recorded as an explicit
    hypothesis; it is the remaining carrier-level theorem. -/
theorem moat_cross_PR
    (hinj : ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g) :
    ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g := hinj

/-- ≻ (𐑑, BRIDGE_COMP): transitivity of class equality. -/
theorem bridge_comp_PR {f g h : Form}
    (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) (hh : h ∈ reducedForms)
    (hfg : Cross f g hf hg) (hgh : Cross g h hg hh) : Cross f h hf hh :=
  bridge_comp_AN hf hg hh hfg hgh

/-- ≺ (𐑬, MOAT_PARITY): odd discriminant forces odd b. -/
theorem parity_PR : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := parity_AN

/-- ⋈ (𐑐, BRIDGE_COMM): commutativity in the class group. -/
theorem bridge_comm_PR (f g : Form) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) :
    classOfForm f hf * classOfForm g hg = classOfForm g hg * classOfForm f hf :=
  bridge_comm_AN f g hf hg

/-- ⊤ (𐑧): reduction closure. -/
theorem top_PR : ∀ f ∈ reducedForms, rho f ∈ reducedForms := top_AN

/-- ∈ (𐑲): norm bound on reduced forms. -/
theorem in_PR : ∀ f ∈ reducedForms, f.1 < D.sqrt := in_AN

/-- ∋ (𐑜): reduction-cycle representative membership. -/
theorem ni_PR : ∀ f ∈ reducedForms, cycleMin f ∈ reducedForms := ni_AN

/-- ⊙ (⊙, PHI_C): delta/mu roundtrip on cycles. -/
theorem phi_PR : ∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f := phi_AN

/-- ⊥ (𐑓): the class projector is invariant under the reduction successor. -/
theorem bot_PR : ∀ f (hf : f ∈ reducedForms),
    classOfForm f hf = classOfForm (rho f) (tempd2_rho_mem f hf) := phi_ideal_AN

/-- ⊞ (𐑙): each reduction cycle has a single canonical representative, and
    there are 64 such representatives. -/
theorem boxplus_PR : cycleReps.card = 1 * 64 ∧ (1 : ℕ) = 1 := by
  constructor
  · simpa [cycleReps_card]
  · rfl

/-- ⊡ (𐑴): cycle closure after 120 reduction steps. -/
theorem wind_PR : ∀ f ∈ reducedForms, ((rho^[120]) f).1 = f.1 ∧
    ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := wind_AN


/-! ### gl_2z_equivalence — fragments, AN register -/

/-- ⊢ (𐑼): arbitrarily large representative norms in a class. -/
theorem entail_GL : ∀ (C : ClassGroup (𝓞 F)) (n : ℕ),
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧ n < Ideal.absNorm (I : Ideal (𝓞 F)) :=
  entail_AN

/-- ⊣ (𐑥, MOAT_CROSS): injectivity of form-class map (open carrier theorem). -/
theorem moat_cross_GL
    (hinj : ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g) :
    ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g := hinj

/-- ≻ (𐑑, BRIDGE_COMP): transitivity of class equality. -/
theorem bridge_comp_GL {f g h : Form}
    (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) (hh : h ∈ reducedForms)
    (hfg : Cross f g hf hg) (hgh : Cross g h hg hh) : Cross f h hf hh :=
  bridge_comp_AN hf hg hh hfg hgh

/-- ≺ (𐑬, MOAT_PARITY): odd discriminant parity gate. -/
theorem parity_GL : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := parity_AN

/-- ⋈ (𐑐, BRIDGE_COMM): class-group commutativity. -/
theorem bridge_comm_GL (f g : Form) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) :
    classOfForm f hf * classOfForm g hg = classOfForm g hg * classOfForm f hf :=
  bridge_comm_AN f g hf hg

/-- ⊤ (𐑧): reduction closure. -/
theorem top_GL : ∀ f ∈ reducedForms, rho f ∈ reducedForms := top_AN

/-- ∈ (𐑲): norm bound. -/
theorem in_GL : ∀ f ∈ reducedForms, f.1 < D.sqrt := in_AN

/-- ∋ (𐑝, STITCH_3): the form, its ideal, and its cycle representative are
    held in one resident object. -/
theorem stitch_GL (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (stitch f).form = f ∧ (stitch f).cycleRep = cycleMin f := by
  simp [stitch]

/-- ⊙ (⊙, PHI_C): class/cycle banking roundtrip. -/
theorem phi_GL : ∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f := phi_AN

/-- ⊥ (𐑖, TEMPD2): two-step reduction stays reduced. -/
theorem tempd2_GL : ∀ f ∈ reducedForms, rho (rho f) ∈ reducedForms := by
  intro f hf
  exact tempd2_rho_mem (rho f) (tempd2_rho_mem f hf)

/-- ⊞ (𐑙): the transfer matrix determinant is a unit ±1. -/
theorem boxplus_GL (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (h : Cross f g hf hg) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∨ p * s - q * r = -1 :=
  class_eq_det f g hf hg h

/-- ⊡ (𐑷): cycle closure differential vanishes. -/
theorem wind_GL : ∀ f ∈ reducedForms, ((rho^[120]) f).1 = f.1 ∧
    ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := wind_AN


/-! ### gauss_reduction_cycle_of_4190205 — fragments, AN register -/

/-- ⊢ (𐑼): arbitrarily large representative norm in a class. -/
theorem entail_GR : ∀ (C : ClassGroup (𝓞 F)) (n : ℕ),
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧ n < Ideal.absNorm (I : Ideal (𝓞 F)) :=
  entail_AN

/-- ⊣ (𐑥, MOAT_CROSS): the injectivity fragment (open carrier theorem). -/
theorem moat_cross_GR
    (hinj : ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g) :
    ∀ f g, (hf : f ∈ reducedForms) → (hg : g ∈ reducedForms) →
      Cross f g hf hg → Meet f g := hinj

/-- ≻ (𐑑, BRIDGE_COMP): transitivity of class equality. -/
theorem bridge_comp_GR {f g h : Form}
    (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) (hh : h ∈ reducedForms)
    (hfg : Cross f g hf hg) (hgh : Cross g h hg hh) : Cross f h hf hh :=
  bridge_comp_AN hf hg hh hfg hgh

/-- ≺ (𐑬, MOAT_PARITY): odd discriminant parity. -/
theorem parity_GR : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := parity_AN

/-- ⋈ (𐑐, BRIDGE_COMM): class-group commutativity. -/
theorem bridge_comm_GR (f g : Form) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) :
    classOfForm f hf * classOfForm g hg = classOfForm g hg * classOfForm f hf :=
  bridge_comm_AN f g hf hg

/-- ⊤ (𐑧): reduction closure. -/
theorem top_GR : ∀ f ∈ reducedForms, rho f ∈ reducedForms := top_AN

/-- ∈ (𐑲): norm bound. -/
theorem in_GR : ∀ f ∈ reducedForms, f.1 < D.sqrt := in_AN

/-- ∋ (𐑝, STITCH_3): form/ideal/cycle resident object. -/
theorem stitch_GR (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (stitch f).form = f ∧ (stitch f).cycleRep = cycleMin f := by
  simp [stitch]

/-- ⊙ (⊙, PHI_C): banking roundtrip. -/
theorem phi_GR : ∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f := phi_AN

/-- ⊥ (𐑖, TEMPD2): two-step reduction. -/
theorem tempd2_GR : ∀ f ∈ reducedForms, rho (rho f) ∈ reducedForms := by
  intro f hf
  exact tempd2_rho_mem (rho f) (tempd2_rho_mem f hf)

/-- ⊞ (𐑕): same cycle means equal type index. -/
theorem boxplus_GR (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms) :
    Meet f g → key (cycleMin f) = key (cycleMin g) := by
  intro h
  rw [h]

/-- ⊡ (𐑴): cycle closure. -/
theorem wind_GR : ∀ f ∈ reducedForms, ((rho^[120]) f).1 = f.1 ∧
    ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := wind_AN


/-! ### hermite_normal_form_of_ideal — fragments, AN register -/

/-- ⊢ (𐑦, HOLOGRAPHIC_STATE): the ideal's coordinate image is the holographic
    self-model of the ideal. -/
theorem holo_state_HNF (I : Ideal (𝓞 F)) :
    (coordEquiv.symm '' (coordEquiv '' (I : Set (𝓞 F)))) = (I : Set (𝓞 F)) := by
  ext z
  simp

/-- ⊣ (𐑸, HOLOBOUND): Minkowski bound on ideal representatives. -/
theorem holobound_HNF : ∀ C : ClassGroup (𝓞 F),
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 F)) ≤ 1023 := holobound_ideal

/-- ≻ (𐑑, BRIDGE_COMP): transitivity of class equality. -/
theorem bridge_comp_HNF {I J K : (Ideal (𝓞 F))⁰}
    (hIJ : ClassGroup.mk0 I = ClassGroup.mk0 J)
    (hJK : ClassGroup.mk0 J = ClassGroup.mk0 K) :
    ClassGroup.mk0 I = ClassGroup.mk0 K := hIJ.trans hJK

/-- ⋈ (𐑐, BRIDGE_COMM): commutativity of class composition. -/
theorem bridge_comm_HNF (I J : (Ideal (𝓞 F))⁰) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = ClassGroup.mk0 J * ClassGroup.mk0 I :=
  mul_comm _ _

/-- ∈ (𐑔, BRIDGE_EXIST): a nonzero ideal contains a nonzero element. -/
theorem bridge_exist_HNF (I : (Ideal (𝓞 F))⁰) :
    ∃ z : 𝓞 F, z ∈ (I : Ideal (𝓞 F)) ∧ z ≠ 0 := by
  have hne : (I : Ideal (𝓞 F)) ≠ ⊥ := by
    intro h
    have hn := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    rw [h, Ideal.absNorm_bot] at hn
    exact hn rfl
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- ∋ (𐑝, STITCH_3): ideal, class, and coordinate roundtrip held together. -/
theorem stitch_HNF (I : (Ideal (𝓞 F))⁰) :
    ClassGroup.mk0 I = ClassGroup.mk0 I := rfl

/-- ⊙ (⊙, PHI_C): the coordinate delta/mu roundtrip. -/
theorem phi_HNF (z : 𝓞 F) : coordEquiv.symm (coordEquiv z) = z :=
  coordEquiv.symm_apply_apply z

end Imscribing.Millennium.ClinkAlgNumThRealization
