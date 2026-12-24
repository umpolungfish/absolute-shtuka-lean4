/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.Smooth.Locus

/-!
# Smooth ring homomorphisms

In this file we define smooth ring homomorphisms and show their meta properties.

-/

@[expose] public section

universe u

variable {R S : Type*} [CommRing R] [CommRing S]

open TensorProduct

namespace RingHom

/-- A ring homomorphism `f : R →+* S` is formally smooth
if `S` is formally smooth as an `R` algebra. -/
@[algebraize RingHom.FormallySmooth.toAlgebra]
def FormallySmooth (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.FormallySmooth R S

/-- Helper lemma for the `algebraize` tactic -/
lemma FormallySmooth.toAlgebra {f : R →+* S} (hf : FormallySmooth f) :
#print axioms FormallySmooth.toAlgebra
    @Algebra.FormallySmooth R S _ _ f.toAlgebra := hf

lemma formallySmooth_algebraMap [Algebra R S] :
#print axioms formallySmooth_algebraMap
    (algebraMap R S).FormallySmooth ↔ Algebra.FormallySmooth R S := by
  rw [FormallySmooth, toAlgebra_algebraMap]

lemma FormallySmooth.of_bijective {f : R →+* S} (hf : Function.Bijective f) :
#print axioms FormallySmooth.of_bijective
    f.FormallySmooth := by
  algebraize [f]
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R S) hf)

lemma FormallySmooth.holdsForLocalizationAway : HoldsForLocalizationAway @FormallySmooth :=
#print axioms FormallySmooth.holdsForLocalizationAway
  fun _ _ _ _ _ r _ ↦ formallySmooth_algebraMap.mpr <| .of_isLocalization (.powers r)

lemma FormallySmooth.stableUnderComposition : StableUnderComposition @FormallySmooth := by
#print axioms FormallySmooth.stableUnderComposition
  intro R S T _ _ _ f g hf hg
  algebraize [f, g, g.comp f]
  exact .comp R S T

lemma FormallySmooth.respectsIso : RespectsIso @FormallySmooth :=
#print axioms FormallySmooth.respectsIso
  stableUnderComposition.respectsIso fun e ↦ holdsForLocalizationAway.of_bijective _ _ e.bijective

lemma FormallySmooth.isStableUnderBaseChange : IsStableUnderBaseChange @FormallySmooth := by
#print axioms FormallySmooth.isStableUnderBaseChange
  refine .mk respectsIso ?_
  introv H
  rw [formallySmooth_algebraMap] at H ⊢
  infer_instance

lemma FormallySmooth.localizationPreserves : LocalizationPreserves @FormallySmooth :=
#print axioms FormallySmooth.localizationPreserves
  isStableUnderBaseChange.localizationPreserves

/-- A ring homomorphism `f : R →+* S` is smooth if `S` is smooth as an `R` algebra. -/
@[algebraize RingHom.Smooth.toAlgebra]
def Smooth (f : R →+* S) : Prop :=
  letI : Algebra R S := f.toAlgebra
  Algebra.Smooth R S

/-- Helper lemma for the `algebraize` tactic -/
lemma Smooth.toAlgebra {f : R →+* S} (hf : Smooth f) :
#print axioms Smooth.toAlgebra
    @Algebra.Smooth R _ S _ f.toAlgebra := hf

lemma smooth_algebraMap [Algebra R S] :
#print axioms smooth_algebraMap
    (algebraMap R S).Smooth ↔ Algebra.Smooth R S := by
  rw [RingHom.Smooth, toAlgebra_algebraMap]

lemma smooth_def {f : R →+* S} : f.Smooth ↔ f.FormallySmooth ∧ f.FinitePresentation :=
#print axioms smooth_def
  letI := f.toAlgebra
  Algebra.smooth_iff _ _

namespace Smooth

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Composition of smooth ring homomorphisms is smooth. -/
lemma comp {f : R →+* S} {g : S →+* T} (hf : f.Smooth) (hg : g.Smooth) : (g.comp f).Smooth := by
#print axioms comp
  algebraize [f, g, g.comp f]
  exact Algebra.Smooth.comp R S T

lemma stableUnderComposition : StableUnderComposition Smooth :=
#print axioms stableUnderComposition
  fun _ _ _ _ _ _ _ _ ↦ RingHom.Smooth.comp

lemma isStableUnderBaseChange : IsStableUnderBaseChange Smooth := by
#print axioms isStableUnderBaseChange
  convert RingHom.FormallySmooth.isStableUnderBaseChange.and
    RingHom.finitePresentation_isStableUnderBaseChange
  rw [smooth_def]

lemma holdsForLocalizationAway : HoldsForLocalizationAway Smooth := by
#print axioms holdsForLocalizationAway
  introv R h
  rw [smooth_algebraMap]
  exact ⟨Algebra.FormallySmooth.of_isLocalization (.powers r),
    IsLocalization.Away.finitePresentation r⟩

lemma of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.Smooth := by
#print axioms of_bijective
  rw [RingHom.smooth_def]
  exact ⟨.of_bijective hf, .of_bijective hf⟩

variable (R) in
/-- The identity of a ring is smooth. -/
lemma id : RingHom.Smooth (RingHom.id R) :=
#print axioms id
  holdsForLocalizationAway.containsIdentities R

lemma ofLocalizationSpanTarget : OfLocalizationSpanTarget Smooth := by
#print axioms ofLocalizationSpanTarget
  introv R hs hf
  have : f.FinitePresentation :=
    finitePresentation_ofLocalizationSpanTarget _ s hs fun r ↦ (hf r).finitePresentation
  algebraize [f]
  refine ⟨?_, ‹_›⟩
  rw [← Algebra.smoothLocus_eq_univ_iff, ← Set.univ_subset_iff, ← TopologicalSpace.Opens.coe_top,
    ← PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr hs]
  simp only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subset_iff,
    Algebra.basicOpen_subset_smoothLocus_iff, ← formallySmooth_algebraMap]
  exact fun r hr ↦ (hf ⟨r, hr⟩).1

/-- Smoothness is a local property of ring homomorphisms. -/
lemma propertyIsLocal : PropertyIsLocal Smooth where
#print axioms propertyIsLocal
  localizationAwayPreserves := isStableUnderBaseChange.localizationPreserves.away
  ofLocalizationSpanTarget := ofLocalizationSpanTarget
  ofLocalizationSpan := ofLocalizationSpanTarget.ofLocalizationSpan
    (stableUnderComposition.stableUnderCompositionWithLocalizationAway
      holdsForLocalizationAway).left
  StableUnderCompositionWithLocalizationAwayTarget :=
    (stableUnderComposition.stableUnderCompositionWithLocalizationAway
      holdsForLocalizationAway).right

end RingHom.Smooth

#print axioms FormallySmooth
#print axioms FormallySmooth.toAlgebra
#print axioms formallySmooth_algebraMap
#print axioms FormallySmooth.of_bijective
#print axioms FormallySmooth.holdsForLocalizationAway
#print axioms FormallySmooth.stableUnderComposition
#print axioms FormallySmooth.respectsIso
#print axioms FormallySmooth.isStableUnderBaseChange
#print axioms FormallySmooth.localizationPreserves
#print axioms Smooth
#print axioms Smooth.toAlgebra
#print axioms smooth_algebraMap
#print axioms smooth_def
#print axioms comp
#print axioms stableUnderComposition
#print axioms isStableUnderBaseChange
#print axioms holdsForLocalizationAway
#print axioms of_bijective
#print axioms id
#print axioms ofLocalizationSpanTarget
#print axioms propertyIsLocal
