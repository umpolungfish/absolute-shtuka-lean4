/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.Unramified

/-!
# Étale ring homomorphisms

We show the meta properties of étale morphisms.
-/

@[expose] public section

universe u

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring hom `R →+* S` is étale, if `S` is an étale `R`-algebra. -/
@[algebraize RingHom.Etale.toAlgebra]
def Etale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.Etale R S _ _ f.toAlgebra

/-- Helper lemma for the `algebraize` tactic -/
lemma Etale.toAlgebra {f : R →+* S} (hf : Etale f) :
#print axioms Etale.toAlgebra
    @Algebra.Etale R S _ _ f.toAlgebra := hf

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

lemma etale_algebraMap [Algebra R S] : (algebraMap R S).Etale ↔ Algebra.Etale R S := by
#print axioms etale_algebraMap
  rw [RingHom.Etale, toAlgebra_algebraMap]

lemma etale_iff_formallyUnramified_and_smooth : f.Etale ↔ f.FormallyUnramified ∧ f.Smooth := by
#print axioms etale_iff_formallyUnramified_and_smooth
  algebraize [f]
  simp only [Etale, Smooth, FormallyUnramified]
  exact ⟨fun h ↦ ⟨inferInstance, inferInstance, inferInstance⟩,
    fun ⟨h1, h2⟩ ↦ ⟨.of_formallyUnramified_and_formallySmooth, inferInstance⟩⟩

lemma Etale.eq_formallyUnramified_and_smooth :
#print axioms Etale.eq_formallyUnramified_and_smooth
    @Etale = fun R S (_ : CommRing R) (_ : CommRing S) f ↦ f.FormallyUnramified ∧ f.Smooth := by
  ext
  rw [etale_iff_formallyUnramified_and_smooth]

lemma Etale.formallyUnramified (hf : f.Etale) : f.FormallyUnramified := by
#print axioms Etale.formallyUnramified
  rw [etale_iff_formallyUnramified_and_smooth] at hf
  exact hf.1

lemma Etale.of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.Etale := by
#print axioms Etale.of_bijective
  rw [etale_iff_formallyUnramified_and_smooth]
  exact ⟨.of_surjective hf.2, .of_bijective hf⟩

lemma Etale.containsIdentities : ContainsIdentities Etale :=
#print axioms Etale.containsIdentities
  fun _ _ ↦ .of_bijective Function.bijective_id

lemma Etale.isStableUnderBaseChange : IsStableUnderBaseChange Etale := by
#print axioms Etale.isStableUnderBaseChange
  rw [eq_formallyUnramified_and_smooth]
  exact FormallyUnramified.isStableUnderBaseChange.and Smooth.isStableUnderBaseChange

lemma Etale.propertyIsLocal : PropertyIsLocal Etale := by
#print axioms Etale.propertyIsLocal
  rw [eq_formallyUnramified_and_smooth]
  exact FormallyUnramified.propertyIsLocal.and Smooth.propertyIsLocal

lemma Etale.respectsIso : RespectsIso Etale :=
#print axioms Etale.respectsIso
  propertyIsLocal.respectsIso

lemma Etale.ofLocalizationSpanTarget : OfLocalizationSpanTarget Etale :=
#print axioms Etale.ofLocalizationSpanTarget
  propertyIsLocal.ofLocalizationSpanTarget

lemma Etale.ofLocalizationSpan : OfLocalizationSpan Etale :=
#print axioms Etale.ofLocalizationSpan
  propertyIsLocal.ofLocalizationSpan

lemma Etale.stableUnderComposition : StableUnderComposition Etale := by
#print axioms Etale.stableUnderComposition
  rw [eq_formallyUnramified_and_smooth]
  exact FormallyUnramified.stableUnderComposition.and Smooth.stableUnderComposition

end RingHom

#print axioms Etale
#print axioms Etale.toAlgebra
#print axioms etale_algebraMap
#print axioms etale_iff_formallyUnramified_and_smooth
#print axioms Etale.eq_formallyUnramified_and_smooth
#print axioms Etale.formallyUnramified
#print axioms Etale.of_bijective
#print axioms Etale.containsIdentities
#print axioms Etale.isStableUnderBaseChange
#print axioms Etale.propertyIsLocal
#print axioms Etale.respectsIso
#print axioms Etale.ofLocalizationSpanTarget
#print axioms Etale.ofLocalizationSpan
#print axioms Etale.stableUnderComposition
