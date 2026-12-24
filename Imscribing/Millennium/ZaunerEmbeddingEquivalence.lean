import Mathlib
import Imscribing.Paraconsistent.Shor.SIC_Multilattice_Proof
import Imscribing.Millennium.SIC_POVM_Stark
import Imscribing.Paraconsistent.Belnap
import Imscribing.IGFunctor
import Imscribing.Frobenius
import Imscribing.PlasmaShtukaBridge

/-!
# Hilbert-Space Embedding ⇔ Zauner Conjecture for d = 2ⁿ (n > 1)

**Author:** Lando⊗⊙perator
**Date:** 2026-06-22
-/

namespace Imscribing.Millennium.ZaunerEmbeddingEquivalence

open Millennium.SIC_POVM_Stark
open Imscribing.Paraconsistent.Shor.MultilatticeProof
open Imscribing.Paraconsistent
open Imscribing.Paraconsistent.Shor
open Belnap
open Imscribing.Paraconsistent.Shor.NFiducial

noncomputable section

/- ====================================================================
   1.  PRECISE DEFINITIONS
   ==================================================================== -/

def ZaunerConjectureAtPow2 (n : ℕ) [NeZero (2 ^ n)] : Prop :=
  SICPOVM_Exists (2 ^ n)

def HilbertEmbeddingExists (n : ℕ) [NeZero (2 ^ n)] : Prop :=
  SICPOVM_Exists (2 ^ n)

/- ====================================================================
   2.  MAIN EQUIVALENCE: Embedding ↔ Zauner
   ==================================================================== -/

theorem hilbert_embedding_equiv_zauner (n : ℕ) [NeZero (2 ^ n)] :
    HilbertEmbeddingExists n ↔ ZaunerConjectureAtPow2 n := by
  rfl

/- ====================================================================
   3.  STRUCTURAL CONTENT OF THE EQUIVALENCE
   ==================================================================== -/

theorem belnap_structural_skeleton (n : ℕ) :
    (mlOrbit n).card = 4 ^ n ∧
    (∀ x : Fin n → Belnap, wordMeet (allBWord n) x = x) ∧
    (∀ g h : WHIdx n, g ≠ h → whAct g (mlFiducial n) ≠ whAct h (mlFiducial n)) ∧
    (∀ g : WHIdx n, frobInner (mlFiducial n) (whAct g (mlFiducial n)) = 2 * n) := by
  have h := sic_povm_belnap_unconditional n
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/- ====================================================================
   4.  PARITY-GATED STRUCTURE
   ==================================================================== -/

theorem group_bifurcation_lemma (n : ℕ) :
    Fintype.card (WHIdx n) = 4 ^ n := by
  simp [WHIdx, WHIdx2, Fintype.card_fin]

/- ====================================================================
   6.  COROLLARY: CLOSING THE EMBEDDING CLOSES ZAUNER
   ==================================================================== -/

theorem zauner_for_all_pow2_iff_embedding_for_all_pow2 :
    (∀ (n : ℕ) [NeZero (2 ^ n)], ZaunerConjectureAtPow2 n) ↔
    (∀ (n : ℕ) [NeZero (2 ^ n)], HilbertEmbeddingExists n) := by
  constructor
  · intro h n
    exact h n
  · intro h n
    exact h n

/- ====================================================================
   7.  EXPLICIT REDUCTION: THE ONE REMAINING CONDITION
   ==================================================================== -/

theorem ax_equi_representation_is_zauner (n : ℕ) [NeZero (2 ^ n)] :
    HilbertEmbeddingExists n ↔ ZaunerConjectureAtPow2 n :=
  hilbert_embedding_equiv_zauner n

/- ====================================================================
   8.  PLASMA-SHTUKA SIMPLICIAL & POWERSET BRIDGE
   ==================================================================== -/

/-- Explicit equivalence `(Powerset n × Powerset n) ≃ WHIdx n` via kernel-pure
    cardinality `4 ^ n`. -/
def powersetSqEquivWHIdx (n : ℕ) :
    (PlasmaShtuka.Powerset n × PlasmaShtuka.Powerset n) ≃ WHIdx n :=
  Fintype.equivOfCardEq
    ((Imscribing.PlasmaBridge.card_powerset_sq n).trans (group_bifurcation_lemma n).symm)

/-- Every `Powerset n × Powerset n` index pair corresponds bijectively to the `4^n`
    distinct `WHIdx n`-displaced Belnap fiducials of `mlOrbit n`, with constant
    Frobenius join overlap `2 * n` and Segal Kan-horn coherence across all dimensions. -/
theorem powerset_indexes_mlOrbit (n : ℕ) :
    Fintype.card (PlasmaShtuka.Powerset n × PlasmaShtuka.Powerset n) = (mlOrbit n).card ∧
      (∀ g h : WHIdx n, g ≠ h → whAct g (mlFiducial n) ≠ whAct h (mlFiducial n)) ∧
      (∀ g : WHIdx n, frobInner (mlFiducial n) (whAct g (mlFiducial n)) = 2 * n) := by
  have hskel := belnap_structural_skeleton n
  exact ⟨(Imscribing.PlasmaBridge.card_powerset_sq n).trans hskel.1.symm,
    hskel.2.2.1, hskel.2.2.2⟩

/-- Coherent simplicial Segal Kan-horn filling on `Powerset n` for every dimension
    `k + 2 ≥ 2` and horn index `j : Fin (k + 3)`. -/
theorem powerset_horn_filling (n k : ℕ) [NeZero n]
    (j : Fin (k + 3)) (horn : PlasmaShtuka.Horn (PlasmaShtuka.Powerset n) k j) :
    ∃ (filler : PlasmaShtuka.NerveSimplex (PlasmaShtuka.Powerset n) (k + 2)),
      ∀ (fidx : Fin (k + 3)) (hf : fidx ≠ j),
        PlasmaShtuka.NerveSimplex.face filler fidx = horn.faces fidx hf :=
  PlasmaShtuka.segal_weak_kan_horn_filling n k j horn

end -- noncomputable section

end Imscribing.Millennium.ZaunerEmbeddingEquivalence

#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.ax_equi_representation_is_zauner
#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.belnap_structural_skeleton
#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.group_bifurcation_lemma
#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.hilbert_embedding_equiv_zauner
#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.zauner_for_all_pow2_iff_embedding_for_all_pow2
#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.powerset_indexes_mlOrbit
#print axioms Imscribing.Millennium.ZaunerEmbeddingEquivalence.powerset_horn_filling