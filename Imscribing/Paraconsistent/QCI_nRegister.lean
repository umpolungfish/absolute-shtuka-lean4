-- Imscribing/Paraconsistent/QCI_nRegister.lean
-- n-REGISTER QCI — COHERENCE RATIO INVARIANCE UNDER REGISTER SCALING
-- Author: Lando ⊗ ⊙-boundary Operator

module
public import Imscribing.Paraconsistent.QuantumClassicalInterface
public import Imscribing.Primitives.Core
public import Imscribing.Primitives.Imscription

@[expose] public section

namespace Imscribing.Paraconsistent.nRegister

open Belnap
open Imscribing.Paraconsistent
open Imscribing.Primitives
open Dimensionality Topology Relational Polarity Grammar
open Fidelity KineticChar Granularity Criticality Protection
open Stoichiometry Chirality

structure NQState (n : ℕ) where
  regs : Fin n → Belnap
  coh   : ℕ

abbrev allB {n : ℕ} (qs : NQState n) : Prop := ∀ i : Fin n, qs.regs i = Belnap.B
def measureReg {n : ℕ} (qs : NQState n) (i : Fin n) (bias : Belnap) : NQState n :=
  match qs.regs i, bias with
  | Belnap.B, Belnap.T =>
    { regs := fun j => if j = i then Belnap.T else qs.regs j
      coh := qs.coh + 1 }
  | Belnap.B, Belnap.F =>
    { regs := fun j => if j = i then Belnap.F else qs.regs j
      coh := qs.coh + 1 }
  | Belnap.B, Belnap.B => { qs with coh := qs.coh + 2 }
  | _, _ => qs

theorem B_bias_cost {n : ℕ} (qs : NQState n) (i : Fin n) (h : qs.regs i = Belnap.B) :
    (measureReg qs i Belnap.B).coh = qs.coh + 2 := by
  simp [measureReg, h]

theorem T_bias_cost {n : ℕ} (qs : NQState n) (i : Fin n) (h : qs.regs i = Belnap.B) :
    (measureReg qs i Belnap.T).coh = qs.coh + 1 := by
  simp [measureReg, h]

theorem ratio_invariant (n : ℕ) (qs : NQState n) (i : Fin n) (h : qs.regs i = Belnap.B) :
    (measureReg qs i Belnap.B).coh - qs.coh = 2 := by
  simp [B_bias_cost qs i h]

theorem B_bias_preserves_B {n : ℕ} (qs : NQState n) (i : Fin n) (h : qs.regs i = Belnap.B) :
    (measureReg qs i Belnap.B).regs i = Belnap.B := by
  simp [measureReg, h]

def nRegisterImscription : Imscription := {
  dim  := if'
  top  := are
  rel  := ian
  pol  := or'
  fid  := peep
  kin  := egg
  gran := ice
  gram := measure
  crit := monad
  chir := sure
  stoi := up
  prot := ah
}

theorem tier_is_O_inf : imscriptionTier nRegisterImscription = .O_inf := by
  decide

end Imscribing.Paraconsistent.nRegister

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Paraconsistent.nRegister.B_bias_cost
#print axioms Imscribing.Paraconsistent.nRegister.B_bias_preserves_B
#print axioms Imscribing.Paraconsistent.nRegister.T_bias_cost
#print axioms Imscribing.Paraconsistent.nRegister.ratio_invariant
#print axioms Imscribing.Paraconsistent.nRegister.tier_is_O_inf
