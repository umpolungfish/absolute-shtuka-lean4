module
import Mathlib

/-!
# SIC phase-space orbits at dimension `2^k`

The phase space at integer level `k` is `(ℤ/2^k)²`.  This module records
the cardinality of the phase space, the standard symplectic form on it,
the freeness of the regular (translation) action, and the resulting
orbit cardinality `4^k` — in particular `4^11 = 4194304` at the SIC
dimension `2048`.
-/

namespace Imscribing.Millennium.SIC2k

variable {k : ℕ}

/-- The phase space `(ℤ/2^k) × (ℤ/2^k)` at level `k`. -/
abbrev PhaseSpace (k : ℕ) := ZMod (2 ^ k) × ZMod (2 ^ k)

/-- `2^k` is a valid (nonzero) modulus at every level. -/
instance : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩

/-- The phase space at level `k` has cardinality `4^k`. -/
theorem card_phaseSpace (k : ℕ) : Fintype.card (PhaseSpace k) = 4 ^ k := by
  rw [Fintype.card_prod, ZMod.card]
  exact (mul_pow 2 2 k).symm

/-- The standard symplectic form on the phase space. -/
def symplecticForm (p q : PhaseSpace k) : ZMod (2 ^ k) :=
  p.1 * q.2 - p.2 * q.1

/-- The symplectic form is nondegenerate: a vector paired trivially with
every vector is zero. -/
theorem symplecticForm_nondegenerate (p : PhaseSpace k)
    (h : ∀ q : PhaseSpace k, symplecticForm p q = 0) : p = 0 := by
  have h1 : p.1 = 0 := by
    have := h (0, 1)
    simpa [symplecticForm] using this
  have h2 : p.2 = 0 := by
    have := h (1, 0)
    simp only [symplecticForm, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one,
      zero_mul, sub_zero, Prod.fst_one, Prod.snd_one, zero_sub] at this
    exact neg_eq_zero.mp this
  exact Prod.ext h1 h2

/-- Freeness of the regular action: the stabilizer of any point under
translation of the phase space on itself is trivial. -/
theorem stabilizer_eq_bot_of_faithful {ψ₀ : PhaseSpace k} :
    AddAction.stabilizer (PhaseSpace k) ψ₀ = ⊥ := by
  ext g
  simp only [AddAction.mem_stabilizer_iff, AddSubgroup.mem_bot]
  constructor
  · intro hg
    change g + ψ₀ = ψ₀ at hg
    exact add_eq_right.mp hg
  · intro hg
    rw [hg]
    change (0 : PhaseSpace k) + ψ₀ = ψ₀
    exact zero_add ψ₀

/-- The orbit of `ψ₀` under the translation action of the phase space on
itself, as a finset. -/
def mlOrbit (k : ℕ) (ψ₀ : PhaseSpace k) : Finset (PhaseSpace k) :=
  Finset.univ.image (fun g : PhaseSpace k => g +ᵥ ψ₀)

theorem mem_mlOrbit {ψ₀ ψ : PhaseSpace k} :
    ψ ∈ mlOrbit k ψ₀ ↔ ψ ∈ AddAction.orbit (PhaseSpace k) ψ₀ := by
  rw [AddAction.mem_orbit_iff]
  simp only [mlOrbit, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every translation orbit in the phase space has full cardinality
`4^k` (orbit–stabilizer, with trivial stabilizer). -/
theorem mlOrbit_card (k : ℕ) (ψ₀ : PhaseSpace k) :
    (mlOrbit k ψ₀).card = 4 ^ k := by
  haveI : Fintype (AddAction.orbit (PhaseSpace k) ψ₀) := Fintype.ofFinite _
  haveI : Fintype (AddAction.stabilizer (PhaseSpace k) ψ₀) := Fintype.ofFinite _
  have hcoe : ((mlOrbit k ψ₀ : Finset (PhaseSpace k)) : Set (PhaseSpace k)) =
      AddAction.orbit (PhaseSpace k) ψ₀ := by
    ext ψ
    simp only [Finset.mem_coe, mem_mlOrbit]
  have hcard : (mlOrbit k ψ₀).card =
      Fintype.card (AddAction.orbit (PhaseSpace k) ψ₀) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.cast (congrArg Subtype hcoe))
  have hstab : Fintype.card (AddAction.stabilizer (PhaseSpace k) ψ₀) = 1 := by
    rw [Fintype.card_congr
      (Equiv.cast (congrArg (fun S : AddSubgroup (PhaseSpace k) => ↥S)
        stabilizer_eq_bot_of_faithful))]
    exact Fintype.card_unique
  have h := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (PhaseSpace k) ψ₀
  rw [hstab, card_phaseSpace] at h
  rw [hcard]
  simpa using h

/-- The orbit cardinality at level `11` (SIC dimension `2048`):
every translation orbit has `4^11` points. -/
theorem mlOrbit_card_11 (ψ₀ : PhaseSpace 11) :
    (mlOrbit 11 ψ₀).card = 4 ^ 11 :=
  mlOrbit_card 11 ψ₀

end Imscribing.Millennium.SIC2k

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.SIC2k.card_phaseSpace
#print axioms Imscribing.Millennium.SIC2k.instNeZeroHPowNatOfNat_imscribing
#print axioms Imscribing.Millennium.SIC2k.mem_mlOrbit
#print axioms Imscribing.Millennium.SIC2k.mlOrbit_card
#print axioms Imscribing.Millennium.SIC2k.mlOrbit_card_11
#print axioms Imscribing.Millennium.SIC2k.stabilizer_eq_bot_of_faithful
#print axioms Imscribing.Millennium.SIC2k.symplecticForm_nondegenerate
