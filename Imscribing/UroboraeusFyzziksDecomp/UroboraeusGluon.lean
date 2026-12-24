import Imscribing.UroboraeusFyzziksDecomp.UroboraeusZBoson

/-!
# The gluon (module 57)

Catalog entry `gluon`
⟨𐑼𐑡𐑩𐑗𐑐𐑘𐑲𐑠⊙𐑓𐑙𐑷⟩: the gauge boson
mediating the strong force, carrying color charge,
massless. The criticality axis sits at the sealed
value and the composition axis carries the sequential
value, so PHI_C and SEQAX promote on both faces. The
memoryless chirality axis gives no TEMPD2. The
exceptional face adds BRIDGE_COMM alone. Read O1/O1;
FP 1.7603, EP 1.9277.

Native realizations: PHI_C is the mass round trip,
splitting the gluon mass to its square root and fusing
back returns the mass exactly, `mu o delta = id` for
the mass; at the massless value the round trip is the
identity on zero. SEQAX is the two-step loop
composition across the generation gap. BRIDGE_COMM is
the canonically non-vanishing probe commutator. The
gluon content is the massless strong-force quantum:
mass zero, below the electron mass, inside the
four-member gauge census, self-interacting through
its color charge.
-/

namespace Uroboraeus.Physics.Gluon

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.ZBoson

/-- The gluon mass: zero, massless. -/
def gluonMassMeV : ℚ := 0

theorem gl_mass_zero : gluonMassMeV = 0 := rfl

/-- SEQAX (both faces): the two-step loop composition. -/
theorem gl_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  zb_seqax

/-- PHI_C (both faces): splitting the mass to `sqrt(m^2)`
and fusing back returns the mass (`mu o delta = id`). -/
theorem gl_phi_c :
    Real.sqrt ((gluonMassMeV : ℝ) ^ 2) = (gluonMassMeV : ℝ) := by
  apply Real.sqrt_sq
  norm_num [gluonMassMeV]

/-- The massless gluon sits below the electron mass. -/
theorem gl_below_electron : gluonMassMeV < electronMassMeV := by
  norm_num [gluonMassMeV, electronMassMeV]

/-- The reference floor: coordinate zero is zero. -/
theorem gl_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem gl_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  zb_bridge_commutator

/-- The gauge census the gluon belongs to: four kinds. -/
theorem gl_gauge_census : Fintype.card GaugeKind = 4 := card_gaugeKind

/-- Capstone. -/
theorem gluon_summary :
    gluonMassMeV = 0 ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      Real.sqrt ((gluonMassMeV : ℝ) ^ 2) = (gluonMassMeV : ℝ) ∧
      gluonMassMeV < electronMassMeV ∧
      (¬(Uroboraeus.Physics.MuonDecay.positionOperator *
          Uroboraeus.Physics.MuonDecay.momentumOperator -
        Uroboraeus.Physics.MuonDecay.momentumOperator *
          Uroboraeus.Physics.MuonDecay.positionOperator = 0)) ∧
      referenceMassSq 0 = 0 ∧
      Fintype.card GaugeKind = 4 :=
  ⟨gl_mass_zero, gl_seqax, gl_phi_c, gl_below_electron,
    gl_bridge_commutator, gl_floor_zero, gl_gauge_census⟩

end Uroboraeus.Physics.Gluon
