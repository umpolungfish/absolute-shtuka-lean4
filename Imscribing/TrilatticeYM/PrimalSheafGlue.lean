/-
  Paradox as the Primal Sheaf Glue.

  Explicit finite sheaf on the cover {L, R} of the total reaction neighbourhood X.
  L carries truth evidence, R carries falsity evidence, O = L ∩ R carries the
  overlap datum. The only overlap value shared by a truth local and a falsity
  local is Belnap4.B, the paradox. The sheaf condition then forces a unique
  global section whose fold is again B, and the core law mu delta = id makes
  that overlap lift lossless and fixed by re-entry.
-/
module
import Mathlib
import Imscribing.TrilatticeYM.Trilattice

namespace Imscribing.TrilatticeYM.PrimalSheafGlue

open scoped BigOperators

/-! ## 1. The finite site -/

inductive Open | L | R | O | X deriving DecidableEq, Repr

/-- Inclusion of opens: O into both arms, both arms into the total. -/
def coverLe : Open → Open → Bool
  | Open.O, Open.O => true | Open.O, Open.L => true | Open.O, Open.R => true | Open.O, Open.X => true
  | Open.L, Open.L => true | Open.L, Open.X => true
  | Open.R, Open.R => true | Open.R, Open.X => true
  | Open.X, Open.X => true
  | _, _ => false

instance : Preorder Open where
  le a b := coverLe a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [coverLe] at hab hbc ⊢

/-! ## 2. The presheaf and its restriction maps -/

/-- Sections: Bool on L and R, Belnap4 on the overlap, a triple (T,F,B) on X.
    The N bit is fixed false on the total, so gluing is unique. -/
def F : Open → Type
  | Open.L => Bool
  | Open.R => Bool
  | Open.O => Belnap4
  | Open.X => Bool × Bool × Bool

abbrev SL : Type := Bool
abbrev SR : Type := Bool
abbrev SO : Type := Belnap4
abbrev SX : Type := Bool × Bool × Bool

def resLX (s : SX) : SL := s.1
def resRX (s : SX) : SR := s.2.1
def resOX (s : SX) : SO := if s.2.2 = true then Belnap4.B else Belnap4.N

/-- A truth local crosses into the overlap by becoming paradox. -/
def resOL (a : SL) : SO := if a = true then Belnap4.B else Belnap4.N

/-- A falsity local crosses into the overlap by becoming paradox. -/
def resOR (b : SR) : SO := if b = true then Belnap4.B else Belnap4.N

/-- Embed a total section into the canonical SIXTEEN_3 carrier. -/
def lift (s : SX) : Sixteen3 := fun b => match b with
  | .T => s.1
  | .F => s.2.1
  | .B => s.2.2
  | .N => false

/-! ## 3. The sheaf condition on the cover -/

def paradoxSection : SX := (true, true, true)

abbrev Compatible (a : SL) (b : SR) : Prop := resOL a = resOR b

abbrev IsGlue (a : SL) (b : SR) (s : SX) : Prop :=
  resLX s = a ∧ resRX s = b ∧ resOX s = resOL a ∧ resOX s = resOR b

theorem compatible_iff_eq :
    ∀ (a : SL) (b : SR), Compatible a b ↔ a = b := by decide

theorem sheaf_unique_glue (a : SL) (b : SR) (h : Compatible a b) :
    ∃ s : SX, IsGlue a b s ∧ ∀ t : SX, IsGlue a b t → t = s := by
  cases a with
  | false =>
      cases b with
      | false =>
          refine ⟨(false, false, false), ?_, ?_⟩
          · simp [IsGlue, resLX, resRX, resOX, resOL, resOR]
          · intro t
            rcases t with ⟨t1, t2, t3⟩
            cases t1 <;> cases t2 <;> cases t3 <;>
              simp [IsGlue, resLX, resRX, resOX, resOL, resOR]
      | true => simp [Compatible, resOL, resOR] at h
  | true =>
      cases b with
      | false => simp [Compatible, resOL, resOR] at h
      | true =>
          refine ⟨paradoxSection, ?_, ?_⟩
          · simp [paradoxSection, IsGlue, resLX, resRX, resOX, resOL, resOR]
          · intro t
            rcases t with ⟨t1, t2, t3⟩
            cases t1 <;> cases t2 <;> cases t3 <;>
              simp [paradoxSection, IsGlue, resLX, resRX, resOX, resOL, resOR]

theorem truth_and_falsity_need_paradox :
    resOL (true : SL) = Belnap4.B ∧
    resOR (true : SR) = Belnap4.B ∧
    ¬ Compatible (true : SL) (false : SR) ∧
    ¬ Compatible (false : SL) (true : SR) := by decide

theorem mixed_locals_do_not_glue :
    ∀ s : SX,
      ¬ IsGlue (true : SL) (false : SR) s ∧
      ¬ IsGlue (false : SL) (true : SR) s := by decide

/-! ## 4. The paradox family and its unique global section -/

theorem paradox_family_has_overlap_B :
    Compatible (true : SL) (true : SR) ∧
    resOL (true : SL) = Belnap4.B := by decide

theorem paradox_global_section_unique :
    ∀ s : SX, IsGlue (true : SL) (true : SR) s → s = paradoxSection := by
  decide

theorem paradox_global_section_exists :
    ∃ s : SX, IsGlue (true : SL) (true : SR) s := by decide

theorem paradox_global_section_folds_to_B :
    ∀ s : SX, IsGlue (true : SL) (true : SR) s →
      canonicalMu (lift s) = Belnap4.B := by decide

theorem paradox_global_section_is_glut :
    lift paradoxSection = canonicalJoinI (canonicalJoinI sTrue sFalse) sBoth := by decide

/-! ## 5. The overlap residue is fixed by re-entry -/

theorem overlap_lift_core_law : canonicalMu (canonicalDelta .B) = .B := by decide

theorem overlap_lift_idempotent : canonicalInc (canonicalDelta .B) = canonicalDelta .B := by decide

theorem overlap_lift_reentry_fixed : canonicalR (canonicalDelta .B) = canonicalDelta .B := by decide

theorem overlap_lift_reentry_stays_paradox : canonicalMu (canonicalR (canonicalDelta .B)) = .B := by
  decide

theorem glued_section_stable_under_reentry :
    canonicalInc (lift paradoxSection) = lift paradoxSection ∧
    canonicalR (lift paradoxSection) = lift paradoxSection := by decide

/-! ## 6. Information monotonicity of the glued section -/

theorem glued_section_below_walk :
    le_i (lift paradoxSection) (canonicalWalk (lift paradoxSection)) = true := by decide

theorem glued_section_below_totality : le_i (lift paradoxSection) sTopI = true := by decide

theorem glut_below_glued_section : le_i sGlut (lift paradoxSection) = true := by decide

theorem glued_section_is_not_void : lift paradoxSection ≠ sVoid := by decide

/-! ## 7. Frame reconstruction, criticality, and spectral residue on the same overlap -/

/-- The SIC dual reconstruction operator Phi = (d+1)I - (1/d)J with d = 2,
    acting on Belnap indexed probability coordinates. -/
noncomputable def sicReconstruct (p : Belnap4 → ℝ) : Belnap4 → ℝ :=
  fun i => 3 * p i - (∑ j : Belnap4, p j) / 2

theorem sic_uniform_contrast (p : Belnap4 → ℝ) :
    sicReconstruct p =
      fun i => (∑ j : Belnap4, p j) / 4 + 3 * (p i - (∑ j : Belnap4, p j) / 4) := by
  funext i
  simp [sicReconstruct]
  ring

theorem sic_uniform_fixed (c : ℝ) :
    sicReconstruct (fun _ : Belnap4 => c) = fun _ : Belnap4 => c := by
  funext i
  simp [sicReconstruct, card_belnap4]
  ring

theorem sic_contrast_gain (p : Belnap4 → ℝ) (h : (∑ j : Belnap4, p j) = 0) :
    sicReconstruct p = fun i => 3 * p i := by
  funext i
  simp [sicReconstruct, h]

/-- Lower frame bound of the contrast sector. The paradox overlap opens it,
    the void overlap closes it. -/
def sicGain (v : Belnap4) : ℝ := if v = Belnap4.B then 3 else 0

theorem paradox_overlap_opens_frame : sicGain (resOL (true : SL)) = 3 := by
  simp [sicGain, resOL]

theorem void_overlap_closes_frame : sicGain (resOL (false : SL)) = 0 := by
  simp [sicGain, resOL]

/-- Leading spectral residue. It vanishes exactly on the compatible families. -/
def leadingResidue (a : SL) (b : SR) : ℝ := if Compatible a b then 0 else 1

noncomputable def transfer (a : SL) (b : SR) (ω : ℝ) : ℝ := leadingResidue a b / ω + 1 / ω ^ 2

theorem residue_cancels_iff_glue (a : SL) (b : SR) :
    leadingResidue a b = 0 ↔ Compatible a b := by
  constructor
  · intro hz
    by_contra h
    simp [leadingResidue, h] at hz
  · intro h
    simp [leadingResidue, h]

theorem paradox_residue_cancels : leadingResidue (true : SL) (true : SR) = 0 := by
  simp [leadingResidue, Compatible, resOL, resOR]

theorem mixed_residue_survives : leadingResidue (true : SL) (false : SR) = 1 := by
  simp [leadingResidue, Compatible, resOL, resOR]

theorem paradox_transfer_is_quadratic (ω : ℝ) :
    transfer (true : SL) (true : SR) ω = 1 / ω ^ 2 := by
  simp [transfer, leadingResidue, Compatible, resOL, resOR]

theorem mixed_transfer_has_linear_tail (ω : ℝ) :
    transfer (true : SL) (false : SR) ω = 1 / ω + 1 / ω ^ 2 := by
  simp [transfer, leadingResidue, Compatible, resOL, resOR]

theorem frame_gain_and_residue_share_overlap :
    sicGain (resOL (true : SL)) = 3 ∧ leadingResidue (true : SL) (true : SR) = 0 := by
  simp [sicGain, resOL, leadingResidue, Compatible, resOR]

/-! ## 8. The overlap datum is the sole input -/

/-- The input type of both constructions is the overlap section itself. -/
abbrev GlueInput := Belnap4

def frameInput (v : GlueInput) : ℝ := sicGain v

def residueInput (v : GlueInput) : ℝ :=
  if v = Belnap4.B || v = Belnap4.N then 0 else 1

noncomputable def transferInput (v : GlueInput) (ω : ℝ) : ℝ :=
  residueInput v / ω + 1 / ω ^ 2

theorem frame_input_is_gain : frameInput = sicGain := rfl

theorem residue_input_paradox : residueInput Belnap4.B = 0 := by simp [residueInput]

theorem residue_input_void : residueInput Belnap4.N = 0 := by simp [residueInput]

theorem residue_input_off_axis : residueInput Belnap4.F = 1 ∧ residueInput Belnap4.T = 1 := by
  simp [residueInput]

theorem paradox_is_unique_maximal_gain_input (v : GlueInput) :
    frameInput v = 3 ↔ v = Belnap4.B := by
  cases v <;> simp [frameInput, sicGain]

theorem zero_residue_inputs (v : GlueInput) :
    residueInput v = 0 ↔ v = Belnap4.B ∨ v = Belnap4.N := by
  cases v <;> simp [residueInput]

/-- Every compatible family factors through one overlap datum. Its gain,
    residue, and transfer are computed from that datum alone. -/
theorem glue_constructions_factor (a : SL) (b : SR) (h : Compatible a b) (ω : ℝ) :
    sicGain (resOL a) = frameInput (resOL a) ∧
    leadingResidue a b = residueInput (resOL a) ∧
    transfer a b ω = transferInput (resOL a) ω := by
  cases a <;> cases b <;>
    simp [Compatible, resOL, resOR, frameInput, residueInput, transferInput,
      transfer, leadingResidue, sicGain] at h ⊢

/-- A mixed family supplies no overlap datum at all. -/
theorem mixed_families_have_no_common_overlap (a : SL) (b : SR) (h : ¬ Compatible a b) :
    resOL a ≠ resOR b := h

/-- Equal overlap data give equal constructions. -/
theorem same_overlap_same_constructions (v w : GlueInput) (h : v = w) (ω : ℝ) :
    frameInput v = frameInput w ∧ residueInput v = residueInput w ∧
    transferInput v ω = transferInput w ω := by
  subst w
  exact ⟨rfl, rfl, rfl⟩

end Imscribing.TrilatticeYM.PrimalSheafGlue

#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.compatible_iff_eq
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.sheaf_unique_glue
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.truth_and_falsity_need_paradox
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.mixed_locals_do_not_glue
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_family_has_overlap_B
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_global_section_unique
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_global_section_exists
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_global_section_folds_to_B
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_global_section_is_glut
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.overlap_lift_core_law
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.overlap_lift_idempotent
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.overlap_lift_reentry_fixed
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.overlap_lift_reentry_stays_paradox
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.glued_section_stable_under_reentry
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.glued_section_below_walk
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.glued_section_below_totality
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.glut_below_glued_section
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.glued_section_is_not_void
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.sic_uniform_contrast
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.sic_uniform_fixed
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.sic_contrast_gain
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_overlap_opens_frame
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.void_overlap_closes_frame
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.residue_cancels_iff_glue
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_residue_cancels
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.mixed_residue_survives
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_transfer_is_quadratic
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.mixed_transfer_has_linear_tail
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.frame_gain_and_residue_share_overlap
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.frame_input_is_gain
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.residue_input_paradox
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.residue_input_void
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.residue_input_off_axis
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.paradox_is_unique_maximal_gain_input
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.zero_residue_inputs
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.glue_constructions_factor
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.mixed_families_have_no_common_overlap
#print axioms Imscribing.TrilatticeYM.PrimalSheafGlue.same_overlap_same_constructions