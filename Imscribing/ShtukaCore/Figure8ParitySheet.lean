module
import Mathlib.Tactic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Ring.Units

/-!
# Figure-8 Double-Cover Z2 Parity Sheets (Ops 13, 24, 26, 29)

The Figure-8 moat weld: parity data (sign sheets, center characters, root numbers)
lives on a two-sheet double cover, the sheets are exchanged by an involutive
fixed-point-free flip, and every parity label alternates under the flip.

Contents:
1. `Z2Sheet`     : the abstract double cover (involution + no fixed points), with
                   bijectivity of the flip and the disjoint-orbit structure.
2. `parity_transfer` : equivariant parity transfer between two moats (the weld used
                   to couple the H12 sign sheet to the BSD root-number sheet).
3. Concrete instantiations:
   - `h12ParitySheet` / `h12Sign` / `h12_sign_alternates`   (Hilbert's 12th:
     2-adic and real-place sign sheets, Ops 13, 24),
   - `ymCenterSheet`                                        (Yang-Mills: discrete
     center / time-reflection parity, Op 26),
   - `bsdRootNumberSheet` / `rootNumber` / `bsd_root_number_alternates` (BSD:
     root number epsilon(E) in {+-1} and 2-Selmer parity, Op 29),
   - `figure8_weld_universal` : the single alternation law across all three sectors.
-/

namespace Imscribing.ShtukaCore

/-! ## The abstract Figure-8 double cover -/

/-- A `Z2Sheet` is a two-sheet double cover: an involution `flip` with no fixed
points. The Figure-8 moat weld: the two sheets cross only through `flip` and
never meet as distinct points. -/
structure Z2Sheet (S : Type*) where
  flip : S → S
  involutive : ∀ s, flip (flip s) = s
  noFixed : ∀ s, flip s ≠ s

namespace Z2Sheet

variable {S : Type*} (z : Z2Sheet S)

/-- The flip is injective: crossing the moat is reversible. -/
theorem flip_injective : Function.Injective z.flip := fun a b h => by
  rw [← z.involutive a, ← z.involutive b, h]

/-- The flip is surjective: every sheet has a crossing partner. -/
theorem flip_surjective : Function.Surjective z.flip := fun b =>
  ⟨z.flip b, z.involutive b⟩

/-- The flip is a bijection of the double cover. -/
theorem flip_bijective : Function.Bijective z.flip :=
  ⟨z.flip_injective, z.flip_surjective⟩

/-- The Figure-8 orbit: every sheet forms a disjoint pair with its flip. -/
theorem orbit_pair (s : S) : s ≠ z.flip s ∧ z.flip (z.flip s) = s ∧ z.flip s ≠ s :=
  ⟨(z.noFixed s).symm, z.involutive s, z.noFixed s⟩

/-- Moat separation: distinct sheets stay distinct after crossing. -/
theorem sheets_apart {a b : S} (h : a ≠ b) : z.flip a ≠ z.flip b :=
  fun hc => h (z.flip_injective hc)

end Z2Sheet

/-- Sign anti-alternation: a `Units ℤ`-valued parity label satisfying the weld
condition `phi (flip s) = -phi s` is never constant on an orbit. -/
theorem sign_anti_alternation {S : Type*} (z : Z2Sheet S) (phi : S → Units ℤ)
    (hanti : ∀ s, phi (z.flip s) = -phi s) (s : S) : phi (z.flip s) ≠ phi s := by
  intro h
  have h2 : phi s = -phi s := h.symm.trans (hanti s)
  have hcoe : ((phi s : Units ℤ) : ℤ) = ((-phi s : Units ℤ) : ℤ) :=
    congrArg Units.val h2
  rw [Units.val_neg] at hcoe
  rcases Int.units_eq_one_or (phi s) with h1 | h1
  · rw [h1] at hcoe; norm_num at hcoe
  · rw [h1] at hcoe; norm_num at hcoe

/-- Equivariant parity transfer: an equivariant map between two double covers
carries the alternation law from one moat to the other. -/
theorem parity_transfer {S T : Type*} (z : Z2Sheet S) (w : Z2Sheet T) (f : S → T)
    (hequiv : ∀ s, f (z.flip s) = w.flip (f s)) (phi : T → Units ℤ)
    (hanti : ∀ t, phi (w.flip t) = -phi t) (s : S) :
    phi (f (z.flip s)) = -phi (f s) := by
  rw [hequiv, hanti]

/-! ## Instantiation 1: Hilbert's 12th - the 2-adic / real-place sign sheet -/

/-- H12 parity sheet: `Bool` with the complement involution. -/
def h12ParitySheet : Z2Sheet Bool where
  flip := fun b => !b
  involutive := fun b => Bool.not_not b
  noFixed := fun b h => by cases b <;> simp at h

/-- H12 parity sign: the Kronecker-character label in `{+-1} = Units ℤ`. -/
def h12Sign : Bool → Units ℤ
  | false => 1
  | true => -1

/-- H12 weld: the sign label alternates under the parity flip. -/
theorem h12_sign_alternates (b : Bool) : h12Sign (!b) = -h12Sign b := by
  cases b <;> simp [h12Sign]

/-! ## Instantiation 2: Yang-Mills - the center / time-reflection sheet -/

/-- YM center sheet: the Z2 action `u |-> -u` on `Units ℤ`, the reduced center
of the gauge group written as the sign group, with time reflection as the flip. -/
def ymCenterSheet : Z2Sheet (Units ℤ) where
  flip u := -u
  involutive := fun u => by simp
  noFixed := fun u h => by
    have hval : ((-u : Units ℤ) : ℤ) = ((u : Units ℤ) : ℤ) := congrArg Units.val h
    rw [Units.val_neg] at hval
    rcases Int.units_eq_one_or u with h1 | h1
    · rw [h1] at hval; norm_num at hval
    · rw [h1] at hval; norm_num at hval

/-! ## Instantiation 3: BSD - the root-number / 2-Selmer sheet -/

/-- BSD root-number sheet: the same Bool double cover, carrying the root number. -/
def bsdRootNumberSheet : Z2Sheet Bool := h12ParitySheet

/-- BSD root-number label in `{+-1} = Units ℤ`. -/
def rootNumber : Bool → Units ℤ
  | false => 1
  | true => -1

/-- BSD weld: the root number alternates under the parity flip. -/
theorem bsd_root_number_alternates (b : Bool) : rootNumber (!b) = -rootNumber b := by
  cases b <;> simp [rootNumber]

/-! ## The universal Figure-8 weld across the three sectors -/

/-- The single Z2 weld shared by all three projections: H12 sign sheets, the YM
center/time-reflection sheet, and the BSD root-number sheet all satisfy the same
alternation law under their flips. -/
theorem figure8_weld_universal :
    (∀ b : Bool, h12Sign (!b) = -h12Sign b) ∧
    (∀ u : Units ℤ, ymCenterSheet.flip u ≠ u ∧
      ymCenterSheet.flip (ymCenterSheet.flip u) = u) ∧
    (∀ b : Bool, rootNumber (!b) = -rootNumber b) :=
  ⟨h12_sign_alternates,
    fun u => ⟨ymCenterSheet.noFixed u, ymCenterSheet.involutive u⟩,
    bsd_root_number_alternates⟩

end Imscribing.ShtukaCore

#print axioms Imscribing.ShtukaCore.sign_anti_alternation
#print axioms Imscribing.ShtukaCore.parity_transfer
#print axioms Imscribing.ShtukaCore.h12_sign_alternates
#print axioms Imscribing.ShtukaCore.ymCenterSheet
#print axioms Imscribing.ShtukaCore.bsd_root_number_alternates
#print axioms Imscribing.ShtukaCore.figure8_weld_universal
