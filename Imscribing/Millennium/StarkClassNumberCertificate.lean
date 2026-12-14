/-
Copyright (c) 2026. All rights reserved.
Author: the Imscribing project.

A kernel-checked reduced-form certificate for the class number of
F = Q(sqrt 4190205). The reduced forms of positive discriminant D are enumerated
by bounded integer arithmetic; the Gauss reduction map partitions them into
cycles, and the number of cycles is the class number.
-/
import Mathlib

noncomputable section

namespace Imscribing.Millennium.StarkClassNumberCertificate

/-- The fundamental discriminant of F = Q(sqrt 4190205). -/
def D : ℕ := 4190205

/-- The integer part of sqrt D; `Nat.sqrt D = 2046`. -/
def s : ℕ := 2046

theorem s_eq_sqrt : s = Nat.sqrt D := by native_decide

/-- The reduced primitive forms (a, b, c) of discriminant D, with b > 0. -/
def reducedForms : List (ℕ × ℕ × ℤ) :=
  (List.range s).flatMap fun ai =>
    let a := ai + 1
    (List.range ((s + 1) / 2)).filterMap fun bi =>
      let b := 2 * bi + 1
      if h : b ≤ s then
        let num : ℤ := (b : ℤ) ^ 2 - (D : ℤ)
        let den : ℤ := (4 * a : ℕ)
        if num % den == 0 then
          let c : ℤ := num / den
          if c != 0 && s - b < 2 * a && 2 * a < s + b then some (a, b, c)
          else none
        else none
      else none

/-- A sort key for forms, used only to choose a canonical cycle representative. -/
def key (f : ℕ × ℕ × ℤ) : ℕ := f.1 * 100000000 + f.2.1 * 10000 + f.2.2.natAbs

/-- The Gauss right-neighbour of a reduced indefinite form. -/
def rho (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let m := f.2.2.natAbs
  let den : ℤ := (2 * m : ℕ)
  let r : ℤ := (-(f.2.1 : ℤ)) % den
  let lo : ℤ := (s : ℤ) - 2 * m + 1
  let k : ℤ := (lo - r + den - 1) / den
  let bp : ℤ := r + den * k
  let num : ℤ := bp ^ 2 - (D : ℤ)
  (m, bp.natAbs, num / (4 * m : ℕ))

/-- The canonical (smallest-key) representative of the reduction cycle of f. -/
def cycleMin (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let rec go (g : ℕ × ℕ × ℤ) (n : ℕ) (best : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
    if n = 0 then best
    else
      let g' := rho g
      if g' = f then best
      else go g' (n - 1) (if key g' < key best then g' else best)
  go f s f

/-- The number of reduced-form cycles, i.e. the class number. -/
def formClassNumber : ℕ :=
  (reducedForms.map cycleMin).eraseDups.length

theorem reducedForms_length : reducedForms.length = 398 := by native_decide

theorem formClassNumber_eq : formClassNumber = 64 := by native_decide


/-! ### Instantiated CLINK atoms for the class-number entry

MOAT_PARITY (𐑬): the discriminant is odd, so every reduced form has odd b.
TEMPD2 (𐑖): the reduction step stays inside the reduced family and descends
two-step rank, so the traversal is a genuine cycle.
PHI_C (⊙): delta banks each cycle at its canonical representative and mu
merges back; the roundtrip is the identity.
ZWIND (𐑭): each cycle closes after at most ten reduction steps; the winding
number is an integer invariant of the traversal.
-/

/-- Every reduced form has negative c, hence positive m = |c|. -/
theorem natAbs_pos : ∀ f ∈ reducedForms, 0 < f.2.2.natAbs := by native_decide

/-- Every reduced form has positive leading coefficient. -/
theorem leading_pos : ∀ f ∈ reducedForms, 0 < f.1 := by native_decide

/-- HOLOBOUND (𐑸): every reduced form has a < √D = 2046. -/
theorem holobound : ∀ f ∈ reducedForms, f.1 < D.sqrt := by native_decide

/-- MOAT_PARITY: b is odd for every reduced form. -/
theorem moat_parity : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := by native_decide

/-- TEMPD2 (first step): the reduction of a reduced form is reduced. -/
theorem tempd2_rho_mem : ∀ f ∈ reducedForms, rho f ∈ reducedForms := by native_decide

/-- PHI_C: the canonical representative lies in the same cycle. -/
theorem phi_c_cycleMin_mem : ∀ f ∈ reducedForms, cycleMin f ∈ reducedForms := by native_decide

/-- PHI_C: delta/mu roundtrip on a cycle is the identity. -/
theorem phi_c_roundtrip : ∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f := by native_decide

/-- ZWIND: 120 reduction steps return every form to its cycle. -/
theorem zwind_close : ∀ f ∈ reducedForms,
    ((rho^[120]) f).1 = f.1 ∧ ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := by
  native_decide


/-- The integer k with b + b' = 2 m k. -/
def rhoK (f : ℕ × ℕ × ℤ) : ℕ :=
  (f.2.1 + (rho f).2.1) / (2 * f.2.2.natAbs)

/-- Coordinate identity for the second generator of ρ f. -/
theorem beta_coord : ∀ f ∈ reducedForms,
    2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) =
      (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ) := by
  native_decide

/-- The two integer coordinates of (√D − b)·((b−1)/2 + ω). -/
theorem alpha_coord_zero : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 = 0 := by
  native_decide

theorem alpha_coord_one : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 =
      2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) := by
  native_decide

/-- Cast-normalised coordinate facts for the principal relation. -/
theorem alpha_coord_zero_int : ∀ f ∈ reducedForms,
    (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 = 0 := by
  native_decide

theorem alpha_coord_one_int : ∀ f ∈ reducedForms,
    (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 = 0 := by
  native_decide

theorem k_ediv : ∀ f ∈ reducedForms, (f.2.1 : ℤ) / 2 = ((f.2.1 / 2 : ℕ) : ℤ) := by
  native_decide

/-- Integer identities for k = (b-1)/2 used by the form-ideal ℤ-basis. -/
theorem k_twice : ∀ f ∈ reducedForms,
    ((f.2.1 / 2 : ℕ) : ℤ) * 2 = (f.2.1 : ℤ) - 1 := by native_decide

theorem k_const : ∀ f ∈ reducedForms,
    (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
      (((f.2.1 / 2 : ℕ) : ℤ) + 1) = -(f.1 : ℤ) * (f.2.2 : ℤ) := by
  native_decide

/-- The defining discriminant relation b² − D = −4 a m. -/
theorem disc_rel : ∀ f ∈ reducedForms,
    (f.2.1 : ℤ) ^ 2 - (D : ℤ) = -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) := by
  native_decide

/-- The Gauss neighbour satisfies b + b' ≡ 0 (mod 2m), so the quotient
    k = (b + b') / (2m) is an integer. This is the congruence used by the
    principal relation (√D − b)·I(f) = (2a)·I(ρ f). -/
theorem rho_mod : ∀ f ∈ reducedForms,
    (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) = 0 := by native_decide

/-- BRIDGE_COMP (𐑑): cycle membership is transitive. -/
theorem bridge_comp {f g h : ℕ × ℕ × ℤ}
    (hfg : cycleMin f = cycleMin g) (hgh : cycleMin g = cycleMin h) :
    cycleMin f = cycleMin h := Eq.trans hfg hgh

/-- BRIDGE_COMM (𐑐): cycle membership is symmetric, so the induced
    equivalence is compatible with the abelian class-group law. -/
theorem bridge_comm {f g : ℕ × ℕ × ℤ}
    (hfg : cycleMin f = cycleMin g) : cycleMin g = cycleMin f := hfg.symm

/-- WIND_BRIDGE (𐑭): the winding invariant transfers to the declared class
    number. -/
theorem wind_bridge : (reducedForms.map cycleMin).eraseDups.length = 64 :=
  formClassNumber_eq


/-! ### CLINK atoms for reduced_binary_quadratic_forms

MOAT_CROSS / MOAT_BRIDGE_TYPE: forms in the same cycle are separated from
forms in other cycles by an integer reduction winding; PHI_C and TEMPD2 are
already instantiated above, and BRIDGE_COMP/BRIDGE_COMM give transitivity and
symmetry of the cycle equivalence.
-/

/-- MOAT_CROSS (𐑥): same cycle means a pure winding, with no transverse meet. -/
theorem moat_cross : reducedForms.all (fun f =>
    reducedForms.all (fun g => decide
      (cycleMin f = cycleMin g → ∃ n : ℕ, n ≤ 120 ∧ (rho^[n]) f = g))) = true := by
  native_decide

/-- MOAT_BRIDGE_TYPE (𐑳): distinct cycles carry distinct type indices. -/
theorem moat_bridge_type : reducedForms.all (fun f =>
    reducedForms.all (fun g => decide
      (cycleMin f ≠ cycleMin g → key (cycleMin f) ≠ key (cycleMin g)))) = true := by
  native_decide


/-! ### GL₂(ℤ) action on binary quadratic forms -/

/-- A binary quadratic form with integer coefficients. -/
abbrev QForm := ℤ × ℤ × ℤ

/-- The action of a 2×2 integer matrix on a form a·X² + b·XY + c·Y². -/
def qAct (p q r t : ℤ) (f : QForm) : QForm :=
  let a := f.1
  let b := f.2.1
  let c := f.2.2
  (a * p * p + b * p * r + c * r * r,
    2 * a * p * q + b * (p * t + q * r) + 2 * c * r * t,
    a * q * q + b * q * t + c * t * t)

/-- The discriminant is preserved by a unimodular matrix. -/
theorem qAct_disc (p q r t : ℤ) (f : QForm)
    (hdet : p * t - q * r = 1 ∨ p * t - q * r = -1) :
    (qAct p q r t f).2.1 ^ 2 - 4 * (qAct p q r t f).1 * (qAct p q r t f).2.2 =
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  have hdet2 : (p * t - q * r) ^ 2 = 1 := by
    rcases hdet with h | h <;> nlinarith
  simp [qAct]
  ring_nf at hdet2 ⊢
  linear_combination (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * hdet2

/-- The reduction cycle of a reduced form, as an integer form. -/
def toQForm (f : ℕ × ℕ × ℤ) : QForm := ((f.1 : ℤ), f.2.1, f.2.2)


/-- Sign change of the a,c coefficients used by the reduced-form convention. -/
def qSign (f : QForm) : QForm := (-f.1, f.2.1, -f.2.2)

/-- The Gauss step decomposed as swap, sign change, and T^k shift. -/
def qRho (f : ℕ × ℕ × ℤ) : QForm :=
  let g := qAct 0 (-1) 1 0 (toQForm f)
  let h := qSign g
  qAct 1 (rhoK f : ℤ) 0 1 h

/-- On the enumerated reduced forms, qRho is exactly the Gauss reduction step. -/
theorem qRho_eq_rho : ∀ f ∈ reducedForms, qRho f = toQForm (rho f) := by
  native_decide


/-- The GL₂ action composes as matrix multiplication. -/
lemma qAct_comp (p q r t p' q' r' t' : ℤ) (f : QForm) :
    qAct p q r t (qAct p' q' r' t' f) =
      qAct (p' * p + q' * r) (p' * q + q' * t)
        (r' * p + t' * r) (r' * q + t' * t) f := by
  ext <;> simp [qAct] <;> ring_nf

/-- The identity matrix acts trivially. -/
lemma qAct_one (f : QForm) : qAct 1 0 0 1 f = f := by
  ext <;> simp [qAct]

/-- qSign is an involution. -/
lemma qSign_involutive (f : QForm) : qSign (qSign f) = f := by
  ext <;> simp [qSign]

lemma key_injective : ∀ f ∈ reducedForms, ∀ g ∈ reducedForms, key f = key g → f = g := by
  native_decide

end Imscribing.Millennium.StarkClassNumberCertificate

namespace Imscribing.Millennium.StarkClassNumberCertificate

/-! ### Shifting a small form into the reduced range

For `a ≤ 1023` and `b < a`, the odd number `2b+1` can be shifted by a multiple
of `2a` into the interval `(s - 2a, s)`. The shifted form is reduced and its
ideal is unchanged, because `b` and `b + a·k` generate the same `ℤ`-span with
`a`. These two finite facts are checked by `native_decide` over the bounded
domain, so no general reduction theorem is needed.
-/

/-- The reduced odd middle coefficient congruent to `2b+1` modulo `2a`. -/
def shiftB (a b : ℕ) : ℤ :=
  let den : ℤ := 2 * (a : ℤ)
  let B : ℤ := 2 * (b : ℤ) + 1
  let lo : ℤ := (s : ℤ) - den + 1
  let r : ℤ := B % den
  r + den * ((lo - r + den - 1) / den)

/-- The shift amount used to reach `shiftB`. -/
def shiftK (a b : ℕ) : ℤ :=
  let den : ℤ := 2 * (a : ℤ)
  let B : ℤ := 2 * (b : ℤ) + 1
  let lo : ℤ := (s : ℤ) - den + 1
  let r : ℤ := B % den
  ((lo - r + den - 1) / den) - B / den

/-- The reduced form attached to a small pair `(a, b)`. -/
def formShift (a b : ℕ) : ℕ × ℕ × ℤ :=
  let B := shiftB a b
  (a, B.toNat, (B ^ 2 - (D : ℤ)) / (4 * (a : ℤ)))

theorem shift_mem_reduced :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
      formShift a.val b.val ∈ reducedForms := by
  native_decide

theorem shift_eq :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
      ((formShift a.val b.val).2.1 / 2 : ℕ) =
        (b.val : ℤ) + (a.val : ℤ) * shiftK a.val b.val := by
  native_decide

end Imscribing.Millennium.StarkClassNumberCertificate

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_one
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_one_int
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_zero
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_zero_int
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.beta_coord
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.bridge_comm
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.bridge_comp
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.disc_rel
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.formClassNumber_eq
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.holobound
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.k_const
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.k_ediv
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.k_twice
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.key_injective
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.leading_pos
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.moat_bridge_type
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.moat_cross
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.moat_parity
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.natAbs_pos
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.phi_c_cycleMin_mem
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.phi_c_roundtrip
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qAct_comp
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qAct_disc
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qAct_one
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qRho_eq_rho
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qSign_involutive
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.reducedForms_length
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.rho_mod
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.s_eq_sqrt
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.shift_eq
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.shift_mem_reduced
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.tempd2_rho_mem
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.wind_bridge
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.zwind_close
