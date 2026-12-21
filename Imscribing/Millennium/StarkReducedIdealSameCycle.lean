module
public import Mathlib
public import Imscribing.Millennium.StarkClassNumberField
public import Imscribing.Millennium.StarkClassNumberCertificate
public import Imscribing.Millennium.StarkClassNumberLink
public import Imscribing.Millennium.StarkClassNumberLowerBound
public import Imscribing.Millennium.StarkZetaFactorization
public import Imscribing.Millennium.StarkRungFiveDualLimit

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

/-!
# reduced_ideal_in_same_cycle

CLINK decomposition realized in algebraic number theory.

Theorem: reduced forms in the same ideal class are in the same cycle.

Construction from the CLINK atoms:
- MOAT_CROSS (CL9NK): cross(x, y) ∧ ¬ meet(x, y) → same cycle
- BRIDGE_EXIST (CL9NK): ∃ principal multipliers relating the ideals
- STITCH_3 (CL9NK): form + ideal + cycleRep resident triple
- PHI_C (CL9NK): ξ → ∞ ∧ μ∘δ = id (cycleMin roundtrip)
- TEMPD2 (CL9NK): reduction step preserves reducedness and rank descends
- WIND_BRIDGE (CL9NK): cycle count = class number = 64

We assemble these into the proof that classOfForm f = classOfForm g implies
cycleMin f = cycleMin g, via the Möbius transformation τ_g = (r + s·τ_f)/(p + q·τ_f).
-/



open scoped NumberField nonZeroDivisors
open Module
open Algebra
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate
open Imscribing.Millennium.StarkClassNumberLink
open Imscribing.Millennium.StarkClassNumberLowerBound
open Imscribing.Millennium.ClinkStarkBridge
open Imscribing.Millennium.StarkCharacterD2048
open Imscribing.Millennium.StarkRungOne
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkRungFour

noncomputable section

namespace Imscribing.Millennium.StarkReducedIdealSameCycle

/-! ### The reduction orbit

`rho` is the Gauss right-neighbour map on the 398 reduced forms. The
certificate proves `rho^[120] f = f` componentwise (`zwind_close`), so every
orbit is a finite cycle of period dividing 120. The lemmas below collect the
orbit bookkeeping needed to pass from "same orbit" to "same canonical
representative": keys separate orbit elements, and `cycleMin` is constant on
orbits. -/

/-- `zwind_close` as a single equality of triples. -/
theorem zwind_eq (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) : rho^[120] f = f := by
  obtain ⟨h1, h2, h3⟩ := zwind_close f hf
  simp only [Prod.ext_iff, h1, h2, h3, and_self]

/-- Tail-recursive iteration of `rho`; kernel-friendly for the certificates
below (deep `Function.iterate` unrolling overflows the evaluator stack). -/
def rhoIter : ℕ → (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ)
  | 0, f => f
  | i + 1, f => rhoIter i (rho f)

theorem rhoIter_eq_iterate (i : ℕ) (f : ℕ × ℕ × ℤ) : rhoIter i f = rho^[i] f := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => rw [rhoIter, ih, Function.iterate_succ_apply]

theorem rhoIter_mem (i : ℕ) (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    rhoIter i f ∈ reducedForms := by
  rw [rhoIter_eq_iterate]
  exact rho_iter_mem i f hf

/-- Whole multiples of the period act trivially. -/
theorem rhoIter_mod_mul (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (k i : ℕ) :
    rhoIter (i + 120 * k) f = rhoIter i f := by
  rw [rhoIter_eq_iterate, rhoIter_eq_iterate]
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : i + 120 * (k + 1) = (i + 120 * k) + 120 := by ring
      rw [h1, Function.iterate_add_apply, zwind_eq f hf]
      exact ih

/-- Iteration count only matters modulo the period. -/
theorem rhoIter_mod (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) {i j : ℕ}
    (h : i % 120 = j % 120) : rhoIter i f = rhoIter j f := by
  rcases le_total i j with hij | hij
  · have hdvd : (j - i) % 120 = 0 := by omega
    have hk : j = i + 120 * ((j - i) / 120) := by
      have := Nat.div_add_mod (j - i) 120
      omega
    rw [hk]
    exact (rhoIter_mod_mul f hf ((j - i) / 120) i).symm
  · have hdvd : (i - j) % 120 = 0 := by omega
    have hk : i = j + 120 * ((i - j) / 120) := by
      have := Nat.div_add_mod (i - j) 120
      omega
    rw [hk]
    exact rhoIter_mod_mul f hf ((i - j) / 120) j

/-- First period of the orbit of `f`. -/
def orbitList (f : ℕ × ℕ × ℤ) : List (ℕ × ℕ × ℤ) :=
  (List.range 120).map (fun i => rhoIter i f)

/-- Orbit elements are reduced. -/
theorem orbitList_mem_reduced (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) {w : ℕ × ℕ × ℤ}
    (hw : w ∈ orbitList f) : w ∈ reducedForms := by
  simp only [orbitList, List.mem_map, List.mem_range] at hw
  obtain ⟨i, -, rfl⟩ := hw
  exact rhoIter_mem i f hf

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
/-- Certificate: within one period, equal keys force equal forms. -/
theorem key_return_cert :
    ∀ f ∈ reducedForms, ∀ i ∈ List.range 120,
      key (rhoIter i f) = key f → rhoIter i f = f := by
  decide +kernel

theorem key_return (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (i : ℕ) (hi : i < 120)
    (hkey : key (rho^[i] f) = key f) : rho^[i] f = f := by
  rw [← rhoIter_eq_iterate] at hkey ⊢
  exact key_return_cert f hf i (by simpa using hi) hkey

theorem rhoIter_add (m n : ℕ) (f : ℕ × ℕ × ℤ) :
    rhoIter (m + n) f = rhoIter n (rhoIter m f) := by
  rw [rhoIter_eq_iterate, rhoIter_eq_iterate, rhoIter_eq_iterate,
    Nat.add_comm m n, Function.iterate_add_apply]

/-- Keys separate the elements of an orbit. -/
theorem orbitList_key_inj (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms)
    {u v : ℕ × ℕ × ℤ} (hu : u ∈ orbitList f) (hv : v ∈ orbitList f)
    (hkey : key u = key v) : u = v := by
  simp only [orbitList, List.mem_map, List.mem_range] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hui : rhoIter i f ∈ reducedForms := rhoIter_mem i f hf
  rcases le_total i j with hij | hij
  · have hstep : rhoIter j f = rhoIter (j - i) (rhoIter i f) := by
      have h1 : rhoIter (i + (j - i)) f = rhoIter (j - i) (rhoIter i f) :=
        rhoIter_add i (j - i) f
      rwa [show i + (j - i) = j from by omega] at h1
    have hkey' : key (rhoIter (j - i) (rhoIter i f)) = key (rhoIter i f) := by
      rw [← hstep]
      exact hkey.symm
    have h1 : rhoIter (j - i) (rhoIter i f) = rhoIter i f :=
      key_return_cert (rhoIter i f) hui (j - i)
        (by simpa using show j - i < 120 from by omega) hkey'
    rw [h1] at hstep
    exact hstep.symm
  · have hstep : rhoIter i f = rhoIter (i - j) (rhoIter j f) := by
      have h1 : rhoIter (j + (i - j)) f = rhoIter (i - j) (rhoIter j f) :=
        rhoIter_add j (i - j) f
      rwa [show j + (i - j) = i from by omega] at h1
    have hkey' : key (rhoIter (i - j) (rhoIter j f)) = key (rhoIter j f) := by
      rw [← hstep]
      exact hkey
    have h1 : rhoIter (i - j) (rhoIter j f) = rhoIter j f :=
      key_return_cert (rhoIter j f) (rhoIter_mem j f hf) (i - j)
        (by simpa using show i - j < 120 from by omega) hkey'
    rw [h1] at hstep
    exact hstep

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
/-- Certificate: `cycleMin f` carries a minimal key on the orbit of `f`. -/
theorem cycleMin_key_le_cert :
    ∀ f ∈ reducedForms, ∀ w ∈ orbitList f, key (cycleMin f) ≤ key w := by
  decide +kernel

/-- Orbit elements arise from indices below 120. -/
theorem orbitList_mk (f : ℕ × ℕ × ℤ) {i : ℕ} (hi : i < 120) :
    rhoIter i f ∈ orbitList f := by
  refine List.mem_map_of_mem ?_
  simpa using hi

/-- The canonical representative of a reduced form agrees with that of any
element of its orbit. -/
theorem cycleMin_orbit_const (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (j : ℕ) :
    cycleMin (rhoIter j f) = cycleMin f := by
  have hg : rhoIter j f ∈ reducedForms := rhoIter_mem j f hf
  obtain ⟨m, -, hm⟩ := exists_rho_iter_cycleMin (rhoIter j f) hg
  have hm' : cycleMin (rhoIter j f) = rhoIter m (rhoIter j f) := by
    rw [← hm]
    simp only [← rhoIter_eq_iterate]
  obtain ⟨m', -, hmz⟩ := exists_rho_iter_cycleMin f hf
  have hm2 : cycleMin f = rhoIter m' f := by
    rw [← hmz]
    simp only [← rhoIter_eq_iterate]
  have hj120 : j % 120 < 120 := Nat.mod_lt _ (by norm_num : 0 < 120)
  have hm120 : m' % 120 < 120 := Nat.mod_lt _ (by norm_num : 0 < 120)
  have hcm_g_mem : cycleMin (rhoIter j f) ∈ orbitList f := by
    have hidx : (m + j) % 120 < 120 := Nat.mod_lt _ (by norm_num : 0 < 120)
    have hmod : rhoIter ((m + j) % 120) f = rhoIter (m + j) f :=
      rhoIter_mod f hf (by omega)
    have hprod : rhoIter (m + j) f = rhoIter m (rhoIter j f) := by
      rw [Nat.add_comm m j]
      exact rhoIter_add j m f
    rw [hm', ← hprod, ← hmod]
    exact orbitList_mk f hidx
  have hcm_f_mem : cycleMin f ∈ orbitList f := by
    have hmod : rhoIter (m' % 120) f = rhoIter m' f := rhoIter_mod f hf (by omega)
    rw [hm2, ← hmod]
    exact orbitList_mk f hm120
  have hjm : rhoIter j f = rhoIter (j % 120) f := rhoIter_mod f hf (by omega)
  have hf_rot : f = rhoIter ((120 - j % 120) % 120) (rhoIter j f) := by
    have hmod : rhoIter (j % 120 + (120 - j % 120) % 120) f = rhoIter 0 f :=
      rhoIter_mod f hf (by omega)
    have hadd : rhoIter 0 f = f := by
      rw [rhoIter_eq_iterate]
      simp
    have hrot : rhoIter ((120 - j % 120) % 120) (rhoIter (j % 120) f)
        = rhoIter (j % 120 + (120 - j % 120) % 120) f :=
      (rhoIter_add (j % 120) ((120 - j % 120) % 120) f).symm
    rw [hjm, hrot, hmod, hadd]
  have hcm_f_in_g : cycleMin f ∈ orbitList (rhoIter j f) := by
    have hidx : (m' % 120 + (120 - j % 120) % 120) % 120 < 120 :=
      Nat.mod_lt _ (by norm_num : 0 < 120)
    have hmod1 : rhoIter ((m' % 120 + (120 - j % 120) % 120) % 120) (rhoIter (j % 120) f)
        = rhoIter (j % 120 + ((m' % 120 + (120 - j % 120) % 120) % 120)) f :=
      (rhoIter_add (j % 120) ((m' % 120 + (120 - j % 120) % 120) % 120) f).symm
    have hmod2 : rhoIter (j % 120 + ((m' % 120 + (120 - j % 120) % 120) % 120)) f
        = rhoIter (m' % 120) f :=
      rhoIter_mod f hf (by omega)
    have hmod3 : rhoIter (m' % 120) f = rhoIter m' f := rhoIter_mod f hf (by omega)
    have hcm : cycleMin f = rhoIter (m' % 120) f := by
      rw [hm2, ← hmod3]
    rw [hcm, ← hmod2, ← hmod1, ← hjm]
    exact orbitList_mk (rhoIter j f) hidx
  have hle1 := cycleMin_key_le_cert f hf (cycleMin (rhoIter j f)) hcm_g_mem
  have hle2 := cycleMin_key_le_cert (rhoIter j f) hg (cycleMin f) hcm_f_in_g
  have hkeyeq : key (cycleMin (rhoIter j f)) = key (cycleMin f) :=
    le_antisymm hle2 hle1
  exact orbitList_key_inj f hf hcm_g_mem hcm_f_mem hkeyeq


/-- Cycle representatives are fixed points of `cycleMin`. -/
theorem cycleReps_fixed (r : {f : ℕ × ℕ × ℤ // f ∈ cycleReps}) : cycleMin r.1 = r.1 := by
  have hm : r.1 ∈ (reducedForms.map cycleMin).toFinset := r.2
  simp only [List.mem_toFinset, List.mem_map] at hm
  obtain ⟨h, hh, heq⟩ := hm
  rw [← heq]
  exact phi_c_roundtrip h hh

lemma repClass_injective : Function.Injective repClass := by
  intro r s hrs
  have hf := cycleReps_mem r
  have hg := cycleReps_mem s
  have hclass : classOfForm r.1 hf = classOfForm s.1 hg := hrs
  by_contra hne
  have hne1 : r.1 ≠ s.1 := fun hc => hne (Subtype.ext hc)
  have hmin : cycleMin r.1 ≠ cycleMin s.1 := by
    rw [cycleReps_fixed r, cycleReps_fixed s]
    exact hne1
  have hbb := no_bounded_generator_between_distinct_cycles r.1 r.2 s.1 s.2 hmin
  have hbt := hasBoundedGenerator_of_classEq r.1 s.1 hf hg hclass
  rw [hbt] at hbb
  exact Bool.noConfusion hbb

lemma classNumber_eq_64_unconditional : NumberField.classNumber F = 64 := by
  have h1 := classNumber_le_64
  have h2 : 64 ≤ NumberField.classNumber F := by
    rw [NumberField.classNumber]
    calc 64 = Fintype.card {f : ℕ × ℕ × ℤ // f ∈ cycleReps} := by
            rw [Fintype.card_coe, cycleReps_card]
      _ ≤ Fintype.card (ClassGroup (𝓞 F)) :=
            Fintype.card_le_of_injective repClass repClass_injective
  omega

lemma knr_unconditional :
    (∑ j : ZMod con, qcharR j *
      -(Real.log (2 * Real.sin (Real.pi * (j.val : ℝ) / (con : ℝ)))))
    = 2 * (((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048)) := by
  have hcn := classNumber_eq_64_unconditional
  have hknr := Imscribing.Millennium.StarkZetaFactorization.knr_from_class_number_formula hcn
  have hcplx :=
    Imscribing.Millennium.StarkDualLimit.sqrt_con_mul_L_one_eq_neg_log_sum
  have hre : (Real.sqrt (con : ℝ)) * (ZMod.LFunction qchar 1).re
      = (∑ j : ZMod con, qcharR j *
          -(Real.log (2 * Real.sin (Real.pi * (j.val : ℝ) / (con : ℝ))))) := by
    have hr := congrArg Complex.re hcplx
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hr
  have h64 : ((hField : ℕ) : ℝ) = 64 := by
    norm_num [SIC.D2048.Moduli.hilbert_class_degree, hField]
  calc (∑ j : ZMod con, qcharR j *
      -(Real.log (2 * Real.sin (Real.pi * (j.val : ℝ) / (con : ℝ)))))
      = Real.sqrt (con : ℝ) * (ZMod.LFunction qchar 1).re := hre.symm
    _ = 2 * 64 * Real.log (epsilonReal 2048) := hknr
    _ = 2 * (((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048)) := by rw [h64]; ring

end Imscribing.Millennium.StarkReducedIdealSameCycle

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.classNumber_eq_64_unconditional
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.cycleMin_key_le_cert
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.cycleMin_orbit_const
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.cycleReps_fixed
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.key_return
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.key_return_cert
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.knr_unconditional
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.orbitList_key_inj
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.orbitList_mem_reduced
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.orbitList_mk
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.repClass_injective
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.rhoIter_add
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.rhoIter_eq_iterate
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.rhoIter_mem
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.rhoIter_mod
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.rhoIter_mod_mul
#print axioms Imscribing.Millennium.StarkReducedIdealSameCycle.zwind_eq
