#!/usr/bin/env python3
"""Rebuild StarkClassNumberCertificate.lean with the pure-Bool rfl method."""
import re, sys

PATH = '/home/mrnob0dy666/imsgct/absolute-shtuka-lean4/Imscribing/Millennium/StarkClassNumberCertificate.lean'
OUT  = '/home/mrnob0dy666/imsgct/absolute-shtuka-lean4/Imscribing/Millennium/StarkClassNumberCertificate.lean.new'

src = open(PATH, encoding='utf-8').read()
lines = src.split('\n')  # 0-indexed

# --- extract the 398 forms from the literal (0-indexed lines 31..130) ---
lit = '\n'.join(lines[31:131])
forms = re.findall(r'\((\d+), (\d+), (-\d+)\)', lit)
assert len(forms) == 398, f'expected 398 forms, got {len(forms)}'

chunks = [forms[i*20:(i+1)*20] for i in range(20)]
chunk_lines = []
for i, ch in enumerate(chunks):
    body = ', '.join(f'({a}, {b}, {c})' for a, b, c in ch)
    chunk_lines.append(f'private def rf{i} : List (ℕ × ℕ × ℤ) :=')
    chunk_lines.append(f'  [{body}]')
    chunk_lines.append('')
appended = ' ++ '.join(f'rf{i}' for i in range(20))
chunk_block = '\n'.join(chunk_lines) + f'def reducedForms : List (ℕ × ℕ × ℤ) :=\n  {appended}\n'

# --- cert_master statement (0-indexed lines 595..648, i.e. 1-indexed 596..649) ---
cm_stmt = '\n'.join(lines[595:649])
assert cm_stmt.startswith('theorem cert_master :'), cm_stmt[:60]

# --- the new consolidated section (replaces 0-indexed lines 402..776) ---
machinery = r'''/-! ### Consolidated kernel certificate (pure-Bool reflection)

Every finite fact about the reduced forms, their Gauss cycles, the winding
number, and the shift domain is discharged by a pure `Bool` evaluator checked
with `rfl`: the Lean kernel computes the full 398-form enumeration and every
derived fact without the native compiler, without `Decidable` proof-object
allocation, and with `ℕ` arithmetic only. The exported theorems below are
derived propositionally from those `rfl` facts, so no `Lean.ofReduceBool` or
`Lean.trustCompiler` axiom enters the footprint.
-/

/-- Bounded universal quantifier on `Bool`, evaluated by structural recursion. -/
private def allLt (N : ℕ) (f : ℕ → Bool) : Bool :=
  match N with
  | 0 => true
  | n + 1 => f n && allLt n f

private theorem allLt_true {N : ℕ} {f : ℕ → Bool} (h : allLt N f = true) :
    ∀ k < N, f k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- Natural-number deduplication used by the injectivity certificate: a `foldr`
    with a `Bool` membership guard, evaluated by `rfl`. -/
private def dedupNatBool (l : List ℕ) : List ℕ :=
  l.foldr (fun a acc => if acc.contains a then acc else a :: acc) []

private theorem dedupNatBool_cons (a : ℕ) (as : List ℕ) :
    dedupNatBool (a :: as) =
      if (dedupNatBool as).contains a then dedupNatBool as else a :: dedupNatBool as := rfl

private theorem mem_dedupNatBool (l : List ℕ) (x : ℕ) : x ∈ dedupNatBool l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNatBool]
  | cons a as ih =>
    rw [dedupNatBool_cons]
    by_cases h : (dedupNatBool as).contains a = true
    · rw [if_pos h]
      constructor
      · intro hx
        exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.contains_iff_mem.mp h
        · exact ih.mpr hx'
    · rw [if_neg h]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mp hx')
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mpr hx')

private theorem dedupNatBool_length_le (l : List ℕ) :
    (dedupNatBool l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupNatBool]
  | cons a as ih =>
    rw [dedupNatBool_cons, List.length_cons]
    by_cases h : (dedupNatBool as).contains a = true
    · rw [if_pos h]; exact ih
    · rw [if_neg h]
      simp only [List.length_cons]
      omega

private theorem nodup_of_dedupNatBool_len {ks : List ℕ}
    (h : (dedupNatBool ks).length = ks.length) : ks.Nodup := by
  induction ks with
  | nil => simp [dedupNatBool]
  | cons a as ih =>
    rw [dedupNatBool_cons, List.length_cons] at h
    by_cases hd : (dedupNatBool as).contains a = true
    · rw [if_pos hd] at h
      have hle := dedupNatBool_length_le as
      omega
    · rw [if_neg hd, List.length_cons, List.length_cons] at h
      refine List.nodup_cons.mpr ⟨?_, ih (by omega)⟩
      · intro hmem
        exact hd (List.contains_iff_mem.mpr ((mem_dedupNatBool as a).mpr hmem))

/-- Reduction of the bounded `ℤ`-divisibility hypothesis to a `ℕ`-modulus test. -/
private theorem dvd_to_nat_mod {a b : ℕ}
    (hdvd : (a : ℤ) ∣ (b : ℤ) ^ 2 + (b : ℤ) - 1047551) :
    (b * b + b) % a = 1047551 % a := by
  obtain ⟨q, hq⟩ := hdvd
  have h2 : (((b * b + b : ℕ) : ℤ)) = (((1047551 : ℕ) : ℤ)) + (((a : ℕ) : ℤ)) * q := by
    push_cast
    linear_combination hq
  have h1 : ((((b * b + b) % a : ℕ) : ℤ)) = (((1047551 % a : ℕ) : ℤ)) := by
    have h3 : ((((b * b + b : ℕ) : ℤ)) % (((a : ℕ) : ℤ))) =
        ((((1047551 : ℕ) : ℤ)) % (((a : ℕ) : ℤ))) := by
      rw [h2, Int.add_mul_emod_self_left]
    rw [← Int.natCast_mod, ← Int.natCast_mod] at h3
    exact h3
  exact Int.ofNat_inj.1 h1

/-- Per-`a` shift check: for every `b < a` with `b² + b ≡ 1047551 (mod a)`, the
    shifted form lies in the certificate list and its declared shift amount is
    correct. Pure `Bool`, evaluated by `rfl`. -/
private def checkShiftForA (a : ℕ) : Bool :=
  if a == 0 then true
  else allLt a fun b =>
    if (b * b + b) % a != 1047551 % a then true
    else
      reducedForms.contains (formShift a b) &&
        (((formShift a b).2.1 / 2 : ℕ) : ℤ) == (b : ℤ) + (a : ℤ) * shiftK a b

private theorem checkShift_ok : allLt 1024 checkShiftForA = true := rfl

/-- The bounded walk: first index `k ≥ acc` with `(rho^[k - acc]) cur = target`,
    or `none` after `rem` steps. Pure structural recursion. -/
private def hitStep (cur target : ℕ × ℕ × ℤ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | rem + 1, acc => if cur = target then some acc else hitStep (rho cur) target rem (acc + 1)

private theorem hitStep_spec {cur target : ℕ × ℕ × ℤ} :
    ∀ (rem acc k : ℕ), hitStep cur target rem acc = some k →
      acc ≤ k ∧ k < acc + rem ∧ (rho^[k - acc]) cur = target := by
  intro rem
  induction rem with
  | zero =>
    intro acc k h
    simp only [hitStep] at h
    exact absurd h (by simp)
  | succ n ih =>
    intro acc k h
    simp only [hitStep] at h
    by_cases heq : cur = target
    · rw [if_pos heq] at h
      simp at h
      subst h
      exact ⟨le_refl _, by omega, by simp [heq]⟩
    · rw [if_neg heq] at h
      obtain ⟨h1, h2, h3⟩ := ih (acc + 1) k h
      refine ⟨by omega, by omega, ?_⟩
      have hsub : k - acc = (k - (acc + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
      exact h3

/-- One-dimensional cycle check: the Gauss cycle of `f` closes with period
    `p ≤ 120` at its canonical representative, and `f` sits at offset `k < p`. -/
private def checkCycle1D (f : ℕ × ℕ × ℤ) : Bool :=
  match hitStep (rho (cycleMin f)) (cycleMin f) 120 1, hitStep (cycleMin f) f 120 0 with
  | some p, some k => k < p && p <= 120
  | _, _ => false

private theorem checkCycle1D_spec {f : ℕ × ℕ × ℤ} (h : checkCycle1D f = true) :
    ∃ p k : ℕ, hitStep (rho (cycleMin f)) (cycleMin f) 120 1 = some p ∧
      hitStep (cycleMin f) f 120 0 = some k ∧ k < p ∧ p ≤ 120 := by
  unfold checkCycle1D at h
  revert h
  generalize hh1 : hitStep (rho (cycleMin f)) (cycleMin f) 120 1 = o1
  generalize hh2 : hitStep (cycleMin f) f 120 0 = o2
  intro h
  cases o1 with
  | none => exact absurd h (by simp)
  | some per =>
    cases o2 with
    | none => exact absurd h (by simp)
    | some off =>
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
      exact ⟨per, off, hh1, hh2, h.1, h.2⟩

/-- Linear MOAT_CROSS fact: every reduced form's Gauss cycle closes at its
    canonical representative with period `p ≤ 120`. Checked by `rfl`. -/
private theorem moat_cross_1d : reducedForms.all checkCycle1D = true := rfl

private theorem cert_natAbs_pos_b : reducedForms.all (fun f => f.2.2.natAbs != 0) = true := rfl

private theorem cert_leading_pos_b : reducedForms.all (fun f => f.1 != 0) = true := rfl

private theorem cert_holobound_b : reducedForms.all (fun f => f.1 < D.sqrt) = true := rfl

private theorem cert_parity_b : reducedForms.all (fun f => f.2.1 % 2 == 1) = true := rfl

private theorem cert_rho_mem_b :
    reducedForms.all (fun f => reducedForms.contains (rho f)) = true := rfl

private theorem cert_cycleMin_mem_b :
    reducedForms.all (fun f => reducedForms.contains (cycleMin f)) = true := rfl

private theorem cert_cycleMin_fix_b :
    reducedForms.all (fun f => cycleMin (cycleMin f) == cycleMin f) = true := rfl

private theorem cert_zwind_b : reducedForms.all (fun f =>
    ((rho^[120] f).1 == f.1) && ((rho^[120] f).2.1 == f.2.1) &&
      ((rho^[120] f).2.2 == f.2.2)) = true := rfl

private theorem cert_beta_b : reducedForms.all (fun f =>
    2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) ==
      (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ)) = true := rfl

private theorem cert_alpha0_b : reducedForms.all (fun f =>
    (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 == (0 : ℤ)) = true := rfl

private theorem cert_alpha1_b : reducedForms.all (fun f =>
    (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 ==
      2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) = true := rfl

private theorem cert_alpha0i_b : reducedForms.all (fun f =>
    (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 == (0 : ℤ)) = true := rfl

private theorem cert_alpha1i_b : reducedForms.all (fun f =>
    (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 == (0 : ℤ)) = true := rfl

private theorem cert_k_ediv_b : reducedForms.all (fun f =>
    (f.2.1 : ℤ) / 2 == ((f.2.1 / 2 : ℕ) : ℤ)) = true := rfl

private theorem cert_k_twice_b : reducedForms.all (fun f =>
    ((f.2.1 / 2 : ℕ) : ℤ) * 2 == (f.2.1 : ℤ) - 1) = true := rfl

private theorem cert_k_const_b : reducedForms.all (fun f =>
    (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
      (((f.2.1 / 2 : ℕ) : ℤ) + 1) == -(f.1 : ℤ) * (f.2.2 : ℤ)) = true := rfl

private theorem cert_disc_b : reducedForms.all (fun f =>
    (f.2.1 : ℤ) ^ 2 - (D : ℤ) == -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) = true := rfl

private theorem cert_rho_mod_b : reducedForms.all (fun f =>
    (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) == 0) = true := rfl

private theorem cert_qrho_b : reducedForms.all (fun f =>
    qRho f == toQForm (rho f)) = true := rfl

private theorem cert_s : s = Nat.sqrt D := rfl

private theorem cert_len : reducedForms.length = 398 := rfl

private theorem cert_cycles : (dedupN (reducedForms.map cycleMin)).length = 64 := rfl

private theorem cert_natAbs_pos : ∀ f ∈ reducedForms, 0 < f.2.2.natAbs := fun f hf =>
  Nat.pos_of_ne_zero (bne_iff_ne.mp (List.all_eq_true.mp cert_natAbs_pos_b f hf))

private theorem cert_leading_pos : ∀ f ∈ reducedForms, 0 < f.1 := fun f hf =>
  Nat.pos_of_ne_zero (bne_iff_ne.mp (List.all_eq_true.mp cert_leading_pos_b f hf))

private theorem cert_holobound : ∀ f ∈ reducedForms, f.1 < D.sqrt := fun f hf =>
  decide_eq_true_eq.mp (List.all_eq_true.mp cert_holobound_b f hf)

private theorem cert_parity : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_parity_b f hf)

private theorem cert_rho_mem : ∀ f ∈ reducedForms, rho f ∈ reducedForms := fun f hf =>
  List.contains_iff_mem.mp (List.all_eq_true.mp cert_rho_mem_b f hf)

private theorem cert_cycleMin_mem : ∀ f ∈ reducedForms, cycleMin f ∈ reducedForms := fun f hf =>
  List.contains_iff_mem.mp (List.all_eq_true.mp cert_cycleMin_mem_b f hf)

private theorem cert_cycleMin_fix : ∀ f ∈ reducedForms,
    cycleMin (cycleMin f) = cycleMin f := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_cycleMin_fix_b f hf)

private theorem cert_zwind : ∀ f ∈ reducedForms,
    ((rho^[120]) f).1 = f.1 ∧ ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := by
  intro f hf
  obtain ⟨h1, h2, h3⟩ := by
    have h := List.all_eq_true.mp cert_zwind_b f hf
    rw [Bool.and_eq_true] at h
    obtain ⟨h12, h3⟩ := h
    rw [Bool.and_eq_true] at h12
    exact ⟨h12.1, h12.2, h3⟩
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3⟩

private theorem cert_beta : ∀ f ∈ reducedForms,
    2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) =
      (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_beta_b f hf)

private theorem cert_alpha0 : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha0_b f hf)

private theorem cert_alpha1 : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 =
      2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha1_b f hf)

private theorem cert_alpha0i : ∀ f ∈ reducedForms,
    (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha0i_b f hf)

private theorem cert_alpha1i : ∀ f ∈ reducedForms,
    (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha1i_b f hf)

private theorem cert_k_ediv : ∀ f ∈ reducedForms,
    (f.2.1 : ℤ) / 2 = ((f.2.1 / 2 : ℕ) : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_k_ediv_b f hf)

private theorem cert_k_twice : ∀ f ∈ reducedForms,
    ((f.2.1 / 2 : ℕ) : ℤ) * 2 = (f.2.1 : ℤ) - 1 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_k_twice_b f hf)

private theorem cert_k_const : ∀ f ∈ reducedForms,
    (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
      (((f.2.1 / 2 : ℕ) : ℤ) + 1) = -(f.1 : ℤ) * (f.2.2 : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_k_const_b f hf)

private theorem cert_disc : ∀ f ∈ reducedForms,
    (f.2.1 : ℤ) ^ 2 - (D : ℤ) = -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_disc_b f hf)

private theorem cert_rho_mod : ∀ f ∈ reducedForms,
    (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_rho_mod_b f hf)

private theorem cert_qrho : ∀ f ∈ reducedForms, qRho f = toQForm (rho f) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_qrho_b f hf)

private theorem key_nodup : (reducedForms.map key).Nodup := by
  have hlen : (dedupNatBool (reducedForms.map key)).length =
      (reducedForms.map key).length := rfl
  exact nodup_of_dedupNatBool_len hlen

private theorem key_inj_cert :
    ∀ f ∈ reducedForms, ∀ g ∈ reducedForms, key f = key g → f = g := by
  intro f hf g hg hkey
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
  have hmi : (reducedForms.map key).get ⟨i, by omega⟩ = key f := by
    rw [List.getElem_map]
    rw [hfi]
  have hmj : (reducedForms.map key).get ⟨j, by omega⟩ = key g := by
    rw [List.getElem_map]
    rw [hgj]
  have hij : i = j :=
    congrArg Fin.val ((List.Nodup.get_inj_iff key_nodup).mp (by rw [hmi, hmj, hkey]))
  subst hij
  exact hfi.trans hgj.symm

private theorem shift_mem_cert :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
        formShift a.val b.val ∈ reducedForms := by
  intro a b ha hb hdvd
  have hA := allLt_true (N := 1024) (f := checkShiftForA) checkShift_ok a.val
    (by have := a.isLt; omega)
  rw [checkShiftForA] at hA
  rw [if_neg (show ¬((a.val == 0) = true) from by
    intro hcon
    exact ha (beq_iff_eq.mp hcon))] at hA
  have hB := allLt_true hA b.val hb
  simp only [] at hB
  rw [if_neg (show ¬((((b.val * b.val + b.val) % a.val) != (1047551 % a.val)) = true) from by
    rw [bne_iff_ne]
    intro hne
    exact hne (dvd_to_nat_mod hdvd))] at hB
  exact List.contains_iff_mem.mp (Bool.and_eq_true.mp hB).1

private theorem shift_eq_cert :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
        ((formShift a.val b.val).2.1 / 2 : ℕ) =
          (b.val : ℤ) + (a.val : ℤ) * shiftK a.val b.val := by
  intro a b ha hb hdvd
  have hA := allLt_true (N := 1024) (f := checkShiftForA) checkShift_ok a.val
    (by have := a.isLt; omega)
  rw [checkShiftForA] at hA
  rw [if_neg (show ¬((a.val == 0) = true) from by
    intro hcon
    exact ha (beq_iff_eq.mp hcon))] at hA
  have hB := allLt_true hA b.val hb
  simp only [] at hB
  rw [if_neg (show ¬((((b.val * b.val + b.val) % a.val) != (1047551 % a.val)) = true) from by
    rw [bne_iff_ne]
    intro hne
    exact hne (dvd_to_nat_mod hdvd))] at hB
  exact beq_iff_eq.mp (Bool.and_eq_true.mp hB).2

'''

cert_proof = '''  := ⟨cert_s,
   ⟨cert_len,
    ⟨cert_cycles,
     ⟨cert_natAbs_pos,
      ⟨cert_leading_pos,
       ⟨cert_holobound,
        ⟨cert_parity,
         ⟨cert_rho_mem,
          ⟨cert_cycleMin_mem,
           ⟨cert_cycleMin_fix,
            ⟨cert_zwind,
             ⟨cert_beta,
              ⟨cert_alpha0,
               ⟨cert_alpha1,
                ⟨cert_alpha0i,
                 ⟨cert_alpha1i,
                  ⟨cert_k_ediv,
                   ⟨cert_k_twice,
                    ⟨cert_k_const,
                     ⟨cert_disc,
                      ⟨cert_rho_mod,
                       ⟨cert_qrho,
                        ⟨key_inj_cert,
                         ⟨shift_mem_cert, shift_eq_cert⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
'''

moat = r'''/-- MOAT_CROSS (𐑥): same cycle means a pure winding, with no transverse meet. -/
theorem moat_cross : reducedForms.all (fun f =>
    reducedForms.all (fun g => decide
      (cycleMin f = cycleMin g → ∃ n : ℕ, n ≤ 120 ∧ (rho^[n]) f = g))) = true := by
  have h1d := moat_cross_1d
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro g hg
  simp only [decide_eq_true_iff]
  intro hcon
  obtain ⟨p, kf, hh1f, hh2f, hkfl, hple⟩ := checkCycle1D_spec (List.all_eq_true.mp h1d f hf)
  obtain ⟨p', kg, hh1g, hh2g, hkgl, _⟩ := checkCycle1D_spec (List.all_eq_true.mp h1d g hg)
  rw [← hcon] at hh1g hh2g
  have hpe : p' = p := Option.some.inj (hh1g.symm.trans hh1f)
  subst hpe
  obtain ⟨hp1, _, hstep⟩ := hitStep_spec 120 1 p hh1f
  obtain ⟨_, _, hstepf⟩ := hitStep_spec 120 0 kf hh2f
  obtain ⟨_, _, hstepg⟩ := hitStep_spec 120 0 kg hh2g
  have hstepf' : (rho^[kf]) (cycleMin f) = f := by
    have h0 : kf - 0 = kf := by omega
    rw [h0]; exact hstepf
  have hstepg' : (rho^[kg]) (cycleMin f) = g := by
    have h0 : kg - 0 = kg := by omega
    rw [h0]; exact hstepg
  have hperiod : (rho^[p]) (cycleMin f) = cycleMin f := by
    have he : p = (p - 1) + 1 := by omega
    rw [he, Function.iterate_add_apply, Function.iterate_one]
    exact hstep
  rcases Nat.le_total kf kg with hle | hlt
  · refine ⟨kg - kf, by omega, ?_⟩
    rw [← hstepf']
    have hsplit : (kg - kf) + kf = kg := by omega
    rw [← Function.iterate_add_apply, hsplit]
    exact hstepg'
  · refine ⟨p - kf + kg, by omega, ?_⟩
    rw [← hstepf']
    have hsplit : p - kf + kg = kg + (p - kf) := by omega
    rw [hsplit, Function.iterate_add_apply]
    have hinner : (rho^[p - kf]) ((rho^[kf]) (cycleMin f)) = cycleMin f := by
      rw [← Function.iterate_add_apply]
      have hsplit2 : (p - kf) + kf = p := by omega
      rw [hsplit2]
      exact hperiod
    rw [hinner]
    exact hstepg'

/-- MOAT_BRIDGE_TYPE (𐑳): distinct cycles carry distinct type indices. -/
theorem moat_bridge_type : reducedForms.all (fun f =>
    reducedForms.all (fun g => decide
      (cycleMin f ≠ cycleMin g → key (cycleMin f) ≠ key (cycleMin g)))) = true := by
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro g hg
  simp only [decide_eq_true_iff]
  intro hne hkey
  exact hne (key_inj_cert _ (phi_c_cycleMin_mem f hf) _ (phi_c_cycleMin_mem g hg) hkey)
'''

# --- assemble ---
head = '\n'.join(lines[0:31])            # through the reducedForms docstring (1-indexed 1..31)
mid  = '\n'.join(lines[131:203])         # 1-indexed 132..203: key .. nodup_dedupN
tail1 = '\n'.join(lines[243:402])        # 1-indexed 244..402: formClassNumber .. formShift+blanks
tail2 = '\n'.join(lines[776:])           # 1-indexed 777..: qRho doc .. EOF

assert lines[131].startswith('def key'), lines[131]
assert 'formClassNumber' in tail1
assert tail2.startswith('/-- On the enumerated reduced forms, qRho'), tail2[:50]

new = (head + '\n' + chunk_block + '\n' + mid + '\n' + tail1 + '\n'
       + machinery + cm_stmt + '\n' + cert_proof + '\n' + moat + '\n' + tail2)

open(OUT, 'w', encoding='utf-8').write(new)
print('wrote', OUT, len(new), 'bytes,', new.count('\n'), 'lines')
