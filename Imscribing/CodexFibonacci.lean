namespace CodexFibonacci

/-! 1. Belnap FOUR & Split–Fuse Retraction (`μ ∘ δ = id`) -/

inductive V where
  | N | T | F | B
  deriving DecidableEq, Repr

def V.fromEvidence : Bool → Bool → V
  | false, false => .N
  | true,  false => .T
  | false, true  => .F
  | true,  true  => .B

def V.bits : V → Bool × Bool
  | .N => (false, false)
  | .T => (true,  false)
  | .F => (false, true)
  | .B => (true,  true)

def V.join (a b : V) : V :=
  let (s1, r1) := a.bits
  let (s2, r2) := b.bits
  V.fromEvidence (s1 || s2) (r1 || r2)

def V.meet (a b : V) : V :=
  let (s1, r1) := a.bits
  let (s2, r2) := b.bits
  V.fromEvidence (s1 && s2) (r1 && r2)

def V.neg (a : V) : V :=
  let (s, r) := a.bits
  V.fromEvidence r s

def fsplit (v : V) : V × V := (v, v)
def ffuse (a b : V) : V := a.join b

theorem join_idem (a : V) : a.join a = a := by cases a <;> decide
theorem join_comm (a b : V) : a.join b = b.join a := by cases a <;> cases b <;> decide
theorem join_assoc (a b c : V) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem neg_involutive (a : V) : a.neg.neg = a := by cases a <;> decide
theorem contradiction_non_explosion :
    V.T.join V.F = V.B ∧ V.B ≠ V.T ∧ V.B ≠ V.F := by decide

theorem special_split_fuse_four (v : V) :
    let (a, b) := fsplit v
    ffuse a b = v := by
  cases v <;> decide

/-! 1b. Axiom-free Int order toolkit.
The core `Int` order lemmas in this toolchain are discharged by `simp`/`omega`
and therefore carry `propext`. These replicas are proved from transparent
definitions (`Int.le`, `Int.lt`, `subNatNat`, `NonNeg`) so the kernel checks
them against zero axioms. -/

private theorem intOfNatAddOne (n : Nat) : Int.ofNat n + 1 = Int.ofNat n.succ :=
  congrArg Int.ofNat (Nat.succ_eq_add_one n).symm

private theorem intLeDest {x y : Int} (h : x ≤ y) : ∃ n : Nat, y - x = Int.ofNat n :=
  Int.le.dest_sub h

private theorem intSubNatNatDest {m n a : Nat} (hS : Int.subNatNat m n = Int.ofNat a) :
    m - n = a := by
  have hS' : (match Nat.sub n m with
    | 0 => Int.ofNat (m - n)
    | Nat.succ k => Int.negSucc k) = Int.ofNat a := hS
  cases hm : Nat.sub n m with
  | zero =>
    rw [hm] at hS'
    exact Int.ofNat.inj hS'
  | succ k =>
    rw [hm] at hS'
    exact Int.noConfusion hS'

private theorem intSubNatNatLtFalse {m n a : Nat} (hlt : m < n)
    (hS : Int.subNatNat m n = Int.ofNat a) : False := by
  have hS' : (match Nat.sub n m with
    | 0 => Int.ofNat (m - n)
    | Nat.succ k => Int.negSucc k) = Int.ofNat a := hS
  cases hm : Nat.sub n m with
  | zero =>
    exact absurd hlt (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hm))
  | succ k =>
    rw [hm] at hS'
    exact Int.noConfusion hS'

private theorem intLeLtFalse {x y : Int} (hle : x ≤ y) (hlt : y < x) : False := by
  obtain ⟨a, ha⟩ := intLeDest hle
  obtain ⟨c, hc⟩ := intLeDest hlt
  cases x with
  | ofNat p =>
    cases y with
    | ofNat q =>
      cases p with
      | zero =>
        rw [intOfNatAddOne q] at hc
        exact Int.noConfusion hc
      | succ i =>
        have haS : Int.subNatNat q (Nat.succ i) = Int.ofNat a := ha
        cases Nat.lt_or_ge q (Nat.succ i) with
        | inl hlt' => exact intSubNatNatLtFalse hlt' haS
        | inr h1 =>
          rw [intOfNatAddOne q] at hc
          have hcS : Int.subNatNat (Nat.succ i) (Nat.succ q) = Int.ofNat c := hc
          cases Nat.lt_or_ge (Nat.succ i) (Nat.succ q) with
          | inl hlt' => exact intSubNatNatLtFalse hlt' hcS
          | inr h2 =>
            have hcE : Nat.succ i - Nat.succ q = c := intSubNatNatDest hcS
            rw [Nat.succ_sub_succ] at hcE
            exact Nat.not_succ_le_self i (Nat.le_trans h1 (Nat.le_of_succ_le_succ h2))
    | negSucc q =>
      cases p with
      | zero => cases hle
      | succ i => cases hle
  | negSucc p =>
    cases y with
    | ofNat q =>
      rw [intOfNatAddOne q] at hc
      exact Int.noConfusion hc
    | negSucc q =>
      have haS : Int.subNatNat (Nat.succ p) (Nat.succ q) = Int.ofNat a := ha
      cases Nat.lt_or_ge (Nat.succ p) (Nat.succ q) with
      | inl hlt' => exact intSubNatNatLtFalse hlt' haS
      | inr h1 =>
        cases q with
        | zero => exact Int.noConfusion hc
        | succ j =>
          have hcS : Int.subNatNat (Nat.succ j) (Nat.succ p) = Int.ofNat c := hc
          cases Nat.lt_or_ge (Nat.succ j) (Nat.succ p) with
          | inl hlt' => exact intSubNatNatLtFalse hlt' hcS
          | inr h2 =>
            have hcE : Nat.succ j - Nat.succ p = c := intSubNatNatDest hcS
            rw [Nat.succ_sub_succ] at hcE
            exact Nat.not_succ_le_self j
              (Nat.le_trans (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

private theorem intLeLtLeFalse {x y z : Int} (h1 : x ≤ y) (h2 : y < z) (h3 : z ≤ x) : False := by
  obtain ⟨a, ha⟩ := intLeDest h1
  obtain ⟨b, hb⟩ := intLeDest h2
  obtain ⟨c, hc⟩ := intLeDest h3
  cases x with
  | ofNat i =>
    cases y with
    | ofNat e =>
      cases z with
      | ofNat r =>
        cases i with
        | zero =>
          cases r with
          | zero =>
            rw [intOfNatAddOne e] at hb
            have hbS : Int.subNatNat 0 (Nat.succ e) = Int.ofNat b := hb
            cases Nat.lt_or_ge 0 (Nat.succ e) with
            | inl hlt' => exact intSubNatNatLtFalse hlt' hbS
            | inr hR => exact Nat.not_succ_le_zero e hR
          | succ j => cases hc
        | succ i' =>
          have haS : Int.subNatNat e (Nat.succ i') = Int.ofNat a := ha
          cases Nat.lt_or_ge e (Nat.succ i') with
          | inl hlt' => exact intSubNatNatLtFalse hlt' haS
          | inr hE =>
            rw [intOfNatAddOne e] at hb
            have hbS : Int.subNatNat r (Nat.succ e) = Int.ofNat b := hb
            cases Nat.lt_or_ge r (Nat.succ e) with
            | inl hlt' => exact intSubNatNatLtFalse hlt' hbS
            | inr hR =>
              cases r with
              | zero => exact Nat.not_succ_le_zero e hR
              | succ j =>
                have hcS : Int.subNatNat (Nat.succ i') (Nat.succ j) = Int.ofNat c := hc
                cases Nat.lt_or_ge (Nat.succ i') (Nat.succ j) with
                | inl hlt' => exact intSubNatNatLtFalse hlt' hcS
                | inr hC =>
                  have hcE : Nat.succ i' - Nat.succ j = c := intSubNatNatDest hcS
                  rw [Nat.succ_sub_succ] at hcE
                  exact Nat.not_succ_le_self i'
                    (Nat.le_trans hE
                      (Nat.le_trans (Nat.le_of_succ_le_succ hR) (Nat.le_of_succ_le_succ hC)))
      | negSucc q =>
        rw [intOfNatAddOne e] at hb
        exact Int.noConfusion hb
    | negSucc q =>
      cases i with
      | zero => cases ha
      | succ i' => cases ha
  | negSucc p =>
    cases z with
    | ofNat r =>
      cases r with
      | zero => cases hc
      | succ j => cases hc
    | negSucc r =>
      cases y with
      | ofNat e =>
        rw [intOfNatAddOne e] at hb
        exact Int.noConfusion hb
      | negSucc q =>
        have haS : Int.subNatNat (Nat.succ p) (Nat.succ q) = Int.ofNat a := ha
        cases Nat.lt_or_ge (Nat.succ p) (Nat.succ q) with
        | inl hlt' => exact intSubNatNatLtFalse hlt' haS
        | inr hA =>
          cases q with
          | zero => exact Int.noConfusion hb
          | succ j =>
            have hbS : Int.subNatNat (Nat.succ j) (Nat.succ r) = Int.ofNat b := hb
            cases Nat.lt_or_ge (Nat.succ j) (Nat.succ r) with
            | inl hlt' => exact intSubNatNatLtFalse hlt' hbS
            | inr hB =>
              have hcS : Int.subNatNat (Nat.succ r) (Nat.succ p) = Int.ofNat c := hc
              cases Nat.lt_or_ge (Nat.succ r) (Nat.succ p) with
              | inl hlt' => exact intSubNatNatLtFalse hlt' hcS
              | inr hC =>
                exact Nat.not_succ_le_self j
                  (Nat.le_trans (Nat.le_of_succ_le_succ hA)
                    (Nat.le_trans (Nat.le_of_succ_le_succ hC) (Nat.le_of_succ_le_succ hB)))

/-! 2. Section X: Numeric Thresholding Never Fabricates `B` (`eps < reject`) -/

def classifyScalar (x : Option Int) (eps reject : Int) : V :=
  match x with
  | none => .N
  | some v =>
      V.fromEvidence
        (match Int.decLe v eps with | isTrue _ => true | isFalse _ => false)
        (match Int.decLe reject v with | isTrue _ => true | isFalse _ => false)

theorem classifyScalar_ne_B (x : Option Int) {eps reject : Int} (h : eps < reject) :
    classifyScalar x eps reject ≠ .B := by
  cases x with
  | none => show V.N ≠ V.B; decide
  | some v =>
      rw [classifyScalar.eq_2]
      match Int.decLe v eps, Int.decLe reject v with
      | isTrue hle, isTrue hge => exact False.elim (intLeLtLeFalse hle h hge)
      | isTrue _, isFalse _ => show V.T ≠ V.B; decide
      | isFalse _, isTrue _ => show V.F ≠ V.B; decide
      | isFalse _, isFalse _ => show V.N ≠ V.B; decide

theorem classifyScalar_middle_band {v eps reject : Int} (h1 : eps < v) (h2 : v < reject) :
    classifyScalar (some v) eps reject = .N := by
  rw [classifyScalar.eq_2]
  match Int.decLe v eps, Int.decLe reject v with
  | isTrue hle, _ => exact False.elim (intLeLtFalse hle h1)
  | isFalse _, isTrue hge => exact False.elim (intLeLtFalse hge h2)
  | isFalse _, isFalse _ => show V.N = V.N; decide

/-! 3. Section XI: `FOUR × FOUR` CNOT / Mixed-Signature Residual & Crowley Class -/

structure CnotResidual where
  comp : V
  leak : V
  deriving DecidableEq, Repr

inductive Tier where
  | Terminal | UnresolvedLeak | Crowley | Contaminated
  | InconsistentGate | Failed | Unmeasured
  deriving DecidableEq, Repr

def CnotResidual.tier (r : CnotResidual) : Tier :=
  match r.comp, r.leak with
  | .T, .T => .Terminal
  | .T, .N => .UnresolvedLeak
  | .T, .B => .Crowley
  | .T, .F => .Contaminated
  | .B, _  => .InconsistentGate
  | .F, _  => .Failed
  | .N, _  => .Unmeasured

def CnotResidual.compose (a b : CnotResidual) : CnotResidual :=
  ⟨a.comp.join b.comp, a.leak.join b.leak⟩

def CnotResidual.fuse (a b : CnotResidual) : CnotResidual := a.compose b
def CnotResidual.split (r : CnotResidual) : CnotResidual × CnotResidual := (r, r)

theorem residual_special_closed (r : CnotResidual) :
    let (a, b) := r.split
    CnotResidual.fuse a b = r := by
  cases r with | mk c l => cases c <;> cases l <;> decide

theorem crowley_from_conflicting_arms :
    (CnotResidual.fuse ⟨.T, .T⟩ ⟨.T, .F⟩).tier = .Crowley := by decide

/-! 4. Sections IV & VI: IMASM 12-Op Protocols & Ouroboricity Crystal Addresses -/

inductive ImasmOp where
  | VINIT | TANCH | AFWD | AREV | CLINK | IMSCRIB
  | FSPLIT | FFUSE | EVALT | EVALF | ENGAGR | IFIX
  deriving DecidableEq, Repr

def allOps : List ImasmOp :=
  [ .VINIT, .TANCH, .AFWD, .AREV, .CLINK, .IMSCRIB,
    .FSPLIT, .FFUSE, .EVALT, .EVALF, .ENGAGR, .IFIX ]

def semiprimeProtocol : List ImasmOp :=
  [ .VINIT, .EVALT, .FSPLIT, .IMSCRIB, .EVALF, .ENGAGR,
    .FFUSE, .AFWD, .CLINK, .AREV, .IFIX, .TANCH ]

def primeProtocol : List ImasmOp :=
  [ .VINIT, .EVALT, .FSPLIT, .IMSCRIB, .AFWD, .CLINK,
    .EVALF, .AREV, .FFUSE, .ENGAGR, .IFIX, .TANCH ]

def isBoundedSplitFuse : List ImasmOp → Bool :=
  fun ops =>
    match ops with
    | [] => false
    | .VINIT :: rest => checkSplit rest false
    | .TANCH :: _ => false
    | .AFWD :: _ => false
    | .FFUSE :: _ => false
    | .AREV :: _ => false
    | .CLINK :: _ => false
    | .IMSCRIB :: _ => false
    | .FSPLIT :: _ => false
    | .EVALT :: _ => false
    | .EVALF :: _ => false
    | .ENGAGR :: _ => false
    | .IFIX :: _ => false
where
  checkSplit : List ImasmOp → Bool → Bool :=
    fun ops seenFuse =>
      match ops with
      | [] => false
      | .TANCH :: [] => seenFuse
      | .TANCH :: h :: rest => checkSplit (h :: rest) seenFuse
      | .FSPLIT :: rest =>
          match seenFuse with
          | false => checkFuse rest
          | true => checkSplit rest true
      | .FFUSE :: rest => checkSplit rest seenFuse
      | .VINIT :: rest => checkSplit rest seenFuse
      | .AFWD :: rest => checkSplit rest seenFuse
      | .AREV :: rest => checkSplit rest seenFuse
      | .CLINK :: rest => checkSplit rest seenFuse
      | .IMSCRIB :: rest => checkSplit rest seenFuse
      | .EVALT :: rest => checkSplit rest seenFuse
      | .EVALF :: rest => checkSplit rest seenFuse
      | .ENGAGR :: rest => checkSplit rest seenFuse
      | .IFIX :: rest => checkSplit rest seenFuse
  checkFuse : List ImasmOp → Bool :=
    fun ops =>
      match ops with
      | [] => false
      | .TANCH :: [] => false
      | .TANCH :: h :: rest => checkFuse (h :: rest)
      | .FFUSE :: rest => checkSplit rest true
      | .FSPLIT :: rest => checkFuse rest
      | .VINIT :: rest => checkFuse rest
      | .AFWD :: rest => checkFuse rest
      | .AREV :: rest => checkFuse rest
      | .CLINK :: rest => checkFuse rest
      | .IMSCRIB :: rest => checkFuse rest
      | .EVALT :: rest => checkFuse rest
      | .EVALF :: rest => checkFuse rest
      | .ENGAGR :: rest => checkFuse rest
      | .IFIX :: rest => checkFuse rest

def isComplete12 (p : List ImasmOp) : Bool :=
  p.length == 12 && allOps.all (fun op => p.contains op)

theorem protocols_valid :
    isComplete12 semiprimeProtocol = true ∧
    isComplete12 primeProtocol = true ∧
    isBoundedSplitFuse semiprimeProtocol = true ∧
    isBoundedSplitFuse primeProtocol = true := by
  decide

def codexStrides : List Nat := [4320000, 864000, 216000, 43200, 14400, 2880, 960, 240, 48, 12, 4, 1]

def encodeCoords : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, s :: ss => c * s + encodeCoords cs ss

theorem codex_tier_addresses :
    encodeCoords [3, 4, 3, 4, 2, 2, 2, 2, 1, 3, 2, 2] codexStrides = 17273854 ∧
    encodeCoords [0, 2, 3, 2, 2, 2, 1, 2, 1, 2, 2, 2] codexStrides = 2498482 ∧
    encodeCoords [2, 1, 2, 2, 0, 3, 1, 2, 2, 1, 2, 0] codexStrides = 10032596 ∧
    encodeCoords [1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0] codexStrides = 4331760 := by
  decide

#print axioms join_idem
#print axioms join_comm
#print axioms join_assoc
#print axioms neg_involutive
#print axioms contradiction_non_explosion
#print axioms special_split_fuse_four
#print axioms intOfNatAddOne
#print axioms intLeDest
#print axioms intSubNatNatDest
#print axioms intSubNatNatLtFalse
#print axioms intLeLtFalse
#print axioms intLeLtLeFalse
#print axioms classifyScalar_ne_B
#print axioms classifyScalar_middle_band
#print axioms residual_special_closed
#print axioms crowley_from_conflicting_arms
#print axioms protocols_valid
#print axioms codex_tier_addresses

end CodexFibonacci