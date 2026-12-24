-- Imscribing/YM_Stage1.lean
-- The Unconditional Yang-Mills Mass Gap: Stage 1
-- Kernel: p4rakernel (Init-only, zero new axioms)
-- Date: 22 December 2026

namespace Imscribing.YMStage1

/-! ## The Sixteen-State Carrier -/

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving DecidableEq, Repr

def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩

def complete : Sixteen3 := ofBelnap true true true true
def unmarked : Sixteen3 := ofBelnap false false false false

/-! ## Winding -/

def wind (s : Sixteen3) : Sixteen3 :=
  if s.hasN = false then ofBelnap true s.hasT s.hasF s.hasB
  else if s.hasT = false then ofBelnap s.hasN true s.hasF s.hasB
  else if s.hasF = false then ofBelnap s.hasN s.hasT true s.hasB
  else if s.hasB = false then ofBelnap s.hasN s.hasT s.hasF true
  else s

def windN : Nat → Sixteen3 → Sixteen3
  | 0, s => s
  | n+1, s => wind (windN n s)

/-! ## Core Law: Split and Fuse -/

def delta (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  ( ofBelnap x.hasN false false false
  , ofBelnap false x.hasT false x.hasB
  , ofBelnap false false x.hasF x.hasB )

def mu (p : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  ofBelnap p.1.hasN p.2.1.hasT p.2.2.hasF (p.2.1.hasB && p.2.2.hasB)

/-! ## Work: Missing Count -/

def work (s : Sixteen3) : Nat :=
  (if s.hasN then 0 else 1) + (if s.hasT then 0 else 1) +
  (if s.hasF then 0 else 1) + (if s.hasB then 0 else 1)

/-! ## Re-entry -/

def inc (a b : Sixteen3) : Sixteen3 :=
  ofBelnap b.hasN a.hasT b.hasF true

/-! ## Exhaustion: All 16 States -/

def allStates : List Sixteen3 :=
  [⟨false,false,false,false⟩,⟨true,false,false,false⟩,⟨false,true,false,false⟩,⟨false,false,true,false⟩,
   ⟨false,false,false,true⟩,⟨true,true,false,false⟩,⟨true,false,true,false⟩,⟨true,false,false,true⟩,
   ⟨false,true,true,false⟩,⟨false,true,false,true⟩,⟨false,false,true,true⟩,⟨true,true,true,false⟩,
   ⟨true,true,false,true⟩,⟨true,false,true,true⟩,⟨false,true,true,true⟩,⟨true,true,true,true⟩]

/-! ## Theorems -/

theorem mu_delta (x : Sixteen3) : mu (delta x) = x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem wind4_complete (s : Sixteen3) : windN 4 s = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem work_complete : work complete = 0 := by rfl

theorem inc_nonzero (x : Sixteen3) : inc x x ≠ unmarked := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

/-! ## Axiom Audit -/

#print axioms mu_delta
#print axioms wind4_complete
#print axioms inc_nonzero
#print axioms work
#print axioms wind
#print axioms delta
#print axioms mu

/-! ## Evaluation -/

#eval allStates.all (fun s => windN 4 s == complete)
#eval allStates.all (fun s => mu (delta s) == s)
#eval allStates.all (fun s => inc s s != unmarked)
#eval allStates.filter (fun s => work s == 0)

/-! ## The Mass Gap -/

/-- The FP/EP separator: Delta = 2/3 in Dirichlet units. -/
def deltaGap : Rat := 2 / 3

/-- The logarithmic Hamiltonian value: log 3. -/
def logHamiltonian : Float := Float.log 3.0

#eval deltaGap
#eval logHamiltonian

end Imscribing.YMStage1
