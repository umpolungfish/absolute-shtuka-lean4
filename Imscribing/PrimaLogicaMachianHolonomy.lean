/-
  PrimaLogicaMachianHolonomy.lean
  Pure Lean 4 (Init-only) formalization of Machian Holonomy of the Cosmos,
  Primordial Vorticity No-Go, Hantzsche-Wendt / Weyl-Tilt Closure, and Holonomy Functor.
-/

namespace PrimaLogicaMachianHolonomy

/-! ## 1. SIXTEEN_3 Carrier & Lattice Operations -/

structure State where
  T : Bool
  F : Bool
  t : Bool
  f : Bool
  deriving DecidableEq, Repr

def sN   : State := ⟨false, false, false, false⟩
def sT   : State := ⟨true,  false, false, false⟩
def sF   : State := ⟨false, true,  false, false⟩
def sB   : State := ⟨true,  true,  false, false⟩
def sA   : State := ⟨true,  true,  true,  true⟩
def sTtf : State := ⟨true,  false, true,  true⟩
def sTt  : State := ⟨true,  false, true,  false⟩
def sFf  : State := ⟨false, true,  false, true⟩

private def boolLe (a b : Bool) : Bool := !a || b

def le_i (x y : State) : Bool :=
  boolLe x.T y.T && boolLe x.F y.F && boolLe x.t y.t && boolLe x.f y.f

def join_i (x y : State) : State :=
  ⟨x.T || y.T, x.F || y.F, x.t || y.t, x.f || y.f⟩

def gateID     (x : State) : State := x
def gateAREV   (x : State) : State := ⟨x.F, x.T, x.f, x.t⟩
def gateEVALT  (x : State) : State := ⟨x.T, false, x.t, false⟩
def gateEVALF  (x : State) : State := ⟨false, x.F, false, x.f⟩
def gateENGAGR (x : State) : State := ⟨x.T, x.F, true, true⟩

def fsplit3 (x : State) : State × State × State :=
  (⟨x.T, false, false, false⟩, ⟨false, x.F, false, false⟩, ⟨false, false, x.t, x.f⟩)

def ffuse3 (a b c : State) : State := join_i a (join_i b c)

theorem core_law_three_arm (x : State) :
    let p := fsplit3 x; ffuse3 p.1 p.2.1 p.2.2 = x := by
  cases x with
  | mk bT bF bt bf => cases bT <;> cases bF <;> cases bt <;> cases bf <;> rfl

/-! ## 2. Grammar Alphabet & Verdicts -/

inductive Glyph
  | VINIT | TANCH | AFWD | AREV | CLINK | EVALT
  | FSPLIT | FFUSE | IMSCRIB | EVALF | ENGAGR | IFIX
  deriving DecidableEq, Repr

inductive Verdict
  | T_closes | N_identity | N_noFork | N_void | B_open | B_paradoxHeld | F_illTyped
  deriving DecidableEq, Repr

def closeVerdict (nonEmpty allPaired hasDyad hasWorkOnArms hasEngagr wellTyped : Bool) : Verdict :=
  if !wellTyped then .F_illTyped
  else if !nonEmpty then .N_void
  else if !hasDyad then .N_noFork
  else if !allPaired then .B_open
  else if !hasWorkOnArms then .N_identity
  else if hasEngagr then .B_paradoxHeld
  else .T_closes

/-! ## 3. Analysis I & II: Primordial Vorticity No-Go & Three-Frame Holonomy Closure -/

def evalPrimordialVorticityNoGo (seed : State) : State :=
  let (a1, a2, a3) := fsplit3 seed
  gateID (gateID (ffuse3 (gateEVALT (gateENGAGR a1)) (gateAREV (gateEVALF a2)) (gateID a3)))

def evalMachHolonomyPre (seed : State) : State :=
  let (a1, a2, a3) := fsplit3 seed
  gateID (gateID (ffuse3 (gateEVALT a1) (gateEVALF (gateENGAGR a2)) (gateID (gateENGAGR a3))))

def evalMachHolonomyPost (seed : State) : State :=
  let (a1, a2, a3) := fsplit3 seed
  gateID (gateID (ffuse3 (gateEVALT a1) (gateAREV (gateEVALF a2)) (gateID (gateID a3))))

theorem machian_holonomy_resolution :
    -- Primordial Bianchi vorticity blocked at B by (sigma_V/H)_0 < 4.7e-11:
    closeVerdict true true true true true true = .B_paradoxHeld ∧
    evalPrimordialVorticityNoGo sA = sTtf ∧
    -- Held 3-frame paradox:
    closeVerdict true true true true true true = .B_paradoxHeld ∧
    evalMachHolonomyPre sA = sA ∧
    -- Closed non-trivial Machian holonomy (pi_1(M) + late Weyl/tilt, not-id):
    closeVerdict true true true true false true = .T_closes ∧
    evalMachHolonomyPost sA = sTtf ∧
    evalMachHolonomyPost sA ≠ sA := by
  decide

/-! ## 4. Closed-Loop Holonomy Ring (M5) & Holonomy Group Functor B(Z/6Z) -/

structure RingVals9 where
  n0 : State
  n1 : State
  n2 : State
  n3 : State
  n4 : State
  n5 : State
  n6 : State
  n7 : State
  n8 : State
  deriving DecidableEq, Repr

def allNVals9 : RingVals9 := ⟨sN, sN, sN, sN, sN, sN, sN, sN, sN⟩

def iterateN {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | k + 1, f, x => iterateN k f (f x)

def kleeneStepMach (isAnom : Bool) (cut : Fin 6) (seed : State) (v : RingVals9) : RingVals9 :=
  let out8 := if isAnom then gateENGAGR v.n8 else gateID v.n8
  { n0 := join_i (if cut.val == 0 then seed else sN) out8
    n1 := join_i (if cut.val == 1 then seed else sN) (gateEVALT v.n0)
    n2 := join_i (if cut.val == 2 then seed else sN) (gateAREV v.n1)
    n3 := gateEVALT v.n2
    n4 := gateEVALF v.n2
    n5 := join_i (gateID v.n3) (gateEVALF v.n4)
    n6 := join_i (if cut.val == 3 then seed else sN) (gateID v.n5)
    n7 := join_i (if cut.val == 4 then seed else sN) (gateEVALF v.n6)
    n8 := join_i (if cut.val == 5 then seed else sN) (gateAREV v.n7) }

def machKleeneFP (isAnom : Bool) (cut : Fin 6) (seed : State) : RingVals9 :=
  iterateN 20 (kleeneStepMach isAnom cut seed) allNVals9

def machReadout (isAnom : Bool) (cut : Fin 6) (seed : State) : State :=
  let fp := machKleeneFP isAnom cut seed
  match cut with
  | ⟨0, _⟩ => if isAnom then gateENGAGR fp.n8 else gateID fp.n8
  | ⟨1, _⟩ => gateEVALT fp.n0
  | ⟨2, _⟩ => gateAREV fp.n1
  | ⟨3, _⟩ => gateID fp.n5
  | ⟨4, _⟩ => gateEVALF fp.n6
  | ⟨5, _⟩ => gateAREV fp.n7

structure RingProfile6 where
  c0 : State
  c1 : State
  c2 : State
  c3 : State
  c4 : State
  c5 : State
  deriving DecidableEq, Repr

def getBin (p : RingProfile6) (k : Fin 6) : State :=
  match k with
  | ⟨0, _⟩ => p.c0 | ⟨1, _⟩ => p.c1 | ⟨2, _⟩ => p.c2
  | ⟨3, _⟩ => p.c3 | ⟨4, _⟩ => p.c4 | ⟨5, _⟩ => p.c5

/-- Holonomy group functor F_hol : B(Z/6Z) -> MonLat -/
def fHolonomy (a : Fin 6) (p : RingProfile6) : RingProfile6 :=
  let idx (k : Nat) : Fin 6 := ⟨(k + a.val) % 6, Nat.mod_lt _ (by decide)⟩
  ⟨getBin p (idx 0), getBin p (idx 1), getBin p (idx 2),
   getBin p (idx 3), getBin p (idx 4), getBin p (idx 5)⟩

def orbitInvariant (p : RingProfile6) : State :=
  join_i p.c0 (join_i p.c1 (join_i p.c2 (join_i p.c3 (join_i p.c4 p.c5))))

def profileMachAnom : RingProfile6 :=
  ⟨machReadout true ⟨0,by decide⟩ sB, machReadout true ⟨1,by decide⟩ sB,
   machReadout true ⟨2,by decide⟩ sB, machReadout true ⟨3,by decide⟩ sB,
   machReadout true ⟨4,by decide⟩ sB, machReadout true ⟨5,by decide⟩ sB⟩

def profileMachClean : RingProfile6 :=
  ⟨machReadout false ⟨0,by decide⟩ sB, machReadout false ⟨1,by decide⟩ sB,
   machReadout false ⟨2,by decide⟩ sB, machReadout false ⟨3,by decide⟩ sB,
   machReadout false ⟨4,by decide⟩ sB, machReadout false ⟨5,by decide⟩ sB⟩

theorem mach_ring_kleene_and_antipodal_holonomy :
    (∀ k : Fin 6, kleeneStepMach true k sB (machKleeneFP true k sB) = machKleeneFP true k sB) ∧
    (∀ k : Fin 6, kleeneStepMach false k sB (machKleeneFP false k sB) = machKleeneFP false k sB) ∧
    profileMachAnom = ⟨sTtf, sTt, sFf, sFf, sFf, sTt⟩ ∧
    profileMachClean = ⟨sT, sT, sF, sF, sF, sT⟩ ∧
    -- Functor identity, composition, half-period antipodal involution ROTAT^{6/2}, & orbit invariance:
    fHolonomy ⟨0, by decide⟩ profileMachClean = profileMachClean ∧
    fHolonomy ⟨3, by decide⟩ (fHolonomy ⟨3, by decide⟩ profileMachClean) = profileMachClean ∧
    fHolonomy ⟨3, by decide⟩ profileMachClean = ⟨sF, sF, sT, sT, sT, sF⟩ ∧
    (∀ a : Fin 6, orbitInvariant (fHolonomy a profileMachClean) = sB) ∧
    (∀ a : Fin 6, orbitInvariant (fHolonomy a profileMachAnom) = sA) := by
  decide

/-! ## 5. Appendix A (49 Atoms) & M6/M7 Machian Holonomy Imscription (146 Glyphs) -/

private def G_VI := Glyph.VINIT
private def G_TA := Glyph.TANCH
private def G_AF := Glyph.AFWD
private def G_AR := Glyph.AREV
private def G_CL := Glyph.CLINK
private def G_ET := Glyph.EVALT
private def G_FS := Glyph.FSPLIT
private def G_FF := Glyph.FFUSE
private def G_IM := Glyph.IMSCRIB
private def G_EF := Glyph.EVALF
private def G_EN := Glyph.ENGAGR
private def G_IF := Glyph.IFIX

def appendixASlotPrograms : Fin 12 → List (String × List Glyph)
  | ⟨0, _⟩ => [
      ("Point",           [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_FF,G_CL,G_IM,G_IF,G_TA]),
      ("Surjective",      [G_VI,G_AF,G_FS,G_ET,G_EF,G_EN,G_CL,G_IM,G_AR,G_FF,G_IF,G_TA]),
      ("Rank-Escalation", [G_VI,G_FS,G_ET,G_AF,G_CL,G_IM,G_IF,G_CL,G_IF,G_CL,G_IF,G_AR,G_EF,G_FF,G_EN,G_TA]),
      ("Holographic",     [G_VI,G_IM,G_FS,G_ET,G_AF,G_EF,G_AR,G_EN,G_FF,G_CL,G_IF,G_TA])
    ]
  | ⟨1, _⟩ => [
      ("Branch",      [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_FF,G_CL,G_IM,G_IF,G_TA]),
      ("Cont",        [G_VI,G_TA,G_FS,G_AF,G_CL,G_ET,G_AR,G_EF,G_FF,G_IM,G_IF,G_EN,G_CL,G_TA]),
      ("Moat-Cross",  [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_IM,G_FF,G_IF,G_TA]),
      ("Irreducible", [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_FF,G_IM,G_IF,G_TA]),
      ("Holobound",   [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_FF,G_EN,G_IM,G_IF,G_TA])
    ]
  | ⟨2, _⟩ => [
      ("Up",      [G_VI,G_AF,G_FS,G_ET,G_AF,G_EN,G_EF,G_AR,G_FF,G_CL,G_IM,G_IF,G_TA]),
      ("Functor", [G_VI,G_FS,G_AF,G_ET,G_CL,G_IM,G_AR,G_EF,G_EN,G_FF,G_IF,G_TA]),
      ("Adjoint", [G_VI,G_TA,G_AF,G_FS,G_AF,G_ET,G_CL,G_IM,G_AF,G_EF,G_CL,G_IM,G_EN,G_AR,G_FF,G_IF,G_TA]),
      ("LR-Dual", [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_EN,G_FF,G_IF,G_IM,G_CL,G_TA])
    ]
  | ⟨3, _⟩ => [
      ("No-Sym",        [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_EN,G_CL,G_IM,G_IF,G_FF,G_TA]),
      ("Superposition", [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_FF,G_EN,G_IM,G_IF,G_TA]),
      ("Moat-Parity",   [G_VI,G_AF,G_FS,G_ET,G_CL,G_IF,G_EF,G_AR,G_EN,G_FF,G_IM,G_TA]),
      ("Fix",           [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_IM,G_IF,G_FF,G_TA]),
      ("PM-Z2",         [G_VI,G_AF,G_FS,G_ET,G_EF,G_EN,G_FF,G_CL,G_IM,G_IF,G_TA])
    ]
  | ⟨4, _⟩ => [
      ("Det",         [G_VI,G_AF,G_FS,G_ET,G_EF,G_EN,G_FF,G_CL,G_IM,G_AR,G_IF,G_TA]),
      ("Mixed",       [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_IM,G_IF,G_FF,G_TA]),
      ("Bridge-Comm", [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_CL,G_IM,G_FF,G_IF,G_TA])
    ]
  | ⟨5, _⟩ => [
      ("Fast",         [G_VI,G_AF,G_FS,G_ET,G_EF,G_EN,G_CL,G_IM,G_FF,G_IF,G_AR,G_TA]),
      ("Noisy",        [G_VI,G_FS,G_AF,G_ET,G_CL,G_IM,G_AR,G_EF,G_EN,G_FF,G_IF,G_TA]),
      ("Gate-Open",    [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_CL,G_IM,G_IF,G_FF,G_TA]),
      ("Infinite-Ext", [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_CL,G_EN,G_FF,G_IM,G_IF,G_TA]),
      ("MBL",          [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_CL,G_IM,G_FF,G_IF,G_TA])
    ]
  | ⟨6, _⟩ => [
      ("Strict",       [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_CL,G_EN,G_FF,G_IM,G_IF,G_TA]),
      ("Bridge-Exist", [G_VI,G_FS,G_AF,G_ET,G_CL,G_IM,G_AR,G_EF,G_EN,G_IF,G_FF,G_TA]),
      ("Proper-Sub",   [G_VI,G_AF,G_CL,G_FS,G_ET,G_EF,G_EN,G_FF,G_AR,G_IM,G_IF,G_TA])
    ]
  | ⟨7, _⟩ => [
      ("AND",       [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_EN,G_FF,G_IM,G_IF,G_TA]),
      ("OR",        [G_VI,G_AF,G_FS,G_ET,G_CL,G_EF,G_AR,G_CL,G_FF,G_EN,G_IM,G_IF,G_TA]),
      ("Seqax",     [G_VI,G_FS,G_AF,G_ET,G_CL,G_AR,G_EF,G_EN,G_IM,G_IF,G_FF,G_TA]),
      ("Broadcast", [G_VI,G_IM,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_FF,G_IF,G_TA])
    ]
  | ⟨8, _⟩ => [
      ("Chaotic",           [G_VI,G_AF,G_CL,G_IM,G_FS,G_ET,G_EF,G_EN,G_FF,G_IF,G_TA]),
      ("Non-Herm-EP",       [G_VI,G_IM,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_FF,G_IF,G_TA]),
      ("Complex",           [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_CL,G_IM,G_IF,G_FF,G_TA]),
      ("Monad",             [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_IM,G_EN,G_FF,G_IF,G_TA]),
      ("Exceptional-Point", [G_VI,G_AF,G_FS,G_ET,G_CL,G_AR,G_EF,G_CL,G_EN,G_FF,G_IM,G_IF,G_CL,G_TA])
    ]
  | ⟨9, _⟩ => [
      ("Periodic",        [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_FF,G_CL,G_IM,G_IF,G_TA]),
      ("S2",              [G_VI,G_FS,G_AF,G_ET,G_CL,G_IM,G_IF,G_AR,G_EF,G_EN,G_FF,G_TA]),
      ("TEMPD2",          [G_VI,G_AF,G_FS,G_ET,G_EF,G_EN,G_AR,G_CL,G_IM,G_IF,G_FF,G_TA]),
      ("Infinite-Stitch", [G_VI,G_AF,G_FS,G_ET,G_EF,G_EN,G_CL,G_IM,G_IF,G_FF,G_TA])
    ]
  | ⟨10, _⟩ => [
      ("1:1",         [G_VI,G_AF,G_AR,G_CL,G_FS,G_ET,G_EF,G_EN,G_FF,G_IM,G_IF,G_TA]),
      ("Same",        [G_VI,G_AF,G_CL,G_FS,G_ET,G_EF,G_EN,G_FF,G_IM,G_IF,G_AR,G_CL,G_TA]),
      ("Moat-Bridge", [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_IM,G_EN,G_FF,G_IF,G_TA])
    ]
  | ⟨11, _⟩ => [
      ("0",     [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_EN,G_IM,G_IF,G_FF,G_TA]),
      ("Z2",    [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_EN,G_FF,G_CL,G_IM,G_IF,G_TA]),
      ("ZWIND", [G_VI,G_FS,G_AF,G_ET,G_AR,G_EF,G_CL,G_IM,G_EN,G_FF,G_IF,G_TA]),
      ("Braid", [G_VI,G_FS,G_AF,G_ET,G_CL,G_IM,G_AR,G_EF,G_EN,G_FF,G_IF,G_TA])
    ]

def lookupAtomProg (s : Fin 12) (name : String) : Option (List Glyph) :=
  match (appendixASlotPrograms s).find? (fun p => p.1 == name) with
  | some (_, prog) => some prog
  | none => none

def takeSegAux : List Glyph → List Glyph × List Glyph
  | [] => ([], [])
  | .VINIT :: tl => ([], .VINIT :: tl)
  | g :: tl =>
    let (hd, rem) := takeSegAux tl
    (g :: hd, rem)

theorem takeSegAux_snd_length_le (xs : List Glyph) : (takeSegAux xs).2.length ≤ xs.length := by
  induction xs with
  | nil => simp [takeSegAux]
  | cons g tl ih =>
      cases g <;> simp [takeSegAux] <;> try exact Nat.le_trans ih (Nat.le_succ _)

def splitOnVInit : List Glyph → List (List Glyph)
  | [] => []
  | .VINIT :: rest =>
    (.VINIT :: (takeSegAux rest).1) :: splitOnVInit (takeSegAux rest).2
  | _ :: rest => splitOnVInit rest
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (takeSegAux_snd_length_le rest)
  · exact Nat.lt_succ_of_le (Nat.le_refl rest.length)

def machianHolonomyTuple : List (Fin 12 × String) :=
  [ (⟨0,  by decide⟩, "Holographic"),
    (⟨1,  by decide⟩, "Holobound"),
    (⟨2,  by decide⟩, "Functor"),
    (⟨3,  by decide⟩, "Fix"),
    (⟨4,  by decide⟩, "Bridge-Comm"),
    (⟨5,  by decide⟩, "Infinite-Ext"),
    (⟨6,  by decide⟩, "Proper-Sub"),
    (⟨7,  by decide⟩, "Seqax"),
    (⟨8,  by decide⟩, "Monad"),
    (⟨9,  by decide⟩, "Periodic"),
    (⟨10, by decide⟩, "Same"),
    (⟨11, by decide⟩, "ZWIND") ]

def compileTupleM6 (t : List (Fin 12 × String)) : Option (List Glyph) :=
  t.foldlM (fun acc (slot, name) =>
    match lookupAtomProg slot name with
    | some p => some (acc ++ p)
    | none   => none) []

def decodeSegmentM7 (s : Fin 12) (seg : List Glyph) : List String :=
  ((appendixASlotPrograms s).filter (fun p => p.2 == seg)).map Prod.fst

def machianWord : List Glyph := (compileTupleM6 machianHolonomyTuple).getD []

theorem machian_imscription_m6_m7_exact :
    compileTupleM6 machianHolonomyTuple = some machianWord ∧
    machianWord.length = 146 ∧
    (splitOnVInit machianWord).length = 12 ∧
    (List.zip machianHolonomyTuple (splitOnVInit machianWord)).all
      (fun ((slot, name), seg) => decodeSegmentM7 slot seg == [name]) = true := by
  native_decide

/-! ## 6. M8 Living-End Pipelines & Collapse Theorem -/

structure Module where
  name      : String
  freeIn    : Bool
  freeOut   : Bool
  hasEngagr : Bool
  deriving DecidableEq, Repr

def modBaseMach : Module := ⟨"BaseMach_SciamaPlanck", false, true, false⟩
def modM1       : Module := ⟨"M1_TopHolonomy_HW",     true,  true, false⟩
def modM2       : Module := ⟨"M2_VorticityBianchi",   true,  true, true⟩
def modM3       : Module := ⟨"M3_WeylTilt",           true,  true, false⟩

def composeM8 (m1 m2 : Module) : Option Module :=
  if m1.freeOut && m2.freeIn then
    some ⟨m1.name ++ ">" ++ m2.name, m1.freeIn, m2.freeOut, m1.hasEngagr || m2.hasEngagr⟩
  else
    none

def verdictM8 (m : Module) : Verdict :=
  closeVerdict true true true true m.hasEngagr true

def allAdmissibleM8 : List Module :=
  let c1 := composeM8 modBaseMach modM1
  let c2 := composeM8 modBaseMach modM2
  let c3 := composeM8 modBaseMach modM3
  let perms3 : List (Module × Module × Module) := [
    (modM1, modM2, modM3), (modM1, modM3, modM2),
    (modM2, modM1, modM3), (modM2, modM3, modM1),
    (modM3, modM1, modM2), (modM3, modM2, modM1)
  ]
  let pMods := perms3.filterMap (fun (x, y, z) => do
    let m1 ← composeM8 modBaseMach x
    let m2 ← composeM8 m1 y
    composeM8 m2 z)
  [c1, c2, c3].filterMap id ++ pMods

theorem mach_m8_refusal_and_collapse :
    composeM8 modM1 modBaseMach = none ∧
    composeM8 modM2 modBaseMach = none ∧
    composeM8 modM3 modBaseMach = none ∧
    allAdmissibleM8.length = 9 ∧
    (allAdmissibleM8.filter (fun m => verdictM8 m == .B_paradoxHeld)).length = 7 ∧
    (allAdmissibleM8.filter (fun m => verdictM8 m == .T_closes)).length = 2 := by
  decide

end PrimaLogicaMachianHolonomy
