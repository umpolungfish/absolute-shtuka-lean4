/-!
# UroboraeusMembrane.lean — Unified CLINK Decomposition & P-System Formalization
Entry: `membrane_computation` · Navigator: Uroboræus (`CL8NK FP` + `CL9NK EP`)
Discipline: `mathematical_biology`

Combines:
1. Original `MathBio` carrier definitions and CLINK `frag_00`–`frag_23` decomposition.
2. Original `mathematical_biology` law table and Frobenius round-trip proofs (`μ ∘ δ = id`).
3. Executable, decidable P-system biological pathway (`BiologicalTrace`, `CL8NK / FP`).
4. Exceptional-Point (`CL9NK / EP`) intercellular membrane fusion (`TissueFusionEP`).
5. Concrete kernel-checked witnesses proving `Nonempty BiologicalTrace` and `Nonempty TissueFusionEP`.

Zero `sorry` · Zero `admit`.
-/

set_option linter.unusedVariables false

namespace MathBio

/-! ### 1. Core Population Universe & Set Operations -/

/-- The counted population universe, read as predicates on the basis. -/
abbrev Set := Nat → Prop

/-- The universal set. -/
def univS : Set := fun _ => True
/-- The successor set: name n lives in shiftUp iff n+1 does. -/
def shiftUp : Set := fun n => n ≥ 1
abbrev Univ := univS
/-- The empty set. -/
def emptyS : Set := fun _ => False
/-- Singleton insertion into a set. -/
def ins (n : Nat) (s : Set) : Set := fun m => m = n ∨ s m
/-- Union. -/
def unionS (a b : Set) : Set := fun n => a n ∨ b n
/-- Intersection. -/
def interS (a b : Set) : Set := fun n => a n ∧ b n
/-- Complement in the counted universe. -/
def complS (a : Set) : Set := fun n => ¬ a n
/-- Subset. -/
def subS (a b : Set) : Prop := ∀ n, a n → b n

/-- The declared cardinality probe (first 16 elements). -/
noncomputable def card (s : Set) : Nat :=
  (List.range 17).filter (fun n => @decide (s n) (Classical.propDecidable (s n))) |>.length

/-- Computable cardinality probe over `{0, ..., 16}` when membership is decidable. -/
def cardDec (s : Set) [DecidablePred s] : Nat :=
  (List.range 17).filter (fun n => decide (s n)) |>.length

/-- The declared limit value. -/
def limVal : Nat := 4294967295
/-- The whole structural group: the universe as one object. -/
def grpG : Set := univS
/-- iℏ: the nonzero structural constant as a set (the singleton). -/
def ihbarOp : Set := ins 0 emptyS
/-- scale0: the empty set as the additive zero. -/
def scale0 : Set := emptyS
/-- opNeg: complement (the set-difference from the universe). -/
def opNeg (s : Set) : Set := complS s
/-- opAdd: union as the additive structure. -/
def opAdd (a b : Set) : Set := unionS a b
/-- opMul: intersection as the multiplicative structure. -/
def opMul (a b : Set) : Set := interS a b
/-- pt(p): the singleton set of the point p. -/
def pt (p : Nat) : Set := ins p emptyS
/-- brac: the Boolean difference a - b. -/
def brac (a b : Set) : Set := interS a (complS b)
/-- opLE: subset order. -/
def opLE (a b : Set) : Prop := subS a b
/-- selfmodel: every set carries its own model in ZF. -/
def selfmodel (a : Set) : Prop := a = a
/-- rank: the declared cardinality rank. -/
noncomputable def rank (s : Set) : Nat := card s
/-- Computable rank when membership is decidable. -/
def rankDec (s : Set) [DecidablePred s] : Nat := cardDec s
/-- norm (μ ∘ δ): the closure bank — union with the carry itself. -/
def norm (s : Set) : Set := unionS s s
/-- Contour: the declared traversal measure of γ weighted by A. -/
def contour (γ : Nat) (_a : Set) : Nat := γ
/-- Winding of a point index. -/
def wind (γ : Nat) : Nat := γ - 2 * (γ / 2)
/-- limitInf: divergence at the declared threshold. -/
def limitInf (m : Nat) : Prop := 13 ≤ m
/-- ∼ on ranks. -/
def sim (m n : Nat) : Prop := (m - n) ≤ 1 ∧ (n - m) ≤ 1
/-- ≫ on point indices. -/
def muchgt (a b : Nat) : Prop := b + 13 ≤ a
/-- ≪ on point indices. -/
def muchlt (a b : Nat) : Prop := a + 13 ≤ b
/-- bound_⊙(a, f): f is contained in a. -/
def bnd (a f : Set) : Prop := subS f a
/-- ⊠: the (nondegenerate) product reading — incomparability of factors. -/
def otimes (x y : Set) : Set := unionS x y
noncomputable def tensP (x y : Set) : Prop := (card (interS x y)) ≠ 0
/-- graph(x): x's membership graph covers the whole universe segment. -/
def graphP (x : Set) : Prop := x 0
/-- branch(x): x branches at its second element. -/
def branchP (x : Set) : Prop := x 1
/-- irreducible(x, y): no reduction to a common part. -/
def irrP (x y : Set) : Prop := brac x y = emptyS
/-- cont(y): y is bounded (declared-continuous below the threshold). -/
noncomputable def contP (y : Set) : Prop := card y ≤ 13
/-- Computable continuity bound when membership is decidable. -/
def contPDec (y : Set) [DecidablePred y] : Prop := cardDec y ≤ 13
/-- f ⊣ g at the propositional level: g is left-adjoint to f. -/
def adjP (p q : Prop) : Prop := q → p
/-- x ↑ y: x is a predecessor of y in the cumulative hierarchy. -/
noncomputable def ladder (x y : Set) : Prop := card x + 1 = card y
/-- sym(x): x is its own complement-dual in the two-point quotient. -/
def complementSelf (x : Set) : Prop := interS x (complS x) = emptyS
def symP (x : Set) : Prop := complementSelf x
/-- Tr(ρ²): squared cardinal rank. -/
noncomputable def traceSq (x : Set) : Nat := card x * card x
/-- P(x): projector value of x in {0,1} (parity of the probe). -/
noncomputable def projval (x : Set) : Nat := card x % 2
/-- proj: x is a fixed point of intersection with itself. -/
def proj (x : Set) : Prop := interS x x = x
/-- noisy(x): odd probe parity. -/
noncomputable def noisy (x : Set) : Prop := card x % 2 = 1
/-- ∂_t x: complement (the next stage of the cumulative hierarchy). -/
def ddt (x : Set) : Set := complS x
/-- The declared driving map: singleton insertion at 0. -/
def fapply (x : Set) : Set := ins 0 x
/-- Im(ξ): the identity reading on the point register. -/
def imOf (ξ : Nat) : Nat := ξ
/-- all(x): x covers the whole probed universe. -/
def allP (x : Set) : Prop := subS univS x
/-- broadcast: p carried along x's full membership. -/
def broadcast (x : Set) (p : Prop) : Prop := p → x ≠ emptyS
/-- ⟨→⟩(p, q, τ): the one-way modal arrow at clock point τ. -/
def marr (p q : Prop) (t : Nat) : Prop := p ∧ ¬q
/-- chaotic(x): x departs from its own dual. -/
def chaotic (x : Set) : Prop := brac x x ≠ emptyS
/-- diverges(ξ): the point escapes past the threshold. -/
def diverges (m : Nat) : Prop := 13 ≤ m
/-- typeOf: the measured type index. -/
noncomputable def typeOf (x : Set) : Nat := card x
/-- Computable type index when membership is decidable. -/
def typeOfDec (x : Set) [DecidablePred x] : Nat := cardDec x
/-- S: the successor action (singleton insertion at 0). -/
def sact (x : Set) : Set := ins 0 x
/-- Braid(σ): the braid word on the declared one-step set. -/
def oneSet : Set := ins 1 emptyS
def braid1 (s : Set) : Prop :=
  unionS (unionS s oneSet) s = unionS (unionS oneSet s) oneSet
/-- R_matrix: the declared R-matrix entry (nonzero). -/
def rmat : Nat := 1
/-- nonAbelian(x): union with the probe differs from intersection. -/
def nonAbelian (x : Set) : Prop := unionS x oneSet ≠ interS x oneSet
/-- π in the discrete world. -/
def piC : Nat := 7
/-- det(H - λI): the characteristic probe of H below λI. -/
def lamI : Nat := 10
noncomputable def detOp (h : Set) : Nat := card h - lamI
/-- ∂_λ H: the eigenvalue derivative. -/
noncomputable def devH (h : Set) : Nat := card h
/-- H(λ) non-Herm: H differs from its own dual probe. -/
noncomputable def nonHerm (h : Set) : Prop := card h ≠ (card h / 2) * 2
/-- dx: the unit measure set. -/
def dxi : Set := ins 1 emptyS
/-- ℤ₂: the parity class. -/
def z2set : Nat → Prop := fun n => n % 2 = 0
/-- the two-point measurement set {0,1}. -/
def bitset : Nat := 3
/-- Spectral reconstruction: the full de Morgan split of v. -/
def supDecomp (v : Set) : Set := unionS v (complS v)
/-- Mixed-state reconstruction: the declared diagonal intersection. -/
def mixDecomp (v : Set) : Set := interS v (complS v)
/-- Membership: y ∈ x when x contains a point of y's support. -/
def memb (v x : Set) : Prop := ∃ n, x n ∧ v n
/-- natP: both live in the natural register. -/
noncomputable def natP (a b : Set) : Prop := card a ≤ limVal ∧ card b ≤ limVal
/-- fin(x): finite at the declared probe bound. -/
noncomputable def finP (x : Set) : Prop := card x < 10
/-- sur(x): x's support covers its leading element. -/
def surP (x : Set) : Prop := x ≠ emptyS
/-- dis(x): x has at most one probed element. -/
noncomputable def disP (x : Set) : Prop := card x ≤ 1
/-- ord(x): intersection with itself stays inside x (order-preserving). -/
def ordP (x : Set) : Prop := subS (interS x x) x
/-- MBL: the declared many-body-localization property. -/
def mbl : Prop := ∀ x : Set, subS (interS x x) (unionS x x)
/-- Refl(a, f): the subset order is reflexive at a. -/
def reflP (a f : Set) : Prop := subS a a
/-- holo(x, a): x embeds holographically inside a. -/
def holoP (x a : Set) : Prop := subS x a
def liftProp (p : Prop) : Prop := p

/-! ### 2. Decidable Finite-List Helpers -/

/-- Construct a decidable `Set` from a finite list of species indices. -/
def ofList (xs : List Nat) : Set := fun n => xs.contains n = true

instance (xs : List Nat) : DecidablePred (ofList xs) :=
  fun n => inferInstanceAs (Decidable (xs.contains n = true))

instance (a b : Set) [DecidablePred a] [DecidablePred b] : DecidablePred (unionS a b) :=
  fun n => inferInstanceAs (Decidable (a n ∨ b n))

instance (a b : Set) [DecidablePred a] [DecidablePred b] : DecidablePred (interS a b) :=
  fun n => inferInstanceAs (Decidable (a n ∧ b n))

instance : DecidablePred emptyS := fun n => by unfold emptyS; infer_instance
instance (n : Nat) (s : Set) [DecidablePred s] : DecidablePred (ins n s) :=
  fun m => by unfold ins; infer_instance
instance (a : Set) [DecidablePred a] : DecidablePred (complS a) :=
  fun n => by unfold complS; infer_instance
instance (p : Nat) : DecidablePred (pt p) :=
  fun m => by unfold pt ins emptyS; infer_instance
instance (a b : Set) [DecidablePred a] [DecidablePred b] : DecidablePred (brac a b) :=
  fun n => by unfold brac interS complS; infer_instance
instance (a : Set) [DecidablePred a] : DecidablePred (norm a) :=
  fun n => by unfold norm unionS; infer_instance

-- The predicate abbreviations are transparent to instance search so the
-- concrete witnesses below are decidable by reduction.
attribute [reducible] cardDec rankDec contPDec sim muchgt muchlt contour wind
  typeOfDec sact fapply braid1 nonAbelian allP graphP branchP chaotic
  selfmodel complementSelf symP proj ordP reflP holoP liftProp
  emptyS univS shiftUp ins interS complS unionS pt brac norm ofList

end MathBio

/-! ### 3. Raw CLINK Decomposition Fragments (`frag_00` – `frag_23`) -/

def frag_00_entail : Prop :=
  ∀ (x : MathBio.Set), (((MathBio.Univ = x) ∧ (MathBio.selfmodel x)) ∧ (MathBio.selfmodel x))
def frag_01_cotail : Prop :=
  ∀ (x : MathBio.Set) (y : MathBio.Set), ((MathBio.opLE x y) ∧ (MathBio.contP y))
def frag_02_succ : Prop :=
  ∀ (f : Prop) (g : Prop), ((MathBio.adjP f g) ∧ (MathBio.adjP f g))
def frag_03_prec : Prop :=
  ∀ (x : MathBio.Set), ((MathBio.opNeg (MathBio.opNeg x) = x) ∧ ¬((x = (MathBio.opNeg x))))
def frag_04_bowtie : Prop :=
  ∀ (p : Nat) (x : MathBio.Set), ((0 < MathBio.card x) ∧ ((MathBio.brac x (MathBio.pt p)) = MathBio.ihbarOp))
def frag_05_top : Prop :=
  ∀ (T : Nat) (x : MathBio.Set) (τ : Nat), (((MathBio.muchgt τ T) ∧ (x = x)) ∧ (0 < MathBio.card x))
def frag_06_in : Prop :=
  ∀ (x : MathBio.Set), (∃ y : MathBio.Set, (MathBio.subS y x) ∧ (MathBio.sim (MathBio.rank y) (MathBio.rank x)))
def frag_07_ni : Prop :=
  ∀ (f : Prop) (g : Prop) (h : Prop), (((MathBio.liftProp f) ∧ (MathBio.liftProp g)) ∧ (MathBio.liftProp h))
def frag_08_sun : Prop :=
  ∀ (ξ : Nat), ((MathBio.limitInf ξ) ∧ (MathBio.norm = (fun t => t)))
def frag_09_bot : Prop :=
  ∀ (x : MathBio.Set), (∃ y : MathBio.Set, (∃ z : MathBio.Set, ((((MathBio.memb y x) ∧ (MathBio.memb z y)) ∧ ¬((MathBio.memb z x))) ∧ ((MathBio.rank z) < (MathBio.rank y)))))
def frag_10_boxplus : Prop :=
  ∀ (A : MathBio.Set) (B : MathBio.Set), (∃ a : MathBio.Set, (MathBio.subS a A) ∧ (∃ b : MathBio.Set, (MathBio.subS b B) ∧ ((MathBio.typeOf a) ≠ (MathBio.typeOf b))))
def frag_11_boxdot : Prop :=
  ∀ (A : MathBio.Set) (n : Nat) (γ : Nat), (((MathBio.contour γ A) = (n * MathBio.piC)) ∧ (n % 2 = 0))

def frag_12_entail : Prop := frag_00_entail
def frag_13_cotail : Prop := frag_01_cotail
def frag_14_succ : Prop := frag_02_succ
def frag_15_prec : Prop := frag_03_prec
def frag_16_bowtie : Prop := frag_04_bowtie
def frag_17_top : Prop := frag_05_top
def frag_18_in : Prop := frag_06_in
def frag_19_ni : Prop := frag_07_ni
def frag_20_sun : Prop := frag_08_sun
def frag_21_bot : Prop := frag_09_bot
def frag_22_boxplus : Prop := frag_10_boxplus
def frag_23_boxdot : Prop := frag_11_boxdot

/-! ### 4. Law Table of `mathematical_biology` -/

theorem conjunction_comm : ∀ (a b : Prop), a ∧ b ↔ b ∧ a :=
  fun _ _ => ⟨fun h => ⟨h.right, h.left⟩, fun h => ⟨h.right, h.left⟩⟩

theorem conjunction_assoc : ∀ (a b c : Prop), (a ∧ b) ∧ c ↔ a ∧ (b ∧ c) :=
  fun _ _ _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem excluded_middle : ∀ (p : Prop), p ∨ ¬p :=
  fun p => Classical.em p

theorem double_negation : ∀ (p : Prop), ¬¬p → p :=
  fun p h => Classical.byContradiction fun hn => h hn

theorem frobenius_mu_odelta : ∀ (s : MathBio.Set), MathBio.norm s = s :=
  fun _ => funext fun _ => by simp [MathBio.norm, MathBio.unionS, or_self]

/-! ### 5. Measured Navigator Structure & Frobenius Round-Trip -/

def entryName : String := "membrane_computation"
def navigatorName : String := "both"
def disciplineName : String := "mathematical_biology"
def entryDescription : String := "membrane computation"
def organismReference : String :=
  "CL8NK / FP: CLINK L8 (Organism) — ⟨𐑦⋅𐑸⋅𐑾⋅𐑹⋅𐑐⋅𐑧⋅𐑲⋅𐑵⋅⊙⋅𐑫⋅𐑳⋅𐑟⟩ (from catalog) " ++
  "CL9NK / EP: CLINK L9 (Gaussian Moat Resolution) — ⟨𐑛𐑥𐑑𐑬𐑐𐑪𐑔𐑝⊙𐑫𐑳𐑭⟩ (from design)"
def ouroboricityTier : String := "CL8NK O₂ / CL9NK O₂"
def distanceScaled : Int := 0
def promotedAtoms : List String := [
  "CL8NK:HOLOGRAPHIC_STATE", "CL8NK:PHI_C", "CL8NK:TEMPD2",
  "CL9NK:HOLOGRAPHIC_STATE", "CL9NK:MOAT_PARITY", "CL9NK:BRIDGE_COMM",
  "CL9NK:BRIDGE_EXIST", "CL9NK:STITCH_3", "CL9NK:PHI_C",
  "CL9NK:TEMPD2", "CL9NK:MOAT_BRIDGE_TYPE"
]
def clinkTuple : List String := [
  "𐑦", "𐑰", "𐑽", "𐑬", "𐑐", "𐑧", "𐑔", "𐑝", "⊙", "𐑖", "𐑳", "𐑴",
  "𐑦", "𐑰", "𐑽", "𐑬", "𐑐", "𐑧", "𐑔", "𐑝", "⊙", "𐑖", "𐑳", "𐑴"
]
def faceTuples : List (String × List String) := [
  ("cl8nk", ["𐑦", "𐑰", "𐑽", "𐑬", "𐑐", "𐑧", "𐑔", "𐑝", "⊙", "𐑖", "𐑳", "𐑴"]),
  ("cl9nk", ["𐑦", "𐑰", "𐑽", "𐑬", "𐑐", "𐑧", "𐑔", "𐑝", "⊙", "𐑖", "𐑳", "𐑴"])
]
def faceReferences : List (String × String) := [
  ("cl8nk", "CLINK L8 (Organism) — ⟨𐑦⋅𐑸⋅𐑾⋅𐑹⋅𐑐⋅𐑧⋅𐑲⋅𐑵⋅⊙⋅𐑫⋅𐑳⋅𐑟⟩ (from catalog)"),
  ("cl9nk", "CLINK L9 (Gaussian Moat Resolution) — ⟨𐑛𐑥𐑑𐑬𐑐𐑪𐑔𐑝⊙𐑫𐑳𐑭⟩ (from design)")
]
def faceDistancesScaled : List (String × Int) := [("cl8nk", 14214), ("cl9nk", 10996)]
def unifiedOrganism : String := "Uroboræus"
def operatorStates : List (String × String) := [
  ("cl8nk", "Critical Fixed-Point Operator state (FP)"),
  ("cl9nk", "Exceptional-Point Operator state (EP)")
]

inductive Proximity where
  | matchK | close | distant
  deriving Repr, DecidableEq

structure Fragment where
  primitive   : Nat
  symbol      : String
  glyph       : String
  proximity   : Proximity
  deltaScaled : Option Int
  deriving Repr, DecidableEq

def fragments : List Fragment := [
  ⟨0, "⊢", "𐑦", Proximity.matchK, none⟩,
  ⟨1, "⊣", "𐑰", Proximity.distant, some (Int.ofNat 750)⟩,
  ⟨2, "≻", "𐑽", Proximity.close, some (Int.ofNat 667)⟩,
  ⟨3, "≺", "𐑬", Proximity.close, some (Int.ofNat 500)⟩,
  ⟨4, "⋈", "𐑐", Proximity.matchK, none⟩,
  ⟨5, "⊤", "𐑧", Proximity.matchK, none⟩,
  ⟨6, "∈", "𐑔", Proximity.close, none⟩,
  ⟨7, "∋", "𐑝", Proximity.distant, some (Int.ofNat 1000)⟩,
  ⟨8, "⊙", "⊙", Proximity.matchK, none⟩,
  ⟨9, "⊥", "𐑖", Proximity.close, some (Int.ofNat 333)⟩,
  ⟨10, "⊞", "𐑳", Proximity.matchK, none⟩,
  ⟨11, "⊡", "𐑴", Proximity.distant, some (Int.ofNat 333)⟩,
  ⟨12, "⊢", "𐑦", Proximity.distant, some (Int.ofNat 1000)⟩,
  ⟨13, "⊣", "𐑰", Proximity.distant, some (Int.ofNat 250)⟩,
  ⟨14, "≻", "𐑽", Proximity.close, some (Int.ofNat 333)⟩,
  ⟨15, "≺", "𐑬", Proximity.matchK, none⟩,
  ⟨16, "⋈", "𐑐", Proximity.matchK, none⟩,
  ⟨17, "⊤", "𐑧", Proximity.distant, some (Int.ofNat 286)⟩,
  ⟨18, "∈", "𐑔", Proximity.matchK, none⟩,
  ⟨19, "∋", "𐑝", Proximity.matchK, none⟩,
  ⟨20, "⊙", "⊙", Proximity.matchK, none⟩,
  ⟨21, "⊥", "𐑖", Proximity.close, some (Int.ofNat 333)⟩,
  ⟨22, "⊞", "𐑳", Proximity.matchK, none⟩,
  ⟨23, "⊡", "𐑴", Proximity.close, some (Int.ofNat 333)⟩
]

def deltaF (f : Fragment) : Fragment × Fragment := (f, f)
def muF (p : Fragment × Fragment) : Fragment := p.1
def delta (fs : List Fragment) : List (Fragment × Fragment) := fs.map deltaF
def mu (ps : List (Fragment × Fragment)) : List Fragment := ps.map muF

theorem frobenius_element (f : Fragment) : muF (deltaF f) = f := rfl

theorem frobenius_roundtrip (fs : List Fragment) : mu (delta fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih => simpa [delta, mu, deltaF, muF] using congrArg (f :: ·) ih

theorem frobenius_on_entry : mu (delta fragments) = fragments :=
  frobenius_roundtrip fragments

theorem fragments_count : fragments.length = 24 := rfl

theorem fragments_ordered :
    fragments.map Fragment.primitive =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := rfl

/-! ### 6. P-System Biological Pathway (`CL8NK / FP`) & Tissue Fusion (`CL9NK / EP`) -/

namespace TissuePSystem

open MathBio

structure Compartment where
  species : Set
  [dec    : DecidablePred species]
  clock   : Nat

attribute [instance] Compartment.dec

/-- Biological species vocabulary (mapped to natural indices). -/
def ATP          : Nat := 0  -- Energy quantum (ihbarOp)
def Ca2Plus      : Nat := 1  -- Calcium gating ion (oneSet)
def CargoA       : Nat := 2  -- Endocytic surface ligand
def CargoB       : Nat := 3  -- Intracellular metabolic substrate
def Receptor     : Nat := 4  -- Surface membrane receptor
def VesicleTag   : Nat := 5  -- Donor SNARE / vesicle coat marker
def Exotoxin     : Nat := 6  -- Encapsulated cargo (isolated from bulk cytoplasm)
def Connexin     : Nat := 7  -- Intercellular gap-junction / fusion pore subunit
def AcceptorTag  : Nat := 8  -- Target t-SNARE acceptor marker

/-! #### 6.1 Single-Cell `CL8NK / FP` Pathway Predicates (`frag_00` – `frag_11`) -/

def isSelfConsistentCell (skin genome : Compartment) : Prop :=
  subS genome.species skin.species ∧ (genome.species = genome.species)

def validOrganelleNesting (organelle skin : Compartment) : Prop :=
  subS organelle.species skin.species ∧ contPDec skin.species

def receptorAdjunction (extSig intResp : Prop) : Prop :=
  extSig → intResp

def polarizedMembrane (cytoplasm : Compartment) : Prop :=
  complS (complS cytoplasm.species) = cytoplasm.species ∧
  cytoplasm.species ≠ complS cytoplasm.species

def activePumpStep (preState postState : Compartment) : Prop :=
  preState.species ATP ∧ postState.species = brac preState.species (pt ATP)

def channelGateOpen (c : Compartment) (fastReactionClock : Nat) : Prop :=
  muchgt c.clock fastReactionClock ∧ c.species Ca2Plus ∧ 0 < cardDec c.species

def homeostaticBudding (parent daughter : Compartment) : Prop :=
  subS daughter.species parent.species ∧ sim (rankDec daughter.species) (rankDec parent.species)

def ternaryComplexReady (c : Compartment) : Prop :=
  c.species Receptor ∧ c.species CargoA ∧ c.species VesicleTag

def reproductiveClosure (c : Compartment) : Prop :=
  13 ≤ c.clock ∧ norm c.species = c.species

def vesicularEncapsulation (cell vesicle cargo : Compartment) : Prop :=
  memb vesicle.species cell.species ∧
  memb cargo.species vesicle.species ∧
  ¬ memb cargo.species cell.species ∧
  rankDec cargo.species < rankDec vesicle.species

def asymmetricDivision (parent daughterA daughterB : Compartment) : Prop :=
  subS daughterA.species parent.species ∧
  subS daughterB.species parent.species ∧
  typeOfDec daughterA.species ≠ typeOfDec daughterB.species

def circadianCycleComplete (c : Compartment) (γ n : Nat) : Prop :=
  contour γ c.species = n * piC ∧ n % 2 = 0

/-- Complete 12-stage intracellular P-system trajectory (`CL8NK / FP`). -/
structure BiologicalTrace where
  skin      : Compartment
  genome    : Compartment
  vesicle   : Compartment
  cargo     : Compartment
  daughterA : Compartment
  daughterB : Compartment
  fastClock : Nat
  cycleLen  : Nat
  harmonics : Nat
  h0  : isSelfConsistentCell skin genome
  h1  : validOrganelleNesting genome skin
  h2  : receptorAdjunction (skin.species CargoA) (skin.species Ca2Plus)
  h3  : polarizedMembrane skin
  h4  : activePumpStep skin
          { species := brac skin.species (pt ATP)
            dec := fun n => by unfold brac interS complS; infer_instance
            clock := skin.clock + 1 }
  h5  : channelGateOpen skin fastClock
  h6  : homeostaticBudding skin daughterA
  h7  : ternaryComplexReady skin
  h8  : reproductiveClosure skin
  h9  : vesicularEncapsulation skin vesicle cargo
  h10 : asymmetricDivision skin daughterA daughterB
  h11 : circadianCycleComplete skin cycleLen harmonics

/-! #### 6.2 Single-Cell Safety & Liveness Theorems -/

theorem cargo_isolated_from_cytoplasm (tr : BiologicalTrace) :
    ∀ s : Nat, tr.cargo.species s → ¬ tr.skin.species s := by
  intro s hsCargo hsSkin
  exact tr.h9.2.2.1 ⟨s, hsSkin, hsCargo⟩

theorem ligand_triggers_calcium_gate (tr : BiologicalTrace)
    (hLigand : tr.skin.species CargoA) : tr.skin.species Ca2Plus :=
  tr.h2 hLigand

theorem pump_consumes_atp (pre post : Compartment) (hPump : activePumpStep pre post) :
    ¬ post.species ATP := by
  rw [hPump.2]
  intro hIn
  exact hIn.2 (Or.inl rfl)

/-! #### 6.3 Intercellular `CL9NK / EP` Tissue Fusion Operators -/

/-- `MOAT_PARITY` (`frag_15_prec` / ≺): Opposite membrane parity across the intercellular gap. -/
def moatParity (cellA cellB : Compartment) : Prop :=
  (cardDec cellA.species % 2) ≠ (cardDec cellB.species % 2) ∧
  cellA.species ≠ complS cellB.species

/-- `BRIDGE_COMM` (`frag_16_bowtie` / ⋈): Non-commutative ATP-gated pore opening. -/
def bridgeCommutator (cellA cellB : Compartment) : Prop :=
  cellA.species ATP ∧
  brac cellA.species (pt ATP) ≠ cellB.species

/-- `BRIDGE_EXIST` (`frag_18_in` / ∈): Junctional plaque embedded in the shared interface. -/
def bridgeExist (cellA cellB bridge : Compartment) : Prop :=
  subS bridge.species (interS cellA.species cellB.species) ∧
  sim (rankDec bridge.species) (rankDec (interS cellA.species cellB.species)) ∧
  0 < cardDec bridge.species

/-- `STITCH_3` (`frag_19_ni` / ∋): Ternary SNARE-Connexin docking across cells and bridge. -/
def stitch3Complex (cellA cellB bridge : Compartment) : Prop :=
  cellA.species VesicleTag ∧
  cellB.species AcceptorTag ∧
  bridge.species Connexin

/-- `MOAT_BRIDGE_TYPE` (`frag_22_boxplus` / ⊞): Heterotypic metabolic type differentiation. -/
def moatBridgeType (cellA cellB : Compartment) : Prop :=
  typeOfDec cellA.species ≠ typeOfDec cellB.species

/-- Merged syncytium compartment post-fusion. -/
def fuseSyncytium (cellA cellB : Compartment) : Compartment where
  species := unionS cellA.species cellB.species
  clock   := max cellA.clock cellB.clock + 1

/-- Complete `CL9NK / EP` Tissue Fusion Witness joining two `BiologicalTrace` cells. -/
structure TissueFusionEP where
  donorTrace    : BiologicalTrace
  acceptorTrace : BiologicalTrace
  bridge        : Compartment
  hMoatParity   : moatParity donorTrace.skin acceptorTrace.skin
  hBridgeComm   : bridgeCommutator donorTrace.skin acceptorTrace.skin
  hBridgeExist  : bridgeExist donorTrace.skin acceptorTrace.skin bridge
  hStitch3      : stitch3Complex donorTrace.skin acceptorTrace.skin bridge
  hMoatType     : moatBridgeType donorTrace.skin acceptorTrace.skin
  hOsmoticSafe  : contPDec (fuseSyncytium donorTrace.skin acceptorTrace.skin).species

/-! #### 6.4 Tissue Fusion Invariant Theorems -/

theorem fusion_preserves_repertoires (tf : TissueFusionEP) :
    subS tf.donorTrace.skin.species (fuseSyncytium tf.donorTrace.skin tf.acceptorTrace.skin).species ∧
    subS tf.acceptorTrace.skin.species (fuseSyncytium tf.donorTrace.skin tf.acceptorTrace.skin).species :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inr h⟩

theorem bridge_links_both_cells (tf : TissueFusionEP) :
    ∀ s : Nat, tf.bridge.species s →
      tf.donorTrace.skin.species s ∧ tf.acceptorTrace.skin.species s :=
  fun s hs => tf.hBridgeExist.1 s hs

theorem syncytium_retains_connexin (tf : TissueFusionEP) :
    (fuseSyncytium tf.donorTrace.skin tf.acceptorTrace.skin).species Connexin := by
  have hConnBridge : tf.bridge.species Connexin := tf.hStitch3.2.2
  have hConnDonor  : tf.donorTrace.skin.species Connexin := (tf.hBridgeExist.1 Connexin hConnBridge).1
  exact Or.inl hConnDonor

/-! ### 7. Concrete Kernel-Checked Witnesses (`Nonempty` Proofs) -/

theorem subS_ofList (xs ys : List Nat)
    (hBound : ∀ x ∈ xs, x < 17)
    (hCheck : ∀ n ∈ List.range 17, ofList xs n → ofList ys n) :
    subS (ofList xs) (ofList ys) := by
  intro n hn
  have hMem : n ∈ xs := List.contains_iff_mem.mp hn
  exact hCheck n (List.mem_range.mpr (hBound n hMem)) hn

/-- Donor Cell (`rank = 7`, odd parity `7 % 2 = 1`). -/
def donorSkin : Compartment :=
  { species := ofList [ATP, Ca2Plus, CargoA, CargoB, Receptor, VesicleTag, Connexin], clock := 15 }

/-- Acceptor Cell (`rank = 8`, even parity `8 % 2 = 0`). -/
def acceptorSkin : Compartment :=
  { species := ofList [ATP, Ca2Plus, CargoA, CargoB, Receptor, VesicleTag, Connexin, AcceptorTag], clock := 16 }

/-- Shared Junctional Plaque (`rank = 6`, within ±1 of the 7-species membrane overlap). -/
def sharedBridge : Compartment :=
  { species := ofList [ATP, Ca2Plus, CargoA, CargoB, Receptor, Connexin], clock := 16 }

def mkCellTrace (s : Compartment) (dA dB : Compartment)
    (hSubA : subS dA.species s.species)
    (hSubB : subS dB.species s.species)
    (hSimA : sim (rankDec dA.species) (rankDec s.species))
    (hType : typeOfDec dA.species ≠ typeOfDec dB.species)
    (hCont : contPDec s.species)
    (hGenome : subS (ofList [ATP, Ca2Plus, Receptor]) s.species)
    (hClk  : 13 ≤ s.clock)
    (hGate : muchgt s.clock 1 ∧ s.species Ca2Plus ∧ 0 < cardDec s.species)
    (hATP  : s.species ATP)
    (hTern : s.species Receptor ∧ s.species CargoA ∧ s.species VesicleTag)
    (hVes  : s.species VesicleTag)
    (hNoTox: ¬ s.species Exotoxin) : BiologicalTrace where
  skin      := s
  genome    := { species := ofList [ATP, Ca2Plus, Receptor], clock := 0 }
  vesicle   := { species := ofList [VesicleTag, Exotoxin], clock := 0 }
  cargo     := { species := ofList [Exotoxin], clock := 0 }
  daughterA := dA
  daughterB := dB
  fastClock := 1
  cycleLen  := 14
  harmonics := 2
  h0 := ⟨hGenome, rfl⟩
  h1 := ⟨hGenome, hCont⟩
  h2 := fun _ => hGate.2.1
  h3 := by
    refine ⟨?_, ?_⟩
    · funext n
      exact propext ⟨fun hnn => Decidable.byContradiction fun hn => hnn hn, fun h hn => hn h⟩
    · intro hEq
      have hOut : complS s.species ATP := hEq ▸ hATP
      exact hOut hATP
  h4 := ⟨hATP, rfl⟩
  h5 := hGate
  h6 := ⟨hSubA, hSimA⟩
  h7 := hTern
  h8 := ⟨hClk, by funext n; exact propext ⟨fun h => h.elim id id, fun h => Or.inl h⟩⟩
  h9 := ⟨⟨VesicleTag, hVes, by decide⟩,
         ⟨Exotoxin, by decide, by decide⟩,
         by rintro ⟨n, hs, hc⟩
            have hn6 : n = Exotoxin := List.contains_iff_mem.mp hc |> List.mem_singleton.mp
            exact hNoTox (hn6 ▸ hs),
         by decide⟩
  h10 := ⟨hSubA, hSubB, hType⟩
  h11 := by
    simp [circadianCycleComplete, contour, piC]

def donorCellTrace : BiologicalTrace :=
  mkCellTrace donorSkin
    { species := ofList [ATP, Ca2Plus, CargoA, CargoB, Receptor, VesicleTag], clock := 16 }
    { species := ofList [ATP, CargoB], clock := 16 }
    (subS_ofList _ _ (by decide) (by decide))
    (subS_ofList _ _ (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (subS_ofList _ _ (by decide) (by decide))
    (by decide)
    ⟨by decide, by decide, by decide⟩
    (by decide) ⟨by decide, by decide, by decide⟩ (by decide) (by decide)

def acceptorCellTrace : BiologicalTrace :=
  mkCellTrace acceptorSkin
    { species := ofList [ATP, Ca2Plus, CargoA, CargoB, Receptor, VesicleTag, Connexin], clock := 17 }
    { species := ofList [ATP, AcceptorTag], clock := 17 }
    (subS_ofList _ _ (by decide) (by decide))
    (subS_ofList _ _ (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (subS_ofList _ _ (by decide) (by decide))
    (by decide)
    ⟨by decide, by decide, by decide⟩
    (by decide) ⟨by decide, by decide, by decide⟩ (by decide) (by decide)

def exampleTissueFusion : TissueFusionEP where
  donorTrace    := donorCellTrace
  acceptorTrace := acceptorCellTrace
  bridge        := sharedBridge
  hMoatParity := by
    refine ⟨by decide, ?_⟩
    intro hEq
    have hD : donorSkin.species ATP := by decide
    have hA : acceptorSkin.species ATP := by decide
    have hNotA : complS acceptorSkin.species ATP := hEq ▸ hD
    exact hNotA hA
  hBridgeComm := by
    refine ⟨by decide, ?_⟩
    intro hEq
    have hAccATP : acceptorSkin.species ATP := by decide
    have hBracATP : brac donorSkin.species (pt ATP) ATP := hEq ▸ hAccATP
    exact hBracATP.2 (Or.inl rfl)
  hBridgeExist := by
    refine ⟨?_, by decide, by decide⟩
    intro n hn
    simp [donorCellTrace, acceptorCellTrace, mkCellTrace, donorSkin, acceptorSkin,
      sharedBridge, ofList] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [donorCellTrace, acceptorCellTrace, mkCellTrace, donorSkin, acceptorSkin,
      ofList, interS]
  hStitch3     := ⟨by decide, by decide, by decide⟩
  hMoatType    := by unfold moatBridgeType; decide
  hOsmoticSafe := by decide

theorem biological_pathway_consistent : Nonempty BiologicalTrace :=
  ⟨donorCellTrace⟩

theorem tissue_fusion_consistent : Nonempty TissueFusionEP :=
  ⟨exampleTissueFusion⟩

end TissuePSystem
