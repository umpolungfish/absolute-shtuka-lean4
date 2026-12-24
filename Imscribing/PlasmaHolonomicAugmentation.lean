import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic
import Imscribing.PlasmaInclosure

open PlasmaShtuka

namespace Imscribing.PlasmaHolonomic

/-! 
  Imports PlasmaInclosure for PlasmaShtuka (Powerset, PlasmaAlgebra, NerveSimplex, Horn,
  segal_weak_kan_horn_filling).
-/

/-! ### 6. Belnap Wire Frobenius Split-Fuse & Atomic Sheaf Cover (`Both = 11`) -/

def maskWireT {n : Nat} : Powerset n := fun i => decide (i.val = 0)
def maskWireF {n : Nat} : Powerset n := fun i => decide (i.val = 1)

def wireDeltaT {n : Nat} [NeZero n] (w : Powerset n) : Powerset n := PlasmaAlgebra.hmul w maskWireT
def wireDeltaF {n : Nat} [NeZero n] (w : Powerset n) : Powerset n := PlasmaAlgebra.hmul w maskWireF

private theorem wireMask_xor_or (b : Bool) (i : Fin 2) :
    ((b && maskWireT i) != (b && maskWireF i)) = b ∧
      ((b && maskWireT i) || (b && maskWireF i)) = b := by
  fin_cases i <;> cases b <;> decide

theorem wire_frobenius_singleton (w z : Powerset 2) :
    z ∈ₚ PlasmaAlgebra.hadd (wireDeltaT w) (wireDeltaF w) ↔ z = w := by
  have hsd : Powerset.symmDiff (wireDeltaT w) (wireDeltaF w) = w := by
    funext i
    have h := (wireMask_xor_or (w i) i).1
    dsimp [Powerset.symmDiff, wireDeltaT, wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter]
    exact h
  have hun : Powerset.union (wireDeltaT w) (wireDeltaF w) = w := by
    funext i
    have h := (wireMask_xor_or (w i) i).2
    dsimp [Powerset.union, wireDeltaT, wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter]
    exact h
  constructor
  · intro hz
    obtain ⟨h1, h2⟩ := hz
    rw [hsd] at h1
    rw [hun] at h2
    funext i
    have h1i := h1 i
    have h2i := h2 i
    cases hwi : w i <;> cases hzi : z i <;> simp_all
  · intro h
    subst h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hsd] at hi
      exact hi
    · rw [hun]
      exact hi

theorem wireDeltaT_in_atomic_stalk {n : Nat} [NeZero n] (w : Powerset n) :
    wireDeltaT w ∈ₚ InclosureStalk (Powerset n) maskWireT := by
  show wireDeltaT w = Powerset.empty n ∨ wireDeltaT w = maskWireT
  by_cases hw : ∀ i : Fin n, i.val = 0 → w i = true
  · right
    funext i
    dsimp only [wireDeltaT, PlasmaAlgebra.hmul, Powerset.inter, maskWireT]
    by_cases hi : i.val = 0
    · rw [hw i hi]
      simp [hi]
    · simp [hi]
  · left
    push_neg at hw
    obtain ⟨i0, hi0, hwi0⟩ := hw
    have hwi0' : w i0 = false := by
      cases h : w i0 with
      | false => rfl
      | true => exact absurd h hwi0
    funext i
    dsimp only [wireDeltaT, PlasmaAlgebra.hmul, Powerset.inter, maskWireT, Powerset.empty]
    by_cases hi : i.val = 0
    · have hieq : i = i0 := Fin.ext (hi.trans hi0.symm)
      simp [hi, hieq, hwi0']
    · simp [hi]

theorem wireDeltaF_in_atomic_stalk {n : Nat} [NeZero n] (w : Powerset n) :
    wireDeltaF w ∈ₚ InclosureStalk (Powerset n) maskWireF := by
  show wireDeltaF w = Powerset.empty n ∨ wireDeltaF w = maskWireF
  by_cases hw : ∀ i : Fin n, i.val = 1 → w i = true
  · right
    funext i
    dsimp only [wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, maskWireF]
    by_cases hi : i.val = 1
    · rw [hw i hi]
      simp [hi]
    · simp [hi]
  · left
    push_neg at hw
    obtain ⟨i0, hi0, hwi0⟩ := hw
    have hwi0' : w i0 = false := by
      cases h : w i0 with
      | false => rfl
      | true => exact absurd h hwi0
    funext i
    dsimp only [wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, maskWireF, Powerset.empty]
    by_cases hi : i.val = 1
    · have hieq : i = i0 := Fin.ext (hi.trans hi0.symm)
      simp [hi, hieq, hwi0']
    · simp [hi]

/-! ### 7. Boundary-Conditioned Moat / Bridge Split & Unpinned `IdealStalk` Subspace -/

def unpinnedMask {n : Nat} (pinned : Powerset n) : Powerset n := fun i => !(pinned i)
def boundaryMoat {n : Nat} [NeZero n] (pinned x : Powerset n) : Powerset n := PlasmaAlgebra.hmul x pinned
def subspaceBridge {n : Nat} [NeZero n] (pinned x : Powerset n) : Powerset n := PlasmaAlgebra.hmul x (unpinnedMask pinned)

private theorem boundary_xor_or (b p : Bool) :
    ((b && p) != (b && (!p))) = b ∧ ((b && p) || (b && (!p))) = b := by
  cases b <;> cases p <;> decide

theorem moat_bridge_disjoint {n : Nat} [NeZero n] (pinned : Powerset n) :
    PlasmaAlgebra.hmul pinned (unpinnedMask pinned) = Powerset.empty n := by
  funext i; dsimp [PlasmaAlgebra.hmul, Powerset.inter, unpinnedMask, Powerset.empty]; cases pinned i <;> rfl

theorem moat_bridge_boundary_frobenius {n : Nat} [NeZero n] (pinned x z : Powerset n) :
    z ∈ₚ PlasmaAlgebra.hadd (boundaryMoat pinned x) (subspaceBridge pinned x) ↔ z = x := by
  have hsd : Powerset.symmDiff (boundaryMoat pinned x) (subspaceBridge pinned x) = x := by
    funext i
    have h := (boundary_xor_or (x i) (pinned i)).1
    dsimp [Powerset.symmDiff, boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul,
      Powerset.inter, unpinnedMask]
    exact h
  have hun : Powerset.union (boundaryMoat pinned x) (subspaceBridge pinned x) = x := by
    funext i
    have h := (boundary_xor_or (x i) (pinned i)).2
    dsimp [Powerset.union, boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul,
      Powerset.inter, unpinnedMask]
    exact h
  constructor
  · intro hz
    obtain ⟨h1, h2⟩ := hz
    rw [hsd] at h1
    rw [hun] at h2
    funext i
    have h1i := h1 i
    have h2i := h2 i
    cases hxi : x i <;> cases hzi : z i <;> simp_all
  · intro h
    subst h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hsd] at hi
      exact hi
    · rw [hun]
      exact hi

/-- The ideal stalk at a mask: powersets contained pointwise in the mask. -/
def IdealStalk {n : Nat} (mask : Powerset n) : NonEmptySet (Powerset n) where
  pred := fun x => ∀ i, x i = true → mask i = true
  nonempty := ⟨Powerset.empty n, fun i hi => by simp [Powerset.empty] at hi⟩

theorem subspaceBridge_in_idealStalk {n : Nat} [NeZero n] (pinned x : Powerset n) :
    subspaceBridge pinned x ∈ₚ IdealStalk (unpinnedMask pinned) := by
  intro i hi
  simp only [subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter, unpinnedMask,
    Bool.and_eq_true] at hi ⊢
  exact hi.2

theorem f2_kernel_splits_on_boundary {n : Nat} [NeZero n] (pinned a b : Powerset n) :
    a = b ↔ (boundaryMoat pinned a = boundaryMoat pinned b ∧ subspaceBridge pinned a = subspaceBridge pinned b) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro ⟨hmoat, hbridge⟩
    funext i
    have hm := congrFun hmoat i
    have hb2 := congrFun hbridge i
    cases hp : pinned i <;> cases ha : a i <;> cases hb : b i <;>
      simp_all [boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter, unpinnedMask]

/-! ### 8. Simplicial 3-Horn / 4-Horn Kan Filling (`m = 4`) & 5-Stage Collapse Walk -/

theorem segal_weak_kan_3horn_filling {n : Nat} [NeZero n] (j : Fin 4) (horn : Horn (Powerset n) 1 j) :
    ∃ (filler : NerveSimplex (Powerset n) 3), ∀ (fidx : Fin 4) (hf : fidx ≠ j), NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling n 1 j horn

theorem segal_weak_kan_4horn_filling {n : Nat} [NeZero n] (j : Fin 5) (horn : Horn (Powerset n) 2 j) :
    ∃ (filler : NerveSimplex (Powerset n) 4), ∀ (fidx : Fin 5) (hf : fidx ≠ j), NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling n 2 j horn

instance instPlasmaAlgebraProd {A B : Type} [PlasmaAlgebra A] [PlasmaAlgebra B] :
    PlasmaAlgebra (A × B) where
  zero := (PlasmaAlgebra.zero, PlasmaAlgebra.zero)
  one := (PlasmaAlgebra.one, PlasmaAlgebra.one)
  nontrivial := by
    intro h
    exact PlasmaAlgebra.nontrivial (congrArg Prod.fst h)
  hadd a b :=
    { pred := fun c => c.1 ∈ₚ PlasmaAlgebra.hadd a.1 b.1 ∧ c.2 ∈ₚ PlasmaAlgebra.hadd a.2 b.2
      nonempty := by
        obtain ⟨x, hx⟩ := (PlasmaAlgebra.hadd a.1 b.1).nonempty
        obtain ⟨y, hy⟩ := (PlasmaAlgebra.hadd a.2 b.2).nonempty
        exact ⟨(x, y), hx, hy⟩ }
  hmul a b := (PlasmaAlgebra.hmul a.1 b.1, PlasmaAlgebra.hmul a.2 b.2)
  hneg a :=
    { pred := fun c => c.1 ∈ₚ PlasmaAlgebra.hneg a.1 ∧ c.2 ∈ₚ PlasmaAlgebra.hneg a.2
      nonempty := by
        obtain ⟨x, hx⟩ := (PlasmaAlgebra.hneg a.1).nonempty
        obtain ⟨y, hy⟩ := (PlasmaAlgebra.hneg a.2).nonempty
        exact ⟨(x, y), hx, hy⟩ }
  hadd_comm := by
    intro a b c
    constructor
    · intro h
      exact ⟨(PlasmaAlgebra.hadd_comm a.1 b.1 c.1).mp h.1,
             (PlasmaAlgebra.hadd_comm a.2 b.2 c.2).mp h.2⟩
    · intro h
      exact ⟨(PlasmaAlgebra.hadd_comm a.1 b.1 c.1).mpr h.1,
             (PlasmaAlgebra.hadd_comm a.2 b.2 c.2).mpr h.2⟩
  hadd_weak_unit := by
    intro a
    exact ⟨PlasmaAlgebra.hadd_weak_unit a.1, PlasmaAlgebra.hadd_weak_unit a.2⟩
  hadd_weak_assoc := by
    intro a b c
    obtain ⟨s, hs1, hs2⟩ := PlasmaAlgebra.hadd_weak_assoc a.1 b.1 c.1
    obtain ⟨t, ht1, ht2⟩ := PlasmaAlgebra.hadd_weak_assoc a.2 b.2 c.2
    obtain ⟨u1, v1, hu1, hv1, hs1'⟩ := hs1
    obtain ⟨u2, v2, hu2, hv2, hs2'⟩ := ht1
    obtain ⟨u1', v1', hu1', hv1', hs1''⟩ := hs2
    obtain ⟨u2', v2', hu2', hv2', hs2''⟩ := ht2
    exact ⟨(s, t),
      ⟨(u1, u2), (v1, v2), ⟨hu1, hu2⟩, Prod.ext hv1 hv2, ⟨hs1', hs2'⟩⟩,
      ⟨(u1', u2'), (v1', v2'), Prod.ext hu1' hu2', ⟨hv1', hv2'⟩, ⟨hs1'', hs2''⟩⟩⟩
  hneg_weak_inv := by
    intro a
    obtain ⟨u1, v1, hu1, hv1, hz1⟩ := PlasmaAlgebra.hneg_weak_inv a.1
    obtain ⟨u2, v2, hu2, hv2, hz2⟩ := PlasmaAlgebra.hneg_weak_inv a.2
    exact ⟨(u1, u2), (v1, v2), Prod.ext hu1 hu2, ⟨hv1, hv2⟩, ⟨hz1, hz2⟩⟩
  hmul_one_left := by
    intro a
    exact Prod.ext (PlasmaAlgebra.hmul_one_left a.1) (PlasmaAlgebra.hmul_one_left a.2)
  hmul_distrib_weak := by
    intro c a b x hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨PlasmaAlgebra.hmul_distrib_weak c.1 a.1 b.1 (PlasmaAlgebra.hmul c.1 s.1) ⟨s.1, hs.1, rfl⟩,
           PlasmaAlgebra.hmul_distrib_weak c.2 a.2 b.2 (PlasmaAlgebra.hmul c.2 s.2) ⟨s.2, hs.2, rfl⟩⟩

def walkSimplexProd {n₁ n₂ m : Nat} [NeZero n₁] [NeZero n₂]
    (w₁ : Fin (m + 1) → Powerset n₁) (w₂ : Fin (m + 1) → Powerset n₂)
    (hw₁ : ∀ p q : Fin (m + 1), p.val ≤ q.val → Powerset.le (w₁ p) (w₁ q))
    (hw₂ : ∀ p q : Fin (m + 1), p.val ≤ q.val → Powerset.le (w₂ p) (w₂ q)) :
    NerveSimplex (Powerset n₁ × Powerset n₂) m :=
  let σ₁ : NerveSimplex (Powerset n₁) m :=
    ⟨w₁,
     fun p q => if p.val ≤ q.val then Powerset.symmDiff (w₁ p) (w₁ q) else Powerset.empty n₁,
     fun p q hpq => by
       show w₁ q ∈ₚ PlasmaAlgebra.hadd (w₁ p)
         (if p.val ≤ q.val then Powerset.symmDiff (w₁ p) (w₁ q) else Powerset.empty n₁)
       rw [if_pos hpq]
       refine ⟨fun i hi => ?_, fun i hi => ?_⟩
       · have hw := hw₁ p q hpq i
         cases ha : w₁ p i <;> cases hb : w₁ q i <;> simp_all [Powerset.symmDiff]
       · cases ha : w₁ p i <;> cases hb : w₁ q i <;> simp_all [Powerset.union, Powerset.symmDiff]⟩
  let σ₂ : NerveSimplex (Powerset n₂) m :=
    ⟨w₂,
     fun p q => if p.val ≤ q.val then Powerset.symmDiff (w₂ p) (w₂ q) else Powerset.empty n₂,
     fun p q hpq => by
       show w₂ q ∈ₚ PlasmaAlgebra.hadd (w₂ p)
         (if p.val ≤ q.val then Powerset.symmDiff (w₂ p) (w₂ q) else Powerset.empty n₂)
       rw [if_pos hpq]
       refine ⟨fun i hi => ?_, fun i hi => ?_⟩
       · have hw := hw₂ p q hpq i
         cases ha : w₂ p i <;> cases hb : w₂ q i <;> simp_all [Powerset.symmDiff]
       · cases ha : w₂ p i <;> cases hb : w₂ q i <;> simp_all [Powerset.union, Powerset.symmDiff]⟩
  ⟨fun r => (σ₁.vertices r, σ₂.vertices r),
   fun p q => (σ₁.step p q, σ₂.step p q),
   fun p q hpq => ⟨σ₁.coherent p q hpq, σ₂.coherent p q hpq⟩⟩

def wireSheafLeft : Fin 5 → Powerset 2
  | ⟨0, _⟩ => Powerset.empty 2
  | ⟨1, _⟩ => maskWireT
  | ⟨2, _⟩ => maskWireT
  | ⟨3, _⟩ => Powerset.top 2
  | ⟨4, _⟩ => Powerset.top 2

def wireSheafRight : Fin 5 → Powerset 2
  | ⟨0, _⟩ => Powerset.empty 2
  | ⟨1, _⟩ => Powerset.empty 2
  | ⟨2, _⟩ => maskWireF
  | ⟨3, _⟩ => maskWireF
  | ⟨4, _⟩ => Powerset.top 2

theorem wireSheafLeft_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) : Powerset.le (wireSheafLeft p) (wireSheafLeft q) := by
  intro i hi; fin_cases p <;> fin_cases q <;> (try { exfalso; omega }) <;> fin_cases i <;> simp_all [wireSheafLeft, maskWireT, Powerset.empty, Powerset.singleton, Powerset.top]

theorem wireSheafRight_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) : Powerset.le (wireSheafRight p) (wireSheafRight q) := by
  intro i hi; fin_cases p <;> fin_cases q <;> (try { exfalso; omega }) <;> fin_cases i <;> simp_all [wireSheafRight, maskWireF, Powerset.empty, Powerset.singleton, Powerset.top]

def wireSheafSimplex4 : NerveSimplex (Powerset 2 × Powerset 2) 4 :=
  walkSimplexProd wireSheafLeft wireSheafRight wireSheafLeft_monotone wireSheafRight_monotone

def stageWalk4 (k : Fin 5) : Powerset 4 := fun i => decide (i.val < k.val)

theorem stageWalk4_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) : Powerset.le (stageWalk4 p) (stageWalk4 q) := by
  intro i hi; dsimp [stageWalk4] at hi ⊢; exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) hpq)

def collapseWalkM4 {n : Nat} [NeZero n] (w : Fin 5 → Powerset n)
    (hw : ∀ p q : Fin 5, p.val ≤ q.val → Powerset.le (w p) (w q)) :
    NerveSimplex (Powerset n × Powerset 4) 4 :=
  walkSimplexProd w stageWalk4 hw stageWalk4_monotone

theorem collapseWalkM4_4horn_fillable {n : Nat} [NeZero n] (j : Fin 5) (horn : Horn (Powerset n) 2 j) :
    ∃ (filler : NerveSimplex (Powerset n) 4), ∀ (fidx : Fin 5) (hf : fidx ≠ j), NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_4horn_filling j horn

end Imscribing.PlasmaHolonomic
