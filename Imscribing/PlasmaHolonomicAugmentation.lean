import Mathlib.Data.Nat.Basic
import Imscribing.PlasmaInclosure
import Imscribing.PlasmaShtukaBridge
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Imscribing.PlasmaHolonomic

open PlasmaShtuka Imscribing.PlasmaBridge PlasmaShtuka.Powerset

/-! 
  Assuming prior imports of PlasmaShtuka (Powerset, PlasmaAlgebra, NerveSimplex, Horn, segal_weak_kkan_horn_filling) 
  and HermeticTrilattice (Sixteen3, leInfo, leTruth, leFalsity, Inc, IncSeq).
-/

/-! ### 6. Belnap Wire Frobenius Split-Fuse & Atomic Sheaf Cover (`Both = 11`) -/

def maskWireT {n : Nat} [NeZero n] : Powerset n := fun i => decide (i.val % 2 = 0)
def maskWireF {n : Nat} [NeZero n] : Powerset n := fun i => decide (i.val % 2 = 1)

def wireDeltaT {n : Nat} [NeZero n] (w : Powerset n) : Powerset n := PlasmaAlgebra.hmul w maskWireT
def wireDeltaF {n : Nat} [NeZero n] (w : Powerset n) : Powerset n := PlasmaAlgebra.hmul w maskWireF

theorem wire_frobenius_singleton {n : Nat} [NeZero n] (w z : Powerset n) :
    z ∈ₚ PlasmaAlgebra.hadd (wireDeltaT w) (wireDeltaF w) ↔ z = w := by
  have hsd : (Powerset.symmDiff (wireDeltaT w) (wireDeltaF w)) = w := by
    funext i
    by_cases hi : i.val % 2 = 0
    · have hi1 : ¬ (i.val % 2 = 1) := by omega
      simp only [wireDeltaT, wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, Powerset.symmDiff,
        maskWireT, maskWireF, hi, hi1, decide_true, decide_false]
      cases hw : w i <;> simp [hw]
    · have hi1 : i.val % 2 = 1 := by omega
      have hi0 : ¬ (i.val % 2 = 0) := hi
      simp only [wireDeltaT, wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, Powerset.symmDiff,
        maskWireT, maskWireF, hi0, hi1, decide_true, decide_false]
      cases hw : w i <;> simp [hw]
  have hun : (Powerset.union (wireDeltaT w) (wireDeltaF w)) = w := by
    funext i
    by_cases hi : i.val % 2 = 0
    · have hi1 : ¬ (i.val % 2 = 1) := by omega
      simp only [wireDeltaT, wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, Powerset.union,
        maskWireT, maskWireF, hi, hi1, decide_true, decide_false]
      cases hw : w i <;> simp [hw]
    · have hi1 : i.val % 2 = 1 := by omega
      have hi0 : ¬ (i.val % 2 = 0) := hi
      simp only [wireDeltaT, wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, Powerset.union,
        maskWireT, maskWireF, hi0, hi1, decide_true, decide_false]
      cases hw : w i <;> simp [hw]
  constructor
  · intro hz
    obtain ⟨hlo, hhi⟩ := hz
    funext i
    have h1 : w i = true → z i = true := by
      have hh := hlo i
      rw [hsd] at hh
      exact hh
    have h2 : z i = true → w i = true := by
      have hh := hhi i
      rw [hun] at hh
      exact hh
    cases hw : w i <;> cases hz' : z i <;> simp_all
  · intro h
    subst h
    constructor
    · intro i hi
      rw [hsd] at hi
      exact hi
    · intro i hi
      rw [hun]
      exact hi

theorem wireDeltaT_le_mask {n : Nat} [NeZero n] (w : Powerset n) :
    Powerset.le (wireDeltaT w) maskWireT := by
  intro i hi
  simp only [wireDeltaT, PlasmaAlgebra.hmul, Powerset.inter, maskWireT] at hi ⊢
  exact (Bool.and_eq_true_iff.mp hi).2

theorem wireDeltaF_le_mask {n : Nat} [NeZero n] (w : Powerset n) :
    Powerset.le (wireDeltaF w) maskWireF := by
  intro i hi
  simp only [wireDeltaF, PlasmaAlgebra.hmul, Powerset.inter, maskWireF] at hi ⊢
  exact (Bool.and_eq_true_iff.mp hi).2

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
    simp only [boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter,
      Powerset.symmDiff, unpinnedMask]
    cases hp : pinned i <;> cases hx : x i <;> simp [boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter, Powerset.union, Powerset.symmDiff, unpinnedMask, hp, hx]
  have hun : Powerset.union (boundaryMoat pinned x) (subspaceBridge pinned x) = x := by
    funext i
    simp only [boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter,
      Powerset.union, unpinnedMask]
    cases hp : pinned i <;> cases hx : x i <;> simp [boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter, Powerset.union, Powerset.symmDiff, unpinnedMask, hp, hx]
  constructor
  · intro hz
    obtain ⟨hlo, hhi⟩ := hz
    funext i
    have h1 : x i = true → z i = true := by
      have hh := hlo i
      rw [hsd] at hh
      exact hh
    have h2 : z i = true → x i = true := by
      have hh := hhi i
      rw [hun] at hh
      exact hh
    cases hx : x i <;> cases hz' : z i <;> simp_all
  · intro h
    subst h
    constructor
    · intro i hi
      rw [hsd] at hi
      exact hi
    · intro i hi
      rw [hun]
      exact hi

theorem subspaceBridge_le_unpinned {n : Nat} [NeZero n] (pinned x : Powerset n) :
    Powerset.le (subspaceBridge pinned x) (unpinnedMask pinned) := by
  intro i hi
  simp only [subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter, unpinnedMask] at hi ⊢
  exact (Bool.and_eq_true_iff.mp hi).2

theorem f2_kernel_splits_on_boundary {n : Nat} [NeZero n] (pinned a b : Powerset n) :
    a = b ↔ (boundaryMoat pinned a = boundaryMoat pinned b ∧ subspaceBridge pinned a = subspaceBridge pinned b) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro ⟨hmoat, hbridge⟩
    funext i
    have hm := congr_fun hmoat i
    have hb2 := congr_fun hbridge i
    cases hp : pinned i <;> cases ha : a i <;> cases hb : b i <;>
      simp [boundaryMoat, subspaceBridge, PlasmaAlgebra.hmul, Powerset.inter, unpinnedMask, hp, ha, hb] at hm hb2 ⊢

/-! ### 8. Simplicial 3-Horn / 4-Horn Kan Filling (`m = 4`) & 5-Stage Collapse Walk -/

theorem segal_weak_kan_3horn_filling {n : Nat} [NeZero n] (j : Fin 4) (horn : Horn (Powerset n) 1 j) :
    ∃ (filler : NerveSimplex (Powerset n) 3), ∀ (fidx : Fin 4) (hf : fidx ≠ j), NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling n 1 j horn

theorem segal_weak_kan_4horn_filling {n : Nat} [NeZero n] (j : Fin 5) (horn : Horn (Powerset n) 2 j) :
    ∃ (filler : NerveSimplex (Powerset n) 4), ∀ (fidx : Fin 5) (hf : fidx ≠ j), NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling n 2 j horn


/-- Product instance: componentwise plasma algebra on pairs of powersets. -/
instance instPlasmaAlgebraProd {n₁ n₂ : Nat} [NeZero n₁] [NeZero n₂] :
    PlasmaAlgebra (Powerset n₁ × Powerset n₂) where
  zero := (Powerset.empty n₁, Powerset.empty n₂)
  one := (Powerset.top n₁, Powerset.top n₂)
  nontrivial := by
    intro h
    have h0 := congrFun (congrArg Prod.fst h) ⟨0, NeZero.pos _⟩
    simp [Powerset.empty, Powerset.top] at h0
  hadd a b := ⟨fun c => c.1 ∈ₚ Powerset.hadd a.1 b.1 ∧ c.2 ∈ₚ Powerset.hadd a.2 b.2,
    by
      obtain ⟨c₁, hc₁⟩ := (Powerset.hadd a.1 b.1).nonempty
      obtain ⟨c₂, hc₂⟩ := (Powerset.hadd a.2 b.2).nonempty
      exact ⟨(c₁, c₂), hc₁, hc₂⟩⟩
  hmul a b := (PlasmaAlgebra.hmul a.1 b.1, PlasmaAlgebra.hmul a.2 b.2)
  hneg a := ⟨fun c => c.1 ∈ₚ PlasmaAlgebra.hneg a.1 ∧ c.2 ∈ₚ PlasmaAlgebra.hneg a.2,
    by
      obtain ⟨c₁, hc₁⟩ := (PlasmaAlgebra.hneg a.1).nonempty
      obtain ⟨c₂, hc₂⟩ := (PlasmaAlgebra.hneg a.2).nonempty
      exact ⟨(c₁, c₂), hc₁, hc₂⟩⟩
  hadd_comm a b c := by
    simp only [NonEmptySet.mem]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(PlasmaAlgebra.hadd_comm a.1 b.1 c.1).mp h1,
        (PlasmaAlgebra.hadd_comm a.2 b.2 c.2).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(PlasmaAlgebra.hadd_comm a.1 b.1 c.1).mpr h1,
        (PlasmaAlgebra.hadd_comm a.2 b.2 c.2).mpr h2⟩
  hadd_weak_unit a := by
    simp only [NonEmptySet.mem]
    exact ⟨PlasmaAlgebra.hadd_weak_unit a.1, PlasmaAlgebra.hadd_weak_unit a.2⟩
  hadd_weak_assoc a b c := by
    obtain ⟨s₁, hs₁a, hs₁b⟩ := PlasmaAlgebra.hadd_weak_assoc a.1 b.1 c.1
    obtain ⟨s₂, hs₂a, hs₂b⟩ := PlasmaAlgebra.hadd_weak_assoc a.2 b.2 c.2
    obtain ⟨u₁, v₁, hu₁, hv₁, hsw₁⟩ := hs₁a
    obtain ⟨u₂, v₂, hu₂, hv₂, hsw₂⟩ := hs₂a
    obtain ⟨w₁, x₁, hw₁, hx₁, htw₁⟩ := hs₁b
    obtain ⟨w₂, x₂, hw₂, hx₂, htw₂⟩ := hs₂b
    refine ⟨(s₁, s₂), ?_, ?_⟩
    · refine ⟨(u₁, u₂), (v₁, v₂), ?_, ?_, ?_⟩
      · exact ⟨hu₁, hu₂⟩
      · exact Prod.ext_iff.mpr ⟨hv₁, hv₂⟩
      · exact ⟨hsw₁, hsw₂⟩
    · refine ⟨(w₁, w₂), (x₁, x₂), ?_, ?_, ?_⟩
      · exact Prod.ext_iff.mpr ⟨hw₁, hw₂⟩
      · exact ⟨hx₁, hx₂⟩
      · exact ⟨htw₁, htw₂⟩
  hneg_weak_inv a := by
    obtain ⟨u₁, w₁, hw₁, hv₁⟩ := PlasmaAlgebra.hneg_weak_inv a.1
    obtain ⟨u₂, w₂, hw₂, hv₂⟩ := PlasmaAlgebra.hneg_weak_inv a.2
    refine ⟨(u₁, u₂), (w₁, w₂), ?_, ?_, ?_⟩
    · exact Prod.ext_iff.mpr ⟨hw₁, hw₂⟩
    · exact ⟨hv₁.1, hv₂.1⟩
    · exact ⟨hv₁.2, hv₂.2⟩
  hmul_one_left a := by
    apply Prod.ext
    · exact PlasmaAlgebra.hmul_one_left a.1
    · exact PlasmaAlgebra.hmul_one_left a.2
  hmul_distrib_weak c a b x hx := by
    obtain ⟨s, hs, rfl⟩ := hx
    constructor
    · exact PlasmaAlgebra.hmul_distrib_weak c.1 a.1 b.1 (PlasmaAlgebra.hmul c.1 s.1) ⟨s.1, hs.1, rfl⟩
    · exact PlasmaAlgebra.hmul_distrib_weak c.2 a.2 b.2 (PlasmaAlgebra.hmul c.2 s.2) ⟨s.2, hs.2, rfl⟩

def walkSimplexProd {n₁ n₂ m : Nat} [NeZero n₁] [NeZero n₂]
    (w₁ : Fin (m + 1) → Powerset n₁) (w₂ : Fin (m + 1) → Powerset n₂)
    (hw₁ : ∀ p q : Fin (m + 1), p.val ≤ q.val → Powerset.le (w₁ p) (w₁ q))
    (hw₂ : ∀ p q : Fin (m + 1), p.val ≤ q.val → Powerset.le (w₂ p) (w₂ q)) :
    NerveSimplex (Powerset n₁ × Powerset n₂) m :=
  let σ₁ : NerveSimplex (Powerset n₁) m := ⟨w₁, fun p q => if p.val ≤ q.val then Powerset.symmDiff (w₁ p) (w₁ q) else Powerset.empty n₁,
              fun p q hpq => ⟨fun i hi => by change (w₁ p).symmDiff (if p.val ≤ q.val then Powerset.symmDiff (w₁ p) (w₁ q) else Powerset.empty n₁) i = true at hi; rw [if_pos hpq] at hi; cases h1 : w₁ p i <;> cases h2 : w₁ q i <;> simp [Powerset.symmDiff, Powerset.union, h1, h2] at hi ⊢, fun i hi => by cases h1 : w₁ p i <;> cases h2 : w₁ q i <;> simp only [h1, h2, if_pos hpq, Powerset.symmDiff, Powerset.union] at hi ⊢ <;> simp_all⟩⟩
  let σ₂ : NerveSimplex (Powerset n₂) m := ⟨w₂, fun p q => if p.val ≤ q.val then Powerset.symmDiff (w₂ p) (w₂ q) else Powerset.empty n₂,
              fun p q hpq => ⟨fun i hi => by change (w₂ p).symmDiff (if p.val ≤ q.val then Powerset.symmDiff (w₂ p) (w₂ q) else Powerset.empty n₂) i = true at hi; rw [if_pos hpq] at hi; cases h1 : w₂ p i <;> cases h2 : w₂ q i <;> simp [Powerset.symmDiff, Powerset.union, h1, h2] at hi ⊢, fun i hi => by cases h1 : w₂ p i <;> cases h2 : w₂ q i <;> simp only [h1, h2, if_pos hpq, Powerset.symmDiff, Powerset.union] at hi ⊢ <;> simp_all⟩⟩
  ⟨fun r => (σ₁.vertices r, σ₂.vertices r),
    fun p q => (σ₁.step p q, σ₂.step p q),
    fun p q hpq => ⟨σ₁.coherent p q hpq, σ₂.coherent p q hpq⟩⟩

def wireSheafLeft : Fin 5 → Powerset 2 := fun i =>
  if i.val = 0 then Powerset.empty 2
  else if i.val ≤ 2 then maskWireT
  else Powerset.top 2

def wireSheafRight : Fin 5 → Powerset 2 := fun i =>
  if i.val ≤ 1 then Powerset.empty 2
  else if i.val ≤ 3 then maskWireF
  else Powerset.top 2

theorem wireSheafLeft_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) : Powerset.le (wireSheafLeft p) (wireSheafLeft q) := by
  intro i hi; fin_cases p <;> fin_cases q <;> (try { exfalso; omega }) <;> fin_cases i <;> simp_all [wireSheafLeft, maskWireT, Powerset.empty, Powerset.top]

theorem wireSheafRight_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) : Powerset.le (wireSheafRight p) (wireSheafRight q) := by
  intro i hi; fin_cases p <;> fin_cases q <;> (try { exfalso; omega }) <;> fin_cases i <;> simp_all [wireSheafRight, maskWireF, Powerset.empty, Powerset.singleton, Powerset.top]

end Imscribing.PlasmaHolonomic
