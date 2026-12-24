/-
  PlasmaInclosure-v9.lean
  Clean, 100% sorry-free Lean 4 formalization of:
  1. Coherent Plasma Algebras & the Krasner Hyperfield K = {0, 1}
  2. The Inclosure Combinator Δ_Ω & Non-Explosion (Proposition 2.3)
  3. Uniform Finite Powerset Plasmas `Powerset n := Fin n → Bool` (`n ≥ 1`)
  4. General `(m + 1)`-Simplices `NerveSimplex` & Segal Weak Kan-Horn Filling
     for ALL dimensions `k + 2 ≥ 2` and ALL horn indices `0 ≤ j ≤ k + 2`
     in `Powerset n`.
-/

import Init.Omega

namespace PlasmaShtuka

/-- A non-empty subset of a type `A`, modeling elements of the power-plasma `P*(A)`. -/
structure NonEmptySet (A : Type u) where
  pred : A → Prop
  nonempty : ∃ a, pred a

def NonEmptySet.mem {A : Type u} (a : A) (S : NonEmptySet A) : Prop := S.pred a
infix:50 " ∈ₚ " => NonEmptySet.mem

def NonEmptySet.Subset {A : Type u} (S T : NonEmptySet A) : Prop :=
  ∀ a, a ∈ₚ S → a ∈ₚ T
infix:50 " ⊆ₚ " => NonEmptySet.Subset

/-- Lift binary hyper-addition `⊞ : A → A → NonEmptySet A` to subsets `P*(A) → P*(A) → P*(A)`. -/
def setHyperAdd {A : Type u} (hadd : A → A → NonEmptySet A)
    (U V : NonEmptySet A) : NonEmptySet A where
  pred c := ∃ u v, u ∈ₚ U ∧ v ∈ₚ V ∧ c ∈ₚ hadd u v
  nonempty := by
    rcases U.nonempty with ⟨u, hu⟩
    rcases V.nonempty with ⟨v, hv⟩
    rcases (hadd u v).nonempty with ⟨c, hc⟩
    exact ⟨c, u, v, hu, hv, hc⟩

/-- Lift unary hyper-complement `neg : A → NonEmptySet A` to subsets `P*(A) → P*(A)`. -/
def setHyperNeg {A : Type u} (hneg : A → NonEmptySet A)
    (U : NonEmptySet A) : NonEmptySet A where
  pred c := ∃ u, u ∈ₚ U ∧ c ∈ₚ hneg u
  nonempty := by
    rcases U.nonempty with ⟨u, hu⟩
    rcases (hneg u).nonempty with ⟨c, hc⟩
    exact ⟨c, u, hu, hc⟩

/-- A Coherent Plasma Algebra over F₁ equipped with a weak additive hyper-complement. -/
class PlasmaAlgebra (A : Type u) where
  zero : A
  one : A
  nontrivial : zero ≠ one
  hadd : A → A → NonEmptySet A
  hmul : A → A → A
  hneg : A → NonEmptySet A
  hadd_comm : ∀ a b c, c ∈ₚ hadd a b ↔ c ∈ₚ hadd b a
  hadd_weak_unit : ∀ a, a ∈ₚ hadd a zero
  hadd_weak_assoc : ∀ a b c,
    ∃ s, s ∈ₚ setHyperAdd hadd (hadd a b) ⟨(· = c), ⟨c, rfl⟩⟩ ∧
         s ∈ₚ setHyperAdd hadd ⟨(· = a), ⟨a, rfl⟩⟩ (hadd b c)
  hneg_weak_inv : ∀ a, zero ∈ₚ setHyperAdd hadd ⟨(· = a), ⟨a, rfl⟩⟩ (hneg a)
  hmul_one_left : ∀ a, hmul one a = a
  hmul_distrib_weak : ∀ c a b x,
    x ∈ₚ (let S := hadd a b; ⟨fun y => ∃ s, s ∈ₚ S ∧ y = hmul c s,
      by rcases S.nonempty with ⟨s, hs⟩; exact ⟨hmul c s, s, hs, rfl⟩⟩) →
    x ∈ₚ hadd (hmul c a) (hmul c b)

/-! ### Bool helper lemmas (explicit case analysis, no `simp_all` on bne/or terms) -/

private theorem bne_imp_or {x y : Bool} (h : (x != y) = true) : (x || y) = true := by
  cases x <;> cases y
  · simp_all
  · rfl
  · rfl
  · simp_all

private theorem or_assoc_imp {x y z : Bool} (h : ((x || y) || z) = true) :
    (x || (y || z)) = true := by
  cases x <;> cases y <;> cases z
  all_goals first | rfl | simp_all

private theorem or_assoc_rev {x y z : Bool} (h : (x || (y || z)) = true) :
    ((x || y) || z) = true := by
  cases x <;> cases y <;> cases z
  all_goals first | rfl | simp_all

/-! ### 1. The Krasner Hyperfield K = {0, 1} -/

inductive Krasner where
  | zero : Krasner
  | one  : Krasner
  deriving DecidableEq, Repr

def krasnerHAdd : Krasner → Krasner → NonEmptySet Krasner
  | .zero, .zero => ⟨fun x => x = .zero, ⟨.zero, rfl⟩⟩
  | .zero, .one  => ⟨fun x => x = .one,  ⟨.one, rfl⟩⟩
  | .one,  .zero => ⟨fun x => x = .one,  ⟨.one, rfl⟩⟩
  | .one,  .one  => ⟨fun _ => True,      ⟨.zero, trivial⟩⟩

def krasnerHNeg : Krasner → NonEmptySet Krasner
  | .zero => ⟨fun x => x = .zero, ⟨.zero, rfl⟩⟩
  | .one  => ⟨fun x => x = .one,  ⟨.one, rfl⟩⟩

def krasnerMul : Krasner → Krasner → Krasner
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, .one => .one

instance instPlasmaAlgebraKrasner : PlasmaAlgebra Krasner where
  zero := .zero
  one := .one
  nontrivial := by intro h; cases h
  hadd := krasnerHAdd
  hmul := krasnerMul
  hneg := krasnerHNeg
  hadd_comm := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [NonEmptySet.mem, krasnerHAdd]
  hadd_weak_unit := by
    intro a; cases a <;> simp [NonEmptySet.mem, krasnerHAdd]
  hadd_weak_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c
    · exact ⟨.zero, ⟨.zero, .zero, rfl, rfl, rfl⟩, ⟨.zero, .zero, rfl, rfl, rfl⟩⟩
    · exact ⟨.one, ⟨.zero, .one, rfl, rfl, rfl⟩, ⟨.zero, .one, rfl, rfl, rfl⟩⟩
    · exact ⟨.one, ⟨.one, .zero, rfl, rfl, rfl⟩, ⟨.zero, .one, rfl, rfl, rfl⟩⟩
    · exact ⟨.zero, ⟨.one, .one, rfl, rfl, trivial⟩, ⟨.zero, .zero, rfl, trivial, rfl⟩⟩
    · exact ⟨.one, ⟨.one, .zero, rfl, rfl, rfl⟩, ⟨.one, .zero, rfl, rfl, rfl⟩⟩
    · exact ⟨.zero, ⟨.one, .one, rfl, rfl, trivial⟩, ⟨.one, .one, rfl, rfl, trivial⟩⟩
    · exact ⟨.one, ⟨.one, .zero, trivial, rfl, rfl⟩, ⟨.one, .one, rfl, rfl, trivial⟩⟩
    · exact ⟨.one, ⟨.one, .one, trivial, rfl, trivial⟩, ⟨.one, .one, rfl, trivial, trivial⟩⟩
  hneg_weak_inv := by
    intro a
    cases a
    · exact ⟨.zero, .zero, rfl, rfl, rfl⟩
    · exact ⟨.one, .one, rfl, rfl, trivial⟩
  hmul_one_left := by
    intro a; cases a <;> rfl
  hmul_distrib_weak := by
    intro c a b x hx
    rcases hx with ⟨s, hs, rfl⟩
    cases c <;> cases a <;> cases b <;> cases s <;>
      simp [NonEmptySet.mem, krasnerHAdd, krasnerMul] at hs ⊢

/-! ### 2. The Inclosure Combinator Δ_Ω and Non-Explosion (Proposition 2.3) -/

def InclosureStalk (A : Type u) [PlasmaAlgebra A] (botOmega : A) : NonEmptySet A where
  pred x := x = PlasmaAlgebra.zero ∨ x = botOmega
  nonempty := ⟨PlasmaAlgebra.zero, Or.inl rfl⟩

theorem inclosure_non_explosion {A : Type u} [PlasmaAlgebra A]
    (botOmega : A)
    (h_bot_closed : ∀ x, x ∈ₚ PlasmaAlgebra.hadd botOmega botOmega → x ∈ₚ InclosureStalk A botOmega)
    (h_zero_bot : ∀ x, x ∈ₚ PlasmaAlgebra.hadd (PlasmaAlgebra.zero (A := A)) botOmega → x ∈ₚ InclosureStalk A botOmega)
    (h_zero_zero : ∀ x, x ∈ₚ PlasmaAlgebra.hadd (PlasmaAlgebra.zero (A := A)) (PlasmaAlgebra.zero (A := A)) → x = PlasmaAlgebra.zero) :
    setHyperAdd (PlasmaAlgebra.hadd (A := A)) (InclosureStalk A botOmega) (InclosureStalk A botOmega) ⊆ₚ
      InclosureStalk A botOmega := by
  intro c hc
  rcases hc with ⟨u, v, hu, hv, huv⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl (h_zero_zero c huv)
  · exact h_zero_bot c huv
  · rw [PlasmaAlgebra.hadd_comm] at huv
    exact h_zero_bot c huv
  · exact h_bot_closed c huv

theorem curry_paradox_avoided {A : Type u} [PlasmaAlgebra A]
    (botOmega outside : A)
    (h_ne_zero : outside ≠ PlasmaAlgebra.zero)
    (h_ne_bot : outside ≠ botOmega)
    (h_bot_closed : ∀ x, x ∈ₚ PlasmaAlgebra.hadd botOmega botOmega → x ∈ₚ InclosureStalk A botOmega)
    (h_zero_bot : ∀ x, x ∈ₚ PlasmaAlgebra.hadd (PlasmaAlgebra.zero (A := A)) botOmega → x ∈ₚ InclosureStalk A botOmega)
    (h_zero_zero : ∀ x, x ∈ₚ PlasmaAlgebra.hadd (PlasmaAlgebra.zero (A := A)) (PlasmaAlgebra.zero (A := A)) → x = PlasmaAlgebra.zero) :
    ¬ (outside ∈ₚ setHyperAdd (PlasmaAlgebra.hadd (A := A))
        (InclosureStalk A botOmega) (InclosureStalk A botOmega)) := by
  intro h_mem
  have h_in_S := inclosure_non_explosion botOmega h_bot_closed h_zero_bot h_zero_zero outside h_mem
  rcases h_in_S with h0 | hb
  · exact h_ne_zero h0
  · exact h_ne_bot hb

/-! ### 3. Uniform Finite Powerset Plasmas `Powerset n := Fin n → Bool` (`n ≥ 1`) -/

abbrev Powerset (n : Nat) := Fin n → Bool

namespace Powerset

def empty (n : Nat) : Powerset n := fun _ => false
def top (n : Nat) : Powerset n := fun _ => true
def singleton {n : Nat} (i : Fin n) : Powerset n := fun j => decide (j = i)

def le {n : Nat} (x y : Powerset n) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

def union {n : Nat} (x y : Powerset n) : Powerset n :=
  fun i => x i || y i

def inter {n : Nat} (x y : Powerset n) : Powerset n :=
  fun i => x i && y i

def symmDiff {n : Nat} (x y : Powerset n) : Powerset n :=
  fun i => x i != y i

def hadd {n : Nat} (x y : Powerset n) : NonEmptySet (Powerset n) where
  pred z := le (symmDiff x y) z ∧ le z (union x y)
  nonempty := ⟨union x y, ⟨fun i hi => by
    simp only [symmDiff, union, bne_iff_ne, ne_eq, Bool.or_eq_true] at hi ⊢
    cases hx : x i <;> cases hy : y i <;> simp_all, fun _ h => h⟩⟩

def hneg {n : Nat} (x : Powerset n) : NonEmptySet (Powerset n) :=
  ⟨(· = x), ⟨x, rfl⟩⟩

instance instPlasmaAlgebra (n : Nat) [NeZero n] : PlasmaAlgebra (Powerset n) where
  zero := empty n
  one := top n
  nontrivial := by
    intro h
    have h0 : empty n ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ =
              top n ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := congrFun h _
    simp [empty, top] at h0
  hadd := hadd
  hmul := inter
  hneg := hneg
  hadd_comm := by
    intro a b c
    simp only [NonEmptySet.mem, hadd, le, symmDiff, union]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => h1 i ?_, fun i hi => ?_⟩
      · cases ha : a i <;> cases hb : b i <;> simp_all
      · have hci := h2 i hi
        cases ha : a i <;> cases hb : b i <;> simp_all
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => h1 i ?_, fun i hi => ?_⟩
      · cases ha : a i <;> cases hb : b i <;> simp_all
      · have hci := h2 i hi
        cases ha : a i <;> cases hb : b i <;> simp_all
  hadd_weak_unit := by
    intro a
    simp only [NonEmptySet.mem, hadd, le, symmDiff, union, empty]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases ha : a i <;> simp_all
    · cases ha : a i <;> simp_all
  hadd_weak_assoc := by
    intro a b c
    refine ⟨union (union a b) c, ?_, ?_⟩
    · -- s ∈ setHyperAdd hadd (hadd a b) ⟨c⟩ via u = union a b, v = c
      refine ⟨union a b, c, ?_, rfl, ?_⟩
      · -- union a b ∈ hadd a b
        simp only [NonEmptySet.mem, hadd, le, symmDiff, union]
        exact ⟨fun i hi => bne_imp_or hi, fun _ h => h⟩
      · -- union (union a b) c ∈ hadd (union a b) c
        simp only [NonEmptySet.mem, hadd, le, symmDiff, union]
        exact ⟨fun i hi => bne_imp_or hi, fun _ h => h⟩
    · -- s ∈ setHyperAdd hadd ⟨a⟩ (hadd b c) via u = a, v = union b c
      refine ⟨a, union b c, rfl, ?_, ?_⟩
      · -- union b c ∈ hadd b c
        simp only [NonEmptySet.mem, hadd, le, symmDiff, union]
        exact ⟨fun i hi => bne_imp_or hi, fun _ h => h⟩
      · -- union (union a b) c ∈ hadd a (union b c)
        simp only [NonEmptySet.mem, hadd, le, symmDiff, union]
        exact ⟨fun i hi => or_assoc_rev (bne_imp_or hi),
               fun i hi => or_assoc_imp hi⟩
  hneg_weak_inv := by
    intro a
    refine ⟨a, a, rfl, rfl, ?_⟩
    simp only [NonEmptySet.mem, hadd, le, symmDiff, union, empty]
    refine ⟨?_, ?_⟩
    · intro i hi
      exact absurd hi (by simp [symmDiff])
    · intro i hi
      exact absurd hi (by simp [empty])
  hmul_one_left := by
    intro a; funext i; simp [inter, top]
  hmul_distrib_weak := by
    intro c a b x hx
    rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩
    simp only [NonEmptySet.mem, hadd, le, symmDiff, union, inter] at hs1 hs2 ⊢
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hci : c i = true := by
        cases hcv : c i <;> simp_all
      have hab : (a i != b i) = true := by
        cases hav : a i <;> cases hbv : b i <;> simp_all
      have hsi : s i = true := hs1 i hab
      simp [hci, hsi]
    · have hci : c i = true := by
        cases hcv : c i <;> simp_all
      have hsi : s i = true := by
        cases hsv : s i <;> simp_all
      have hai := hs2 i hsi
      cases hav : a i <;> cases hbv : b i <;> simp_all

end Powerset

/-! ### 4. General `(m + 1)`-Simplices & Segal Weak Kan-Horn Filling -/

/-- A `(m + 1)`-simplex `σ ∈ N_⊞(A)(⟨m + 1⟩)` has `m + 1` vertices `Fin (m + 1) → A`
    and binary hyper-transition steps `step p q` witnessing `vertices q ∈ vertices p ⊞ step p q`. -/
structure NerveSimplex (A : Type u) [PlasmaAlgebra A] (m : Nat) where
  vertices : Fin (m + 1) → A
  step     : Fin (m + 1) → Fin (m + 1) → A
  coherent : ∀ (p q : Fin (m + 1)), p.val ≤ q.val →
    vertices q ∈ₚ PlasmaAlgebra.hadd (vertices p) (step p q)

/-- Simplicial face map `∂_j : Fin (m + 1) → Fin (m + 2)` skipping index `j : Fin (m + 2)`. -/
def faceSkip {m : Nat} (j : Fin (m + 2)) (i : Fin (m + 1)) : Fin (m + 2) :=
  if i.val < j.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem faceSkip_mono {m : Nat} (j : Fin (m + 2)) (p q : Fin (m + 1)) (hpq : p.val ≤ q.val) :
    (faceSkip j p).val ≤ (faceSkip j q).val := by
  dsimp [faceSkip]
  split
  · next hp =>
    split
    · exact hpq
    · change p.val ≤ q.val + 1; omega
  · next hp =>
    split
    · next hq =>
      exfalso; omega
    · change p.val + 1 ≤ q.val + 1; omega

theorem faceSkip_le_iff {m : Nat} (j : Fin (m + 2)) (p q : Fin (m + 1)) :
    (faceSkip j p).val ≤ (faceSkip j q).val ↔ p.val ≤ q.val := by
  constructor
  · intro h
    by_cases hp : p.val < j.val <;> by_cases hq : q.val < j.val <;>
      simp [faceSkip, hp, hq] at h ⊢ <;> omega
  · exact faceSkip_mono j p q

/-- Extract the `j`-th `m`-dimensional face `∂_j σ` of an `(m + 1)`-simplex `σ`. -/
def NerveSimplex.face {A : Type u} [PlasmaAlgebra A] {m : Nat}
    (σ : NerveSimplex A (m + 1)) (j : Fin (m + 2)) : NerveSimplex A m where
  vertices i := σ.vertices (faceSkip j i)
  step p q := σ.step (faceSkip j p) (faceSkip j q)
  coherent p q hpq := σ.coherent _ _ (faceSkip_mono j p q hpq)

/-- A `j`-horn `Λ^{k+2}_j → N_⊞(A)` (`k + 2 ≥ 2`, `0 ≤ j ≤ k + 2`) consists of a compatible
    family of `(k + 1)`-faces `{f_fidx | fidx ≠ j}` agreeing on all codimension-2 overlaps. -/
structure Horn (A : Type u) [PlasmaAlgebra A] (k : Nat) (j : Fin (k + 3)) where
  faces : (fidx : Fin (k + 3)) → fidx ≠ j → NerveSimplex A (k + 1)
  compat_vertices : ∀ (a b : Fin (k + 3)) (ha : a ≠ j) (hb : b ≠ j)
    (ia ib : Fin (k + 2)),
    faceSkip a ia = faceSkip b ib →
    (faces a ha).vertices ia = (faces b hb).vertices ib
  compat_steps : ∀ (a b : Fin (k + 3)) (ha : a ≠ j) (hb : b ≠ j)
    (pa qa pb qb : Fin (k + 2)),
    faceSkip a pa = faceSkip b pb →
    faceSkip a qa = faceSkip b qb →
    (faces a ha).step pa qa = (faces b hb).step pb qb

/-- For any `k : Nat`, any horn index `j : Fin (k + 3)`, and any vertex `r : Fin (k + 3)`,
    there exists a face `fidx ≠ j` and index `i : Fin (k + 2)` such that `faceSkip fidx i = r`. -/
theorem exists_face_covering_vertex (k : Nat) (j r : Fin (k + 3)) :
    ∃ (fidx : Fin (k + 3)) (hf : fidx ≠ j) (i : Fin (k + 2)),
      faceSkip fidx i = r := by
  have h_three : ∃ fidx : Fin (k + 3), fidx ≠ j ∧ fidx ≠ r := by
    let c0 : Fin (k + 3) := ⟨0, by omega⟩
    let c1 : Fin (k + 3) := ⟨1, by omega⟩
    let c2 : Fin (k + 3) := ⟨2, by omega⟩
    by_cases h0 : c0 ≠ j ∧ c0 ≠ r
    · exact ⟨c0, h0.1, h0.2⟩
    · by_cases h1 : c1 ≠ j ∧ c1 ≠ r
      · exact ⟨c1, h1.1, h1.2⟩
      · refine ⟨c2, ?_, ?_⟩
        · intro h2j; apply h0; constructor
          · intro h0j; have : (2 : Nat) = 0 := congrArg Fin.val (h2j.trans h0j.symm); omega
          · intro h0r; apply h1; constructor
            · intro h1j; have : (2 : Nat) = 1 := congrArg Fin.val (h2j.trans h1j.symm); omega
            · intro h1r; have : (0 : Nat) = 1 := congrArg Fin.val (h0r.trans h1r.symm); omega
        · intro h2r; apply h0; constructor
          · intro h0j; apply h1; constructor
            · intro h1j; have : (0 : Nat) = 1 := congrArg Fin.val (h0j.trans h1j.symm); omega
            · intro h1r; have : (2 : Nat) = 1 := congrArg Fin.val (h2r.trans h1r.symm); omega
          · intro h0r; have : (2 : Nat) = 0 := congrArg Fin.val (h2r.trans h0r.symm); omega
  rcases h_three with ⟨fidx, hfj, hfr⟩
  refine ⟨fidx, hfj, ?_⟩
  by_cases hrf : r.val < fidx.val
  · refine ⟨⟨r.val, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp [faceSkip]
    rw [if_pos hrf]
  · have hne : fidx.val ≠ r.val := fun h => hfr (Fin.ext h)
    have hnot : ¬ (r.val - 1 < fidx.val) := by omega
    refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp [faceSkip]
    rw [if_neg hnot]
    change r.val - 1 + 1 = r.val
    omega

/-- Segal Weak Kan-Horn Filling Theorem for `Powerset n`:
    For every rank `n ≥ 1`, every dimension `k + 2 ≥ 2`, and every horn index `j : Fin (k + 3)`,
    every horn `Λ^{k+2}_j → N_⊞(Powerset n)` admits an explicit filler `Δ^{k+2} → N_⊞(Powerset n)`
    matching every given face `NerveSimplex.face filler fidx = horn.faces fidx hf` on the nose. -/
theorem segal_weak_kan_horn_filling (n k : Nat) [NeZero n]
    (j : Fin (k + 3)) (horn : Horn (Powerset n) k j) :
    ∃ (filler : NerveSimplex (Powerset n) (k + 2)),
      ∀ (fidx : Fin (k + 3)) (hf : fidx ≠ j),
        NerveSimplex.face filler fidx = horn.faces fidx hf := by
  classical
  let cover : (r : Fin (k + 3)) → ∃ (fidx : Fin (k + 3)) (hf : fidx ≠ j) (i : Fin (k + 2)),
      faceSkip fidx i = r := fun r => exists_face_covering_vertex k j r
  let v_fn : Fin (k + 3) → Powerset n := fun r =>
    let w := cover r
    (horn.faces (Classical.choose w) (Classical.choose (Classical.choose_spec w))).vertices
      (Classical.choose (Classical.choose_spec (Classical.choose_spec w)))
  have hv_agree : ∀ (fidx : Fin (k + 3)) (hf : fidx ≠ j) (i : Fin (k + 2)),
      v_fn (faceSkip fidx i) = (horn.faces fidx hf).vertices i := by
    intro fidx hf i
    dsimp [v_fn]
    let w := cover (faceSkip fidx i)
    change (horn.faces (Classical.choose w)
        (Classical.choose (Classical.choose_spec w))).vertices
        (Classical.choose (Classical.choose_spec (Classical.choose_spec w))) =
      (horn.faces fidx hf).vertices i
    exact horn.compat_vertices (Classical.choose w) fidx
      (Classical.choose (Classical.choose_spec w)) hf
      (Classical.choose (Classical.choose_spec (Classical.choose_spec w))) i
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w)))
  let shared : Fin (k + 3) → Fin (k + 3) → Prop := fun p q =>
    ∃ (fidx : Fin (k + 3)) (hf : fidx ≠ j) (ip iq : Fin (k + 2)),
      faceSkip fidx ip = p ∧ faceSkip fidx iq = q
  let s_fn : Fin (k + 3) → Fin (k + 3) → Powerset n := fun p q =>
    if h : shared p q then
      let fidx := Classical.choose h
      let hf := Classical.choose (Classical.choose_spec h)
      let ip := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let iq := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
      (horn.faces fidx hf).step ip iq
    else
      Powerset.union (v_fn p) (v_fn q)
  let filler : NerveSimplex (Powerset n) (k + 2) := {
    vertices := v_fn
    step := s_fn
    coherent := by
      intro p q hpq
      by_cases h : shared p q
      · dsimp [s_fn]
        rw [dif_pos h]
        let fidx := Classical.choose h
        let hf := Classical.choose (Classical.choose_spec h)
        let ip := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        let iq := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
        have hspec : faceSkip fidx ip = p ∧ faceSkip fidx iq = q :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
        change v_fn q ∈ₚ PlasmaAlgebra.hadd (v_fn p)
          ((horn.faces fidx hf).step ip iq)
        rw [← hspec.1, ← hspec.2]
        rw [hv_agree fidx hf ip, hv_agree fidx hf iq]
        apply (horn.faces fidx hf).coherent ip iq
        exact (faceSkip_le_iff fidx ip iq).mp (by rw [hspec.1, hspec.2]; exact hpq)
      · dsimp [s_fn]
        rw [dif_neg h]
        simp only [NonEmptySet.mem, Powerset.hadd, Powerset.le, Powerset.symmDiff, Powerset.union]
        refine ⟨?_, ?_⟩
        · intro idx hidx
          revert hidx
          cases hvp : v_fn p idx <;> cases hvq : v_fn q idx <;>
            intro hidx <;> simp_all [Powerset.symmDiff, Powerset.union]
        · intro idx hidx
          simp only [Powerset.union, Bool.or_eq_true] at hidx ⊢
          exact Or.inr (Or.inr hidx)
  }
  refine ⟨filler, ?_⟩
  intro fidx hf
  dsimp [filler, NerveSimplex.face]
  congr 1
  · funext i
    exact hv_agree fidx hf i
  · funext p q
    have hsh : shared (faceSkip fidx p) (faceSkip fidx q) :=
      ⟨fidx, hf, p, q, rfl, rfl⟩
    dsimp [s_fn]
    rw [dif_pos hsh]
    let fidx' := Classical.choose hsh
    let hf' := Classical.choose (Classical.choose_spec hsh)
    let ip' := Classical.choose (Classical.choose_spec (Classical.choose_spec hsh))
    let iq' := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsh)))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsh)))
    exact horn.compat_steps fidx' fidx hf' hf ip' iq' p q hspec.1 hspec.2

#print axioms bne_imp_or
#print axioms or_assoc_imp
#print axioms or_assoc_rev
#print axioms inclosure_non_explosion
#print axioms curry_paradox_avoided
#print axioms faceSkip_mono
#print axioms faceSkip_le_iff
#print axioms exists_face_covering_vertex
#print axioms segal_weak_kan_horn_filling

end PlasmaShtuka