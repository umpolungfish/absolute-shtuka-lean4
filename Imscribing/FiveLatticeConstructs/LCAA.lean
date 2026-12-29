import Init

/-!
LCAA: the nematic director carries a two-sheet orientation cover, while
integer point-defect charge is acted on by sheet exchange through sign.
The resulting charge carrier is the semidirect product Z ⋊ Z₂. The algebra
below is stated for any abelian group with a genuine Z₂ action, so the same
fusion proof applies to the homotopy charge group π₂(RP²) ≅ Z.
-/

namespace Imscribing.FiveLatticeConstructs.LCAA

structure AbelianGroupData (C : Type) where
  zero : C
  add : C → C → C
  neg : C → C
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  neg_add : ∀ a, add (neg a) a = zero

structure Z2Action {C : Type} (G : AbelianGroupData C) where
  act : Bool → C → C
  act_false : ∀ a, act false a = a
  act_zero : ∀ s, act s G.zero = G.zero
  act_add : ∀ s a b, act s (G.add a b) = G.add (act s a) (act s b)
  act_comp : ∀ s t a, act s (act t a) = act (xor s t) a

structure RP2Charge (C : Type) where
  sheet : Bool
  charge : C
  deriving DecidableEq, Repr

theorem RP2Charge.ext {C : Type} {a b : RP2Charge C}
    (hs : a.sheet = b.sheet) (hq : a.charge = b.charge) : a = b := by
  cases a
  cases b
  cases hs
  cases hq
  rfl

def fuse {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a b : RP2Charge C) : RP2Charge C :=
  ⟨xor a.sheet b.sheet, G.add a.charge (A.act a.sheet b.charge)⟩

def unit {C : Type} (G : AbelianGroupData C) : RP2Charge C :=
  ⟨false, G.zero⟩

def inverse {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a : RP2Charge C) : RP2Charge C :=
  ⟨a.sheet, A.act a.sheet (G.neg a.charge)⟩

theorem fuse_assoc {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a b c : RP2Charge C) : fuse G A (fuse G A a b) c = fuse G A a (fuse G A b c) := by
  rcases a with ⟨sa, qa⟩
  rcases b with ⟨sb, qb⟩
  rcases c with ⟨sc, qc⟩
  apply RP2Charge.ext
  · cases sa <;> cases sb <;> cases sc <;> rfl
  · change G.add (G.add qa (A.act sa qb)) (A.act (xor sa sb) qc) =
      G.add qa (A.act sa (G.add qb (A.act sb qc)))
    rw [A.act_add, A.act_comp]
    exact G.add_assoc qa (A.act sa qb) (A.act (xor sa sb) qc)

theorem unit_fuse {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a : RP2Charge C) : fuse G A (unit G) a = a := by
  rcases a with ⟨s, q⟩
  apply RP2Charge.ext
  · cases s <;> rfl
  · change G.add G.zero (A.act false q) = q
    rw [A.act_false, G.zero_add]

theorem fuse_unit {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a : RP2Charge C) : fuse G A a (unit G) = a := by
  rcases a with ⟨s, q⟩
  apply RP2Charge.ext
  · cases s <;> rfl
  · change G.add q (A.act s G.zero) = q
    rw [A.act_zero, G.add_zero]

theorem inverse_right {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a : RP2Charge C) : fuse G A a (inverse G A a) = unit G := by
  rcases a with ⟨s, q⟩
  apply RP2Charge.ext
  · cases s <;> rfl
  · change G.add q (A.act s (A.act s (G.neg q))) = G.zero
    rw [A.act_comp]
    cases s with
    | false =>
        change G.add q (A.act false (G.neg q)) = G.zero
        rw [A.act_false, G.add_neg]
    | true =>
        change G.add q (A.act false (G.neg q)) = G.zero
        rw [A.act_false, G.add_neg]

theorem inverse_left {C : Type} (G : AbelianGroupData C) (A : Z2Action G)
    (a : RP2Charge C) : fuse G A (inverse G A a) a = unit G := by
  rcases a with ⟨s, q⟩
  apply RP2Charge.ext
  · cases s <;> rfl
  · change G.add (A.act s (G.neg q)) (A.act s q) = G.zero
    rw [← A.act_add, G.neg_add, A.act_zero]

/-! A symmetric traceless rank-two tensor in three dimensions has five
    independent coordinates. The remaining diagonal coordinate is fixed by
    the vanishing trace equation in the additive group. -/
structure QTensor (C : Type) (G : AbelianGroupData C) where
  q11 : C
  q12 : C
  q13 : C
  q22 : C
  q23 : C
  q33 : C
  traceless : G.add (G.add q11 q22) q33 = G.zero

def tracelessCompletion {C : Type} (G : AbelianGroupData C)
    (q11 q12 q13 q22 q23 : C) : QTensor C G where
  q11 := q11
  q12 := q12
  q13 := q13
  q22 := q22
  q23 := q23
  q33 := G.neg (G.add q11 q22)
  traceless := G.add_neg _

theorem group_add_left_cancel {C : Type} (G : AbelianGroupData C)
    (a b c : C) (h : G.add a b = G.add a c) : b = c := by
  calc
    b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [G.neg_add]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (G.add_assoc _ _ _).symm
    _ = G.add G.zero c := by rw [G.neg_add]
    _ = c := G.zero_add c

theorem tracelessCompletion_unique {C : Type} (G : AbelianGroupData C)
    (q11 q22 q33 : C) (h : G.add (G.add q11 q22) q33 = G.zero) :
    q33 = G.neg (G.add q11 q22) := by
  apply group_add_left_cancel G (G.add q11 q22) q33 (G.neg (G.add q11 q22))
  calc
    G.add (G.add q11 q22) q33 = G.zero := h
    _ = G.add (G.add q11 q22) (G.neg (G.add q11 q22)) := (G.add_neg _).symm

#print axioms fuse_assoc
#print axioms unit_fuse
#print axioms inverse_left
#print axioms inverse_right
#print axioms tracelessCompletion_unique

end Imscribing.FiveLatticeConstructs.LCAA
