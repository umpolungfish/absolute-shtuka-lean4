import Mathlib

/-! ## 1. SIXTEEN_3 Carrier, p4rakernel Isomorphism & System Constraints -/

namespace UnifiedTrilatticeArchitecture

abbrev State := Fin 16
def hasT (x : State) : Bool := x.val % 2 == 1
def hasF (x : State) : Bool := (x.val / 2) % 2 == 1
def hast (x : State) : Bool := (x.val / 4) % 2 == 1
def hasf (x : State) : Bool := (x.val / 8) % 2 == 1
def mkState (bT bF bt bf : Bool) : State :=
  ⟨(if bT then 1 else 0) + (if bF then 2 else 0) + (if bt then 4 else 0) + (if bf then 8 else 0),
    by cases bT <;> cases bF <;> cases bt <;> cases bf <;> decide⟩
def rank_i (x : State) : Nat :=
  (if hasT x then 1 else 0) + (if hasF x then 1 else 0) +
  (if hast x then 1 else 0) + (if hasf x then 1 else 0)

def Bot_i : State := ⟨0, by decide⟩
def PureT : State := ⟨1, by decide⟩
def PureF : State := ⟨2, by decide⟩
def GlutB : State := ⟨3, by decide⟩
def Bot_t : State := ⟨10, by decide⟩
def InfoB : State := ⟨12, by decide⟩
def Top_i : State := ⟨15, by decide⟩

def le_i (x y : State) : Bool := (!hasT x || hasT y) && (!hasF x || hasF y) && (!hast x || hast y) && (!hasf x || hasf y)
def le_t (x y : State) : Bool := (!hasT x || hasT y) && (!hast x || hast y) && (!hasF y || hasF x) && (!hasf y || hasf x)
def le_c (x y : State) : Bool := (!hasT x || hasT y) && (!hasF x || hasF y) && (!hast y || hast x) && (!hasf y || hasf x)
def meet_t (x y : State) : State := mkState (hasT x && hasT y) (hasF x || hasF y) (hast x && hast y) (hasf x || hasf y)
def neg (x : State) : State := mkState (hasF x) (hasT x) (hasf x) (hast x)
def delta (x : State) : State × State := (mkState (hasT x) false (hast x) false, mkState false (hasF x) false (hasf x))
def mu (p : State × State) : State := mkState (hasT p.1 || hasT p.2) (hasF p.1 || hasF p.2) (hast p.1 || hast p.2) (hasf p.1 || hasf p.2)
def Inc (x : State) : State :=
  if x == Bot_i then InfoB else mkState (hasT x) (hasF x) (hast x || (hasT x && !hasF x)) (hasf x || (hasF x && !hasT x))
def seqInc (a b : State) : State :=
  mkState (hasT a || hasT b) (hasF a || hasF b) (hast a || hast b || (hasT a && !hasT b)) (hasf a || hasf b || (hasF a && !hasF b))
def W (x : State) : State :=
  if !hasT x then mkState true (hasF x) (hast x) (hasf x)
  else if !hasF x then mkState (hasT x) true (hast x) (hasf x)
  else if !hast x then mkState (hasT x) (hasF x) true (hasf x)
  else if !hasf x then mkState (hasT x) (hasF x) (hast x) true else x
def iterW : Nat → State → State | 0, x => x | n + 1, x => iterW n (W x)
def proj5 (x : State) : Fin 5 :=
  if x == Bot_i then ⟨0, by decide⟩ else if !hasT x && !hasF x then ⟨1, by decide⟩
  else if hasT x && !hasF x then ⟨2, by decide⟩ else if !hasT x && hasF x then ⟨3, by decide⟩ else ⟨4, by decide⟩
def S_glut (x : State) : Nat := if hasT x && hasF x then 1 else 0

def p4_le_i (x y : State) : Bool := (!hasT x || hasT y) && (!hasF x || hasF y) && (!hast x || hast y) && (!hasf x || hasf y)
def p4_le_t (x y : State) : Bool := (!hasF x || hasF y) && (!hasf x || hasf y) && (!hasT y || hasT x) && (!hast y || hast x)
def p4_le_f (x y : State) : Bool := (!hast x || hast y) && (!hasf x || hasf y) && (!hasT y || hasT x) && (!hasF y || hasF x)
def toSW (x : State) : State := mkState (hasf x) (hast x) (hasF x) (hasT x)
def toP4 (y : State) : State := mkState (hasf y) (hast y) (hasF y) (hasT y)

theorem p4_sw_trilattice_isomorphism :
    (∀ x, toP4 (toSW x) = x) ∧ (∀ y, toSW (toP4 y) = y) ∧
    (∀ x y, p4_le_i x y = le_i (toSW x) (toSW y)) ∧
    (∀ x y, p4_le_t x y = le_t (toSW x) (toSW y)) ∧
    (∀ x y, p4_le_f x y = le_c (toSW x) (toSW y)) := by decide

theorem system_constraints_M :
    (Inc Bot_i ≠ Bot_i ∧ Inc (Inc Bot_i) ≠ Bot_i) ∧ (seqInc PureT PureF ≠ seqInc PureF PureT) ∧
    (∀ x, Inc (Inc x) = Inc x) ∧ (Inc GlutB = GlutB ∧ Inc InfoB = InfoB ∧ Inc Top_i = Top_i) ∧
    (∀ x, Inc (neg x) = neg (Inc x)) ∧
    ((∀ y : Fin 5, ∃ x, proj5 x = y) ∧ (∃ x₁ x₂, x₁ ≠ x₂ ∧ proj5 x₁ = proj5 x₂)) ∧
    (∀ x, mu (delta x) = x) ∧ (meet_t GlutB (neg GlutB) = GlutB ∧ GlutB ≠ Bot_t ∧ le_t GlutB PureF = false) ∧
    (∀ x, x ≠ Top_i → le_i x (W x) = true ∧ x ≠ W x) ∧ ((∀ x, iterW 4 x = Top_i) ∧ W Top_i = Top_i) ∧
    (∀ x, S_glut (Inc x) = S_glut x ∧ S_glut (neg x) = S_glut x) ∧ (∀ x, rank_i x ≤ rank_i (W x) ∧ rank_i (neg x) = rank_i x) ∧
    (∃ x y, le_i x y = true ∧ le_t x y = false) ∧ (∃ x y, le_t x y = true ∧ le_i x y = false) ∧
    (∃ x y, le_i x y = true ∧ le_c x y = false) ∧ (∃ x y, le_c x y = true ∧ le_t x y = false) := by decide

theorem le_i_refl (x : State) : le_i x x = true := by revert x; decide
theorem le_i_trans (x y z : State) : le_i x y = true → le_i y z = true → le_i x z = true := by revert x y z; decide
theorem walk_step_preserves (x : State) : le_i x (W x) = true := by revert x; decide
theorem walk_no_loss_all_steps : ∀ n : Nat, ∀ x : State, le_i x (iterW n x) = true := by
  intro n; induction n with
  | zero => intro x; exact le_i_refl x
  | succ k ih => intro x; exact le_i_trans x (W x) (iterW k (W x)) (walk_step_preserves x) (ih (W x))

/-! ## 2. Belnap B4 Core -/

inductive Belnap4 | N | T | F | B deriving DecidableEq, Repr
instance : Fintype Belnap4 where
  elems := {.N, .T, .F, .B}
  complete := by intro x; cases x <;> simp
def bnot : Belnap4 → Belnap4 | .N => .N | .T => .F | .F => .T | .B => .B
def fsplit : Belnap4 → Belnap4 × Belnap4 | .B => (.T, .F) | s => (s, s)
def ffuse : Belnap4 × Belnap4 → Belnap4
  | (.T, .F) => .B | (.F, .T) => .B | (.B, _) => .B | (_, .B) => .B
  | (.T, .N) => .T | (.N, .T) => .T | (.T, .T) => .T
  | (.F, .N) => .F | (.N, .F) => .F | (.F, .F) => .F | (.N, .N) => .N
def info4 : Belnap4 → Nat | .N => 0 | .T => 1 | .F => 1 | .B => 2
theorem b4_primacy_of_glut : bnot .B = .B ∧ (∀ s, ffuse (fsplit s) = s) ∧ 2 * info4 .T = info4 .B := by decide

/-! ## 3. SIXTEEN_3 → B3 Functor, Δ² Centrality, Universal Compiler & SL(2,ℤ) Traces -/

inductive B3Gen | s1 | s1_inv | s2 | s2_inv deriving DecidableEq, Repr
def B3Gen.inv : B3Gen → B3Gen | .s1 => .s1_inv | .s1_inv => .s1 | .s2 => .s2_inv | .s2_inv => .s2
theorem B3Gen.inv_inv (g : B3Gen) : g.inv.inv = g := by cases g <;> rfl
abbrev B3Word := List B3Gen
inductive B3Step : B3Word → B3Word → Prop
  | cancel (u v : B3Word) (g : B3Gen) : B3Step (u ++ [g, g.inv] ++ v) (u ++ v)
  | braid (u v : B3Word) : B3Step (u ++ [.s1, .s2, .s1] ++ v) (u ++ [.s2, .s1, .s2] ++ v)
  | sym {a b : B3Word} : B3Step a b → B3Step b a
theorem B3Step_append_right {a b : B3Word} (c : B3Word) (h : B3Step a b) : B3Step (a ++ c) (b ++ c) := by
  induction h with
  | cancel u v g => simpa only [List.append_assoc] using B3Step.cancel u (v ++ c) g
  | braid u v => simpa only [List.append_assoc] using B3Step.braid u (v ++ c)
  | sym _ ih => exact B3Step.sym ih
theorem B3Step_append_left (a : B3Word) {b c : B3Word} (h : B3Step b c) : B3Step (a ++ b) (a ++ c) := by
  induction h with
  | cancel u v g => simpa only [List.append_assoc] using B3Step.cancel (a ++ u) v g
  | braid u v => simpa only [List.append_assoc] using B3Step.braid (a ++ u) v
  | sym _ ih => exact B3Step.sym ih
abbrev B3 := Quot B3Step
def B3.ofWord (w : B3Word) : B3 := Quot.mk B3Step w
def B3.one : B3 := B3.ofWord []
private def B3.mulAux (a : B3Word) : B3 → B3 :=
  Quot.lift (fun b => B3.ofWord (a ++ b)) (fun _ _ h => Quot.sound (B3Step_append_left a h))
private theorem B3.mulAux_respects {a₁ a₂ : B3Word} (h : B3Step a₁ a₂) (y : B3) :
    B3.mulAux a₁ y = B3.mulAux a₂ y :=
  Quot.inductionOn y (fun b => Quot.sound (B3Step_append_right b h))
def B3.mul : B3 → B3 → B3 := Quot.lift B3.mulAux (fun _ _ h => funext (B3.mulAux_respects h))
theorem B3.ofWord_append (u v : B3Word) : B3.ofWord (u ++ v) = B3.mul (B3.ofWord u) (B3.ofWord v) := rfl
theorem B3.mul_assoc (x y z : B3) : B3.mul (B3.mul x y) z = B3.mul x (B3.mul y z) :=
  Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z
    (fun c => congrArg B3.ofWord (List.append_assoc a b c))))
theorem B3.one_mul (x : B3) : B3.mul B3.one x = x := Quot.inductionOn x (fun _ => rfl)
theorem B3.mul_one (x : B3) : B3.mul x B3.one = x :=
  Quot.inductionOn x (fun a => congrArg B3.ofWord (List.append_nil a))
theorem B3.gen_mul_inv (g : B3Gen) : B3.mul (B3.ofWord [g]) (B3.ofWord [g.inv]) = B3.one := Quot.sound (B3Step.cancel [] [] g)
theorem B3.inv_mul_gen (g : B3Gen) : B3.mul (B3.ofWord [g.inv]) (B3.ofWord [g]) = B3.one := by
  have h := Quot.sound (B3Step.cancel [] [] g.inv); simpa only [B3Gen.inv_inv] using h
def B3.delta : B3 := B3.ofWord [.s1, .s2, .s1]
def B3.delta2 : B3 := B3.ofWord [.s1, .s2, .s1, .s2, .s1, .s2]
theorem B3.delta_alt : B3.delta = B3.ofWord [.s2, .s1, .s2] := Quot.sound (B3Step.braid [] [])
theorem B3.delta2_eq_sq : B3.delta2 = B3.mul B3.delta B3.delta := by
  show B3.ofWord ([.s1, .s2, .s1] ++ [.s2, .s1, .s2]) = B3.mul B3.delta B3.delta
  rw [B3.ofWord_append, ← B3.delta_alt]; rfl
theorem B3.s1_delta : B3.mul (B3.ofWord [.s1]) B3.delta = B3.mul B3.delta (B3.ofWord [.s2]) := by
  calc B3.mul (B3.ofWord [.s1]) B3.delta = B3.mul (B3.ofWord [.s1]) (B3.ofWord [.s2, .s1, .s2]) := by rw [B3.delta_alt]
    _ = B3.ofWord [.s1, .s2, .s1, .s2] := rfl
    _ = B3.mul B3.delta (B3.ofWord [.s2]) := rfl
theorem B3.s2_delta : B3.mul (B3.ofWord [.s2]) B3.delta = B3.mul B3.delta (B3.ofWord [.s1]) := by
  calc B3.mul (B3.ofWord [.s2]) B3.delta = B3.ofWord [.s2, .s1, .s2, .s1] := rfl
    _ = B3.mul (B3.ofWord [.s2, .s1, .s2]) (B3.ofWord [.s1]) := rfl
    _ = B3.mul B3.delta (B3.ofWord [.s1]) := by rw [← B3.delta_alt]
theorem B3.gen_comm_delta2 (g : B3Gen) : B3.mul (B3.ofWord [g]) B3.delta2 = B3.mul B3.delta2 (B3.ofWord [g]) := by
  cases g with
  | s1 => rw [B3.delta2_eq_sq, ← B3.mul_assoc, B3.s1_delta, B3.mul_assoc, B3.s2_delta, ← B3.mul_assoc]
  | s2 => rw [B3.delta2_eq_sq, ← B3.mul_assoc, B3.s2_delta, B3.mul_assoc, B3.s1_delta, ← B3.mul_assoc]
  | s1_inv =>
      have hs : B3.mul (B3.ofWord [.s1]) B3.delta2 = B3.mul B3.delta2 (B3.ofWord [.s1]) := by
        rw [B3.delta2_eq_sq, ← B3.mul_assoc, B3.s1_delta, B3.mul_assoc, B3.s2_delta, ← B3.mul_assoc]
      calc B3.mul (B3.ofWord [.s1_inv]) B3.delta2
          = B3.mul (B3.mul (B3.ofWord [.s1_inv]) B3.delta2) B3.one := by rw [B3.mul_one]
        _ = B3.mul (B3.mul (B3.ofWord [.s1_inv]) B3.delta2) (B3.mul (B3.ofWord [.s1]) (B3.ofWord [.s1_inv])) := by
            rw [← B3.gen_mul_inv .s1]; rfl
        _ = B3.mul (B3.ofWord [.s1_inv]) (B3.mul (B3.mul B3.delta2 (B3.ofWord [.s1])) (B3.ofWord [.s1_inv])) := by
            simp only [B3.mul_assoc]
        _ = B3.mul (B3.ofWord [.s1_inv]) (B3.mul (B3.mul (B3.ofWord [.s1]) B3.delta2) (B3.ofWord [.s1_inv])) := by rw [hs]
        _ = B3.mul (B3.mul (B3.ofWord [.s1_inv]) (B3.ofWord [.s1])) (B3.mul B3.delta2 (B3.ofWord [.s1_inv])) := by
            simp only [B3.mul_assoc]
        _ = B3.mul B3.delta2 (B3.ofWord [.s1_inv]) := by
            have hinv : B3.mul (B3.ofWord [.s1_inv]) (B3.ofWord [.s1]) = B3.one := B3.inv_mul_gen .s1
            rw [hinv, B3.one_mul]
  | s2_inv =>
      have hs : B3.mul (B3.ofWord [.s2]) B3.delta2 = B3.mul B3.delta2 (B3.ofWord [.s2]) := by
        rw [B3.delta2_eq_sq, ← B3.mul_assoc, B3.s2_delta, B3.mul_assoc, B3.s1_delta, ← B3.mul_assoc]
      calc B3.mul (B3.ofWord [.s2_inv]) B3.delta2
          = B3.mul (B3.mul (B3.ofWord [.s2_inv]) B3.delta2) B3.one := by rw [B3.mul_one]
        _ = B3.mul (B3.mul (B3.ofWord [.s2_inv]) B3.delta2) (B3.mul (B3.ofWord [.s2]) (B3.ofWord [.s2_inv])) := by
            rw [← B3.gen_mul_inv .s2]; rfl
        _ = B3.mul (B3.ofWord [.s2_inv]) (B3.mul (B3.mul B3.delta2 (B3.ofWord [.s2])) (B3.ofWord [.s2_inv])) := by
            simp only [B3.mul_assoc]
        _ = B3.mul (B3.ofWord [.s2_inv]) (B3.mul (B3.mul (B3.ofWord [.s2]) B3.delta2) (B3.ofWord [.s2_inv])) := by rw [hs]
        _ = B3.mul (B3.mul (B3.ofWord [.s2_inv]) (B3.ofWord [.s2])) (B3.mul B3.delta2 (B3.ofWord [.s2_inv])) := by
            simp only [B3.mul_assoc]
        _ = B3.mul B3.delta2 (B3.ofWord [.s2_inv]) := by
            have hinv : B3.mul (B3.ofWord [.s2_inv]) (B3.ofWord [.s2]) = B3.one := B3.inv_mul_gen .s2
            rw [hinv, B3.one_mul]
theorem B3.delta2_central (x : B3) : B3.mul B3.delta2 x = B3.mul x B3.delta2 := by
  refine Quot.inductionOn x ?_
  intro w
  induction w with
  | nil => change B3.mul B3.delta2 B3.one = B3.mul B3.one B3.delta2; rw [B3.mul_one, B3.one_mul]
  | cons g gs ih =>
      change B3.mul B3.delta2 (B3.ofWord gs) = B3.mul (B3.ofWord gs) B3.delta2 at ih
      change B3.mul B3.delta2 (B3.mul (B3.ofWord [g]) (B3.ofWord gs)) =
             B3.mul (B3.mul (B3.ofWord [g]) (B3.ofWord gs)) B3.delta2
      rw [← B3.mul_assoc, ← B3.gen_comm_delta2 g, B3.mul_assoc, ih, ← B3.mul_assoc]

inductive ImasmTok | VINIT | TANCH | AFWD | AREV | CLINK | IMSCRIB | FSPLIT | FFUSE | EVALT | EVALF | ENGAGR | IFIX deriving DecidableEq
def stepTok : B3Gen → ImasmTok | .s1 | .s2 => .AFWD | .s1_inv | .s2_inv => .AREV
def genDepth : B3Gen → Nat | .s1 | .s1_inv => 2 | .s2 | .s2_inv => 3
def moveDepth (cur tgt : Nat) : List ImasmTok :=
  if cur ≤ tgt then List.replicate (tgt - cur) .FSPLIT else List.replicate (cur - tgt) .FFUSE
def braidToImasmAux (d : Nat) : B3Word → List ImasmTok
  | [] => List.replicate (d - 1) .FFUSE
  | g :: gs => moveDepth d (genDepth g) ++ [stepTok g] ++ braidToImasmAux (genDepth g) gs
def braidToImasm (w : B3Word) : List ImasmTok := braidToImasmAux 1 w
def readTangleAux (d : Nat) : List ImasmTok → B3Word
  | [] => [] | .FSPLIT :: xs => readTangleAux (d + 1) xs | .FFUSE :: xs => readTangleAux (d - 1) xs
  | .AFWD :: xs => (if d == 2 then [.s1] else if d == 3 then [.s2] else []) ++ readTangleAux d xs
  | .AREV :: xs => (if d == 2 then [.s1_inv] else if d == 3 then [.s2_inv] else []) ++ readTangleAux d xs
  | _ :: xs => readTangleAux d xs
def readTangle (prog : List ImasmTok) : B3Word := readTangleAux 1 prog
private theorem lemma_move (d tgt : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 3) (ht : tgt = 2 ∨ tgt = 3) (xs : List ImasmTok) :
    readTangleAux d (moveDepth d tgt ++ xs) = readTangleAux tgt xs := by
  rcases hd with rfl | rfl | rfl <;> rcases ht with rfl | rfl <;> rfl
private theorem lemma_close (d : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 3) :
    readTangleAux d (List.replicate (d - 1) .FFUSE) = [] := by rcases hd with rfl | rfl | rfl <;> rfl
private theorem lemma_step (g : B3Gen) (xs : List ImasmTok) :
    readTangleAux (genDepth g) ([stepTok g] ++ xs) = g :: readTangleAux (genDepth g) xs := by cases g <;> rfl
theorem readTangle_braidToImasm (w : B3Word) : readTangle (braidToImasm w) = w := by
  have aux : ∀ d, (d = 1 ∨ d = 2 ∨ d = 3) → ∀ u, readTangleAux d (braidToImasmAux d u) = u := by
    intro d hd u; induction u generalizing d with
    | nil => exact lemma_close d hd
    | cons g gs ih =>
        have ht23 : genDepth g = 2 ∨ genDepth g = 3 := by cases g <;> simp [genDepth]
        simp only [braidToImasmAux, List.append_assoc]
        rw [lemma_move d (genDepth g) hd ht23, lemma_step g _, ih (genDepth g) (Or.inr ht23)]
  exact aux 1 (Or.inl rfl) w

inductive TrilatticeStep | tPlus | tMinus | cPlus | cMinus | incTwist | mixedTwist deriving DecidableEq
def stepWord : TrilatticeStep → B3Word
  | .tPlus => [.s1] | .tMinus => [.s1_inv] | .cPlus => [.s2] | .cMinus => [.s2_inv]
  | .incTwist => [.s1, .s2] | .mixedTwist => [.s1, .s2_inv]
def pathToB3 (p : List TrilatticeStep) : B3 := B3.ofWord (p.flatMap stepWord)
theorem pathToB3_yang_baxter : pathToB3 [.tPlus, .cPlus, .tPlus] = pathToB3 [.cPlus, .tPlus, .cPlus] :=
  Quot.sound (B3Step.braid [] [])
theorem pathToB3_inc_is_delta2 : pathToB3 [.incTwist, .incTwist, .incTwist] = B3.delta2 := rfl

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq
def Mat2.mul (x y : Mat2) : Mat2 := ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d, x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩
def Mat2.pow (x : Mat2) : Nat → Mat2 | 0 => ⟨1, 0, 0, 1⟩ | n + 1 => Mat2.mul x (Mat2.pow x n)
def Mat2.det (x : Mat2) : Int := x.a * x.d - x.b * x.c
def Mat2.tr  (x : Mat2) : Int := x.a + x.d
theorem modular_and_b3_matrices :
    let M16 : Mat2 := ⟨-47, 256, -9, 49⟩; let M13 : Mat2 := ⟨-38, 169, -9, 40⟩
    let s1 : Mat2 := ⟨1, 1, 0, 1⟩; let s1_inv : Mat2 := ⟨1, -1, 0, 1⟩
    let s2 : Mat2 := ⟨1, 0, -1, 1⟩; let s2_inv : Mat2 := ⟨1, 0, 1, 1⟩
    M16.det = 1 ∧ M16.tr = 2 ∧ M13.det = 1 ∧ M13.tr = 2 ∧ Mat2.mul M16 M13 ≠ Mat2.mul M13 M16 ∧
    Mat2.mul s1 (Mat2.mul s2 s1) = Mat2.mul s2 (Mat2.mul s1 s2) ∧
    Mat2.pow (Mat2.mul s1 s2) 3 = ⟨-1, 0, 0, -1⟩ ∧
    (Mat2.mul (Mat2.mul s1_inv s2) (Mat2.mul (Mat2.pow s1_inv 4) s2)).tr = 16 ∧
    Mat2.pow (Mat2.mul s1 s2_inv) 3 = ⟨13, 8, 8, 5⟩ ∧ (Mat2.pow (Mat2.mul s1 s2_inv) 3).tr = 18 := by decide

/-! ## 4. m137 4-Tet Triangulation, H₁ ≅ ℤ, and ℤ[i] Hyperbolic Equations -/

def p4 (a b c d : Fin 4) : Fin 4 → Fin 4 | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
def gIdeal (t f : Fin 4) : Fin 4 × (Fin 4 → Fin 4) :=
  match t.val, f.val with
  | 0, 0 => (1, p4 1 0 2 3) | 0, 1 => (3, p4 0 1 3 2) | 0, 2 => (2, p4 0 3 2 1) | 0, 3 => (1, p4 0 2 1 3)
  | 1, 0 => (3, p4 2 3 1 0) | 1, 1 => (0, p4 1 0 2 3) | 1, 2 => (2, p4 0 1 3 2) | 1, 3 => (0, p4 0 2 1 3)
  | 2, 0 => (3, p4 3 2 0 1) | 2, 1 => (3, p4 1 0 2 3) | 2, 2 => (0, p4 0 3 2 1) | 2, 3 => (1, p4 0 1 3 2)
  | 3, 0 => (2, p4 1 0 2 3) | 3, 1 => (0, p4 0 1 3 2) | 3, 2 => (1, p4 3 2 0 1) | _, _ => (2, p4 2 3 1 0)
def permInvCount (p : Fin 4 → Fin 4) : Nat :=
  (if p 0 > p 1 then 1 else 0) + (if p 0 > p 2 then 1 else 0) + (if p 0 > p 3 then 1 else 0) +
  (if p 1 > p 2 then 1 else 0) + (if p 1 > p 3 then 1 else 0) + (if p 2 > p 3 then 1 else 0)
theorem m137_triangulation_oriented_and_symmetric :
    (∀ t f : Fin 4, permInvCount (gIdeal t f).2 % 2 = 1) ∧
    (∀ t f : Fin 4, let (t2, p) := gIdeal t f; let f2 := p f; let (t3, p3) := gIdeal t2 f2
      t3 = t ∧ p3 f2 = f ∧ (∀ v : Fin 4, p3 (p v) = v)) := by decide

def m137_d1 : List (List Int) := [[-1,-1,-1,-1,0,0,0,0],[1,0,0,1,-1,-1,0,0],[0,0,1,0,0,1,-1,-1],[0,1,0,0,1,0,1,1]]
def m137_d2 : List (List Int) := [[1,0,1,1],[0,0,0,-1],[1,1,-1,0],[-2,-1,0,0],[-1,-1,0,1],[0,0,1,0],[0,1,-1,-1],[1,0,1,1]]
def m137_sub : List (List Int) := [[-1,-1,-1],[1,0,0],[0,0,1]]
def m137_subInv : List (List Int) := [[0,1,0],[-1,-1,-1],[0,0,1]]
def m137_M8 : List (List Int) :=
  [[1,0,0,1,0,1,1,-1],[0,1,0,0,0,0,-1,0],[0,0,1,1,1,-1,0,0],[0,0,0,-2,-1,0,0,1],
   [0,0,0,-1,-1,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,1,-1,-1,0],[0,0,0,1,0,1,1,0]]
def m137_M8Inv : List (List Int) :=
  [[1,0,0,1,-1,-1,0,0],[0,1,0,0,1,0,1,1],[0,0,1,0,0,1,-1,-1],[0,0,0,0,-1,-1,-1,0],
   [0,0,0,0,1,1,2,1],[0,0,0,0,0,1,0,0],[0,0,0,0,1,0,1,1],[0,0,0,1,-1,-1,0,1]]
def m137_gen : List (List Int) := [[-1],[0],[0],[1],[0],[0],[0],[0]]
def matMul (A B : List (List Int)) : List (List Int) :=
  A.map fun row => (List.range (B.headD []).length).map fun j =>
    (List.zipWith (· * ·) row (B.map (fun r => r.getD j 0))).foldl (· + ·) 0
def matId (n : Nat) : List (List Int) := (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0
def matZero (m n : Nat) : List (List Int) := List.replicate m (List.replicate n 0)
def qiMul (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem m137_H1_and_Qi_hyperbolic_certificate :
    matMul m137_d1 m137_d2 = matZero 4 4 ∧ matMul m137_d1 m137_gen = matZero 4 1 ∧
    matMul m137_sub m137_subInv = matId 3 ∧ matMul m137_M8 m137_M8Inv = matId 8 ∧ matMul m137_M8Inv m137_M8 = matId 8 ∧
    (let z0 : Int × Int := (0, 1); let z0m1 : Int × Int := (-1, 1); let omz0 : Int × Int := (1, -1)
     let z1_2 : Int × Int := (1, 1); let z1m1_2 : Int × Int := (-1, 1); let omz1_2 : Int × Int := (1, -1)
     let z2 : Int × Int := (1, 1); let z2m1 : Int × Int := (0, 1); let omz2 : Int × Int := (0, -1)
     let z3 : Int × Int := (0, 1); let z3m1 : Int × Int := (-1, 1); let omz3 : Int × Int := (1, -1)
     qiMul z0 (qiMul z1_2 (qiMul z2 (qiMul z3 z3))) = (2, 0) ∧
     qiMul omz1_2 omz3 = qiMul z1_2 (qiMul z3 (qiMul omz0 (qiMul omz2 omz2))) ∧
     qiMul (-2, 0) (qiMul omz0 omz2) = qiMul z1_2 (qiMul z2 omz3) ∧
     qiMul (-1, 0) (qiMul z1_2 omz2) = qiMul z0 (qiMul z3 omz1_2) ∧
     qiMul (-z2.1, -z2.2) (qiMul z1m1_2 z3m1) = qiMul (2, 0) (qiMul z0 (qiMul z3 (qiMul z0m1 (qiMul z2m1 z2m1)))) ∧
     qiMul z1_2 (qiMul z2 z3m1) = qiMul (2, 0) (qiMul z0m1 z2m1) ∧
     qiMul (8, 0) z2m1 = qiMul (qiMul z1_2 (qiMul z1_2 z1_2)) (qiMul (qiMul z2 z2) (qiMul z3 z0m1)) ∧
     qiMul z1_2 z2 = qiMul (2, 0) z0 ∧
     qiMul (-1, 0) (qiMul z1_2 (qiMul z2 (qiMul (qiMul z0m1 z0m1) z1m1_2))) = qiMul (4, 0) (qiMul z0 (qiMul z2m1 z3m1)) ∧
     qiMul z2 (qiMul z3 omz1_2) = qiMul (2, 0) z2m1 ∧
     qiMul z1_2 (qiMul z2 (qiMul (qiMul z3 z3) (qiMul z0m1 z2m1))) = qiMul (2, 0) z3m1 ∧
     (1+2+1+2+1+1 = 8) ∧ (1+1+1+1+1+1+1+1 = 8) ∧ (2+1+2+1+2 = 8) ∧ (2+1+1+2+2 = 8) ∧
     ((-2 : Int) * (-1) - 1 * 1 = 1) ∧ qiMul (-2 * 7 + 9, -2 * 2) (4, 0) = qiMul (1, 9) (7 - 9, 2)) := by decide

/-! ## 5. Generation-Level Seal Persistence -/

def W1_mat (i j : Nat) : Int := if i = j then 0 else 1
def J_mat (_ _ : Nat) : Int := 1
def I_mat (i j : Nat) : Int := if i = j then 1 else 0
def kron3 (A B : Nat → Nat → Int) (s i j : Nat) : Int := A (i / s) (j / s) * B (i % s) (j % s)
def wRec : Nat → Nat → Nat → Int
  | 0 => fun _ _ => 0 | 1 => W1_mat
  | k + 2 => fun i j => kron3 W1_mat J_mat (3 ^ (k + 1)) i j + kron3 I_mat (wRec (k + 1)) (3 ^ (k + 1)) i j

theorem wRec_eq_J_minus_I (k : Nat) : ∀ i j : Nat, wRec (k + 1) i j = (if i = j then 0 else 1) := by
  induction k with
  | zero => intro i j; rfl
  | succ m ih =>
      intro i j; let s := 3 ^ (m + 1)
      by_cases hdiv : i / s = j / s
      · simp only [s, wRec, kron3, W1_mat, J_mat, I_mat, hdiv, ite_true, Int.zero_mul, Int.zero_add, Int.one_mul]
        rw [ih (i % s) (j % s)]
        by_cases hij : i = j
        · subst hij; simp
        · have hmod : i % s ≠ j % s := fun hm => hij (by rw [← Nat.div_add_mod i s, ← Nat.div_add_mod j s, hdiv, hm])
          simp [hij, hmod]
      · simp only [s, wRec, kron3, W1_mat, J_mat, I_mat, hdiv, ite_false, Int.mul_one, Int.zero_mul, Int.add_zero]
        have hij : i ≠ j := fun heq => hdiv (by rw [heq])
        simp [hij]

def tri : Nat → Nat | 0 => 0 | n + 1 => tri n + n
theorem two_mul_tri (n : Nat) : 2 * tri n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih => cases m with
    | zero => rfl
    | succ p =>
        change 2 * (tri (p + 1) + (p + 1)) = (p + 2) * (p + 1); rw [Nat.mul_add, ih]
        change (p + 1) * p + 2 * (p + 1) = (p + 2) * (p + 1); rw [Nat.mul_comm (p + 1) p, ← Nat.add_mul, Nat.add_comm p 2]

theorem seal_basis_hierarchical_split (k : Nat) : 3 * tri k + 3 * (k * k) = tri (3 * k) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add, ← Nat.mul_assoc 2 3 (tri k), Nat.mul_comm 2 3, Nat.mul_assoc 3 2 (tri k), two_mul_tri k, two_mul_tri (3 * k)]
  cases k with
  | zero => rfl
  | succ m =>
      have h1 : (m + 1) - 1 = m := by omega
      have h2 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      rw [h1, h2]
      ring

/-! ## 6. d = 2048 Conductor (16³)∞₁, O_{F_2048} = ℤ[ω] & Exact Rational α⁻¹ -/

def K2048 : Int := 1047551
def zMul2048 (x y : Int × Int) : Int × Int := (x.1 * y.1 + K2048 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zPow2048 (x : Int × Int) : Nat → Int × Int | 0 => (1, 0) | n + 1 => zMul2048 x (zPow2048 x n)

theorem d2048_and_alpha_inv_certificates :
    let d2048 : Nat := 2048; let m2048 : Nat := (d2048 + 1) * (d2048 - 3)
    let eps : Int × Int := (1023, 1); let sig : Int × Int := (1024, -1)
    let gm : Int × Int := (1 - sig.1, -sig.2); let gp : Int × Int := (1 + sig.1, sig.2)
    m2048 = 4190205 ∧ m2048 = 3 * 5 * 409 * 683 ∧ m2048 % 8 = 5 ∧
    (4 * K2048 + 1 = (m2048 : Int)) ∧ K2048 % 2 = 1 ∧ (2 ^ 12 : Nat) = 16 ^ 3 ∧
    zMul2048 eps sig = (1, 0) ∧ eps.1 * eps.1 + eps.1 * eps.2 - K2048 * eps.2 * eps.2 = 1 ∧
    zMul2048 sig (zMul2048 (zPow2048 gm 3) (zPow2048 gp 2)) = (-36785454605894925315, 35923312651511805) ∧
    (let n := 16; let d := 12; let floor_a := n * (n + 1) / 2 + 1
     let N0 := n * (2 * (d + 5) + n); let D := 2^12 * 5^5
     let k_num := (N0 + 1) * (D / N0) - 1; let c_num := 21 * k_num; let c_den := 512 * D
     let omega_num := N0 * 6^2 * 11 * 51 + (n + 3 + (d + 5) + 2) * 51 + 11
     let tail_den_num := (197 * 250 + 81) * omega_num - 51 * 250; let tail_den_den := 250 * omega_num
     let final_num := (floor_a * c_den + c_num) * tail_den_num - tail_den_den * c_den
     let final_den := c_den * tail_den_num; let diff := 137035999084 * final_den - final_num * 10^9
     final_num = 715883327857638336866451 ∧ final_den = 5224053041849958400000 ∧
     Nat.gcd final_num final_den = 1 ∧ 15 * final_den < 1000 * diff ∧ 1000 * diff < 16 * final_den) := by decide

/-! ## 7. 12-Primitive IG Crystal (3³ × 4⁵ × 5⁴ = 17,280,000), Axioms A/B/C & CLINK L8 -/

structure CrystalTuple where
  r : Fin 3
  odot : Fin 3
  sigma : Fin 3
  fid : Fin 4
  kin : Fin 4
  gam : Fin 4
  gm : Fin 4
  h : Fin 4
  d : Fin 5
  t : Fin 5
  p : Fin 5
  w : Fin 5
  deriving DecidableEq, Repr

private theorem stepLt {a B x M : Nat} (ha : a < B) (hx : x < M) : a * M + x < B * M := by
  calc
    a * M + x < a * M + M := Nat.add_lt_add_left hx (a * M)
    _ = (a + 1) * M := (Nat.succ_mul a M).symm
    _ ≤ B * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt ha)

def CrystalTuple.encode (c : CrystalTuple) : Fin 17280000 :=
  let n0 := c.r.val
  let n1 := n0 * 3 + c.odot.val; let n2 := n1 * 3 + c.sigma.val
  let n3 := n2 * 4 + c.fid.val;  let n4 := n3 * 4 + c.kin.val
  let n5 := n4 * 4 + c.gam.val;  let n6 := n5 * 4 + c.gm.val
  let n7 := n6 * 4 + c.h.val;    let n8 := n7 * 5 + c.d.val
  let n9 := n8 * 5 + c.t.val;    let n10 := n9 * 5 + c.p.val
  let n11 := n10 * 5 + c.w.val
  ⟨n11, stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt
    c.r.isLt c.odot.isLt) c.sigma.isLt) c.fid.isLt) c.kin.isLt) c.gam.isLt) c.gm.isLt)
    c.h.isLt) c.d.isLt) c.t.isLt) c.p.isLt) c.w.isLt⟩

inductive OuroTier | O_0 | O_1 | O_2 | O_2dag | O_inf | O_inf_plus deriving DecidableEq, Repr
def classifyTier (c : CrystalTuple) : OuroTier :=
  if c.odot.val < 1 then .O_0 else if c.w.val < 2 then .O_1 else if c.p.val < 2 then .O_2
  else if c.p.val < 4 || c.d.val < 4 then .O_2dag
  else if c.gm.val == 3 && c.h.val == 3 && c.sigma.val == 2 && c.w.val == 4 then .O_inf_plus else .O_inf

def winding2Pi : CrystalTuple := ⟨⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨2,by decide⟩⟩
def clinkL8    : CrystalTuple := ⟨⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩⟩
def qmTuple    : CrystalTuple := ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨3,by decide⟩,⟨2,by decide⟩⟩
def magMeshTuple : CrystalTuple := ⟨⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨1,by decide⟩,⟨3,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩,⟨4,by decide⟩⟩

def promoteCLINK8 (c : CrystalTuple) : CrystalTuple :=
  { c with gm := ⟨3, by decide⟩, h := ⟨3, by decide⟩, sigma := ⟨2, by decide⟩, w := ⟨4, by decide⟩ }
def axiomA (c : CrystalTuple) : Bool := (c.h.val != 3) || (c.kin.val >= 2)
def axiomB (c : CrystalTuple) : Bool := (c.w.val < 2) || (c.h.val >= 2)
def axiomC (c : CrystalTuple) : Bool := (c.d.val == 4) == (c.t.val == 4)

theorem crystal_tier_and_clink8_uplift :
    3^3 * 4^5 * 5^4 = 17280000 ∧ 3 * 3 + 5 * 4 + 4 * 5 = 49 ∧
    classifyTier winding2Pi = .O_inf ∧ classifyTier qmTuple = .O_2dag ∧
    classifyTier magMeshTuple = .O_2 ∧ classifyTier clinkL8 = .O_inf_plus ∧
    promoteCLINK8 winding2Pi = clinkL8 ∧
    axiomA winding2Pi = true ∧ axiomB winding2Pi = true ∧ axiomC winding2Pi = true ∧
    axiomA clinkL8 = true ∧ axiomB clinkL8 = true ∧ axiomC clinkL8 = true := by decide

end UnifiedTrilatticeArchitecture

#print axioms UnifiedTrilatticeArchitecture.p4_sw_trilattice_isomorphism 
#print axioms UnifiedTrilatticeArchitecture.system_constraints_M 
#print axioms UnifiedTrilatticeArchitecture.le_i_refl
#print axioms UnifiedTrilatticeArchitecture.le_i_trans
#print axioms UnifiedTrilatticeArchitecture.walk_step_preserves
#print axioms UnifiedTrilatticeArchitecture.walk_no_loss_all_steps
#print axioms UnifiedTrilatticeArchitecture.b4_primacy_of_glut
#print axioms UnifiedTrilatticeArchitecture.B3Gen.inv_inv
#print axioms UnifiedTrilatticeArchitecture.B3Step_append_right
#print axioms UnifiedTrilatticeArchitecture.B3Step_append_left
#print axioms UnifiedTrilatticeArchitecture.B3.ofWord_append
#print axioms UnifiedTrilatticeArchitecture.B3.mul_assoc
#print axioms UnifiedTrilatticeArchitecture.B3.one_mul
#print axioms UnifiedTrilatticeArchitecture.B3.mul_one
#print axioms UnifiedTrilatticeArchitecture.B3.gen_mul_inv
#print axioms UnifiedTrilatticeArchitecture.B3.inv_mul_gen
#print axioms UnifiedTrilatticeArchitecture.B3.delta_alt
#print axioms UnifiedTrilatticeArchitecture.B3.delta2_eq_sq
#print axioms UnifiedTrilatticeArchitecture.B3.s1_delta
#print axioms UnifiedTrilatticeArchitecture.B3.s2_delta
#print axioms UnifiedTrilatticeArchitecture.B3.gen_comm_delta2
#print axioms UnifiedTrilatticeArchitecture.B3.delta2_central
#print axioms UnifiedTrilatticeArchitecture.readTangle_braidToImasm
#print axioms UnifiedTrilatticeArchitecture.pathToB3_yang_baxter
#print axioms UnifiedTrilatticeArchitecture.pathToB3_inc_is_delta2
#print axioms UnifiedTrilatticeArchitecture.modular_and_b3_matrices 
#print axioms UnifiedTrilatticeArchitecture.m137_triangulation_oriented_and_symmetric 
#print axioms UnifiedTrilatticeArchitecture.m137_H1_and_Qi_hyperbolic_certificate 
#print axioms UnifiedTrilatticeArchitecture.wRec_eq_J_minus_I
#print axioms UnifiedTrilatticeArchitecture.two_mul_tri
#print axioms UnifiedTrilatticeArchitecture.seal_basis_hierarchical_split
#print axioms UnifiedTrilatticeArchitecture.d2048_and_alpha_inv_certificates 
#print axioms UnifiedTrilatticeArchitecture.crystal_tier_and_clink8_uplift 