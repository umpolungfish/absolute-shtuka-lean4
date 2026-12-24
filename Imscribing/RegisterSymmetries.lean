/-!
# V₄ Register Symmetries & Quaternion (Q₈) Modulo-2 Shadow
Self-contained Lean 4 formalization (no external dependencies required).
-/

/-- The finite field 𝔽₂ = ℤ/2ℤ -/
inductive F2 : Type
  | zero : F2
  | one  : F2
  deriving DecidableEq, Repr

namespace F2

def add : F2 → F2 → F2
  | zero, x => x
  | x, zero => x
  | one, one => zero

def mul : F2 → F2 → F2
  | one, one => one
  | _, _     => zero

instance : Add F2 := ⟨add⟩
instance : Mul F2 := ⟨mul⟩
instance : Zero F2 := ⟨zero⟩
instance : One F2 := ⟨one⟩

/-- Canonical ring projection π : ℤ → 𝔽₂ (x ↦ x mod 2) -/
def ofInt (n : Int) : F2 :=
  if n % 2 == 0 then zero else one

end F2

/-- 4×4 Matrices over a scalar type α -/
abbrev Mat4 (α : Type) := Fin 4 → Fin 4 → α

namespace Mat4

def mul [Zero α] [Add α] [Mul α] (A B : Mat4 α) : Mat4 α :=
  fun i k =>
    (A i 0 * B 0 k) + (A i 1 * B 1 k) + (A i 2 * B 2 k) + (A i 3 * B 3 k)

def neg [Neg α] (A : Mat4 α) : Mat4 α :=
  fun i j => -(A i j)

def mod2 (A : Mat4 Int) : Mat4 F2 :=
  fun i j => F2.ofInt (A i j)

/-- Helper to construct a 4×4 matrix from 4 rows of 4 elements -/
def ofRows (r0 r1 r2 r3 : α × α × α × α) : Mat4 α :=
  let getRow : Fin 4 → (α × α × α × α)
    | 0 => r0
    | 1 => r1
    | 2 => r2
    | 3 => r3
  fun i j =>
    let (c0, c1, c2, c3) := getRow i
    match j with
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | 3 => c3

end Mat4

/-! ## 1. The Klein Four-Group V₄ on 𝔽₂⁴ -/

section V4_Action

open F2 Mat4

def I_F2 : Mat4 F2 := ofRows
  (1, 0, 0, 0)
  (0, 1, 0, 0)
  (0, 0, 1, 0)
  (0, 0, 0, 1)

/-- Truth-Swap (¬ₜ): swaps N ↔ T (0 ↔ 1) and F ↔ B (2 ↔ 3) -/
def M_neg_t : Mat4 F2 := ofRows
  (0, 1, 0, 0)
  (1, 0, 0, 0)
  (0, 0, 0, 1)
  (0, 0, 1, 0)

/-- Belnap Negation (¬ᵢ): swaps N ↔ B (0 ↔ 3) and T ↔ F (1 ↔ 2) -/
def M_neg_i : Mat4 F2 := ofRows
  (0, 0, 0, 1)
  (0, 0, 1, 0)
  (0, 1, 0, 0)
  (1, 0, 0, 0)

/-- Falsity-Swap (¬_f): swaps N ↔ F (0 ↔ 2) and T ↔ B (1 ↔ 3) -/
def M_neg_f : Mat4 F2 := ofRows
  (0, 0, 1, 0)
  (0, 0, 0, 1)
  (1, 0, 0, 0)
  (0, 1, 0, 0)

theorem v4_involutions :
    mul M_neg_t M_neg_t = I_F2 ∧
    mul M_neg_i M_neg_i = I_F2 ∧
    mul M_neg_f M_neg_f = I_F2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext i j; fin_cases i <;> fin_cases j <;> rfl)

theorem v4_commutation :
    mul M_neg_t M_neg_i = M_neg_f ∧
    mul M_neg_i M_neg_t = M_neg_f := by
  refine ⟨?_, ?_⟩ <;> (funext i j; fin_cases i <;> fin_cases j <;> rfl)

end V4_Action

/-! ## 2. Quaternion Group Q₈ Lift over ℤ⁴ & Modulo-2 Shadow -/

section Q8_Lift

open Mat4

def I_Z : Mat4 Int := ofRows
  (1, 0, 0, 0)
  (0, 1, 0, 0)
  (0, 0, 1, 0)
  (0, 0, 0, 1)

def q_i : Mat4 Int := ofRows
  (0, -1,  0,  0)
  (1,  0,  0,  0)
  (0,  0,  0, -1)
  (0,  0,  1,  0)

def q_j : Mat4 Int := ofRows
  (0,  0,  0, -1)
  (0,  0,  1,  0)
  (0, -1,  0,  0)
  (1,  0,  0,  0)

def q_k : Mat4 Int := ofRows
  (0,  0, -1,  0)
  (0,  0,  0,  1)
  (1,  0,  0,  0)
  (0, -1,  0,  0)

/-- Fundamental Quaternion Relations: i² = j² = k² = -I and ij = -ji = k -/
theorem quaternion_relations :
    mul q_i q_i = neg I_Z ∧
    mul q_j q_j = neg I_Z ∧
    mul q_k q_k = neg I_Z ∧
    mul q_i q_j = q_k ∧
    mul q_j q_i = neg q_k := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Modulo-2 Projection Theorem: (i, j, k) mod 2 = (M_¬ₜ, M_¬ᵢ, M_¬_f) -/
theorem quaternion_mod2_shadow :
    mod2 q_i = M_neg_t ∧
    mod2 q_j = M_neg_i ∧
    mod2 q_k = M_neg_f := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext i j; fin_cases i <;> fin_cases j <;> rfl)

end Q8_Lift
