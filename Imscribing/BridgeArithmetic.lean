/-!
Imscribing.BridgeArithmetic — constructive, zero-axiom formalization of §§8–13 of
THE UROBORÆUS FOUNDATION (`ℂ⁷` Jordan chain, 49-dimensional frame, monopole & anomaly
arithmetic, degree-4 bridge Gram matrix `G(η)` and positivity, weak CP cyclic invariant,
elliptic curve `I_η, J_η, j(E_η)`, modular/CP separation, and `T_Φ` trace discriminant).

Zero imports, zero `sorry`, zero classical axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Imscribing.BridgeArithmetic

-- ============================================================================
-- 1. Constructive Int Positivity and Gaussian Integer Semiring
-- ============================================================================

def absNat : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

theorem int_mul_self_eq_ofNat (x : Int) :
    x * x = Int.ofNat (absNat x * absNat x) := by
  cases x with
  | ofNat _ => rfl
  | negSucc _ => rfl

private theorem one_sub_succ (k : Nat) : 1 - (k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.pred ih

private theorem subNatNat_succ_one (k : Nat) : Int.subNatNat (k + 1) 1 = Int.ofNat k := by
  have h : 1 - (k + 1) = 0 := one_sub_succ k
  change (match 1 - (k + 1) with | 0 => Int.ofNat k | Nat.succ m => Int.negSucc m) = Int.ofNat k
  cases h2 : 1 - (k + 1) with
  | zero => rfl
  | succ m =>
    have hc : Nat.succ m = 0 := Eq.trans (Eq.symm h2) h
    cases hc

theorem int_ofNat_succ_pos (k : Nat) : (0 : Int) < Int.ofNat (k + 1) := by
  change (Int.subNatNat (k + 1) 1).NonNeg
  rw [subNatNat_succ_one k]
  exact Int.NonNeg.mk k

structure GaussInt where
  re : Int
  im : Int
deriving Inhabited, BEq, DecidableEq, Repr

def gZero : GaussInt := ⟨0, 0⟩
def gOne  : GaussInt := ⟨1, 0⟩
def gI    : GaussInt := ⟨0, 1⟩
def gOfInt (n : Int) : GaussInt := ⟨n, 0⟩

def gAdd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def gNeg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def gSub (a b : GaussInt) : GaussInt := gAdd a (gNeg b)
def gConj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def gMul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

-- Univariate polynomials over ℤ[i] (PolyG)
abbrev PolyG := List GaussInt

def pgAdd : PolyG → PolyG → PolyG
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, b :: bs => gAdd a b :: pgAdd as bs

def pgNeg : PolyG → PolyG
  | [] => []
  | a :: as => gNeg a :: pgNeg as

def pgSub (p q : PolyG) : PolyG := pgAdd p (pgNeg q)

def pgConj : PolyG → PolyG
  | [] => []
  | a :: as => gConj a :: pgConj as

def pgScale (c : GaussInt) : PolyG → PolyG
  | [] => []
  | a :: as => gMul c a :: pgScale c as

def pgMul : PolyG → PolyG → PolyG
  | [], _ => []
  | a :: as, q => pgAdd (pgScale a q) (gZero :: pgMul as q)

def pgTrim : PolyG → PolyG
  | [] => []
  | a :: as =>
    match pgTrim as with
    | [] => match decEq a gZero with
            | isTrue _ => []
            | isFalse _ => [a]
    | b :: bs => a :: b :: bs

-- ============================================================================
-- 2. Section 8: Spin-3 ℂ⁷ Jordan Chain N₇, Signature (25, 24), Dim 49 = 7²
-- ============================================================================

structure Row7G where
  c0 : GaussInt
  c1 : GaussInt
  c2 : GaussInt
  c3 : GaussInt
  c4 : GaussInt
  c5 : GaussInt
  c6 : GaussInt
deriving Inhabited, BEq, DecidableEq, Repr

structure Mat7G where
  r0 : Row7G
  r1 : Row7G
  r2 : Row7G
  r3 : Row7G
  r4 : Row7G
  r5 : Row7G
  r6 : Row7G
deriving Inhabited, BEq, DecidableEq, Repr

def row7At (r : Row7G) (j : Nat) : GaussInt :=
  match j with
  | 0 => r.c0 | 1 => r.c1 | 2 => r.c2 | 3 => r.c3
  | 4 => r.c4 | 5 => r.c5 | _ => r.c6

def mat7At (M : Mat7G) (i j : Nat) : GaussInt :=
  let r := match i with
    | 0 => M.r0 | 1 => M.r1 | 2 => M.r2 | 3 => M.r3
    | 4 => M.r4 | 5 => M.r5 | _ => M.r6
  row7At r j

def dot7G (A B : Mat7G) (i j : Nat) : GaussInt :=
  gAdd (gAdd (gAdd (gMul (mat7At A i 0) (mat7At B 0 j))
                   (gMul (mat7At A i 1) (mat7At B 1 j)))
             (gAdd (gMul (mat7At A i 2) (mat7At B 2 j))
                   (gMul (mat7At A i 3) (mat7At B 3 j))))
       (gAdd (gAdd (gMul (mat7At A i 4) (mat7At B 4 j))
                   (gMul (mat7At A i 5) (mat7At B 5 j)))
             (gMul (mat7At A i 6) (mat7At B 6 j)))

def mul7Row (A B : Mat7G) (i : Nat) : Row7G :=
  ⟨dot7G A B i 0, dot7G A B i 1, dot7G A B i 2, dot7G A B i 3,
   dot7G A B i 4, dot7G A B i 5, dot7G A B i 6⟩

def mat7Mul (A B : Mat7G) : Mat7G :=
  ⟨mul7Row A B 0, mul7Row A B 1, mul7Row A B 2, mul7Row A B 3,
   mul7Row A B 4, mul7Row A B 5, mul7Row A B 6⟩

def mat7Add (A B : Mat7G) : Mat7G :=
  let addR := fun (u v : Row7G) =>
    Row7G.mk (gAdd u.c0 v.c0) (gAdd u.c1 v.c1) (gAdd u.c2 v.c2)
             (gAdd u.c3 v.c3) (gAdd u.c4 v.c4) (gAdd u.c5 v.c5) (gAdd u.c6 v.c6)
  ⟨addR A.r0 B.r0, addR A.r1 B.r1, addR A.r2 B.r2, addR A.r3 B.r3,
   addR A.r4 B.r4, addR A.r5 B.r5, addR A.r6 B.r6⟩

def mat7Zero : Mat7G :=
  let z : Row7G := ⟨gZero, gZero, gZero, gZero, gZero, gZero, gZero⟩
  ⟨z, z, z, z, z, z, z⟩

def mat7Id : Mat7G :=
  ⟨ ⟨gOne, gZero, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gOne, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gOne, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gOne, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gOne, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gOne, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gZero, gOne⟩ ⟩

-- Spin-3 generators in monomial basis e_k = z^(6-k) w^k of H⁰(O(6)) ≅ ℂ⁷
def Jx2_7 : Mat7G :=
  ⟨ ⟨gZero, gOfInt 1, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gOfInt 6, gZero, gOfInt 2, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gOfInt 5, gZero, gOfInt 3, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gOfInt 4, gZero, gOfInt 4, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gOfInt 3, gZero, gOfInt 5, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gOfInt 2, gZero, gOfInt 6⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gOfInt 1, gZero⟩ ⟩

def Jz_7 : Mat7G :=
  ⟨ ⟨gOfInt 3, gZero, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gOfInt 2, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gOfInt 1, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gOfInt (-1), gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gOfInt (-2), gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gZero, gOfInt (-3)⟩ ⟩

def R3_7 : Mat7G :=
  ⟨ ⟨gZero, gZero, gZero, gZero, gZero, gZero, gOne⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gOne, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gOne, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gOne, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gOne, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gOne, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gOne, gZero, gZero, gZero, gZero, gZero, gZero⟩ ⟩

-- 2*N_7 = 2*J_x - 2i*J_z and passive shifted operator 2*H_eff(E0=0,γ=1) = 2*J_x - 2i*(J_z + 3I)
def N7_2 : Mat7G :=
  ⟨ ⟨⟨0, -6⟩, gOfInt 1, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gOfInt 6, ⟨0, -4⟩, gOfInt 2, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gOfInt 5, ⟨0, -2⟩, gOfInt 3, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gOfInt 4, gZero, gOfInt 4, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gOfInt 3, ⟨0, 2⟩, gOfInt 5, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gOfInt 2, ⟨0, 4⟩, gOfInt 6⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gOfInt 1, ⟨0, 6⟩⟩ ⟩

def H_eff2 : Mat7G :=
  ⟨ ⟨⟨0, -12⟩, gOfInt 1, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gOfInt 6, ⟨0, -10⟩, gOfInt 2, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gOfInt 5, ⟨0, -8⟩, gOfInt 3, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gOfInt 4, ⟨0, -6⟩, gOfInt 4, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gOfInt 3, ⟨0, -4⟩, gOfInt 5, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gOfInt 2, ⟨0, -2⟩, gOfInt 6⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gOfInt 1, gZero⟩ ⟩

def sixI : Mat7G :=
  ⟨ ⟨⟨0, 6⟩, gZero, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, ⟨0, 6⟩, gZero, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, ⟨0, 6⟩, gZero, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, ⟨0, 6⟩, gZero, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, ⟨0, 6⟩, gZero, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, ⟨0, 6⟩, gZero⟩,
    ⟨gZero, gZero, gZero, gZero, gZero, gZero, ⟨0, 6⟩⟩ ⟩

private def N7_sq_nf : Mat7G :=
  ⟨ ⟨gOfInt (-30), ⟨0, -10⟩, gOfInt 2, gZero, gZero, gZero, gZero⟩,
    ⟨⟨0, -60⟩, gZero, ⟨0, -12⟩, gOfInt 6, gZero, gZero, gZero⟩,
    ⟨gOfInt 30, ⟨0, -30⟩, gOfInt 18, ⟨0, -6⟩, gOfInt 12, gZero, gZero⟩,
    ⟨gZero, gOfInt 20, ⟨0, -8⟩, gOfInt 24, ⟨0, 8⟩, gOfInt 20, gZero⟩,
    ⟨gZero, gZero, gOfInt 12, ⟨0, 6⟩, gOfInt 18, ⟨0, 30⟩, gOfInt 30⟩,
    ⟨gZero, gZero, gZero, gOfInt 6, ⟨0, 12⟩, gZero, ⟨0, 60⟩⟩,
    ⟨gZero, gZero, gZero, gZero, gOfInt 2, ⟨0, 10⟩, gOfInt (-30)⟩ ⟩

private def N7_pow4_nf : Mat7G :=
  ⟨ ⟨gOfInt 360, ⟨0, 240⟩, gOfInt (-144), ⟨0, -72⟩, gOfInt 24, gZero, gZero⟩,
    ⟨⟨0, 1440⟩, gOfInt (-840), ⟨0, -384⟩, gOfInt 72, ⟨0, -96⟩, gOfInt 120, gZero⟩,
    ⟨gOfInt (-2160), ⟨0, -960⟩, gOfInt 120, ⟨0, -360⟩, gOfInt 480, ⟨0, 240⟩, gOfInt 360⟩,
    ⟨⟨0, -1440⟩, gOfInt 240, ⟨0, -480⟩, gOfInt 720, ⟨0, 480⟩, gOfInt 240, ⟨0, 1440⟩⟩,
    ⟨gOfInt 360, ⟨0, -240⟩, gOfInt 480, ⟨0, 360⟩, gOfInt 120, ⟨0, 960⟩, gOfInt (-2160)⟩,
    ⟨gZero, gOfInt 120, ⟨0, 96⟩, gOfInt 72, ⟨0, 384⟩, gOfInt (-840), ⟨0, -1440⟩⟩,
    ⟨gZero, gZero, gOfInt 24, ⟨0, 72⟩, gOfInt (-144), ⟨0, -240⟩, gOfInt 360⟩ ⟩

private def N7_pow6_nf : Mat7G :=
  ⟨ ⟨gOfInt (-720), ⟨0, -720⟩, gOfInt 720, ⟨0, 720⟩, gOfInt (-720), ⟨0, -720⟩, gOfInt 720⟩,
    ⟨⟨0, -4320⟩, gOfInt 4320, ⟨0, 4320⟩, gOfInt (-4320), ⟨0, -4320⟩, gOfInt 4320, ⟨0, 4320⟩⟩,
    ⟨gOfInt 10800, ⟨0, 10800⟩, gOfInt (-10800), ⟨0, -10800⟩, gOfInt 10800, ⟨0, 10800⟩, gOfInt (-10800)⟩,
    ⟨⟨0, 14400⟩, gOfInt (-14400), ⟨0, -14400⟩, gOfInt 14400, ⟨0, 14400⟩, gOfInt (-14400), ⟨0, -14400⟩⟩,
    ⟨gOfInt (-10800), ⟨0, -10800⟩, gOfInt 10800, ⟨0, 10800⟩, gOfInt (-10800), ⟨0, -10800⟩, gOfInt 10800⟩,
    ⟨⟨0, -4320⟩, gOfInt 4320, ⟨0, 4320⟩, gOfInt (-4320), ⟨0, -4320⟩, gOfInt 4320, ⟨0, 4320⟩⟩,
    ⟨gOfInt 720, ⟨0, 720⟩, gOfInt (-720), ⟨0, -720⟩, gOfInt 720, ⟨0, 720⟩, gOfInt (-720)⟩ ⟩

def mat7Pow : Mat7G → Nat → Mat7G
  | _, 0 => mat7Id
  | A, n + 1 => mat7Mul (mat7Pow A n) A

private theorem N7_sq_eq : mat7Mul N7_2 N7_2 = N7_sq_nf := rfl
private theorem N7_pow7_eq : mat7Mul N7_pow6_nf N7_2 = mat7Zero := rfl

theorem N7_2_pow6_eq : mat7Pow N7_2 6 = N7_pow6_nf := by
  change mat7Mul (mat7Mul (mat7Mul (mat7Mul (mat7Mul (mat7Mul mat7Id N7_2) N7_2) N7_2) N7_2) N7_2) N7_2 = N7_pow6_nf
  have h1 : mat7Mul mat7Id N7_2 = N7_2 := rfl
  rw [h1, N7_sq_eq]
  have h34 : mat7Mul (mat7Mul N7_sq_nf N7_2) N7_2 = N7_pow4_nf := rfl
  rw [h34]
  have h56 : mat7Mul (mat7Mul N7_pow4_nf N7_2) N7_2 = N7_pow6_nf := rfl
  exact h56

theorem N7_2_nilpotent_order7 : mat7Pow N7_2 7 = mat7Zero ∧ mat7Pow N7_2 6 ≠ mat7Zero := by
  constructor
  · change mat7Mul (mat7Pow N7_2 6) N7_2 = mat7Zero
    rw [N7_2_pow6_eq, N7_pow7_eq]
  · rw [N7_2_pow6_eq]
    decide

theorem passive_Heff_shifted_eq_N7 : mat7Add H_eff2 sixI = N7_2 := rfl

theorem R3_symmetries :
    mat7Mul R3_7 R3_7 = mat7Id ∧
    mat7Mul (mat7Mul R3_7 Jx2_7) R3_7 = Jx2_7 ∧
    mat7Add (mat7Mul (mat7Mul R3_7 Jz_7) R3_7) Jz_7 = mat7Zero :=
  ⟨rfl, rfl, rfl⟩

theorem krein7_signature_and_jordan_sum :
    (4 * 4 + 3 * 3 = 25) ∧ (4 * 3 + 3 * 4 = 24) ∧ (25 + 24 = 49) ∧
    (1 + 3 + 5 + 7 + 9 + 11 + 13 = 49) ∧ (7 * 7 = 49) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 3. Sections 9–10: Monopole Index, Isometric Embeddings, & Anomaly Sums
-- ============================================================================

theorem family_index_and_multipoles :
    (1 + 3 + 5 = 9) ∧ (3 * 3 = 9) ∧
    (2 * (1 + 4 + 9) = 28) ∧ (28 = 2 * 14) ∧
    (3 * 84 = 252) ∧ (252 = 2 * 126) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- SM hypercharges scaled by 6: q = 1, u^c = -4, d^c = 2, l = -3, e^c = 6
theorem sm_anomalies_and_global_parity :
    ((2 : Int) - 1 - 1 = 0) ∧
    (2 * (1 : Int) + (-4) + 2 = 0) ∧
    (3 * (1 : Int) + (-3) = 0) ∧
    (6 * (1 : Int) + 3 * (-4) + 3 * 2 + 2 * (-3) + 6 = 0) ∧
    (6 * (1 : Int) + 3 * (-64) + 3 * 8 + 2 * (-27) + 216 = 0) ∧
    (2 * (1 * (1 + 1) * (2 * 1 + 1) / 3) = 4) ∧
    (3 * (3 + 1) = 12) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 4. Sections 11–12: Degree-4 Bridge G₀(η), Positivity, χ_K, & Cyclic CP
-- ============================================================================

structure Mat3G where
  a00 : GaussInt
  a01 : GaussInt
  a02 : GaussInt
  a10 : GaussInt
  a11 : GaussInt
  a12 : GaussInt
  a20 : GaussInt
  a21 : GaussInt
  a22 : GaussInt
deriving Inhabited, BEq, DecidableEq, Repr

structure Mat3PolyG where
  a00 : PolyG
  a01 : PolyG
  a02 : PolyG
  a10 : PolyG
  a11 : PolyG
  a12 : PolyG
  a20 : PolyG
  a21 : PolyG
  a22 : PolyG
deriving Inhabited, BEq, DecidableEq, Repr

def det2P (a b c d : PolyG) : PolyG := pgSub (pgMul a d) (pgMul b c)

def det3P (M : Mat3PolyG) : PolyG :=
  pgAdd (pgSub (pgMul M.a00 (det2P M.a11 M.a12 M.a21 M.a22))
               (pgMul M.a01 (det2P M.a10 M.a12 M.a20 M.a22)))
        (pgMul M.a02 (det2P M.a10 M.a11 M.a20 M.a21))

def trimMat3P (M : Mat3PolyG) : Mat3PolyG :=
  ⟨ pgTrim M.a00, pgTrim M.a01, pgTrim M.a02,
    pgTrim M.a10, pgTrim M.a11, pgTrim M.a12,
    pgTrim M.a20, pgTrim M.a21, pgTrim M.a22 ⟩

-- Construct C_η^H * (420 W₆) * C_η directly over PolyG (no square roots!)
private def w6_420 : Nat → GaussInt
  | 0 => gOfInt 60 | 1 => gOfInt 10 | 2 => gOfInt 4 | 3 => gOfInt 3
  | 4 => gOfInt 4  | 5 => gOfInt 10 | _ => gOfInt 60

private def cEtaEntry (r c : Nat) : PolyG :=
  match r, c with
  | 0, 0 => [gOne] | 0, 1 => [] | 0, 2 => []
  | 1, 0 => [gOne] | 1, 1 => [gOne] | 1, 2 => []
  | 2, 0 => [gOne] | 2, 1 => [gOne] | 2, 2 => [gOne]
  | 3, 0 => [gZero, gI] | 3, 1 => [gOne] | 3, 2 => [gOne]
  | 4, 0 => [gOne] | 4, 1 => [gZero, gI] | 4, 2 => [gOne]
  | 5, 0 => [] | 5, 1 => [gOne] | 5, 2 => [gZero, gI]
  | _, 0 => [] | _, 1 => [] | _, _ => [gOne]

private def g0EntryPoly (i j : Nat) : PolyG :=
  let term := fun r => pgScale (w6_420 r) (pgMul (pgConj (cEtaEntry r i)) (cEtaEntry r j))
  pgAdd (pgAdd (pgAdd (term 0) (term 1)) (pgAdd (term 2) (term 3)))
        (pgAdd (pgAdd (term 4) (term 5)) (term 6))

def G0_from_C_poly : Mat3PolyG :=
  ⟨ g0EntryPoly 0 0, g0EntryPoly 0 1, g0EntryPoly 0 2,
    g0EntryPoly 1 0, g0EntryPoly 1 1, g0EntryPoly 1 2,
    g0EntryPoly 2 0, g0EntryPoly 2 1, g0EntryPoly 2 2 ⟩

def G0_canon_poly : Mat3PolyG :=
  ⟨ [gOfInt 78, gZero, gOfInt 3], [gOfInt 14, gI], [gOfInt 8, ⟨0, -3⟩],
    [gOfInt 14, ⟨0, -1⟩], [gOfInt 27, gZero, gOfInt 4], [gOfInt 7, ⟨0, 6⟩],
    [gOfInt 8, ⟨0, 3⟩], [gOfInt 7, ⟨0, -6⟩], [gOfInt 71, gZero, gOfInt 10] ⟩

theorem G0_matches_C_eta_gram : trimMat3P G0_from_C_poly = G0_canon_poly := rfl

-- Exact polynomial-level identities for leading principal minors of G₀(η)
theorem G0_minor1_poly_eq :
    G0_canon_poly.a00 = [gOfInt 78, gZero, gOfInt 3] := rfl

theorem G0_minor2_poly_eq :
    pgTrim (det2P G0_canon_poly.a00 G0_canon_poly.a01 G0_canon_poly.a10 G0_canon_poly.a11) =
      [gOfInt 1910, gZero, gOfInt 392, gZero, gOfInt 12] := rfl

theorem G0_det_poly_eq :
    pgTrim (det3P G0_canon_poly) =
      [gOfInt 131628, gZero, gOfInt 42836, gZero, gOfInt 4628, gZero, gOfInt 120] := rfl

-- Pointwise evaluations of the minors for every integer η
def evalG0_minor1 (η : Int) : Int := 3 * (η * η) + 78
def evalG0_minor2 (η : Int) : Int := 12 * ((η * η) * (η * η)) + 392 * (η * η) + 1910
def evalG0_det    (η : Int) : Int :=
  120 * (((η * η) * (η * η)) * (η * η)) +
  4628 * ((η * η) * (η * η)) +
  42836 * (η * η) +
  131628

theorem G0_minor1_pos (η : Int) : (0 : Int) < evalG0_minor1 η := by
  dsimp [evalG0_minor1]
  rw [int_mul_self_eq_ofNat η]
  exact int_ofNat_succ_pos _

theorem G0_minor2_pos (η : Int) : (0 : Int) < evalG0_minor2 η := by
  dsimp [evalG0_minor2]
  rw [int_mul_self_eq_ofNat η]
  exact int_ofNat_succ_pos _

theorem G0_det_pos (η : Int) : (0 : Int) < evalG0_det η := by
  dsimp [evalG0_det]
  rw [int_mul_self_eq_ofNat η]
  exact int_ofNat_succ_pos _

-- M_K = diag(3, 3, 1) * G₀(η) (similar to 420 * K(η), pure ℤ[i][η]!)
def MK_poly : Mat3PolyG :=
  ⟨ pgScale (gOfInt 3) G0_canon_poly.a00, pgScale (gOfInt 3) G0_canon_poly.a01, pgScale (gOfInt 3) G0_canon_poly.a02,
    pgScale (gOfInt 3) G0_canon_poly.a10, pgScale (gOfInt 3) G0_canon_poly.a11, pgScale (gOfInt 3) G0_canon_poly.a12,
    G0_canon_poly.a20, G0_canon_poly.a21, G0_canon_poly.a22 ⟩

def MK_tr_poly : PolyG :=
  pgAdd (pgAdd MK_poly.a00 MK_poly.a11) MK_poly.a22

def MK_min2_poly : PolyG :=
  pgAdd (pgAdd (det2P MK_poly.a00 MK_poly.a01 MK_poly.a10 MK_poly.a11)
               (det2P MK_poly.a00 MK_poly.a02 MK_poly.a20 MK_poly.a22))
        (det2P MK_poly.a11 MK_poly.a12 MK_poly.a21 MK_poly.a22)

theorem MK_charpoly_coefficients_match :
    pgTrim MK_tr_poly = [gOfInt 386, gZero, gOfInt 31] ∧
    pgTrim MK_min2_poly = [gOfInt (6 * 6536), gZero, gOfInt (6 * 1339), gZero, gOfInt (6 * 53)] ∧
    pgTrim (det3P MK_poly) = [gOfInt (36 * 32907), gZero, gOfInt (36 * 10709), gZero, gOfInt (36 * 1157), gZero, gOfInt (36 * 30)] :=
  ⟨rfl, rfl, rfl⟩

-- Cyclic CP invariant: Im((G0)_01 * (G0)_12 * (G0)_20) = 2 * η * (511 - 9 * η²)
def G0_cyclic_poly : PolyG :=
  pgMul G0_canon_poly.a01 (pgMul G0_canon_poly.a12 G0_canon_poly.a20)

theorem G0_cyclic_poly_im_eq :
    pgTrim G0_cyclic_poly = [gOfInt 784, ⟨0, 2 * 511⟩, gOfInt (-321), ⟨0, -(2 * 9)⟩] :=
  rfl

-- ============================================================================
-- 5. Section 13: Elliptic Curve E_η, j(E_η), CP/Modular Separation, & T_Φ
-- ============================================================================

def I_eta_poly    : PolyG := [gOfInt 13, ⟨0, -3⟩]
def J_eta_poly    : PolyG := [gOfInt 43, ⟨0, 9⟩, gOfInt 27]
def Disc_eta_poly : PolyG := [gOfInt 257, ⟨0, -254⟩, gOfInt (-135), ⟨0, -14⟩, gOfInt (-27)]

theorem elliptic_syzygy_poly :
    pgTrim (pgSub (pgScale (gOfInt 4) (pgMul I_eta_poly (pgMul I_eta_poly I_eta_poly)))
                  (pgMul J_eta_poly J_eta_poly)) =
    pgTrim (pgScale (gOfInt 27) Disc_eta_poly) := rfl

theorem j_E0_rational :
    pgScale (gOfInt 256) (pgMul I_eta_poly (pgMul I_eta_poly I_eta_poly)) =
      [gOfInt 562432, ⟨0, -389376⟩, gOfInt (-89856), ⟨0, 6912⟩] ∧
    Disc_eta_poly = [gOfInt 257, ⟨0, -254⟩, gOfInt (-135), ⟨0, -14⟩, gOfInt (-27)] :=
  ⟨rfl, rfl⟩

theorem j_im_num_and_denom_poly :
    pgTrim (pgMul (pgScale (gOfInt 256) (pgMul I_eta_poly (pgMul I_eta_poly I_eta_poly)))
                  (pgConj Disc_eta_poly)) =
      [ gOfInt 144545024, ⟨0, 42788096⟩, gOfInt (-119808), ⟨0, 39392768⟩,
        gOfInt 640512, ⟨0, 8322048⟩, gOfInt 2329344, ⟨0, -186624⟩ ] ∧
    pgTrim (pgMul Disc_eta_poly (pgConj Disc_eta_poly)) =
      [ gOfInt 66049, gZero, gOfInt (-4874), gZero, gOfInt 11459, gZero, gOfInt 7486, gZero, gOfInt 729 ] :=
  ⟨rfl, rfl⟩

-- Universal positivity of the octic denominator of Im j(E_η) via square completion:
-- 729 x⁴ + 7486 x³ + 11459 x² - 4874 x + 66049 = (70x - 35)² + 729 x⁴ + 7486 x³ + 6559 x² + 26 x + 64824
def evalImJDenom_sq (η : Int) : Int :=
  let x := η * η
  (70 * x - 35) * (70 * x - 35) +
  729 * (x * (x * (x * x))) +
  7486 * (x * (x * x)) +
  6559 * (x * x) +
  26 * x +
  64824

theorem evalImJDenom_sq_pos (η : Int) : (0 : Int) < evalImJDenom_sq η := by
  dsimp [evalImJDenom_sq]
  rw [int_mul_self_eq_ofNat (70 * (η * η) - 35), int_mul_self_eq_ofNat η]
  exact int_ofNat_succ_pos _

def discAt (η : Int) : GaussInt :=
  ⟨ 257 - 135 * (η * η) - 27 * ((η * η) * (η * η)),
    -(254 * η + 14 * (η * (η * η))) ⟩

theorem discAt_zero : discAt 0 = ⟨257, 0⟩ := rfl

theorem discAt_zero_ne_zero : discAt 0 ≠ gZero := by decide

-- Non-coincidence of weak CP zero (η_CP² = 511/9) and modular zero (729 x³ - 32508 x² - 153878 x - 167141 = 0)
theorem cp_zero_not_modular_zero :
    (9 * 511 * 511 * 511 - 3612 * 511 * 511 - 153878 * 511 - 167141 * 9 : Int) = 177590500 ∧
    (177590500 : Int) ≠ 0 :=
  ⟨rfl, by decide⟩

theorem im_j_at_cp_zero_rational_factor :
    let x_num : Int := 511
    let x_den : Int := 9
    let p_scaled : Int := 9 * x_num^3 - 3612 * x_num^2 - 153878 * x_num - 167141 * x_den
    let den_scaled : Int :=
      729 * x_num^4 + 7486 * x_den * x_num^3 + 11459 * x_den^2 * x_num^2
      - 4874 * x_den^3 * x_num + 66049 * x_den^4
    (-256 * p_scaled * 243 : Int) * 181275365 = (-33979392 : Int) * den_scaled :=
  rfl

-- Divisor companion matrix T_Φ in C[w]/(Φ_η) and det(M_tr) = Disc(Φ_η)
structure Mat4PolyG where
  a00 : PolyG
  a01 : PolyG
  a02 : PolyG
  a03 : PolyG
  a10 : PolyG
  a11 : PolyG
  a12 : PolyG
  a13 : PolyG
  a20 : PolyG
  a21 : PolyG
  a22 : PolyG
  a23 : PolyG
  a30 : PolyG
  a31 : PolyG
  a32 : PolyG
  a33 : PolyG
deriving Inhabited, BEq, DecidableEq, Repr

def det4P (M : Mat4PolyG) : PolyG :=
  let c0 := det3P ⟨M.a11, M.a12, M.a13, M.a21, M.a22, M.a23, M.a31, M.a32, M.a33⟩
  let c1 := det3P ⟨M.a10, M.a12, M.a13, M.a20, M.a22, M.a23, M.a30, M.a32, M.a33⟩
  let c2 := det3P ⟨M.a10, M.a11, M.a13, M.a20, M.a21, M.a23, M.a30, M.a31, M.a33⟩
  let c3 := det3P ⟨M.a10, M.a11, M.a12, M.a20, M.a21, M.a22, M.a30, M.a31, M.a32⟩
  pgSub (pgAdd (pgSub (pgMul M.a00 c0) (pgMul M.a01 c1)) (pgMul M.a02 c2)) (pgMul M.a03 c3)

def mat4PAt (M : Mat4PolyG) (i j : Nat) : PolyG :=
  match i, j with
  | 0, 0 => M.a00 | 0, 1 => M.a01 | 0, 2 => M.a02 | 0, _ => M.a03
  | 1, 0 => M.a10 | 1, 1 => M.a11 | 1, 2 => M.a12 | 1, _ => M.a13
  | 2, 0 => M.a20 | 2, 1 => M.a21 | 2, 2 => M.a22 | 2, _ => M.a23
  | _, 0 => M.a30 | _, 1 => M.a31 | _, 2 => M.a32 | _, _ => M.a33

def dot4P (A B : Mat4PolyG) (i j : Nat) : PolyG :=
  pgTrim (pgAdd (pgAdd (pgMul (mat4PAt A i 0) (mat4PAt B 0 j))
                       (pgMul (mat4PAt A i 1) (mat4PAt B 1 j)))
                (pgAdd (pgMul (mat4PAt A i 2) (mat4PAt B 2 j))
                       (pgMul (mat4PAt A i 3) (mat4PAt B 3 j))))

def mat4PMul (A B : Mat4PolyG) : Mat4PolyG :=
  ⟨ dot4P A B 0 0, dot4P A B 0 1, dot4P A B 0 2, dot4P A B 0 3,
    dot4P A B 1 0, dot4P A B 1 1, dot4P A B 1 2, dot4P A B 1 3,
    dot4P A B 2 0, dot4P A B 2 1, dot4P A B 2 2, dot4P A B 2 3,
    dot4P A B 3 0, dot4P A B 3 1, dot4P A B 3 2, dot4P A B 3 3 ⟩

def mat4PTrace (M : Mat4PolyG) : PolyG :=
  pgTrim (pgAdd (pgAdd M.a00 M.a11) (pgAdd M.a22 M.a33))

def T_Phi_0 : Mat4PolyG :=
  ⟨ [gOne], [], [], [], [], [gOne], [], [], [], [], [gOne], [], [], [], [], [gOne] ⟩

def T_Phi_1 : Mat4PolyG :=
  ⟨ [], [], [], [gOfInt (-1)],
    [gOne], [], [], [gOfInt (-1)],
    [], [gOne], [], [gOfInt (-1)],
    [], [], [gOne], [gZero, ⟨0, -1⟩] ⟩

private def T_Phi_2 : Mat4PolyG :=
  ⟨ [], [], [gOfInt (-1)], [gZero, ⟨0, 1⟩],
    [], [], [gOfInt (-1)], [gOfInt (-1), ⟨0, 1⟩],
    [gOfInt 1], [], [gOfInt (-1)], [gOfInt (-1), ⟨0, 1⟩],
    [], [gOfInt 1], [gZero, ⟨0, -1⟩], [gOfInt (-1), gZero, gOfInt (-1)] ⟩

private def T_Phi_3 : Mat4PolyG :=
  ⟨ [], [gOfInt (-1)], [gZero, ⟨0, 1⟩], [gOfInt 1, gZero, gOfInt 1],
    [], [gOfInt (-1)], [gOfInt (-1), ⟨0, 1⟩], [gOfInt 1, ⟨0, 1⟩, gOfInt 1],
    [], [gOfInt (-1)], [gOfInt (-1), ⟨0, 1⟩], [gZero, ⟨0, 1⟩, gOfInt 1],
    [gOfInt 1], [gZero, ⟨0, -1⟩], [gOfInt (-1), gZero, gOfInt (-1)], [gOfInt (-1), ⟨0, 2⟩, gZero, ⟨0, 1⟩] ⟩

private def T_Phi_4 : Mat4PolyG :=
  ⟨ [gOfInt (-1)], [gZero, ⟨0, 1⟩], [gOfInt 1, gZero, gOfInt 1], [gOfInt 1, ⟨0, -2⟩, gZero, ⟨0, -1⟩],
    [gOfInt (-1)], [gOfInt (-1), ⟨0, 1⟩], [gOfInt 1, ⟨0, 1⟩, gOfInt 1], [gOfInt 2, ⟨0, -2⟩, gOfInt 1, ⟨0, -1⟩],
    [gOfInt (-1)], [gOfInt (-1), ⟨0, 1⟩], [gZero, ⟨0, 1⟩, gOfInt 1], [gOfInt 2, ⟨0, -1⟩, gOfInt 1, ⟨0, -1⟩],
    [gZero, ⟨0, -1⟩], [gOfInt (-1), gZero, gOfInt (-1)], [gOfInt (-1), ⟨0, 2⟩, gZero, ⟨0, 1⟩], [gZero, ⟨0, 2⟩, gOfInt 3, gZero, gOfInt 1] ⟩

private def T_Phi_5 : Mat4PolyG :=
  ⟨ [gZero, ⟨0, 1⟩], [gOfInt 1, gZero, gOfInt 1], [gOfInt 1, ⟨0, -2⟩, gZero, ⟨0, -1⟩], [gZero, ⟨0, -2⟩, gOfInt (-3), gZero, gOfInt (-1)],
    [gOfInt (-1), ⟨0, 1⟩], [gOfInt 1, ⟨0, 1⟩, gOfInt 1], [gOfInt 2, ⟨0, -2⟩, gOfInt 1, ⟨0, -1⟩], [gOfInt 1, ⟨0, -4⟩, gOfInt (-3), ⟨0, -1⟩, gOfInt (-1)],
    [gOfInt (-1), ⟨0, 1⟩], [gZero, ⟨0, 1⟩, gOfInt 1], [gOfInt 2, ⟨0, -1⟩, gOfInt 1, ⟨0, -1⟩], [gOfInt 2, ⟨0, -4⟩, gOfInt (-2), ⟨0, -1⟩, gOfInt (-1)],
    [gOfInt (-1), gZero, gOfInt (-1)], [gOfInt (-1), ⟨0, 2⟩, gZero, ⟨0, 1⟩], [gZero, ⟨0, 2⟩, gOfInt 3, gZero, gOfInt 1], [gOfInt 2, ⟨0, -1⟩, gOfInt 3, ⟨0, -4⟩, gZero, ⟨0, -1⟩] ⟩

private def T_Phi_6 : Mat4PolyG :=
  ⟨ [gOfInt 1, gZero, gOfInt 1], [gOfInt 1, ⟨0, -2⟩, gZero, ⟨0, -1⟩], [gZero, ⟨0, -2⟩, gOfInt (-3), gZero, gOfInt (-1)], [gOfInt (-2), ⟨0, 1⟩, gOfInt (-3), ⟨0, 4⟩, gZero, ⟨0, 1⟩],
    [gOfInt 1, ⟨0, 1⟩, gOfInt 1], [gOfInt 2, ⟨0, -2⟩, gOfInt 1, ⟨0, -1⟩], [gOfInt 1, ⟨0, -4⟩, gOfInt (-3), ⟨0, -1⟩, gOfInt (-1)], [gOfInt (-2), ⟨0, -1⟩, gOfInt (-6), ⟨0, 4⟩, gOfInt (-1), ⟨0, 1⟩],
    [gZero, ⟨0, 1⟩, gOfInt 1], [gOfInt 2, ⟨0, -1⟩, gOfInt 1, ⟨0, -1⟩], [gOfInt 2, ⟨0, -4⟩, gOfInt (-2), ⟨0, -1⟩, gOfInt (-1)], [gOfInt (-1), ⟨0, -3⟩, gOfInt (-6), ⟨0, 3⟩, gOfInt (-1), ⟨0, 1⟩],
    [gOfInt (-1), ⟨0, 2⟩, gZero, ⟨0, 1⟩], [gZero, ⟨0, 2⟩, gOfInt 3, gZero, gOfInt 1], [gOfInt 2, ⟨0, -1⟩, gOfInt 3, ⟨0, -4⟩, gZero, ⟨0, -1⟩], [gOfInt 2, ⟨0, -6⟩, gOfInt (-3), ⟨0, -4⟩, gOfInt (-5), gZero, gOfInt (-1)] ⟩

theorem T_Phi_pows_verified :
    mat4PMul T_Phi_1 T_Phi_1 = T_Phi_2 ∧
    mat4PMul T_Phi_2 T_Phi_1 = T_Phi_3 ∧
    mat4PMul T_Phi_3 T_Phi_1 = T_Phi_4 ∧
    mat4PMul T_Phi_4 T_Phi_1 = T_Phi_5 ∧
    mat4PMul T_Phi_5 T_Phi_1 = T_Phi_6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def M_tr_poly : Mat4PolyG :=
  let s0 := mat4PTrace T_Phi_0
  let s1 := mat4PTrace T_Phi_1
  let s2 := mat4PTrace T_Phi_2
  let s3 := mat4PTrace T_Phi_3
  let s4 := mat4PTrace T_Phi_4
  let s5 := mat4PTrace T_Phi_5
  let s6 := mat4PTrace T_Phi_6
  ⟨ s0, s1, s2, s3,
    s1, s2, s3, s4,
    s2, s3, s4, s5,
    s3, s4, s5, s6 ⟩

theorem det_M_tr_eq_disc_poly : pgTrim (det4P M_tr_poly) = Disc_eta_poly := rfl

-- ============================================================================
-- 6. Axiom Hygiene Audit & Executable Sanity Check
-- ============================================================================

#print axioms int_mul_self_eq_ofNat
#print axioms N7_2_nilpotent_order7
#print axioms passive_Heff_shifted_eq_N7
#print axioms R3_symmetries
#print axioms krein7_signature_and_jordan_sum
#print axioms sm_anomalies_and_global_parity
#print axioms G0_matches_C_eta_gram
#print axioms G0_minor1_poly_eq
#print axioms G0_minor2_poly_eq
#print axioms G0_det_poly_eq
#print axioms G0_minor1_pos
#print axioms G0_minor2_pos
#print axioms G0_det_pos
#print axioms MK_charpoly_coefficients_match
#print axioms G0_cyclic_poly_im_eq
#print axioms elliptic_syzygy_poly
#print axioms j_E0_rational
#print axioms j_im_num_and_denom_poly
#print axioms evalImJDenom_sq_pos
#print axioms discAt_zero_ne_zero
#print axioms cp_zero_not_modular_zero
#print axioms im_j_at_cp_zero_rational_factor
#print axioms T_Phi_pows_verified
#print axioms det_M_tr_eq_disc_poly

#eval
  let ok := [(-5 : Int), -2, -1, 0, 1, 2, 7].all fun η =>
    0 < evalG0_minor1 η &&
    0 < evalG0_minor2 η &&
    0 < evalG0_det η &&
    0 < evalImJDenom_sq η &&
    (discAt η ≠ gZero)
  if ok then "BridgeArithmetic: all sampled bridge/elliptic/trace invariants verified."
  else "ERROR"

end Imscribing.BridgeArithmetic