/-
BSD_W11a1_SymbolHecke.lean

The Hecke operators `T_p` for the good primes `p = 2, 3, 5, 7` on the
Manin-symbol module `Sym` of `Gamma_0(11)`, presented by explicit integer
columns on the twelve coset symbols.  For each prime the operator
descends to the quotient `Sym / ManinRel` (the three trace functionals
vanish on every `T_p`-image of an `sRel` or `dRel` generator), fixes the
winding line with eigenvalue `a_p = c11 p` on each of the two winding
directions, and fixes the cusp line with eigenvalue `p + 1`:  the cusp
element maps to `(p + 1) * cuspElem` and the winding element maps to
`a_p * windElem` in the quotient.  All statements are finite checks,
discharged by `decide` over the twelve coset points.
-/

import Imscribing.Millennium.BSD_W11a1_ManinSymbols
import Imscribing.Millennium.BSD_W11a1_SymSplit

namespace Imscribing.Millennium.TrilatticeBSD

/-! ## The operators -/
/-- Column presentation of `T_p` for `p = 2`: the `T_p`-image of the
coset symbol `k` is the integer vector `tp2Col k`. -/
def tp2Col : P11 → Sym
  | (P11.aff 0) => fun y => if y = (P11.aff 6) then (1) else if y = P11.inf then (-3) else 0
  | (P11.aff 1) => fun _ => 0
  | (P11.aff 2) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 6) then (1) else 0
  | (P11.aff 3) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 4) then (-2) else if y = (P11.aff 6) then (2) else 0
  | (P11.aff 4) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (1) else if y = (P11.aff 8) then (1) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 5) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 8) then (1) else if y = (P11.aff 10) then (1) else 0
  | (P11.aff 6) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 3) then (1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 8) then (1) else 0
  | (P11.aff 7) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (-1) else if y = (P11.aff 3) then (2) else if y = (P11.aff 9) then (1) else 0
  | (P11.aff 8) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (1) else 0
  | (P11.aff 9) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 4) then (1) else if y = (P11.aff 7) then (1) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (1) else 0
  | (P11.aff 10) => fun y => if y = (P11.aff 1) then (-3) else if y = (P11.aff 5) then (1) else if y = (P11.aff 9) then (1) else if y = (P11.aff 10) then (1) else 0
  | P11.inf => fun y => if y = (P11.aff 6) then (-1) else if y = P11.inf then (3) else 0

/-- The Hecke operator `T_p` for `p = 2` on `Sym`, by linearity in the
symbol coordinates. -/
def tp2 : Sym → Sym := fun v y => ∑ k : P11, v k * tp2Col k y

/-- Column presentation of `T_p` for `p = 3`: the `T_p`-image of the
coset symbol `k` is the integer vector `tp3Col k`. -/
def tp3Col : P11 → Sym
  | (P11.aff 0) => fun y => if y = (P11.aff 1) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = P11.inf then (-4) else 0
  | (P11.aff 1) => fun _ => 0
  | (P11.aff 2) => fun y => if y = (P11.aff 2) then (-1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 6) then (-1) else 0
  | (P11.aff 3) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-2) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 9) then (1) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 4) => fun y => if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-3) else if y = (P11.aff 4) then (1) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 9) then (1) else 0
  | (P11.aff 5) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 8) then (1) else 0
  | (P11.aff 6) => fun y => if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (1) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 7) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 6) then (1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (1) else if y = (P11.aff 10) then (1) else 0
  | (P11.aff 8) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (3) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 6) then (1) else if y = (P11.aff 8) then (-2) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (2) else 0
  | (P11.aff 9) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 4) then (-1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 6) then (1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 10) then (1) else 0
  | (P11.aff 10) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 7) then (1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 10) then (1) else 0
  | P11.inf => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 3) then (1) else if y = (P11.aff 4) then (-1) else if y = P11.inf then (4) else 0

/-- The Hecke operator `T_p` for `p = 3` on `Sym`, by linearity in the
symbol coordinates. -/
def tp3 : Sym → Sym := fun v y => ∑ k : P11, v k * tp3Col k y

/-- Column presentation of `T_p` for `p = 5`: the `T_p`-image of the
coset symbol `k` is the integer vector `tp5Col k`. -/
def tp5Col : P11 → Sym
  | (P11.aff 0) => fun y => if y = (P11.aff 1) then (2) else if y = (P11.aff 2) then (-1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 6) then (1) else if y = (P11.aff 7) then (1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (1) else if y = P11.inf then (-6) else 0
  | (P11.aff 1) => fun _ => 0
  | (P11.aff 2) => fun y => if y = (P11.aff 2) then (-1) else if y = (P11.aff 3) then (1) else if y = (P11.aff 4) then (-1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (2) else if y = (P11.aff 8) then (-2) else if y = (P11.aff 9) then (1) else 0
  | (P11.aff 3) => fun y => if y = (P11.aff 3) then (1) else if y = (P11.aff 4) then (-1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 7) then (1) else if y = (P11.aff 8) then (-2) else if y = (P11.aff 10) then (1) else 0
  | (P11.aff 4) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (-2) else if y = (P11.aff 3) then (1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 7) then (2) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (2) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 5) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (-3) else if y = (P11.aff 6) then (2) else if y = (P11.aff 7) then (2) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (1) else 0
  | (P11.aff 6) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (-3) else if y = (P11.aff 4) then (2) else if y = (P11.aff 5) then (-2) else if y = (P11.aff 7) then (2) else if y = (P11.aff 9) then (2) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 7) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 5) then (-2) else if y = (P11.aff 6) then (1) else if y = (P11.aff 7) then (2) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (1) else 0
  | (P11.aff 8) => fun y => if y = (P11.aff 1) then (-3) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (3) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 9) => fun y => if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (-3) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (2) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (2) else 0
  | (P11.aff 10) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 3) then (-2) else if y = (P11.aff 4) then (2) else if y = (P11.aff 5) then (-2) else if y = (P11.aff 6) then (1) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 8) then (1) else if y = (P11.aff 10) then (1) else 0
  | P11.inf => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 8) then (1) else if y = (P11.aff 9) then (-1) else if y = P11.inf then (6) else 0

/-- The Hecke operator `T_p` for `p = 5` on `Sym`, by linearity in the
symbol coordinates. -/
def tp5 : Sym → Sym := fun v y => ∑ k : P11, v k * tp5Col k y

/-- Column presentation of `T_p` for `p = 7`: the `T_p`-image of the
coset symbol `k` is the integer vector `tp7Col k`. -/
def tp7Col : P11 → Sym
  | (P11.aff 0) => fun y => if y = (P11.aff 1) then (3) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 8) then (1) else if y = (P11.aff 9) then (-1) else if y = P11.inf then (-8) else 0
  | (P11.aff 1) => fun _ => 0
  | (P11.aff 2) => fun y => if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-2) else if y = (P11.aff 4) then (2) else if y = (P11.aff 5) then (2) else if y = (P11.aff 6) then (-3) else if y = (P11.aff 9) then (-2) else 0
  | (P11.aff 3) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 8) then (2) else if y = (P11.aff 9) then (-2) else 0
  | (P11.aff 4) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 8) then (2) else if y = (P11.aff 9) then (-1) else 0
  | (P11.aff 5) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (2) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (2) else if y = (P11.aff 6) then (-1) else if y = (P11.aff 7) then (-2) else if y = (P11.aff 8) then (3) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (-2) else 0
  | (P11.aff 6) => fun y => if y = (P11.aff 1) then (-2) else if y = (P11.aff 2) then (1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 5) then (2) else if y = (P11.aff 7) then (-3) else if y = (P11.aff 8) then (2) else if y = (P11.aff 9) then (1) else 0
  | (P11.aff 7) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (2) else if y = (P11.aff 5) then (3) else if y = (P11.aff 7) then (-3) else if y = (P11.aff 8) then (1) else if y = (P11.aff 10) then (-2) else 0
  | (P11.aff 8) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (1) else if y = (P11.aff 5) then (3) else if y = (P11.aff 7) then (-3) else if y = (P11.aff 8) then (1) else if y = (P11.aff 9) then (-1) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 9) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 2) then (1) else if y = (P11.aff 5) then (2) else if y = (P11.aff 7) then (-1) else if y = (P11.aff 8) then (1) else if y = (P11.aff 9) then (-2) else if y = (P11.aff 10) then (-1) else 0
  | (P11.aff 10) => fun y => if y = (P11.aff 1) then (-1) else if y = (P11.aff 3) then (-1) else if y = (P11.aff 4) then (1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 6) then (1) else if y = (P11.aff 9) then (1) else if y = (P11.aff 10) then (-1) else 0
  | P11.inf => fun y => if y = (P11.aff 1) then (-3) else if y = (P11.aff 3) then (1) else if y = (P11.aff 4) then (-1) else if y = (P11.aff 5) then (-1) else if y = (P11.aff 7) then (1) else if y = (P11.aff 8) then (-1) else if y = (P11.aff 9) then (1) else if y = P11.inf then (8) else 0

/-- The Hecke operator `T_p` for `p = 7` on `Sym`, by linearity in the
symbol coordinates. -/
def tp7 : Sym → Sym := fun v y => ∑ k : P11, v k * tp7Col k y

/-! ## Descent to the quotient -/
/-- `T_2` preserves the sRel relations: all three trace
functionals vanish on `tp2 (sRel x)`. -/
theorem tp2_sRel_lam : ∀ x : P11,
    lamW2 (tp2 (sRel x)) = 0 ∧ lamW1 (tp2 (sRel x)) = 0 ∧
      lamCusp (tp2 (sRel x)) = 0 := by
  decide

/-- `T_2` preserves the dRel relations: all three trace
functionals vanish on `tp2 (dRel x)`. -/
theorem tp2_dRel_lam : ∀ x : P11,
    lamW2 (tp2 (dRel x)) = 0 ∧ lamW1 (tp2 (dRel x)) = 0 ∧
      lamCusp (tp2 (dRel x)) = 0 := by
  decide

/-- `T_3` preserves the sRel relations: all three trace
functionals vanish on `tp3 (sRel x)`. -/
theorem tp3_sRel_lam : ∀ x : P11,
    lamW2 (tp3 (sRel x)) = 0 ∧ lamW1 (tp3 (sRel x)) = 0 ∧
      lamCusp (tp3 (sRel x)) = 0 := by
  decide

/-- `T_3` preserves the dRel relations: all three trace
functionals vanish on `tp3 (dRel x)`. -/
theorem tp3_dRel_lam : ∀ x : P11,
    lamW2 (tp3 (dRel x)) = 0 ∧ lamW1 (tp3 (dRel x)) = 0 ∧
      lamCusp (tp3 (dRel x)) = 0 := by
  decide

/-- `T_5` preserves the sRel relations: all three trace
functionals vanish on `tp5 (sRel x)`. -/
theorem tp5_sRel_lam : ∀ x : P11,
    lamW2 (tp5 (sRel x)) = 0 ∧ lamW1 (tp5 (sRel x)) = 0 ∧
      lamCusp (tp5 (sRel x)) = 0 := by
  decide

/-- `T_5` preserves the dRel relations: all three trace
functionals vanish on `tp5 (dRel x)`. -/
theorem tp5_dRel_lam : ∀ x : P11,
    lamW2 (tp5 (dRel x)) = 0 ∧ lamW1 (tp5 (dRel x)) = 0 ∧
      lamCusp (tp5 (dRel x)) = 0 := by
  decide

/-- `T_7` preserves the sRel relations: all three trace
functionals vanish on `tp7 (sRel x)`. -/
theorem tp7_sRel_lam : ∀ x : P11,
    lamW2 (tp7 (sRel x)) = 0 ∧ lamW1 (tp7 (sRel x)) = 0 ∧
      lamCusp (tp7 (sRel x)) = 0 := by
  decide

/-- `T_7` preserves the dRel relations: all three trace
functionals vanish on `tp7 (dRel x)`. -/
theorem tp7_dRel_lam : ∀ x : P11,
    lamW2 (tp7 (dRel x)) = 0 ∧ lamW1 (tp7 (dRel x)) = 0 ∧
      lamCusp (tp7 (dRel x)) = 0 := by
  decide

/-! ## Eigen-structure on the winding and cusp lines -/
/-- `T_2` scales the winding element by `a_2 = -2 = c11 2` in the
quotient. -/
theorem tp2_windElem :
    lamW2 (tp2 windElem) = -2 ∧ lamW1 (tp2 windElem) = 0 ∧
      lamCusp (tp2 windElem) = 0 := by
  decide

/-- `T_2` scales the cusp element by `p + 1 = 3` in the quotient. -/
theorem tp2_cuspElem :
    lamW2 (tp2 cuspElem) = 2 ∧ lamW1 (tp2 cuspElem) = 0 ∧
      lamCusp (tp2 cuspElem) = 6 := by
  decide

/-- `T_3` scales the winding element by `a_3 = -1 = c11 3` in the
quotient. -/
theorem tp3_windElem :
    lamW2 (tp3 windElem) = -1 ∧ lamW1 (tp3 windElem) = 0 ∧
      lamCusp (tp3 windElem) = 0 := by
  decide

/-- `T_3` scales the cusp element by `p + 1 = 4` in the quotient. -/
theorem tp3_cuspElem :
    lamW2 (tp3 cuspElem) = 2 ∧ lamW1 (tp3 cuspElem) = 0 ∧
      lamCusp (tp3 cuspElem) = 8 := by
  decide

/-- `T_5` scales the winding element by `a_5 = 1 = c11 5` in the
quotient. -/
theorem tp5_windElem :
    lamW2 (tp5 windElem) = 1 ∧ lamW1 (tp5 windElem) = 0 ∧
      lamCusp (tp5 windElem) = 0 := by
  decide

/-- `T_5` scales the cusp element by `p + 1 = 6` in the quotient. -/
theorem tp5_cuspElem :
    lamW2 (tp5 cuspElem) = 2 ∧ lamW1 (tp5 cuspElem) = 0 ∧
      lamCusp (tp5 cuspElem) = 12 := by
  decide

/-- `T_7` scales the winding element by `a_7 = -2 = c11 7` in the
quotient. -/
theorem tp7_windElem :
    lamW2 (tp7 windElem) = -2 ∧ lamW1 (tp7 windElem) = 0 ∧
      lamCusp (tp7 windElem) = 0 := by
  decide

/-- `T_7` scales the cusp element by `p + 1 = 8` in the quotient. -/
theorem tp7_cuspElem :
    lamW2 (tp7 cuspElem) = 4 ∧ lamW1 (tp7 cuspElem) = 0 ∧
      lamCusp (tp7 cuspElem) = 16 := by
  decide

/-! ## Quotient matrix in the dual basis -/
/-- The matrix of `T_2` on the quotient, in the dual basis
`(db0, db1, db2)`: the winding block is `a_p` times the identity and the
cusp direction carries `p + 1`. -/
theorem tp2_quot :
    lamW2 (tp2 db0) = -2 ∧ lamW1 (tp2 db0) = 0 ∧ lamCusp (tp2 db0) = 0 ∧
    lamW2 (tp2 db1) = 0 ∧ lamW1 (tp2 db1) = -2 ∧ lamCusp (tp2 db1) = 0 ∧
    lamW2 (tp2 db2) = 1 ∧ lamW1 (tp2 db2) = 0 ∧ lamCusp (tp2 db2) = 3 := by
  decide

/-- The matrix of `T_3` on the quotient, in the dual basis
`(db0, db1, db2)`: the winding block is `a_p` times the identity and the
cusp direction carries `p + 1`. -/
theorem tp3_quot :
    lamW2 (tp3 db0) = -1 ∧ lamW1 (tp3 db0) = 0 ∧ lamCusp (tp3 db0) = 0 ∧
    lamW2 (tp3 db1) = 0 ∧ lamW1 (tp3 db1) = -1 ∧ lamCusp (tp3 db1) = 0 ∧
    lamW2 (tp3 db2) = 1 ∧ lamW1 (tp3 db2) = 0 ∧ lamCusp (tp3 db2) = 4 := by
  decide

/-- The matrix of `T_5` on the quotient, in the dual basis
`(db0, db1, db2)`: the winding block is `a_p` times the identity and the
cusp direction carries `p + 1`. -/
theorem tp5_quot :
    lamW2 (tp5 db0) = 1 ∧ lamW1 (tp5 db0) = 0 ∧ lamCusp (tp5 db0) = 0 ∧
    lamW2 (tp5 db1) = 0 ∧ lamW1 (tp5 db1) = 1 ∧ lamCusp (tp5 db1) = 0 ∧
    lamW2 (tp5 db2) = 1 ∧ lamW1 (tp5 db2) = 0 ∧ lamCusp (tp5 db2) = 6 := by
  decide

/-- The matrix of `T_7` on the quotient, in the dual basis
`(db0, db1, db2)`: the winding block is `a_p` times the identity and the
cusp direction carries `p + 1`. -/
theorem tp7_quot :
    lamW2 (tp7 db0) = -2 ∧ lamW1 (tp7 db0) = 0 ∧ lamCusp (tp7 db0) = 0 ∧
    lamW2 (tp7 db1) = 0 ∧ lamW1 (tp7 db1) = -2 ∧ lamCusp (tp7 db1) = 0 ∧
    lamW2 (tp7 db2) = 2 ∧ lamW1 (tp7 db2) = 0 ∧ lamCusp (tp7 db2) = 8 := by
  decide

end Imscribing.Millennium.TrilatticeBSD
