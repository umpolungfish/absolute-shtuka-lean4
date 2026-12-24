import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace BSD_W11a1_HeckeUniform

/-! ## 1. Projective Line P¹(𝔽₁₁), Sym, and Cusp Functional `lamCusp` -/

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

inductive P11 : Type
  | aff : ZMod 11 → P11
  | inf : P11
  deriving DecidableEq

abbrev Sym := P11 → ℚ

def delta (x : P11) : Sym := fun y => if y = x then 1 else 0

def lamCusp (v : Sym) : ℚ := v P11.inf - v (P11.aff 0)

lemma lamCusp_zero : lamCusp 0 = 0 := by
  simp [lamCusp]

lemma lamCusp_add (v w : Sym) : lamCusp (v + w) = lamCusp v + lamCusp w := by
  simp [lamCusp]; ring

lemma lamCusp_neg (v : Sym) : lamCusp (-v) = -lamCusp v := by
  simp [lamCusp]; ring

lemma lamCusp_sub (v w : Sym) : lamCusp (v - w) = lamCusp v - lamCusp w := by
  simp [lamCusp]; ring

lemma lamCusp_smul (c : ℚ) (v : Sym) : lamCusp (c • v) = c * lamCusp v := by
  simp [lamCusp, Pi.smul_apply, smul_eq_mul]; ring

lemma lamCusp_delta_inf : lamCusp (delta P11.inf) = 1 := by
  simp [lamCusp, delta]

lemma lamCusp_delta_aff_zero : lamCusp (delta (P11.aff 0)) = -1 := by
  simp [lamCusp, delta]

lemma lamCusp_delta_aff_ne_zero (z : ZMod 11) (hz : z ≠ 0) :
    lamCusp (delta (P11.aff z)) = 0 := by
  have h0 : (0 : ZMod 11) ≠ z := hz.symm
  simp [lamCusp, delta, h0]

def aRow (c d : ℤ) : P11 :=
  if (c : ZMod 11) = 0 then P11.inf
  else P11.aff ((d : ZMod 11) / (c : ZMod 11))

def ind11 (x : ℤ) : ℚ :=
  if (x : ZMod 11) = 0 then 1 else 0

lemma lamCusp_delta_aRow (c d : ℤ)
    (hcop : ¬ ((c : ZMod 11) = 0 ∧ (d : ZMod 11) = 0)) :
    lamCusp (delta (aRow c d)) = ind11 c - ind11 d := by
  by_cases hc : (c : ZMod 11) = 0
  · have hd : (d : ZMod 11) ≠ 0 := fun h => hcop ⟨hc, h⟩
    simp [aRow, hc, hd, ind11, lamCusp_delta_inf]
  · by_cases hd : (d : ZMod 11) = 0
    · simp [aRow, hc, hd, ind11, lamCusp_delta_aff_zero]
    · have hdiv : (d : ZMod 11) / (c : ZMod 11) ≠ 0 := div_ne_zero hd hc
      simp [aRow, hc, hd, ind11, lamCusp_delta_aff_ne_zero _ hdiv]

/-! ## 2. Continued Fraction Digits, 2×2 Matrices, and `col1` Theorem -/

def cfDigits (x y : ℤ) : List ℤ :=
  if hy : 0 < y then
    (x / y) :: cfDigits y (x % y)
  else []
termination_by y.natAbs
decreasing_by
  have hr0 : 0 ≤ x % y := Int.emod_nonneg x (by omega)
  have hr1 : x % y < y := Int.emod_lt_of_pos x hy
  exact Int.ofNat_lt.mp (by
    rw [Int.natAbs_of_nonneg hr0, Int.natAbs_of_nonneg (le_of_lt hy)]
    exact hr1)

structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def matOne : Mat2 := ⟨1, 0, 0, 1⟩

def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def matStep (q : ℤ) : Mat2 := ⟨q, 1, 1, 0⟩

def matDet (M : Mat2) : ℤ := M.a * M.d - M.b * M.c

def matProd : List ℤ → Mat2
  | [] => matOne
  | q :: l => matMul (matStep q) (matProd l)

lemma matMul_matOne (M : Mat2) : matMul M matOne = M := by
  cases M; simp [matMul, matOne]

lemma matOne_matMul (M : Mat2) : matMul matOne M = M := by
  cases M; simp [matMul, matOne]

lemma matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma matDet_matOne : matDet matOne = 1 := by
  simp [matDet, matOne]

lemma matDet_matMul_matStep (M : Mat2) (q : ℤ) :
    matDet (matMul M (matStep q)) = -matDet M := by
  simp [matDet, matMul, matStep]; ring

private lemma gcd_emod_eq (x y : ℤ) : Int.gcd x y = Int.gcd y (x % y) := by
  apply Nat.dvd_antisymm
  · refine Int.dvd_gcd (Int.gcd_dvd_right x y) ?_
    have h1 : (Int.gcd x y : ℤ) ∣ x := Int.gcd_dvd_left x y
    have h2 : (Int.gcd x y : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hmod : x % y = x - y * (x / y) := by
      have := Int.mul_ediv_add_emod x y
      omega
    rw [hmod]
    exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
  · refine Int.dvd_gcd ?_ (Int.gcd_dvd_left y (x % y))
    have h1 : (Int.gcd y (x % y) : ℤ) ∣ y := Int.gcd_dvd_left y (x % y)
    have h2 : (Int.gcd y (x % y) : ℤ) ∣ x % y := Int.gcd_dvd_right y (x % y)
    have hx : (Int.gcd y (x % y) : ℤ) ∣ y * (x / y) + x % y :=
      Int.dvd_add (dvd_mul_of_dvd_left h1 _) h2
    rwa [Int.mul_ediv_add_emod x y] at hx

private lemma matProd_cfDigits_col1_aux (n : ℕ) :
    ∀ x y : ℤ, y.natAbs = n → 0 < y →
      (matProd (cfDigits x y)).a * (Int.gcd x y : ℤ) = x ∧
      (matProd (cfDigits x y)).c * (Int.gcd x y : ℤ) = y := by
  refine Nat.strong_induction_on n ?_
  intro n ih x y hyn hy
  rw [cfDigits, dif_pos hy]
  have hr0 : 0 ≤ x % y := Int.emod_nonneg x (by omega)
  have hr1 : x % y < y := Int.emod_lt_of_pos x hy
  by_cases hr : x % y = 0
  · have hcf0 : cfDigits y (x % y) = [] := by
      rw [cfDigits, hr, dif_neg (by omega)]
    rw [hcf0]
    simp only [matProd, matMul, matStep, matOne]
    have hdiv : x = y * (x / y) := by
      have := Int.mul_ediv_add_emod x y
      omega
    have hgcd : Int.gcd x y = y.natAbs := by
      apply Nat.dvd_antisymm
      · exact Int.ofNat_dvd_left.mp (Int.gcd_dvd_right x y)
      · refine Int.dvd_gcd ?_ (Int.ofNat_dvd_left.mpr dvd_rfl)
        rw [hdiv]
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr dvd_rfl) _
    have hyabs : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg (le_of_lt hy)
    rw [hgcd, hyabs]
    exact ⟨by linarith, by ring⟩
  · have hrpos : 0 < x % y := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hrlt : (x % y).natAbs < n := by
      rw [← hyn]
      exact Int.ofNat_lt.mp (by
        rw [Int.natAbs_of_nonneg hr0, Int.natAbs_of_nonneg (le_of_lt hy)]
        exact hr1)
    rcases ih (x % y).natAbs hrlt y (x % y) rfl hrpos with ⟨iha, ihc⟩
    rw [gcd_emod_eq x y]
    simp only [matProd, matMul, matStep]
    have hdiv : y * (x / y) + x % y = x := Int.mul_ediv_add_emod x y
    constructor
    · calc ((x / y) * (matProd (cfDigits y (x % y))).a +
              1 * (matProd (cfDigits y (x % y))).c) * (Int.gcd y (x % y) : ℤ)
          = (x / y) * ((matProd (cfDigits y (x % y))).a * (Int.gcd y (x % y) : ℤ)) +
            (matProd (cfDigits y (x % y))).c * (Int.gcd y (x % y) : ℤ) := by ring
        _ = (x / y) * y + x % y := by rw [iha, ihc]
        _ = x := by linarith
    · calc (1 * (matProd (cfDigits y (x % y))).a +
              0 * (matProd (cfDigits y (x % y))).c) * (Int.gcd y (x % y) : ℤ)
          = (matProd (cfDigits y (x % y))).a * (Int.gcd y (x % y) : ℤ) := by ring
        _ = y := iha

theorem matProd_cfDigits_col1 (x y : ℤ) (hy : 0 < y) :
    (matProd (cfDigits x y)).a * (Int.gcd x y : ℤ) = x ∧
    (matProd (cfDigits x y)).c * (Int.gcd x y : ℤ) = y :=
  matProd_cfDigits_col1_aux y.natAbs x y rfl hy

/-! ## 3. `infTo` Telescoping Theorem -/

structure InfState where
  mat : Mat2
  sym : Sym

def stepInf (st : InfState) (q : ℤ) : InfState :=
  let M' := matMul st.mat (matStep q)
  let b := st.mat.c
  let dd := M'.c
  let term : Sym :=
    if matDet M' = 1 then delta (aRow dd b)
    else -delta (aRow b dd)
  { mat := M', sym := st.sym + term }

def initInf : InfState := { mat := matOne, sym := 0 }

private lemma stepInf_inv (st : InfState) (q : ℤ)
    (hdet : matDet st.mat = 1 ∨ matDet st.mat = -1)
    (hlam : lamCusp st.sym = ind11 st.mat.c - 1) :
    (matDet (stepInf st q).mat = 1 ∨ matDet (stepInf st q).mat = -1) ∧
    lamCusp (stepInf st q).sym = ind11 (stepInf st q).mat.c - 1 := by
  dsimp [stepInf]
  set M' := matMul st.mat (matStep q)
  have hdet' : matDet M' = -matDet st.mat := matDet_matMul_matStep st.mat q
  have hdet_pm : matDet M' = 1 ∨ matDet M' = -1 := by
    rcases hdet with h | h <;> simp [hdet', h]
  refine ⟨hdet_pm, ?_⟩
  have hrel : M'.a * st.mat.c - M'.b * M'.c = matDet M' := by
    simp [M', matDet, matMul, matStep]
  have hcop : ¬ ((M'.c : ZMod 11) = 0 ∧ (st.mat.c : ZMod 11) = 0) := by
    rintro ⟨hc1, hc2⟩
    have hmod := congrArg (Int.cast : ℤ → ZMod 11) hrel
    push_cast at hmod
    rw [hc1, hc2, mul_zero, mul_zero, sub_zero] at hmod
    rcases hdet_pm with h1 | hm1
    · rw [h1] at hmod; exact absurd hmod (by decide)
    · rw [hm1] at hmod; exact absurd hmod (by decide)
  have hcop' : ¬ ((st.mat.c : ZMod 11) = 0 ∧ (M'.c : ZMod 11) = 0) :=
    fun ⟨h1, h2⟩ => hcop ⟨h2, h1⟩
  rw [lamCusp_add, hlam]
  by_cases h1 : matDet M' = 1
  · simp only [h1, ite_true]
    rw [lamCusp_delta_aRow M'.c st.mat.c hcop]
    ring
  · simp only [h1, ite_false]
    rw [lamCusp_neg, lamCusp_delta_aRow st.mat.c M'.c hcop']
    ring

private lemma foldl_stepInf_inv (l : List ℤ) :
    ∀ st : InfState,
      (matDet st.mat = 1 ∨ matDet st.mat = -1) →
      lamCusp st.sym = ind11 st.mat.c - 1 →
      (l.foldl stepInf st).mat = matMul st.mat (matProd l) ∧
      lamCusp (l.foldl stepInf st).sym = ind11 (l.foldl stepInf st).mat.c - 1 := by
  induction l with
  | nil =>
    intro st _ hlam
    simp [matProd, matMul_matOne, hlam]
  | cons q l ih =>
    intro st hdet hlam
    have hnext := stepInf_inv st q hdet hlam
    have hrec := ih (stepInf st q) hnext.1 hnext.2
    refine ⟨?_, hrec.2⟩
    change (l.foldl stepInf (stepInf st q)).mat = matMul st.mat (matMul (matStep q) (matProd l))
    rw [hrec.1]
    exact matMul_assoc st.mat (matStep q) (matProd l)

def infToRat (w : ℚ) : Sym :=
  ((cfDigits w.num w.den).foldl stepInf initInf).sym

def pathVecRat (u v : ℚ) : Sym := infToRat v - infToRat u

def phiCRat (w : ℚ) : ℚ :=
  if 11 ∣ w.den then 1 else 0

theorem lamCusp_infToRat (w : ℚ) :
    lamCusp (infToRat w) = phiCRat w - 1 := by
  have hfold := foldl_stepInf_inv (cfDigits w.num w.den) initInf
    (Or.inl matDet_matOne)
    (by simp [initInf, lamCusp, ind11, matOne])
  have hmat : ((cfDigits w.num w.den).foldl stepInf initInf).mat =
      matProd (cfDigits w.num w.den) := by
    have h1 : matMul initInf.mat (matProd (cfDigits w.num w.den))
        = matProd (cfDigits w.num w.den) := by
      simp [initInf, matOne_matMul]
    rw [hfold.1, h1]
  have hcol := matProd_cfDigits_col1 w.num (w.den : ℤ) (by exact_mod_cast w.pos)
  have hgcd : Int.gcd w.num (w.den : ℤ) = 1 := by
    simpa [Int.gcd, Int.natAbs_natCast] using w.reduced
  have hc : (matProd (cfDigits w.num w.den)).c = (w.den : ℤ) := by
    have h2 := hcol.2
    rw [hgcd, Int.ofNat_one, mul_one] at h2
    exact h2
  have hiff : (((w.den : ℤ) : ZMod 11) = 0) ↔ 11 ∣ w.den := by
    rw [Int.cast_natCast]
    exact CharP.cast_eq_zero_iff (ZMod 11) 11 w.den
  calc lamCusp (infToRat w)
      = ind11 ((cfDigits w.num w.den).foldl stepInf initInf).mat.c - 1 := hfold.2
    _ = ind11 (w.den : ℤ) - 1 := by rw [hmat, hc]
    _ = phiCRat w - 1 := by simp only [phiCRat, ind11, hiff]

theorem lamCusp_pathVecRat (u v : ℚ) :
    lamCusp (pathVecRat u v) = phiCRat v - phiCRat u := by
  rw [pathVecRat, lamCusp_sub, lamCusp_infToRat, lamCusp_infToRat]
  ring

/-! ## 4. Extension to `ℚ ∪ {∞}` (`QInf := Option ℚ`) -/

abbrev QInf := Option ℚ

def phiCExt : QInf → ℚ
  | none => 1
  | some w => phiCRat w

def infToExt : QInf → Sym
  | none => 0
  | some w => infToRat w

def pathVecExt (u v : QInf) : Sym := infToExt v - infToExt u

theorem lamCusp_infToExt (x : QInf) :
    lamCusp (infToExt x) = phiCExt x - 1 := by
  cases x with
  | none => simp [infToExt, phiCExt, lamCusp_zero]
  | some w => simp [infToExt, phiCExt, lamCusp_infToRat]

theorem lamCusp_pathVecExt (u v : QInf) :
    lamCusp (pathVecExt u v) = phiCExt v - phiCExt u := by
  rw [pathVecExt, lamCusp_sub, lamCusp_infToExt, lamCusp_infToExt]
  ring

/-! ## 5. Hecke Invariance of `φC` for `11 ∤ p` -/

private lemma rat_mul_den (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) = (q.num : ℚ) := div_mul_cancel₀ _ hd
  rw [Rat.num_div_den q] at h1
  exact h1

private lemma rat_num_den_not_both_dvd11 (w : ℚ) :
    ¬ ((w.num : ZMod 11) = 0 ∧ (w.den : ZMod 11) = 0) := by
  rintro ⟨hn, hd⟩
  have hn11 : 11 ∣ w.num.natAbs :=
    Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd w.num 11).mp hn)
  have hd11 : 11 ∣ w.den :=
    (CharP.cast_eq_zero_iff (ZMod 11) 11 w.den).mp hd
  have hcop : Nat.gcd w.num.natAbs w.den = 1 := w.reduced
  have hg : 11 ∣ Nat.gcd w.num.natAbs w.den := Nat.dvd_gcd hn11 hd11
  rw [hcop] at hg
  exact absurd hg (by decide)

lemma den_dvd11_mul_iff (w : ℚ) (p : ℕ) (hp : ¬ 11 ∣ p) :
    11 ∣ ((p : ℚ) * w).den ↔ 11 ∣ w.den := by
  set q : ℚ := (p : ℚ) * w
  have hp0 : (p : ZMod 11) ≠ 0 := fun h =>
    hp ((CharP.cast_eq_zero_iff (ZMod 11) 11 p).mp h)
  have hq_rat : (q.num : ℚ) * (w.den : ℚ) = (p : ℚ) * (w.num : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) * (w.den : ℚ)
        = (q * (q.den : ℚ)) * (w.den : ℚ) := by rw [rat_mul_den]
      _ = ((p : ℚ) * (w * (w.den : ℚ))) * (q.den : ℚ) := by dsimp [q]; ring
      _ = (p : ℚ) * (w.num : ℚ) * (q.den : ℚ) := by rw [rat_mul_den]
  have hq_int : q.num * (w.den : ℤ) = (p : ℤ) * w.num * (q.den : ℤ) := by
    exact_mod_cast hq_rat
  have hq_mod : (q.num : ZMod 11) * (w.den : ZMod 11) =
      (p : ZMod 11) * (w.num : ZMod 11) * (q.den : ZMod 11) := by
    have h := congrArg (Int.cast : ℤ → ZMod 11) hq_int
    push_cast at h
    exact h
  rw [← CharP.cast_eq_zero_iff (ZMod 11) 11 q.den,
      ← CharP.cast_eq_zero_iff (ZMod 11) 11 w.den]
  constructor
  · intro hqd
    rw [hqd, mul_zero] at hq_mod
    rcases mul_eq_zero.mp hq_mod with hqn | hwd
    · exact False.elim (rat_num_den_not_both_dvd11 q ⟨hqn, hqd⟩)
    · exact hwd
  · intro hwd
    rw [hwd, mul_zero] at hq_mod
    rcases mul_eq_zero.mp hq_mod.symm with hpw | hqd
    · rcases mul_eq_zero.mp hpw with hpz | hwn
      · exact False.elim (hp0 hpz)
      · exact False.elim (rat_num_den_not_both_dvd11 w ⟨hwn, hwd⟩)
    · exact hqd

lemma den_dvd11_add_div_iff (w : ℚ) (p j : ℕ) (hp : ¬ 11 ∣ p) :
    11 ∣ ((w + (j : ℚ)) / (p : ℚ)).den ↔ 11 ∣ w.den := by
  have hp_nat : p ≠ 0 := by
    intro h0; subst h0; exact hp (by decide)
  have hp_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_nat
  have hp_mod : (p : ZMod 11) ≠ 0 := fun h =>
    hp ((CharP.cast_eq_zero_iff (ZMod 11) 11 p).mp h)
  set q : ℚ := (w + (j : ℚ)) / (p : ℚ)
  have hq_mul : q * (p : ℚ) = w + (j : ℚ) := div_mul_cancel₀ _ hp_rat
  have hq_rat : (q.num : ℚ) * (p : ℚ) * (w.den : ℚ) =
      ((w.num : ℚ) + (j : ℚ) * (w.den : ℚ)) * (q.den : ℚ) := by
    calc (q.num : ℚ) * (p : ℚ) * (w.den : ℚ)
        = (q * (q.den : ℚ)) * (p : ℚ) * (w.den : ℚ) := by rw [rat_mul_den]
      _ = (q * (p : ℚ)) * (w.den : ℚ) * (q.den : ℚ) := by ring
      _ = (w * (w.den : ℚ) + (j : ℚ) * (w.den : ℚ)) * (q.den : ℚ) := by
          rw [hq_mul]; ring
      _ = ((w.num : ℚ) + (j : ℚ) * (w.den : ℚ)) * (q.den : ℚ) := by rw [rat_mul_den]
  have hq_int : q.num * (p : ℤ) * (w.den : ℤ) =
      (w.num + (j : ℤ) * (w.den : ℤ)) * (q.den : ℤ) := by
    exact_mod_cast hq_rat
  have hq_mod : (q.num : ZMod 11) * (p : ZMod 11) * (w.den : ZMod 11) =
      ((w.num : ZMod 11) + (j : ZMod 11) * (w.den : ZMod 11)) * (q.den : ZMod 11) := by
    have h := congrArg (Int.cast : ℤ → ZMod 11) hq_int
    push_cast at h
    exact h
  rw [← CharP.cast_eq_zero_iff (ZMod 11) 11 q.den,
      ← CharP.cast_eq_zero_iff (ZMod 11) 11 w.den]
  constructor
  · intro hqd
    rw [hqd, mul_zero] at hq_mod
    rcases mul_eq_zero.mp hq_mod with hqp | hwd
    · rcases mul_eq_zero.mp hqp with hqn | hpz
      · exact False.elim (rat_num_den_not_both_dvd11 q ⟨hqn, hqd⟩)
      · exact False.elim (hp_mod hpz)
    · exact hwd
  · intro hwd
    rw [hwd, mul_zero, mul_zero, add_zero] at hq_mod
    rcases mul_eq_zero.mp hq_mod.symm with hwn | hqd
    · exact False.elim (rat_num_den_not_both_dvd11 w ⟨hwn, hwd⟩)
    · exact hqd

theorem phiCRat_mul (p : ℕ) (hp : ¬ 11 ∣ p) (w : ℚ) :
    phiCRat ((p : ℚ) * w) = phiCRat w := by
  simp [phiCRat, den_dvd11_mul_iff w p hp]

theorem phiCRat_shiftDiv (p j : ℕ) (hp : ¬ 11 ∣ p) (w : ℚ) :
    phiCRat ((w + (j : ℚ)) / (p : ℚ)) = phiCRat w := by
  simp [phiCRat, den_dvd11_add_div_iff w p j hp]

def mulExt (p : ℕ) : QInf → QInf
  | none => none
  | some w => some ((p : ℚ) * w)

def shiftDivExt (p j : ℕ) : QInf → QInf
  | none => none
  | some w => some ((w + (j : ℚ)) / (p : ℚ))

theorem phiCExt_mul (p : ℕ) (hp : ¬ 11 ∣ p) (x : QInf) :
    phiCExt (mulExt p x) = phiCExt x := by
  cases x with
  | none => rfl
  | some w => exact phiCRat_mul p hp w

theorem phiCExt_shiftDiv (p j : ℕ) (hp : ¬ 11 ∣ p) (x : QInf) :
    phiCExt (shiftDivExt p j x) = phiCExt x := by
  cases x with
  | none => rfl
  | some w => exact phiCRat_shiftDiv p j hp w

/-! ## 6. `PForm`, Hecke Action `T_p`, `ev`, `liftSym`, and Relation Descent -/

abbrev PForm (α : Type) := List ((α × α) × ℚ)

def evalPForm {α : Type} (path : α → α → Sym) : PForm α → Sym
  | [] => 0
  | ((u, v), c) :: rest => c • path u v + evalPForm path rest

def evalScalar {α : Type} (phi : α → ℚ) : PForm α → ℚ
  | [] => 0
  | ((u, v), c) :: rest => c * (phi v - phi u) + evalScalar phi rest

def heckePForm {α : Type} (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α)
    (p : ℕ) : PForm α → PForm α
  | [] => []
  | ((u, v), c) :: rest =>
    ((List.range p).map (fun j => ((shiftDivP p j u, shiftDivP p j v), c)) ++
      [((mulP p u, mulP p v), c)]) ++ heckePForm mulP shiftDivP p rest

lemma evalPForm_append {α : Type} (path : α → α → Sym) (l₁ l₂ : PForm α) :
    evalPForm path (l₁ ++ l₂) = evalPForm path l₁ + evalPForm path l₂ := by
  induction l₁ with
  | nil => simp [evalPForm]
  | cons hd tl ih =>
    rcases hd with ⟨⟨u, v⟩, c⟩
    simp [evalPForm, ih, add_assoc]

lemma evalPForm_smul {α : Type} (path : α → α → Sym) (a : ℚ) (l : PForm α) :
    evalPForm path (l.map (fun (pr, c) => (pr, a * c))) = a • evalPForm path l := by
  induction l with
  | nil => simp [evalPForm]
  | cons hd tl ih =>
    rcases hd with ⟨⟨u, v⟩, c⟩
    simp [evalPForm, ih, smul_add, mul_smul]

lemma lamCusp_evalPForm {α : Type} (path : α → α → Sym) (phi : α → ℚ)
    (hpath : ∀ u v, lamCusp (path u v) = phi v - phi u) (l : PForm α) :
    lamCusp (evalPForm path l) = evalScalar phi l := by
  induction l with
  | nil => simp [evalPForm, evalScalar, lamCusp_zero]
  | cons hd tl ih =>
    rcases hd with ⟨⟨u, v⟩, c⟩
    simp only [evalPForm, evalScalar]
    rw [lamCusp_add, lamCusp_smul, hpath u v, ih]

private lemma evalScalar_append {α : Type} (phi : α → ℚ) (l₁ l₂ : PForm α) :
    evalScalar phi (l₁ ++ l₂) = evalScalar phi l₁ + evalScalar phi l₂ := by
  induction l₁ with
  | nil => simp [evalScalar]
  | cons hd tl ih =>
    rcases hd with ⟨⟨u, v⟩, c⟩
    simp [evalScalar, ih, add_assoc]

private lemma evalScalar_map_range {α : Type} (phi : α → ℚ)
    (shiftDivP : ℕ → ℕ → α → α) (p : ℕ)
    (hshift : ∀ j x, phi (shiftDivP p j x) = phi x)
    (u v : α) (c : ℚ) (n : ℕ) :
    evalScalar phi ((List.range n).map (fun j => ((shiftDivP p j u, shiftDivP p j v), c))) =
      (n : ℚ) * (c * (phi v - phi u)) := by
  induction n with
  | zero => simp [evalScalar]
  | succ n ih =>
    rw [List.range_succ, List.map_append, evalScalar_append, ih]
    simp [evalScalar, hshift]
    push_cast
    ring

theorem evalScalar_heckePForm {α : Type} (phi : α → ℚ) (mulP : ℕ → α → α)
    (shiftDivP : ℕ → ℕ → α → α) (p : ℕ)
    (hmul : ∀ x, phi (mulP p x) = phi x)
    (hshift : ∀ j x, phi (shiftDivP p j x) = phi x)
    (l : PForm α) :
    evalScalar phi (heckePForm mulP shiftDivP p l) = ((p : ℚ) + 1) * evalScalar phi l := by
  induction l with
  | nil => simp [heckePForm, evalScalar]
  | cons hd tl ih =>
    rcases hd with ⟨⟨u, v⟩, c⟩
    simp only [heckePForm]
    rw [evalScalar_append, evalScalar_append,
        evalScalar_map_range phi shiftDivP p hshift u v c p, ih]
    simp only [evalScalar, hmul]
    ring

theorem lamCusp_heckePForm {α : Type} (path : α → α → Sym) (phi : α → ℚ)
    (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α) (p : ℕ)
    (hpath : ∀ u v, lamCusp (path u v) = phi v - phi u)
    (hmul : ∀ x, phi (mulP p x) = phi x)
    (hshift : ∀ j x, phi (shiftDivP p j x) = phi x)
    (l : PForm α) :
    lamCusp (evalPForm path (heckePForm mulP shiftDivP p l)) =
      ((p : ℚ) + 1) * lamCusp (evalPForm path l) := by
  rw [lamCusp_evalPForm path phi hpath,
      evalScalar_heckePForm phi mulP shiftDivP p hmul hshift,
      lamCusp_evalPForm path phi hpath]

theorem lamCusp_heckePFormRat (p : ℕ) (hp : ¬ 11 ∣ p) (l : PForm ℚ) :
    lamCusp (evalPForm pathVecRat
      (heckePForm (fun m w => (m : ℚ) * w) (fun m j w => (w + (j : ℚ)) / (m : ℚ)) p l)) =
      ((p : ℚ) + 1) * lamCusp (evalPForm pathVecRat l) :=
  lamCusp_heckePForm pathVecRat phiCRat
    (fun m w => (m : ℚ) * w) (fun m j w => (w + (j : ℚ)) / (m : ℚ)) p
    lamCusp_pathVecRat (phiCRat_mul p hp) (fun j => phiCRat_shiftDiv p j hp) l

theorem lamCusp_heckePFormExt (p : ℕ) (hp : ¬ 11 ∣ p) (l : PForm QInf) :
    lamCusp (evalPForm pathVecExt (heckePForm mulExt shiftDivExt p l)) =
      ((p : ℚ) + 1) * lamCusp (evalPForm pathVecExt l) :=
  lamCusp_heckePForm pathVecExt phiCExt mulExt shiftDivExt p
    lamCusp_pathVecExt (phiCExt_mul p hp) (fun j => phiCExt_shiftDiv p j hp) l

/-! ## 7. Basis Representatives, `liftSym`, `heckeSym`, and S/I Relation Descent -/

def allAff11 : List (ZMod 11) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def allP11 : List P11 := P11.inf :: allAff11.map P11.aff

def pairOfRat : P11 → ℚ × ℚ
  | P11.inf => (0, 1 / 11)
  | P11.aff z =>
    if z = 0 then (1 / 11, 0)
    else (-1 / (z.val : ℚ), 0)

def pairOfExt : P11 → QInf × QInf
  | P11.inf => (some 0, none)
  | P11.aff z =>
    if z = 0 then (none, some 0)
    else (some (-1 / (z.val : ℚ)), some 0)

private lemma den_one_div_eleven : 11 ∣ ((1 : ℚ) / 11).den := by
  set q : ℚ := (1 : ℚ) / 11
  have h1 : q * (11 : ℚ) = 1 := by dsimp [q]; norm_num
  have h2 : (q.num : ℚ) * 11 = (q.den : ℚ) := by
    calc (q.num : ℚ) * 11
        = (q * (q.den : ℚ)) * 11 := by rw [rat_mul_den]
      _ = (q * 11) * (q.den : ℚ) := by ring
      _ = (q.den : ℚ) := by rw [h1, one_mul]
  have h3 : q.num * 11 = (q.den : ℤ) := by exact_mod_cast h2
  have h4 : ((11 : ℤ)) ∣ ((q.den : ℤ)) := ⟨q.num, by rw [← h3]; ring⟩
  exact Int.ofNat_dvd_left.mp h4

private lemma not_dvd11_neg_one_div_zval (z : ZMod 11) (hz : z ≠ 0) :
    ¬ 11 ∣ ((-1 : ℚ) / (z.val : ℚ)).den := by
  have hzval_ne : z.val ≠ 0 := by
    intro h0
    apply hz
    rw [← ZMod.natCast_zmod_val z, h0]
    rfl
  have hz_rat : ((z.val : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hzval_ne
  set q : ℚ := (-1 : ℚ) / (z.val : ℚ)
  have h1 : q * (z.val : ℚ) = -1 := by
    dsimp [q]; exact div_mul_cancel₀ _ hz_rat
  have h2 : (q.num : ℚ) * (z.val : ℚ) = -(q.den : ℚ) := by
    calc (q.num : ℚ) * (z.val : ℚ)
        = (q * (q.den : ℚ)) * (z.val : ℚ) := by rw [rat_mul_den]
      _ = (q * (z.val : ℚ)) * (q.den : ℚ) := by ring
      _ = -(q.den : ℚ) := by rw [h1]; ring
  have h3 : q.num * (z.val : ℤ) = -(q.den : ℤ) := by exact_mod_cast h2
  intro hdvd
  have hqd : (q.den : ZMod 11) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 11) 11 q.den).mpr hdvd
  have hmod := congrArg (Int.cast : ℤ → ZMod 11) h3
  push_cast at hmod
  rw [ZMod.natCast_zmod_val, hqd, neg_zero] at hmod
  rcases mul_eq_zero.mp hmod with hqn | hz0
  · exact rat_num_den_not_both_dvd11 q ⟨hqn, hqd⟩
  · exact hz hz0

lemma phiCRat_pairOfRat (x : P11) :
    phiCRat (pairOfRat x).2 - phiCRat (pairOfRat x).1 = lamCusp (delta x) := by
  cases x with
  | inf =>
    have h0 : ¬ 11 ∣ (0 : ℚ).den := by norm_num
    simp [pairOfRat, phiCRat, h0, den_one_div_eleven, lamCusp_delta_inf]
  | aff z =>
    by_cases hz : z = 0
    · subst hz
      have h0 : ¬ 11 ∣ (0 : ℚ).den := by norm_num
      simp [pairOfRat, phiCRat, h0, den_one_div_eleven, lamCusp_delta_aff_zero]
    · have h0 : ¬ 11 ∣ (0 : ℚ).den := by norm_num
      have hnz := not_dvd11_neg_one_div_zval z hz
      simp only [pairOfRat, if_neg hz, phiCRat, if_neg hnz, if_neg h0,
        lamCusp_delta_aff_ne_zero z hz]
      norm_num

lemma phiCExt_pairOfExt (x : P11) :
    phiCExt (pairOfExt x).2 - phiCExt (pairOfExt x).1 = lamCusp (delta x) := by
  cases x with
  | inf =>
    have h0 : ¬ 11 ∣ (0 : ℚ).den := by norm_num
    simp [pairOfExt, phiCExt, phiCRat, h0, lamCusp_delta_inf]
  | aff z =>
    by_cases hz : z = 0
    · subst hz
      have h0 : ¬ 11 ∣ (0 : ℚ).den := by norm_num
      simp [pairOfExt, phiCExt, phiCRat, h0, lamCusp_delta_aff_zero]
    · have h0 : ¬ 11 ∣ (0 : ℚ).den := by norm_num
      have hnz := not_dvd11_neg_one_div_zval z hz
      simp only [pairOfExt, if_neg hz, phiCExt, phiCRat, if_neg hnz, if_neg h0,
        lamCusp_delta_aff_ne_zero z hz]
      norm_num

def liftSym {α : Type} (pairOf : P11 → α × α) (v : Sym) : PForm α :=
  allP11.map (fun x => (pairOf x, v x))

def heckeSym {α : Type} (path : α → α → Sym) (pairOf : P11 → α × α)
    (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α) (p : ℕ) (v : Sym) : Sym :=
  evalPForm path (heckePForm mulP shiftDivP p (liftSym pairOf v))

def heckeSymRat (p : ℕ) (v : Sym) : Sym :=
  heckeSym pathVecRat pairOfRat
    (fun m w => (m : ℚ) * w) (fun m j w => (w + (j : ℚ)) / (m : ℚ)) p v

def heckeSymExt (p : ℕ) (v : Sym) : Sym :=
  heckeSym pathVecExt pairOfExt mulExt shiftDivExt p v

lemma evalScalar_liftSym {α : Type} (phi : α → ℚ) (pairOf : P11 → α × α)
    (hpair : ∀ x, phi (pairOf x).2 - phi (pairOf x).1 = lamCusp (delta x))
    (v : Sym) :
    evalScalar phi (liftSym pairOf v) = lamCusp v := by
  simp only [liftSym, allP11, allAff11, List.map_cons, List.map_nil, evalScalar]
  rw [hpair P11.inf, hpair (P11.aff 0),
      hpair (P11.aff 1), hpair (P11.aff 2), hpair (P11.aff 3), hpair (P11.aff 4),
      hpair (P11.aff 5), hpair (P11.aff 6), hpair (P11.aff 7), hpair (P11.aff 8),
      hpair (P11.aff 9), hpair (P11.aff 10)]
  rw [lamCusp_delta_inf, lamCusp_delta_aff_zero,
      lamCusp_delta_aff_ne_zero 1 (by decide),
      lamCusp_delta_aff_ne_zero 2 (by decide),
      lamCusp_delta_aff_ne_zero 3 (by decide),
      lamCusp_delta_aff_ne_zero 4 (by decide),
      lamCusp_delta_aff_ne_zero 5 (by decide),
      lamCusp_delta_aff_ne_zero 6 (by decide),
      lamCusp_delta_aff_ne_zero 7 (by decide),
      lamCusp_delta_aff_ne_zero 8 (by decide),
      lamCusp_delta_aff_ne_zero 9 (by decide),
      lamCusp_delta_aff_ne_zero 10 (by decide)]
  simp only [lamCusp]
  ring

theorem lamCusp_heckeSym {α : Type} (path : α → α → Sym) (phi : α → ℚ)
    (pairOf : P11 → α × α) (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α) (p : ℕ)
    (hpath : ∀ u v, lamCusp (path u v) = phi v - phi u)
    (hmul : ∀ x, phi (mulP p x) = phi x)
    (hshift : ∀ j x, phi (shiftDivP p j x) = phi x)
    (hpair : ∀ x, phi (pairOf x).2 - phi (pairOf x).1 = lamCusp (delta x))
    (v : Sym) :
    lamCusp (heckeSym path pairOf mulP shiftDivP p v) = ((p : ℚ) + 1) * lamCusp v := by
  rw [heckeSym, lamCusp_evalPForm path phi hpath,
      evalScalar_heckePForm phi mulP shiftDivP p hmul hshift,
      evalScalar_liftSym phi pairOf hpair v]

theorem lamCusp_heckeSymRat (p : ℕ) (hp : ¬ 11 ∣ p) (v : Sym) :
    lamCusp (heckeSymRat p v) = ((p : ℚ) + 1) * lamCusp v :=
  lamCusp_heckeSym pathVecRat phiCRat pairOfRat
    (fun m w => (m : ℚ) * w) (fun m j w => (w + (j : ℚ)) / (m : ℚ)) p
    lamCusp_pathVecRat (phiCRat_mul p hp) (fun j => phiCRat_shiftDiv p j hp) phiCRat_pairOfRat v

theorem lamCusp_heckeSymExt (p : ℕ) (hp : ¬ 11 ∣ p) (v : Sym) :
    lamCusp (heckeSymExt p v) = ((p : ℚ) + 1) * lamCusp v :=
  lamCusp_heckeSym pathVecExt phiCExt pairOfExt mulExt shiftDivExt p
    lamCusp_pathVecExt (phiCExt_mul p hp) (fun j => phiCExt_shiftDiv p j hp) phiCExt_pairOfExt v

/-! ### S and I Manin Relations and Descent -/

def sAct : P11 → P11
  | P11.inf => P11.aff 0
  | P11.aff z => if z = 0 then P11.inf else P11.aff (-z⁻¹)

def uAct : P11 → P11
  | P11.inf => P11.aff (-1)
  | P11.aff z =>
    if z = 0 then P11.inf
    else if z = -1 then P11.aff 0
    else P11.aff ((-1 - z) / z)

def sRel (x : P11) : Sym := delta x + delta (sAct x)
def iRel (x : P11) : Sym := delta x + delta (uAct x) + delta (uAct (uAct x))

lemma lamCusp_sRel (x : P11) : lamCusp (sRel x) = 0 := by
  cases x with
  | inf => simp [sRel, sAct, lamCusp_add, lamCusp_delta_inf, lamCusp_delta_aff_zero]
  | aff z =>
    by_cases hz : z = 0
    · subst hz; simp [sRel, sAct, lamCusp_add, lamCusp_delta_inf, lamCusp_delta_aff_zero]
    · have hz' : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
      simp [sRel, sAct, hz, lamCusp_add, lamCusp_delta_aff_ne_zero _ hz,
        lamCusp_delta_aff_ne_zero _ hz']

lemma lamCusp_iRel (x : P11) : lamCusp (iRel x) = 0 := by
  cases x with
  | inf =>
    have hm1 : (-1 : ZMod 11) ≠ 0 := by decide
    simp [iRel, uAct, hm1, lamCusp_add, lamCusp_delta_inf, lamCusp_delta_aff_zero,
      lamCusp_delta_aff_ne_zero _ hm1]
  | aff z =>
    by_cases hz : z = 0
    · subst hz
      have hm1 : (-1 : ZMod 11) ≠ 0 := by decide
      simp [iRel, uAct, lamCusp_add, lamCusp_delta_inf, lamCusp_delta_aff_zero,
        lamCusp_delta_aff_ne_zero _ hm1]
    · by_cases hzm1 : z = -1
      · subst hzm1
        simp [iRel, uAct, hz, lamCusp_add, lamCusp_delta_inf, lamCusp_delta_aff_zero,
          lamCusp_delta_aff_ne_zero _ hz]
      · have hw0 : (-1 - z) / z ≠ 0 := by
          intro hw
          have hnum : -1 - z = 0 := (div_eq_zero_iff.mp hw).resolve_right hz
          rw [sub_eq_zero] at hnum
          exact hzm1 hnum.symm
        have hwm1 : (-1 - z) / z ≠ -1 := by
          intro hw
          have hnum : -1 - z = -1 * z := (div_eq_iff hz).mp hw
          have h1 : (-1 : ZMod 11) = 0 := by
            calc (-1 : ZMod 11) = (-1 - z) + z := by ring
              _ = (-1 * z) + z := by rw [hnum]
              _ = 0 := by ring
          exact absurd h1 (by decide)
        have hw2 : (-1 - (-1 - z) / z) / ((-1 - z) / z) ≠ 0 := by
          intro h0
          rw [div_eq_zero_iff] at h0
          rcases h0 with h0 | h0
          · rw [sub_eq_zero] at h0
            exact hwm1 h0.symm
          · exact hw0 h0
        have hu1 : uAct (P11.aff z) = P11.aff ((-1 - z) / z) := by
          simp [uAct, hz, hzm1]
        have hu2 : uAct (P11.aff ((-1 - z) / z))
            = P11.aff ((-1 - (-1 - z) / z) / ((-1 - z) / z)) := by
          simp [uAct, hw0, hwm1]
        simp only [iRel, hu1, hu2, lamCusp_add,
          lamCusp_delta_aff_ne_zero z hz,
          lamCusp_delta_aff_ne_zero _ hw0,
          lamCusp_delta_aff_ne_zero _ hw2]
        norm_num

theorem lamCusp_heckeSymRat_sRel (p : ℕ) (hp : ¬ 11 ∣ p) (x : P11) :
    lamCusp (heckeSymRat p (sRel x)) = 0 := by
  rw [lamCusp_heckeSymRat p hp, lamCusp_sRel, mul_zero]

theorem lamCusp_heckeSymRat_iRel (p : ℕ) (hp : ¬ 11 ∣ p) (x : P11) :
    lamCusp (heckeSymRat p (iRel x)) = 0 := by
  rw [lamCusp_heckeSymRat p hp, lamCusp_iRel, mul_zero]

theorem lamCusp_heckeSymExt_sRel (p : ℕ) (hp : ¬ 11 ∣ p) (x : P11) :
    lamCusp (heckeSymExt p (sRel x)) = 0 := by
  rw [lamCusp_heckeSymExt p hp, lamCusp_sRel, mul_zero]

theorem lamCusp_heckeSymExt_iRel (p : ℕ) (hp : ¬ 11 ∣ p) (x : P11) :
    lamCusp (heckeSymExt p (iRel x)) = 0 := by
  rw [lamCusp_heckeSymExt p hp, lamCusp_iRel, mul_zero]

/-! ## 8. Finite 12-Column Identification Bridge for Baked Operators -/

private lemma list_sum_ite_eq {β : Type} [DecidableEq β]
    (l : List β) (hnodup : l.Nodup) (f : β → ℚ) (x : β) (hx : x ∈ l) :
    (l.map (fun k => if x = k then f k else 0)).sum = f x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | hxt
    · simp only [ite_true]
      have hzero : (t.map (fun k => if x = k then f k else 0)).sum = 0 := by
        clear ih
        induction t with
        | nil => simp
        | cons b s ihs =>
          rw [List.nodup_cons] at hnodup
          simp only [List.mem_cons, not_or] at hnodup
          simp only [List.map_cons, List.sum_cons, if_neg hnodup.1.1, zero_add]
          exact ihs ⟨hnodup.1.2, hnodup.2.2⟩
      rw [hzero, add_zero]
    · have hne : x ≠ a := fun h => hnodup.1 (h ▸ hxt)
      simp only [if_neg hne, zero_add]
      exact ih hnodup.2 hxt

private lemma allP11_nodup : allP11.Nodup := by
  decide

private lemma mem_allP11 (x : P11) : x ∈ allP11 := by
  cases x with
  | inf => simp [allP11]
  | aff z =>
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨z, ?_, rfl⟩
    have hlt : z.val < 11 := ZMod.val_lt z
    rw [← ZMod.natCast_zmod_val z]
    have hv : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 ∨
              z.val = 6 ∨ z.val = 7 ∨ z.val = 8 ∨ z.val = 9 ∨ z.val = 10 := by omega
    rcases hv with h | h | h | h | h | h | h | h | h | h | h <;> simp [allAff11, h]

private lemma list_sum_sym_apply (l : List P11) (g : P11 → Sym) (y : P11) :
    (l.map g).sum y = (l.map (fun x => g x y)).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih]

lemma sym_eq_sum_allP11 (v : Sym) :
    v = (allP11.map (fun x => v x • delta x)).sum := by
  funext y
  rw [list_sum_sym_apply]
  have heq : allP11.map (fun x => (v x • delta x) y) =
      allP11.map (fun x => if y = x then v x else 0) := by
    refine List.map_congr_left ?_
    intro x _
    by_cases h : y = x
    · simp [delta, h]
    · simp [delta, h]
  rw [heq]
  exact (list_sum_ite_eq allP11 allP11_nodup v y (mem_allP11 y)).symm

private lemma map_sum_linear (T : Sym → Sym)
    (hzero : T 0 = 0) (hadd : ∀ a b, T (a + b) = T a + T b)
    (l : List P11) (g : P11 → Sym) :
    T (l.map g).sum = (l.map (fun x => T (g x))).sum := by
  induction l with
  | nil => simp [hzero]
  | cons x t ih => simp [hadd, ih]

private lemma heckePForm_singleton_smul {α : Type}
    (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α) (p : ℕ)
    (pr : α × α) (c : ℚ) :
    heckePForm mulP shiftDivP p [(pr, c)] =
      (heckePForm mulP shiftDivP p [(pr, 1)]).map (fun (e, r) => (e, c * r)) := by
  rcases pr with ⟨u, v⟩
  simp [heckePForm, List.map_map, Function.comp_def]

private lemma evalPForm_heckePForm_list {α : Type} (path : α → α → Sym)
    (pairOf : P11 → α × α) (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α)
    (p : ℕ) (v : Sym) (l : List P11) :
    evalPForm path (heckePForm mulP shiftDivP p (l.map (fun x => (pairOf x, v x)))) =
      (l.map (fun x => v x • evalPForm path (heckePForm mulP shiftDivP p [(pairOf x, 1)]))).sum := by
  induction l with
  | nil => simp [heckePForm, evalPForm]
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : heckePForm mulP shiftDivP p ((pairOf x, v x) :: t.map (fun y => (pairOf y, v y))) =
        heckePForm mulP shiftDivP p [(pairOf x, v x)] ++
        heckePForm mulP shiftDivP p (t.map (fun y => (pairOf y, v y))) := by
      simp [heckePForm, List.append_nil]
    rw [hsplit, evalPForm_append, heckePForm_singleton_smul, evalPForm_smul, ih]

theorem heckeSym_eq_of_basis {α : Type} (path : α → α → Sym)
    (pairOf : P11 → α × α) (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α)
    (p : ℕ) (T_sym : Sym → Sym)
    (hzero : T_sym 0 = 0)
    (hadd : ∀ a b, T_sym (a + b) = T_sym a + T_sym b)
    (hsmul : ∀ (c : ℚ) a, T_sym (c • a) = c • T_sym a)
    (hcol : ∀ x : P11,
      T_sym (delta x) = evalPForm path (heckePForm mulP shiftDivP p [(pairOf x, 1)]))
    (v : Sym) :
    T_sym v = heckeSym path pairOf mulP shiftDivP p v := by
  conv_lhs => rw [sym_eq_sum_allP11 v]
  rw [map_sum_linear T_sym hzero hadd]
  have hmap : allP11.map (fun x => T_sym (v x • delta x)) =
      allP11.map (fun x => v x • evalPForm path (heckePForm mulP shiftDivP p [(pairOf x, 1)])) := by
    refine List.map_congr_left ?_
    intro x _
    rw [hsmul, hcol x]
  rw [hmap]
  exact (evalPForm_heckePForm_list path pairOf mulP shiftDivP p v allP11).symm

theorem lamCusp_of_hecke_eq {α : Type} (path : α → α → Sym) (phi : α → ℚ)
    (pairOf : P11 → α × α) (mulP : ℕ → α → α) (shiftDivP : ℕ → ℕ → α → α)
    (p : ℕ) (T_sym : Sym → Sym)
    (hpath : ∀ u v, lamCusp (path u v) = phi v - phi u)
    (hmul : ∀ x, phi (mulP p x) = phi x)
    (hshift : ∀ j x, phi (shiftDivP p j x) = phi x)
    (hpair : ∀ x, phi (pairOf x).2 - phi (pairOf x).1 = lamCusp (delta x))
    (hzero : T_sym 0 = 0)
    (hadd : ∀ a b, T_sym (a + b) = T_sym a + T_sym b)
    (hsmul : ∀ (c : ℚ) a, T_sym (c • a) = c • T_sym a)
    (hcol : ∀ x : P11,
      T_sym (delta x) = evalPForm path (heckePForm mulP shiftDivP p [(pairOf x, 1)])) :
    (∀ v : Sym, lamCusp (T_sym v) = ((p : ℚ) + 1) * lamCusp v) ∧
    (∀ x : P11, lamCusp (T_sym (sRel x)) = 0) ∧
    (∀ x : P11, lamCusp (T_sym (iRel x)) = 0) := by
  have heigen : ∀ v : Sym, lamCusp (T_sym v) = ((p : ℚ) + 1) * lamCusp v := by
    intro v
    rw [heckeSym_eq_of_basis path pairOf mulP shiftDivP p T_sym hzero hadd hsmul hcol v]
    exact lamCusp_heckeSym path phi pairOf mulP shiftDivP p hpath hmul hshift hpair v
  refine ⟨heigen, ?_, ?_⟩
  · intro x; rw [heigen (sRel x), lamCusp_sRel, mul_zero]
  · intro x; rw [heigen (iRel x), lamCusp_iRel, mul_zero]

end BSD_W11a1_HeckeUniform
