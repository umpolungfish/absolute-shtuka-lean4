/-
  Imscribing/GodelOntological.lean
  Purely constructive formalization of Gödel's ontological argument in the
  trilattice Prima Logica (SIXTEEN_3).

  Architecture:
  1. `Sixteen3`: the 16-element carrier P({T, F, t, f}), its four orders
     (information ≤_i, truth ≤_t, constructivity ≤_c, falsity ≤_f), mutual
     order independence, Grammar gates (≺, ⊤, ⊥, ⊞, ∈, ∋), re-entry `Inc`,
     and the exact Frobenius return law `μ ∘ δ = id`.
  2. `PrimaVal`: constructive universe-polymorphic lift `{T, F, t, f : Prop}`
     separating direct constructive witness/refutation (`T`, `F`) from
     coherent acceptability/rejectability (`t`, `f`).
  3. Unconditional constructive Gödel derivation (`th1`–`th4`, `modal_collapse`,
     `axioms_consistent`) in the `{t}` acceptability layer over arbitrary
     `i : Type u`, `w : Type v`, with zero classical axioms.
  4. Direct-witness `{T}`-slice theorems (`th1_T`–`th4_T`, `modal_collapse_T`,
     `axioms_consistent_T`) under constructive slice regularity (`NoGlut`,
     `NoGap`, `Stable` / `Decidable`).
  5. Coincidentia Oppositorum (`god_coincidentia_of_glut`,
     `god_classical_excludes_opposite`, `god_is_coincidentia_in_ambient`,
     `ambient_retains_B_and_N`) and the 3-state `KProp` Kripke obstruction
     (`i = Bool`, `w = Unit`) proving why `{T}` without `{t}` cannot deduce
     `∃ x, God P x` without slice regularity.

  Zero imports, zero `sorry`, zero Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound` are never used).
-/

namespace Imscribing.GodelOntological

/-! ## Part I: The Finite Trilattice `Sixteen3` (Prima Logica Carrier) -/

namespace Prima

/-- The 16-element carrier `SIXTEEN_3 = P({T, F, t, f})`:
    `T` proven, `F` refuted, `t` acceptable, `f` rejectable. -/
structure Sixteen3 : Type where
  T : Bool
  F : Bool
  t : Bool
  f : Bool
  deriving DecidableEq, Repr

namespace Sixteen3

/-- Canonical slices of `SIXTEEN_3`. -/
def N_val    : Sixteen3 := ⟨false, false, false, false⟩  -- {}
def T_val    : Sixteen3 := ⟨true,  false, false, false⟩  -- {T}
def F_val    : Sixteen3 := ⟨false, true,  false, false⟩  -- {F}
def B_val    : Sixteen3 := ⟨true,  true,  false, false⟩  -- {T, F}
def t_val    : Sixteen3 := ⟨false, false, true,  false⟩  -- {t}
def f_val    : Sixteen3 := ⟨false, false, false, true⟩   -- {f}
def tf_val   : Sixteen3 := ⟨false, false, true,  true⟩   -- {t, f}
def topT_val : Sixteen3 := ⟨true,  false, true,  false⟩  -- {T, t}
def botT_val : Sixteen3 := ⟨false, true,  false, true⟩   -- {F, f}
def A_val    : Sixteen3 := ⟨true,  true,  true,  true⟩   -- {T, F, t, f}

private def boolLe (a b : Bool) : Bool := !a || b

private theorem boolLe_refl : ∀ a : Bool, boolLe a a = true
  | false => rfl
  | true  => rfl

private theorem boolLe_trans : ∀ {a b c : Bool},
    boolLe a b = true → boolLe b c = true → boolLe a c = true
  | false, _,     _     => fun _ _ => rfl
  | true,  true,  true  => fun _ _ => rfl
  | true,  false, _     => fun h1 _ => Bool.noConfusion h1
  | true,  true,  false => fun _ h2 => Bool.noConfusion h2

private theorem boolLe_antisymm : ∀ {a b : Bool},
    boolLe a b = true → boolLe b a = true → a = b
  | false, false => fun _ _ => rfl
  | true,  true  => fun _ _ => rfl
  | true,  false => fun h1 _ => Bool.noConfusion h1
  | false, true  => fun _ h2 => Bool.noConfusion h2

private theorem boolLe_or_left : ∀ a b : Bool, boolLe a (a || b) = true
  | false, _ => rfl
  | true,  _ => rfl

private theorem boolLe_or_right : ∀ a b : Bool, boolLe b (a || b) = true
  | _,     false => rfl
  | false, true  => rfl
  | true,  true  => rfl

private theorem boolLe_or_lub : ∀ {a b c : Bool},
    boolLe a c = true → boolLe b c = true → boolLe (a || b) c = true
  | false, false, false => fun _ _ => rfl
  | false, false, true  => fun _ _ => rfl
  | false, true,  true  => fun _ _ => rfl
  | true,  false, true  => fun _ _ => rfl
  | true,  true,  true  => fun _ _ => rfl
  | true,  _,     false => fun h1 _ => Bool.noConfusion h1
  | false, true,  false => fun _ h2 => Bool.noConfusion h2

private theorem boolLe_and_left : ∀ a b : Bool, boolLe (a && b) a = true
  | false, _ => rfl
  | true,  false => rfl
  | true,  true  => rfl

private theorem boolLe_and_right : ∀ a b : Bool, boolLe (a && b) b = true
  | false, _ => rfl
  | true,  false => rfl
  | true,  true  => rfl

private theorem boolLe_and_glb : ∀ {a b c : Bool},
    boolLe c a = true → boolLe c b = true → boolLe c (a && b) = true
  | _, _, false => fun _ _ => rfl
  | true, true, true => fun _ _ => rfl
  | false, _, true => fun h1 _ => Bool.noConfusion h1
  | true, false, true => fun _ h2 => Bool.noConfusion h2

private theorem and4_eq_true : ∀ {a b c d : Bool},
    (a && b && c && d) = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true
  | true,  true,  true,  true  => ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  | false, _,     _,     _     => ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => Bool.noConfusion h⟩
  | true,  false, _,     _     => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => Bool.noConfusion h⟩
  | true,  true,  false, _     => ⟨fun h => Bool.noConfusion h, fun ⟨_, _, h, _⟩ => Bool.noConfusion h⟩
  | true,  true,  true,  false => ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, h⟩ => Bool.noConfusion h⟩

/-- Information order `≤_i` (`x ⊆ y`). -/
def le_iB (x y : Sixteen3) : Bool :=
  boolLe x.T y.T && boolLe x.F y.F && boolLe x.t y.t && boolLe x.f y.f

/-- Truth order `≤_t` (`x ∩ {T,t} ⊆ y ∩ {T,t}` and `y ∩ {F,f} ⊆ x ∩ {F,f}`). -/
def le_tB (x y : Sixteen3) : Bool :=
  boolLe x.T y.T && boolLe x.t y.t && boolLe y.F x.F && boolLe y.f x.f

/-- Constructivity order `≤_c` (`x ∩ {T,F} ⊆ y ∩ {T,F}` and `y ∩ {t,f} ⊆ x ∩ {t,f}`). -/
def le_cB (x y : Sixteen3) : Bool :=
  boolLe x.T y.T && boolLe x.F y.F && boolLe y.t x.t && boolLe y.f x.f

/-- Falsity order `≤_f` (dual of `≤_t`). -/
def le_fB (x y : Sixteen3) : Bool :=
  boolLe x.F y.F && boolLe x.f y.f && boolLe y.T x.T && boolLe y.t x.t

def le_i (x y : Sixteen3) : Prop := le_iB x y = true
def le_t (x y : Sixteen3) : Prop := le_tB x y = true
def le_c (x y : Sixteen3) : Prop := le_cB x y = true
def le_f (x y : Sixteen3) : Prop := le_fB x y = true

/-- Lattice operations for `≤_i`, `≤_t`, `≤_c`, `≤_f`. -/
def join_i (x y : Sixteen3) : Sixteen3 := ⟨x.T || y.T, x.F || y.F, x.t || y.t, x.f || y.f⟩
def meet_i (x y : Sixteen3) : Sixteen3 := ⟨x.T && y.T, x.F && y.F, x.t && y.t, x.f && y.f⟩

def join_t (x y : Sixteen3) : Sixteen3 := ⟨x.T || y.T, x.F && y.F, x.t || y.t, x.f && y.f⟩
def meet_t (x y : Sixteen3) : Sixteen3 := ⟨x.T && y.T, x.F || y.F, x.t && y.t, x.f || y.f⟩

def join_c (x y : Sixteen3) : Sixteen3 := ⟨x.T || y.T, x.F || y.F, x.t && y.t, x.f && y.f⟩
def meet_c (x y : Sixteen3) : Sixteen3 := ⟨x.T && y.T, x.F && y.F, x.t || y.t, x.f || y.f⟩

def join_f (x y : Sixteen3) : Sixteen3 := ⟨x.T && y.T, x.F || y.F, x.t && y.t, x.f || y.f⟩
def meet_f (x y : Sixteen3) : Sixteen3 := ⟨x.T || y.T, x.F && y.F, x.t || y.t, x.f && y.f⟩

/-! ### Partial-Order and Lattice Laws (Axiom-Free) -/

theorem le_i_refl (x : Sixteen3) : le_i x x :=
  and4_eq_true.mpr ⟨boolLe_refl _, boolLe_refl _, boolLe_refl _, boolLe_refl _⟩

theorem le_i_trans {x y z : Sixteen3} (hxy : le_i x y) (hyz : le_i y z) : le_i x z := by
  have ⟨hT1, hF1, ht1, hf1⟩ := and4_eq_true.mp hxy
  have ⟨hT2, hF2, ht2, hf2⟩ := and4_eq_true.mp hyz
  exact and4_eq_true.mpr
    ⟨boolLe_trans hT1 hT2, boolLe_trans hF1 hF2, boolLe_trans ht1 ht2, boolLe_trans hf1 hf2⟩

theorem le_i_antisymm {x y : Sixteen3} (hxy : le_i x y) (hyx : le_i y x) : x = y := by
  have ⟨hT1, hF1, ht1, hf1⟩ := and4_eq_true.mp hxy
  have ⟨hT2, hF2, ht2, hf2⟩ := and4_eq_true.mp hyx
  cases x; cases y
  have eT := boolLe_antisymm hT1 hT2
  have eF := boolLe_antisymm hF1 hF2
  have et := boolLe_antisymm ht1 ht2
  have ef := boolLe_antisymm hf1 hf2
  subst eT; subst eF; subst et; subst ef; rfl

theorem le_t_refl (x : Sixteen3) : le_t x x :=
  and4_eq_true.mpr ⟨boolLe_refl _, boolLe_refl _, boolLe_refl _, boolLe_refl _⟩

theorem le_t_trans {x y z : Sixteen3} (hxy : le_t x y) (hyz : le_t y z) : le_t x z := by
  have ⟨hT1, ht1, hF1, hf1⟩ := and4_eq_true.mp hxy
  have ⟨hT2, ht2, hF2, hf2⟩ := and4_eq_true.mp hyz
  exact and4_eq_true.mpr
    ⟨boolLe_trans hT1 hT2, boolLe_trans ht1 ht2, boolLe_trans hF2 hF1, boolLe_trans hf2 hf1⟩

theorem le_t_antisymm {x y : Sixteen3} (hxy : le_t x y) (hyx : le_t y x) : x = y := by
  have ⟨hT1, ht1, hF1, hf1⟩ := and4_eq_true.mp hxy
  have ⟨hT2, ht2, hF2, hf2⟩ := and4_eq_true.mp hyx
  cases x; cases y
  have eT := boolLe_antisymm hT1 hT2
  have et := boolLe_antisymm ht1 ht2
  have eF := boolLe_antisymm hF2 hF1
  have ef := boolLe_antisymm hf2 hf1
  subst eT; subst eF; subst et; subst ef; rfl

theorem le_c_refl (x : Sixteen3) : le_c x x :=
  and4_eq_true.mpr ⟨boolLe_refl _, boolLe_refl _, boolLe_refl _, boolLe_refl _⟩

theorem le_c_trans {x y z : Sixteen3} (hxy : le_c x y) (hyz : le_c y z) : le_c x z := by
  have ⟨hT1, hF1, ht1, hf1⟩ := and4_eq_true.mp hxy
  have ⟨hT2, hF2, ht2, hf2⟩ := and4_eq_true.mp hyz
  exact and4_eq_true.mpr
    ⟨boolLe_trans hT1 hT2, boolLe_trans hF1 hF2, boolLe_trans ht2 ht1, boolLe_trans hf2 hf1⟩

theorem le_c_antisymm {x y : Sixteen3} (hxy : le_c x y) (hyx : le_c y x) : x = y := by
  have ⟨hT1, hF1, ht1, hf1⟩ := and4_eq_true.mp hxy
  have ⟨hT2, hF2, ht2, hf2⟩ := and4_eq_true.mp hyx
  cases x; cases y
  have eT := boolLe_antisymm hT1 hT2
  have eF := boolLe_antisymm hF1 hF2
  have et := boolLe_antisymm ht2 ht1
  have ef := boolLe_antisymm hf2 hf1
  subst eT; subst eF; subst et; subst ef; rfl

theorem le_f_refl (x : Sixteen3) : le_f x x :=
  and4_eq_true.mpr ⟨boolLe_refl _, boolLe_refl _, boolLe_refl _, boolLe_refl _⟩

theorem le_f_trans {x y z : Sixteen3} (hxy : le_f x y) (hyz : le_f y z) : le_f x z := by
  have ⟨hF1, hf1, hT1, ht1⟩ := and4_eq_true.mp hxy
  have ⟨hF2, hf2, hT2, ht2⟩ := and4_eq_true.mp hyz
  exact and4_eq_true.mpr
    ⟨boolLe_trans hF1 hF2, boolLe_trans hf1 hf2, boolLe_trans hT2 hT1, boolLe_trans ht2 ht1⟩

theorem le_f_antisymm {x y : Sixteen3} (hxy : le_f x y) (hyx : le_f y x) : x = y := by
  have ⟨hF1, hf1, hT1, ht1⟩ := and4_eq_true.mp hxy
  have ⟨hF2, hf2, hT2, ht2⟩ := and4_eq_true.mp hyx
  cases x; cases y
  have eF := boolLe_antisymm hF1 hF2
  have ef := boolLe_antisymm hf1 hf2
  have eT := boolLe_antisymm hT2 hT1
  have et := boolLe_antisymm ht2 ht1
  subst eT; subst eF; subst et; subst ef; rfl

theorem join_i_left (x y : Sixteen3) : le_i x (join_i x y) :=
  and4_eq_true.mpr ⟨boolLe_or_left _ _, boolLe_or_left _ _, boolLe_or_left _ _, boolLe_or_left _ _⟩

theorem join_i_right (x y : Sixteen3) : le_i y (join_i x y) :=
  and4_eq_true.mpr ⟨boolLe_or_right _ _, boolLe_or_right _ _, boolLe_or_right _ _, boolLe_or_right _ _⟩

theorem join_i_lub {x y z : Sixteen3} (hx : le_i x z) (hy : le_i y z) : le_i (join_i x y) z := by
  have ⟨xT, xF, xt, xf⟩ := and4_eq_true.mp hx
  have ⟨yT, yF, yt, yf⟩ := and4_eq_true.mp hy
  exact and4_eq_true.mpr
    ⟨boolLe_or_lub xT yT, boolLe_or_lub xF yF, boolLe_or_lub xt yt, boolLe_or_lub xf yf⟩

theorem meet_i_left (x y : Sixteen3) : le_i (meet_i x y) x :=
  and4_eq_true.mpr ⟨boolLe_and_left _ _, boolLe_and_left _ _, boolLe_and_left _ _, boolLe_and_left _ _⟩

theorem meet_i_right (x y : Sixteen3) : le_i (meet_i x y) y :=
  and4_eq_true.mpr ⟨boolLe_and_right _ _, boolLe_and_right _ _, boolLe_and_right _ _, boolLe_and_right _ _⟩

theorem meet_i_glb {x y z : Sixteen3} (hx : le_i z x) (hy : le_i z y) : le_i z (meet_i x y) := by
  have ⟨xT, xF, xt, xf⟩ := and4_eq_true.mp hx
  have ⟨yT, yF, yt, yf⟩ := and4_eq_true.mp hy
  exact and4_eq_true.mpr
    ⟨boolLe_and_glb xT yT, boolLe_and_glb xF yF, boolLe_and_glb xt yt, boolLe_and_glb xf yf⟩

theorem join_t_left (x y : Sixteen3) : le_t x (join_t x y) :=
  and4_eq_true.mpr ⟨boolLe_or_left _ _, boolLe_or_left _ _, boolLe_and_left _ _, boolLe_and_left _ _⟩

theorem join_t_right (x y : Sixteen3) : le_t y (join_t x y) :=
  and4_eq_true.mpr ⟨boolLe_or_right _ _, boolLe_or_right _ _, boolLe_and_right _ _, boolLe_and_right _ _⟩

theorem join_t_lub {x y z : Sixteen3} (hx : le_t x z) (hy : le_t y z) : le_t (join_t x y) z := by
  have ⟨xT, xt, xF, xf⟩ := and4_eq_true.mp hx
  have ⟨yT, yt, yF, yf⟩ := and4_eq_true.mp hy
  exact and4_eq_true.mpr
    ⟨boolLe_or_lub xT yT, boolLe_or_lub xt yt, boolLe_and_glb xF yF, boolLe_and_glb xf yf⟩

theorem join_c_left (x y : Sixteen3) : le_c x (join_c x y) :=
  and4_eq_true.mpr ⟨boolLe_or_left _ _, boolLe_or_left _ _, boolLe_and_left _ _, boolLe_and_left _ _⟩

theorem join_c_right (x y : Sixteen3) : le_c y (join_c x y) :=
  and4_eq_true.mpr ⟨boolLe_or_right _ _, boolLe_or_right _ _, boolLe_and_right _ _, boolLe_and_right _ _⟩

theorem join_c_lub {x y z : Sixteen3} (hx : le_c x z) (hy : le_c y z) : le_c (join_c x y) z := by
  have ⟨xT, xF, xt, xf⟩ := and4_eq_true.mp hx
  have ⟨yT, yF, yt, yf⟩ := and4_eq_true.mp hy
  exact and4_eq_true.mpr
    ⟨boolLe_or_lub xT yT, boolLe_or_lub xF yF, boolLe_and_glb xt yt, boolLe_and_glb xf yf⟩

/-! ### Mutual Order Independence -/

theorem orders_independent :
    (le_t F_val N_val ∧ ¬ le_i F_val N_val) ∧
    (le_i N_val F_val ∧ ¬ le_t N_val F_val) ∧
    (le_c tf_val N_val ∧ ¬ le_i tf_val N_val) ∧
    (le_i N_val tf_val ∧ ¬ le_c N_val tf_val) ∧
    (le_c T_val B_val ∧ ¬ le_t T_val B_val) ∧
    (le_t F_val N_val ∧ ¬ le_c F_val N_val) ∧
    (le_f N_val F_val ∧ ¬ le_t N_val F_val) :=
  ⟨⟨rfl, fun h => Bool.noConfusion h⟩,
   ⟨rfl, fun h => Bool.noConfusion h⟩,
   ⟨rfl, fun h => Bool.noConfusion h⟩,
   ⟨rfl, fun h => Bool.noConfusion h⟩,
   ⟨rfl, fun h => Bool.noConfusion h⟩,
   ⟨rfl, fun h => Bool.noConfusion h⟩,
   ⟨rfl, fun h => Bool.noConfusion h⟩⟩

/-! ### Grammar Opcodes, Paraconsistent Involution `≺`, Re-entry, and `μ ∘ δ = id` -/

/-- `≺` (AREV): negation involution `T ↔ F`, `t ↔ f`. -/
def arev (x : Sixteen3) : Sixteen3 := ⟨x.F, x.T, x.f, x.t⟩

/-- `⊤` (EVALT): truth-side gate `x ↦ x ∩ {T, t}`. -/
def evalT (x : Sixteen3) : Sixteen3 := ⟨x.T, false, x.t, false⟩

/-- `⊥` (EVALF): falsity-side gate `x ↦ x ∩ {F, f}`. -/
def evalF (x : Sixteen3) : Sixteen3 := ⟨false, x.F, false, x.f⟩

/-- `⊞` (ENGAGR): hold paradox; sets `t` and `f` as a block. -/
def engagr (x : Sixteen3) : Sixteen3 := ⟨x.T, x.F, true, true⟩

/-- `∈` (FSPLIT, 2-arm): split `δ`. -/
def fsplit2 (x : Sixteen3) : Sixteen3 × Sixteen3 := (evalT x, evalF x)

/-- `∋` (FFUSE, 2-arm): fuse `μ` (information join). -/
def ffuse2 (a b : Sixteen3) : Sixteen3 := join_i a b

/-- `∈` (FSPLIT, 3-arm): split `δ` into `{T}`, `{F}`, `{t, f}`. -/
def fsplit3 (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  (⟨x.T, false, false, false⟩, ⟨false, x.F, false, false⟩, ⟨false, false, x.t, x.f⟩)

/-- `∋` (FFUSE, 3-arm): fuse `μ` over three arms. -/
def ffuse3 (a b c : Sixteen3) : Sixteen3 := join_i (join_i a b) c

/-- Inclosure / re-entry operator `Inc` on `SIXTEEN_3`. -/
def Inc (x : Sixteen3) : Sixteen3 := join_i x B_val

theorem arev_involutive (x : Sixteen3) : arev (arev x) = x := by
  cases x; rfl

theorem arev_fixes_B : arev B_val = B_val := rfl
theorem arev_fixes_N : arev N_val = N_val := rfl
theorem arev_fixes_A : arev A_val = A_val := rfl

theorem arev_anti_t {x y : Sixteen3} (h : le_t x y) : le_t (arev y) (arev x) := by
  have ⟨hT, ht, hF, hf⟩ := and4_eq_true.mp h
  exact and4_eq_true.mpr ⟨hF, hf, hT, ht⟩

theorem arev_mono_i {x y : Sixteen3} (h : le_i x y) : le_i (arev x) (arev y) := by
  have ⟨hT, hF, ht, hf⟩ := and4_eq_true.mp h
  exact and4_eq_true.mpr ⟨hF, hT, hf, ht⟩

theorem arev_mono_c {x y : Sixteen3} (h : le_c x y) : le_c (arev x) (arev y) := by
  have ⟨hT, hF, ht, hf⟩ := and4_eq_true.mp h
  exact and4_eq_true.mpr ⟨hF, hT, hf, ht⟩

/-- Paraconsistency of `B = {T, F}`: Coincidentia Oppositorum without explosion. -/
theorem B_non_trivial : B_val ≠ A_val ∧ B_val ≠ N_val ∧ arev B_val = B_val :=
  ⟨fun h => Bool.noConfusion (congrArg Sixteen3.t h),
   fun h => Bool.noConfusion (congrArg Sixteen3.T h),
   rfl⟩

/-- Exact Frobenius split–fuse law `μ ∘ δ = id` (two-arm). -/
theorem frobenius_two (x : Sixteen3) :
    ffuse2 (fsplit2 x).1 (fsplit2 x).2 = x := by
  cases x with
  | mk xT xF xt xf =>
    cases xT <;> cases xF <;> cases xt <;> cases xf <;> rfl

/-- Exact Frobenius split–fuse law `μ ∘ δ = id` (three-arm). -/
theorem frobenius_three (x : Sixteen3) :
    ffuse3 (fsplit3 x).1 (fsplit3 x).2.1 (fsplit3 x).2.2 = x := by
  cases x with
  | mk xT xF xt xf =>
    cases xT <;> cases xF <;> cases xt <;> cases xf <;> rfl

/-- Inclosure / re-entry axioms: non-collapse from void, idempotence, monotonicity,
    fixed point `B`, and non-commutativity of observation gates. -/
theorem inc_non_void : Inc (Inc N_val) ≠ N_val :=
  fun h => Bool.noConfusion (congrArg Sixteen3.T h)

theorem inc_idempotent (x : Sixteen3) : Inc (Inc x) = Inc x := by
  cases x with
  | mk xT xF xt xf =>
    cases xT <;> cases xF <;> cases xt <;> cases xf <;> rfl

theorem inc_fixed_B : Inc B_val = B_val := rfl
theorem inc_fixed_A : Inc A_val = A_val := rfl

theorem inc_monotone_i {x y : Sixteen3} (h : le_i x y) : le_i (Inc x) (Inc y) :=
  join_i_lub (le_i_trans h (join_i_left y B_val)) (join_i_right y B_val)

theorem observation_non_commutative :
    evalT (Inc N_val) ≠ Inc (evalT N_val) ∧
    evalT (engagr N_val) ≠ engagr (evalT N_val) :=
  ⟨fun h => Bool.noConfusion (congrArg Sixteen3.F h),
   fun h => Bool.noConfusion (congrArg Sixteen3.f h)⟩

end Sixteen3

/-! ## Part II: Constructive Universe-Polymorphic `PrimaVal` (`SIXTEEN_3` in `Prop^4`) -/

/-- A constructive trilattice proposition separating:
    - `T`: proven (direct constructive witness)
    - `F`: refuted (direct constructive counter-witness)
    - `t`: acceptable (coherent / irrefutable truth layer)
    - `f`: rejectable (rejectable falsity layer) -/
structure PrimaVal : Type where
  T : Prop
  F : Prop
  t : Prop
  f : Prop

namespace PrimaVal

/-- Embed any finite `Sixteen3` value into `PrimaVal`. -/
def ofSixteen3 (x : Sixteen3) : PrimaVal where
  T := x.T = true
  F := x.F = true
  t := x.t = true
  f := x.f = true

/-- Canonical constructive lift of `P : Prop` into `PrimaVal`:
    `T = P`, `F = ¬ P`, `t = ¬ ¬ P` (acceptability), `f = ¬ P`. -/
def ofProp (P : Prop) : PrimaVal where
  T := P
  F := ¬ P
  t := ¬ ¬ P
  f := ¬ P

def N : PrimaVal := ⟨False, False, False, False⟩
def T_val : PrimaVal := ⟨True, False, False, False⟩
def F_val : PrimaVal := ⟨False, True, False, False⟩
def B : PrimaVal := ⟨True, True, False, False⟩
def A : PrimaVal := ⟨True, True, True, True⟩

def peq (p q : PrimaVal) : Prop :=
  (p.T ↔ q.T) ∧ (p.F ↔ q.F) ∧ (p.t ↔ q.t) ∧ (p.f ↔ q.f)

def le_i (p q : PrimaVal) : Prop :=
  (p.T → q.T) ∧ (p.F → q.F) ∧ (p.t → q.t) ∧ (p.f → q.f)

def le_t (p q : PrimaVal) : Prop :=
  (p.T → q.T) ∧ (p.t → q.t) ∧ (q.F → p.F) ∧ (q.f → p.f)

def le_c (p q : PrimaVal) : Prop :=
  (p.T → q.T) ∧ (p.F → q.F) ∧ (q.t → p.t) ∧ (q.f → p.f)

/-- Paraconsistent involution `≺` (`AREV`) on `PrimaVal`. -/
def arev (p : PrimaVal) : PrimaVal where
  T := p.F
  F := p.T
  t := p.f
  f := p.t

theorem arev_involutive (p : PrimaVal) : arev (arev p) = p := rfl
theorem arev_fixes_B : arev B = B := rfl

/-- Grammar gates & Frobenius return `μ ∘ δ = id` on `PrimaVal`. -/
def evalT (p : PrimaVal) : PrimaVal := ⟨p.T, False, p.t, False⟩
def evalF (p : PrimaVal) : PrimaVal := ⟨False, p.F, False, p.f⟩
def fsplit2 (p : PrimaVal) : PrimaVal × PrimaVal := (evalT p, evalF p)
def ffuse2 (a b : PrimaVal) : PrimaVal := ⟨a.T ∨ b.T, a.F ∨ b.F, a.t ∨ b.t, a.f ∨ b.f⟩

theorem frobenius_two (p : PrimaVal) :
    peq (ffuse2 (fsplit2 p).1 (fsplit2 p).2) p :=
  ⟨⟨fun h => match h with | Or.inl ht => ht | Or.inr hf => False.elim hf, Or.inl⟩,
   ⟨fun h => match h with | Or.inl hf => False.elim hf | Or.inr hf => hf, Or.inr⟩,
   ⟨fun h => match h with | Or.inl ht => ht | Or.inr hf => False.elim hf, Or.inl⟩,
   ⟨fun h => match h with | Or.inl hf => False.elim hf | Or.inr hf => hf, Or.inr⟩⟩

/-- Prima negation: `≺` (`T ↔ F`) on the `{T, F}` witness slice, and
    constructive exclusion (`¬`) on the `{t, f}` acceptability layer. -/
def pnot (p : PrimaVal) : PrimaVal where
  T := p.F
  F := p.T
  t := ¬ p.t
  f := p.t

def pand (p q : PrimaVal) : PrimaVal where
  T := p.T ∧ q.T
  F := p.F ∨ q.F
  t := p.t ∧ q.t
  f := p.f ∨ q.f

def por (p q : PrimaVal) : PrimaVal where
  T := p.T ∨ q.T
  F := p.F ∧ q.F
  t := p.t ∨ q.t
  f := p.f ∧ q.f

def pimp (p q : PrimaVal) : PrimaVal where
  T := p.T → q.T
  F := p.T ∧ q.F
  t := p.t → ¬ ¬ q.t
  f := p.t ∧ q.f

def piff (p q : PrimaVal) : PrimaVal := pand (pimp p q) (pimp q p)

def pall {α : Sort _} (f : α → PrimaVal) : PrimaVal where
  T := ∀ a, (f a).T
  F := ∃ a, (f a).F
  t := ∀ a, (f a).t
  f := ∃ a, (f a).f

def pex {α : Sort _} (f : α → PrimaVal) : PrimaVal where
  T := ∃ a, (f a).T
  F := ∀ a, (f a).F
  t := ¬ ¬ (∃ a, (f a).t)
  f := ∀ a, (f a).f

def pbox {w : Type _} (r : w → Prop) (f : w → PrimaVal) : PrimaVal where
  T := ∀ y, r y → (f y).T
  F := ∃ y, r y ∧ (f y).F
  t := ∀ y, r y → ¬ ¬ (f y).t
  f := ∃ y, r y ∧ (f y).f

def pdia {w : Type _} (r : w → Prop) (f : w → PrimaVal) : PrimaVal where
  T := ∃ y, r y ∧ (f y).T
  F := ∀ y, r y → (f y).F
  t := ¬ ¬ (∃ y, r y ∧ (f y).t)
  f := ∀ y, r y → (f y).f

end PrimaVal

end Prima

/-! ## Part III: Constructive Higher-Order Modal Prima Logica -/

universe u v

open Prima

/-- A modal Prima proposition: a trilattice value at each world. -/
abbrev MProp (w : Type v) := w → PrimaVal

def mnot (p : MProp w) : MProp w := fun x => PrimaVal.pnot (p x)
def mand (p q : MProp w) : MProp w := fun x => PrimaVal.pand (p x) (q x)
def mor  (p q : MProp w) : MProp w := fun x => PrimaVal.por (p x) (q x)
def mimp (p q : MProp w) : MProp w := fun x => PrimaVal.pimp (p x) (q x)
def miff (p q : MProp w) : MProp w := fun x => PrimaVal.piff (p x) (q x)

def mall {α : Sort _} (f : α → MProp w) : MProp w := fun x => PrimaVal.pall (fun a => f a x)
def mex  {α : Sort _} (f : α → MProp w) : MProp w := fun x => PrimaVal.pex  (fun a => f a x)

def box (r : w → w → Prop) (p : MProp w) : MProp w :=
  fun x => PrimaVal.pbox (fun y => r x y) p

def dia (r : w → w → Prop) (p : MProp w) : MProp w :=
  fun x => PrimaVal.pdia (fun y => r x y) p

/-- Prima acceptability validity (`{t}` channel): holds at every world. -/
def valid (p : MProp w) : Prop := ∀ x, (p x).t

/-- Direct constructive witness validity (`{T}` channel): holds at every world. -/
def validT (p : MProp w) : Prop := ∀ x, (p x).T

/-- Frame relational properties (self-contained, zero external imports). -/
def FrameReflexive  (r : w → w → Prop) : Prop := ∀ x, r x x
def FrameSymmetric  (r : w → w → Prop) : Prop := ∀ ⦃x y⦄, r x y → r y x
def FrameTransitive (r : w → w → Prop) : Prop := ∀ ⦃x y z⦄, r x y → r y z → r x z

section Argument

variable {i : Type u} {w : Type v}
variable (r : w → w → Prop)
variable (P : (i → MProp w) → MProp w)

/-- Df.1  God-like: an individual bearing every positive property. -/
def God (x : i) : MProp w :=
  mall fun φ : i → MProp w => mimp (P φ) (φ x)

/-- Df.2  Essence: `φ` holds of `x` and necessitates every property `x` has. -/
def ess (φ : i → MProp w) (x : i) : MProp w :=
  mand (φ x) (mall fun ψ : i → MProp w =>
    mimp (ψ x) (box r (mall fun y : i => mimp (φ y) (ψ y))))

/-- Df.3  Necessary existence: every essence of `x` is necessarily instantiated. -/
def NE (x : i) : MProp w :=
  mall fun φ : i → MProp w =>
    mimp (ess r φ x) (box r (mex fun y : i => φ y))

/-! ### Unconditional Constructive Derivation (`{t}` Acceptability Channel) -/

def Ax1 : Prop :=
  ∀ φ ψ : i → MProp w,
    valid (mimp (mand (P φ) (box r (mall fun x : i => mimp (φ x) (ψ x)))) (P ψ))

def Ax2 : Prop :=
  ∀ φ : i → MProp w, valid (miff (P (fun x => mnot (φ x))) (mnot (P φ)))

def Ax3 : Prop := valid (P (God P))

def Ax4 : Prop := ∀ φ : i → MProp w, valid (mimp (P φ) (box r (P φ)))

def Ax5 : Prop := valid (P (NE r))

/-- Th.1 (Constructive Prima Logica): Every positive property is possibly instantiated. -/
theorem th1 (h1 : Ax1 r P) (h2 : Ax2 P) (φ : i → MProp w) :
    valid (mimp (P φ) (dia r (mex φ))) := by
  intro world hPφ hcon
  have hempty : (box r (mall fun x => mimp (φ x) (mnot (φ x))) world).t := by
    intro y hry hn
    apply hn
    intro x hφxy hnot
    exact hcon (fun h => h ⟨y, hry, fun hnx => hnx ⟨x, hφxy⟩⟩)
  have hnnPneg : ¬ ¬ (P (fun x => mnot (φ x)) world).t :=
    h1 φ (fun x => mnot (φ x)) world ⟨hPφ, hempty⟩
  exact hnnPneg (fun hPneg => (h2 φ world).1 hPneg (fun hn => hn hPφ))

/-- Th.2 (Constructive Prima Logica): Possibly a God-like individual exists. -/
theorem th2 (h1 : Ax1 r P) (h2 : Ax2 P) (h3 : Ax3 P) :
    valid (dia r (mex (God P))) := by
  intro world hn
  exact th1 r P h1 h2 (God P) world (h3 world) (fun h => h hn)

/-- Th.3 (Constructive Prima Logica): Being God-like is an essence of any God-like individual. -/
theorem th3 (h2 : Ax2 P) (h4 : Ax4 r P) (x : i) :
    valid (mimp (God P x) (ess r (God P) x)) := by
  intro world hGx hness
  apply hness
  refine ⟨hGx, ?_⟩
  intro ψ hψx hnbox
  have hnnPψ : ¬ ¬ (P ψ world).t := by
    intro hnPψ
    have hnnPneg : ¬ ¬ (P (fun z => mnot (ψ z)) world).t :=
      (h2 ψ world).2 hnPψ
    exact hnnPneg (fun hPneg => hGx (fun z => mnot (ψ z)) hPneg (fun hn => hn hψx))
  apply hnnPψ
  intro hPψ
  have hnnbox : ¬ ¬ (box r (P ψ) world).t := h4 ψ world hPψ
  apply hnnbox
  intro hbox
  apply hnbox
  intro v hrv hnin
  apply hbox v hrv
  intro hPψv
  apply hnin
  intro y hGyv
  exact hGyv ψ hPψv

/-- Th.4 (Constructive Prima Logica): Necessarily a God-like individual exists. -/
theorem th4
    (h1 : Ax1 r P) (h2 : Ax2 P) (h3 : Ax3 P) (h4 : Ax4 r P) (h5 : Ax5 r P)
    (hsymm : FrameSymmetric r) (htrans : FrameTransitive r) :
    valid (box r (mex (God P))) := by
  intro world t hrwt hnAt
  have hL : ∀ v, (∃ x, (God P x v).t) → (box r (mex (God P)) v).t := by
    intro v ⟨x, hGx⟩ u hvu hnu
    have hnnEss : ¬ ¬ (ess r (God P) x v).t := th3 r P h2 h4 x v hGx
    apply hnnEss
    intro hEss
    have hnnNEx : ¬ ¬ (NE r x v).t := hGx (NE r) (h5 v)
    apply hnnNEx
    intro hNEx
    have hnnBox : ¬ ¬ (box r (mex (God P)) v).t := hNEx (God P) hEss
    apply hnnBox
    intro hBox
    exact hBox u hvu hnu
  apply th2 r P h1 h2 h3 world
  intro ⟨v, hrwv, hnnAv⟩
  apply hnnAv
  intro hAv
  exact hL v hAv t (htrans (hsymm hrwv) hrwt) hnAt

/-- Modal collapse (Constructive Prima Logica): everything true in the `{t}`
    acceptability layer is necessarily true in that layer. -/
theorem modal_collapse
    (h1 : Ax1 r P) (h2 : Ax2 P) (h3 : Ax3 P) (h4 : Ax4 r P) (h5 : Ax5 r P)
    (hrefl : FrameReflexive r) (hsymm : FrameSymmetric r) (htrans : FrameTransitive r)
    (φ : MProp w) :
    valid (mimp φ (box r φ)) := by
  intro world hφ hnbox
  have hbe : (box r (mex (God P)) world).t :=
    th4 r P h1 h2 h3 h4 h5 hsymm htrans world
  apply hbe world (hrefl world)
  intro hnnG
  apply hnnG
  intro ⟨g, hGg⟩
  apply th3 r P h2 h4 g world hGg
  intro hess
  apply hess.2 (fun _ => φ) hφ
  intro hentail
  apply hnbox
  intro v hrv hnφv
  apply hbe v hrv
  intro hnnGv
  apply hnnGv
  intro ⟨y, hGyv⟩
  apply hentail v hrv
  intro hy
  exact hy y hGyv hnφv

/-- If a proposition is `t`-to-`T` regular (every acceptable truth has a
    constructive witness), modal collapse also lands in the direct `{T}` slice. -/
theorem modal_collapse_regular_target
    (h1 : Ax1 r P) (h2 : Ax2 P) (h3 : Ax3 P) (h4 : Ax4 r P) (h5 : Ax5 r P)
    (hrefl : FrameReflexive r) (hsymm : FrameSymmetric r) (htrans : FrameTransitive r)
    (φ : MProp w) (hreg : ∀ v, ¬ ¬ (φ v).t → (φ v).T) :
    ∀ world, (φ world).t → ∀ v, r world v → (φ v).T := by
  intro world hφ v hrv
  apply hreg v
  intro hnφv
  apply modal_collapse r P h1 h2 h3 h4 h5 hrefl hsymm htrans φ world hφ
  intro hbox
  exact hbox v hrv hnφv

/-! ### Direct-Witness Slice (`{T}` Channel, Constructive Under Regularity) -/

def Ax1_T : Prop :=
  ∀ φ ψ : i → MProp w,
    validT (mimp (mand (P φ) (box r (mall fun x : i => mimp (φ x) (ψ x)))) (P ψ))

def Ax2_T : Prop :=
  ∀ φ : i → MProp w, validT (miff (P (fun x => mnot (φ x))) (mnot (P φ)))

def Ax3_T : Prop := validT (P (God P))
def Ax4_T : Prop := ∀ φ : i → MProp w, validT (mimp (P φ) (box r (P φ)))
def Ax5_T : Prop := validT (P (NE r))

/-- No-glut (consistency) on `{T, F}`: excludes `B = {T, F}`. -/
def NoGlut (p : PrimaVal) : Prop := ¬ (p.T ∧ p.F)

/-- No-gap (exhaustiveness) on `{T, F}`: excludes `N = {}`. -/
def NoGap (p : PrimaVal) : Prop := ¬ p.T → p.F

/-- Constructive double-negation stability (satisfied by any `Decidable` prop). -/
def Stable (A : Prop) : Prop := ¬ ¬ A → A

theorem stable_of_decidable {A : Prop} [Decidable A] : Stable A :=
  fun h => if ha : A then ha else False.elim (h ha)

theorem th1_T (h1 : Ax1_T r P) (h2 : Ax2_T P) (φ : i → MProp w)
    (hglut : ∀ world : w, NoGlut (P φ world))
    (hstab : ∀ world : w, Stable (dia r (mex φ) world).T) :
    validT (mimp (P φ) (dia r (mex φ))) := by
  intro world hPφ
  apply hstab world
  intro hcon
  have hempty : (box r (mall fun x => mimp (φ x) (mnot (φ x))) world).T := by
    intro y hry x hφxy
    exact False.elim (hcon ⟨y, hry, ⟨x, hφxy⟩⟩)
  have hPnegφ : (P (fun x => mnot (φ x)) world).T :=
    h1 φ (fun x => mnot (φ x)) world ⟨hPφ, hempty⟩
  exact hglut world ⟨hPφ, (h2 φ world).1 hPnegφ⟩

theorem th2_T (h1 : Ax1_T r P) (h2 : Ax2_T P) (h3 : Ax3_T P)
    (hglut : ∀ world : w, NoGlut (P (God P) world))
    (hstab : ∀ world : w, Stable (dia r (mex (God P)) world).T) :
    validT (dia r (mex (God P))) :=
  fun world => th1_T r P h1 h2 (God P) hglut hstab world (h3 world)

theorem th3_T (h2 : Ax2_T P) (h4 : Ax4_T r P) (x : i)
    (hgap : ∀ (ψ : i → MProp w) (world : w), NoGap (P ψ world))
    (hstabP : ∀ (ψ : i → MProp w) (world : w), Stable (P ψ world).T)
    (hglutψ : ∀ (ψ : i → MProp w) (world : w), NoGlut (ψ x world)) :
    validT (mimp (God P x) (ess r (God P) x)) := by
  intro world hGx
  refine ⟨hGx, ?_⟩
  intro ψ hψx
  have hPψ : (P ψ world).T := by
    apply hstabP ψ world
    intro hnot
    have hPnegψ : (P (fun z => mnot (ψ z)) world).T :=
      (h2 ψ world).2 (hgap ψ world hnot)
    have hnegψx : (ψ x world).F := hGx (fun z => mnot (ψ z)) hPnegψ
    exact hglutψ ψ world ⟨hψx, hnegψx⟩
  have hbox : (box r (P ψ) world).T := h4 ψ world hPψ
  intro v hrv y hGyv
  exact hGyv ψ (hbox v hrv)

theorem th4_T
    (h2_T : validT (dia r (mex (God P))))
    (h3_T : ∀ x : i, validT (mimp (God P x) (ess r (God P) x)))
    (h5 : Ax5_T r P)
    (hsymm : FrameSymmetric r) (htrans : FrameTransitive r) :
    validT (box r (mex (God P))) := by
  intro world t hrwt
  match h2_T world with
  | ⟨v, hrwv, ⟨x, hGx⟩⟩ =>
    have hNEx : (NE r x v).T := hGx (NE r) (h5 v)
    have hEss : (ess r (God P) x v).T := h3_T x v hGx
    exact hNEx (God P) hEss t (htrans (hsymm hrwv) hrwt)

theorem modal_collapse_T
    (h3_T : ∀ x : i, validT (mimp (God P x) (ess r (God P) x)))
    (h4_T : validT (box r (mex (God P))))
    (hrefl : FrameReflexive r)
    (φ : MProp w) :
    validT (mimp φ (box r φ)) := by
  intro world hφ v hrv
  have hbe : (box r (mex (God P)) world).T := h4_T world
  match hbe world (hrefl world), hbe v hrv with
  | ⟨g, hGg⟩, ⟨y, hGyv⟩ =>
    have hess : (ess r (God P) g world).T := h3_T g world hGg
    have hentail : (box r (mall fun z => mimp (God P z) φ) world).T :=
      hess.2 (fun _ => φ) hφ
    exact hentail v hrv y hGyv

end Argument

/-! ## Part IV: Consistency of Both Axiom Layers (Axiom-Free) -/

theorem axioms_consistent :
    ∃ (r : Unit → Unit → Prop) (P : (Unit → MProp Unit) → MProp Unit),
      FrameReflexive r ∧ FrameSymmetric r ∧ FrameTransitive r ∧
      Ax1 r P ∧ Ax2 P ∧ Ax3 P ∧ Ax4 r P ∧ Ax5 r P := by
  refine ⟨fun _ _ => True, fun φ world => φ () world, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; trivial
  · intro _ _ _; trivial
  · intro _ _ _ _ _; trivial
  · intro φ ψ world h hn
    apply h.2 world trivial
    intro hall
    exact hall () h.1 hn
  · intro φ world
    exact ⟨fun h hn => hn h, fun h hn => hn h⟩
  · intro world φ h hn
    exact hn h
  · intro φ world hPφ hn
    apply hn
    intro y _ hn2
    apply hn2
    cases y; cases world; exact hPφ
  · intro world φ hess hn
    apply hn
    intro z _ hn2
    apply hn2
    intro hne
    cases z; cases world
    exact hne ⟨(), hess.1⟩

theorem axioms_consistent_T :
    ∃ (r : Unit → Unit → Prop) (P : (Unit → MProp Unit) → MProp Unit),
      FrameReflexive r ∧ FrameSymmetric r ∧ FrameTransitive r ∧
      Ax1_T r P ∧ Ax2_T P ∧ Ax3_T P ∧ Ax4_T r P ∧ Ax5_T r P := by
  refine ⟨fun _ _ => True, fun φ world => φ () world, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; trivial
  · intro _ _ _; trivial
  · intro _ _ _ _ _; trivial
  · intro φ ψ world h
    exact h.2 world trivial () h.1
  · intro φ world
    exact ⟨fun h => h, fun h => h⟩
  · intro world φ h
    exact h
  · intro φ world hPφ y _
    cases y; cases world; exact hPφ
  · intro world φ hess z _
    cases z; cases world
    exact ⟨(), hess.1⟩

/-! ## Part V: God as Coincidentia Oppositorum and the Kripke Witness Obstruction -/

/-- In Prima Logica, whenever `x` is God-like on `{T}` and any paraconsistent
    positive property `φ` holds at `x` with both `T` and `F` (e.g. `PrimaVal.B`),
    `God P x world` itself lies in the Coincidentia Oppositorum `B = {T, F}`
    (`le_i B (God P x world)`): holding both opposites without explosion. -/
theorem god_coincidentia_of_glut {i : Type u} {w : Type v}
    (P : (i → MProp w) → MProp w) (x : i) (world : w)
    (hG : (God P x world).T)
    (φ : i → MProp w) (hPφ : (P φ world).T) (hFφ : (φ x world).F) :
    PrimaVal.le_i PrimaVal.B (God P x world) :=
  ⟨fun _ => hG, fun _ => ⟨φ, hPφ, hFφ⟩, False.elim, False.elim⟩

/-- Imposing the Boolean `NoGlut` cut on properties excludes `F` from `God`,
    showing that one-sided `{T}` without Coincidentia Oppositorum is an artifact
    of restricting away from `B`, not of `God` itself. -/
theorem god_classical_excludes_opposite {i : Type u} {w : Type v}
    (P : (i → MProp w) → MProp w) (x : i) (world : w)
    (hglut : ∀ φ : i → MProp w, NoGlut (φ x world))
    (hG : (God P x world).T) :
    ¬ (God P x world).F := by
  intro ⟨φ, hPφ, hFφ⟩
  exact hglut φ ⟨hG φ hPφ, hFφ⟩

/-- Canonical ambient S5 model where `Ax1`–`Ax5` and `Ax1_T`–`Ax5_T` both hold,
    pure falsity `F_val` is rejected (`¬ (P F_val ()).T`), and `God P () ()` is
    the Coincidentia Oppositorum `A = {T, F, t, f}` (containing `B = {T, F}`). -/
theorem god_is_coincidentia_in_ambient :
    let r : Unit → Unit → Prop := fun _ _ => True
    let P : (Unit → MProp Unit) → MProp Unit := fun φ world => φ () world
    FrameReflexive r ∧ FrameSymmetric r ∧ FrameTransitive r ∧
    Ax1 r P ∧ Ax2 P ∧ Ax3 P ∧ Ax4 r P ∧ Ax5 r P ∧
    Ax1_T r P ∧ Ax2_T P ∧ Ax3_T P ∧ Ax4_T r P ∧ Ax5_T r P ∧
    ¬ (P (fun _ _ => PrimaVal.F_val) ()).T ∧
    PrimaVal.peq (God P () ()) PrimaVal.A ∧
    PrimaVal.le_i PrimaVal.B (God P () ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; trivial
  · intro _ _ _; trivial
  · intro _ _ _ _ _; trivial
  · intro φ ψ world h hn
    apply h.2 world trivial
    intro hall
    exact hall () h.1 hn
  · intro φ world
    exact ⟨fun h hn => hn h, fun h hn => hn h⟩
  · intro world φ h hn
    exact hn h
  · intro φ world hPφ hn
    apply hn
    intro y _ hn2
    apply hn2
    cases y; cases world; exact hPφ
  · intro world φ hess hn
    apply hn
    intro z _ hn2
    apply hn2
    intro hne
    cases z; cases world
    exact hne ⟨(), hess.1⟩
  · intro φ ψ world h
    exact h.2 world trivial () h.1
  · intro φ world
    exact ⟨fun h => h, fun h => h⟩
  · intro world φ h
    exact h
  · intro φ world hPφ y _
    cases y; cases world; exact hPφ
  · intro world φ hess z _
    cases z; cases world
    exact ⟨(), hess.1⟩
  · intro hF
    exact hF
  · refine ⟨⟨fun _ => trivial, fun _ _ h => h⟩,
            ⟨fun _ => trivial, fun _ => ⟨fun _ _ => PrimaVal.B, trivial, trivial⟩⟩,
            ⟨fun _ => trivial, fun _ _ h hn => hn h⟩,
            ⟨fun _ => trivial, fun _ => ⟨fun _ _ => PrimaVal.A, trivial, trivial⟩⟩⟩
  · exact ⟨fun _ _ h => h, fun _ => ⟨fun _ _ => PrimaVal.B, trivial, trivial⟩,
           False.elim, False.elim⟩

/-- While the direct-witness `{T, F}` slice (`th1_T`–`modal_collapse_T`) uses
    `NoGlut` and `NoGap` to extract one-sided `{T}` witnesses, the ambient
    `Sixteen3` trilattice retains both `B = {T, F}` and `N = {}` intact under
    Frobenius split–fuse (`μ ∘ δ = id`). -/
theorem ambient_retains_B_and_N :
    (Sixteen3.ffuse2 (Sixteen3.fsplit2 Sixteen3.B_val).1 (Sixteen3.fsplit2 Sixteen3.B_val).2 =
      Sixteen3.B_val) ∧
    (Sixteen3.ffuse2 (Sixteen3.fsplit2 Sixteen3.N_val).1 (Sixteen3.fsplit2 Sixteen3.N_val).2 =
      Sixteen3.N_val) ∧
    ¬ NoGlut PrimaVal.B ∧
    ¬ NoGap PrimaVal.N :=
  ⟨Sixteen3.frobenius_two Sixteen3.B_val,
   Sixteen3.frobenius_two Sixteen3.N_val,
   fun h => h ⟨trivial, trivial⟩,
   fun h => h (fun f => f)⟩

/-- 3-state intuitionistic Kripke Heyting algebra (`s₀ < s₁`, `s₀ < s₂`), proving
    that even with full intuitionistic exclusion `Ax2` (no gaps, no gluts),
    `Ax1`–`Ax5` over `i = Bool`, `w = Unit` do not constructively derive `∃ x, God P x`
    at the `{T}` witness level (`s₁ ∪ s₂ = s12 ≠ top`), whereas the `{t}` acceptability
    level `¬ ¬ ∃ x, God P x` holds (`knot (knot s12) = top`). -/
inductive KProp : Type
  | bot | s1 | s2 | s12 | top

namespace KProp

def at0 : KProp → Bool
  | .bot => false
  | .s1  => false
  | .s2  => false
  | .s12 => false
  | .top => true

def at1 : KProp → Bool
  | .bot => false
  | .s1  => true
  | .s2  => false
  | .s12 => true
  | .top => true

def at2 : KProp → Bool
  | .bot => false
  | .s1  => false
  | .s2  => true
  | .s12 => true
  | .top => true

def mk (b0 b1 b2 : Bool) : KProp :=
  cond (b0 && b1 && b2) .top
    (cond b1 (cond b2 .s12 .s1) (cond b2 .s2 .bot))

theorem eq_of_at : ∀ {a b : KProp},
    a.at0 = b.at0 → a.at1 = b.at1 → a.at2 = b.at2 → a = b
  | .bot, .bot => fun _ _ _ => rfl
  | .s1,  .s1  => fun _ _ _ => rfl
  | .s2,  .s2  => fun _ _ _ => rfl
  | .s12, .s12 => fun _ _ _ => rfl
  | .top, .top => fun _ _ _ => rfl
  | .bot, .s1  => fun _ h1 _ => Bool.noConfusion h1
  | .bot, .s2  => fun _ _ h2 => Bool.noConfusion h2
  | .bot, .s12 => fun _ h1 _ => Bool.noConfusion h1
  | .bot, .top => fun h0 _ _ => Bool.noConfusion h0
  | .s1,  .bot => fun _ h1 _ => Bool.noConfusion h1
  | .s1,  .s2  => fun _ h1 _ => Bool.noConfusion h1
  | .s1,  .s12 => fun _ _ h2 => Bool.noConfusion h2
  | .s1,  .top => fun h0 _ _ => Bool.noConfusion h0
  | .s2,  .bot => fun _ _ h2 => Bool.noConfusion h2
  | .s2,  .s1  => fun _ h1 _ => Bool.noConfusion h1
  | .s2,  .s12 => fun _ h1 _ => Bool.noConfusion h1
  | .s2,  .top => fun h0 _ _ => Bool.noConfusion h0
  | .s12, .bot => fun _ h1 _ => Bool.noConfusion h1
  | .s12, .s1  => fun _ _ h2 => Bool.noConfusion h2
  | .s12, .s2  => fun _ h1 _ => Bool.noConfusion h1
  | .s12, .top => fun h0 _ _ => Bool.noConfusion h0
  | .top, .bot => fun h0 _ _ => Bool.noConfusion h0
  | .top, .s1  => fun h0 _ _ => Bool.noConfusion h0
  | .top, .s2  => fun h0 _ _ => Bool.noConfusion h0
  | .top, .s12 => fun h0 _ _ => Bool.noConfusion h0

def kand (a b : KProp) : KProp :=
  mk (a.at0 && b.at0) (a.at1 && b.at1) (a.at2 && b.at2)

def kor (a b : KProp) : KProp :=
  mk (a.at0 || b.at0) (a.at1 || b.at1) (a.at2 || b.at2)

def kimp (a b : KProp) : KProp :=
  mk ((!a.at0 || b.at0) && (!a.at1 || b.at1) && (!a.at2 || b.at2))
     (!a.at1 || b.at1)
     (!a.at2 || b.at2)

def knot (a : KProp) : KProp := kimp a .bot
def kiff (a b : KProp) : KProp := kand (kimp a b) (kimp b a)

theorem at0_kand (a b : KProp) : (kand a b).at0 = (a.at0 && b.at0) := by
  cases a <;> cases b <;> rfl
theorem at1_kand (a b : KProp) : (kand a b).at1 = (a.at1 && b.at1) := by
  cases a <;> cases b <;> rfl
theorem at2_kand (a b : KProp) : (kand a b).at2 = (a.at2 && b.at2) := by
  cases a <;> cases b <;> rfl

theorem at0_kor (a b : KProp) : (kor a b).at0 = (a.at0 || b.at0) := by
  cases a <;> cases b <;> rfl
theorem at1_kor (a b : KProp) : (kor a b).at1 = (a.at1 || b.at1) := by
  cases a <;> cases b <;> rfl
theorem at2_kor (a b : KProp) : (kor a b).at2 = (a.at2 || b.at2) := by
  cases a <;> cases b <;> rfl

theorem at1_kimp (a b : KProp) : (kimp a b).at1 = (!a.at1 || b.at1) := by
  cases a <;> cases b <;> rfl
theorem at2_kimp (a b : KProp) : (kimp a b).at2 = (!a.at2 || b.at2) := by
  cases a <;> cases b <;> rfl
theorem at0_kimp (a b : KProp) :
    (kimp a b).at0 = ((!a.at0 || b.at0) && (!a.at1 || b.at1) && (!a.at2 || b.at2)) := by
  cases a <;> cases b <;> rfl

def kP' (a b : KProp) : KProp := mk (a.at1 && b.at2) a.at1 b.at2
def kP (φ : Bool → KProp) : KProp := kP' (φ true) (φ false)

theorem at0_kP' (a b : KProp) : (kP' a b).at0 = (a.at1 && b.at2) := by
  cases a <;> cases b <;> rfl
theorem at1_kP' (a b : KProp) : (kP' a b).at1 = a.at1 := by
  cases a <;> cases b <;> rfl
theorem at2_kP' (a b : KProp) : (kP' a b).at2 = b.at2 := by
  cases a <;> cases b <;> rfl

def kall5 (f : KProp → KProp) : KProp :=
  kand (f .bot) (kand (f .s1) (kand (f .s2) (kand (f .s12) (f .top))))

def kallPred (f : (Bool → KProp) → KProp) : KProp :=
  kall5 fun pT => kall5 fun pF => f fun b => cond b pT pF

def kGod (x : Bool) : KProp :=
  kallPred fun φ => kimp (kP φ) (φ x)

def kess (φ : Bool → KProp) (x : Bool) : KProp :=
  kand (φ x) (kallPred fun ψ =>
    kimp (ψ x) (kand (kimp (φ true) (ψ true)) (kimp (φ false) (ψ false))))

def kNE (x : Bool) : KProp :=
  kallPred fun φ => kimp (kess φ x) (kor (φ true) (φ false))

private theorem at1_kall5_eq_true (f : KProp → KProp)
    (h : ∀ p, (f p).at1 = true) : (kall5 f).at1 = true := by
  unfold kall5
  rw [at1_kand, at1_kand, at1_kand, at1_kand, h .bot, h .s1, h .s2, h .s12, h .top]
  rfl

private theorem at2_kall5_eq_true (f : KProp → KProp)
    (h : ∀ p, (f p).at2 = true) : (kall5 f).at2 = true := by
  unfold kall5
  rw [at2_kand, at2_kand, at2_kand, at2_kand, h .bot, h .s1, h .s2, h .s12, h .top]
  rfl

private theorem b_and_false : ∀ a : Bool, (a && false) = false
  | false => rfl
  | true  => rfl

private theorem b_or_true : ∀ a : Bool, (a || true) = true
  | false => rfl
  | true  => rfl

private theorem b_not_true_or_false : (!true || false) = false := rfl

private theorem kAx1_c1 : ∀ (u0 u2 v0 v1 x1 x2 y1 y2 : Bool),
    (!(x1 && x2 && ((u0 && (!x1 || y1) && u2) && (v0 && v1 && (!x2 || y2)))) || (y1 && y2)) = true
  | _,  _,  _,  _,  false, _,     _,     _     => rfl
  | _,  _,  _,  _,  true,  false, _,     _     => rfl
  | _,  _,  _,  _,  true,  true,  true,  true  => b_or_true _
  | u0, _,  _,  _,  true,  true,  false, _     => by
      rw [b_not_true_or_false, b_and_false u0]
      rfl
  | _,  _,  v0, v1, true,  true,  true,  false => by
      rw [b_not_true_or_false, b_and_false (v0 && v1), b_and_false]
      rfl

private theorem kAx1_c2 (v1 x1 y1 : Bool) :
    (!(x1 && ((!x1 || y1) && v1)) || y1) = true := by
  cases x1 <;> cases y1 <;> cases v1 <;> rfl

private theorem kAx1_c3 (u2 x2 y2 : Bool) :
    (!(x2 && (u2 && (!x2 || y2))) || y2) = true := by
  cases x2 <;> cases y2 <;> cases u2 <;> rfl

private theorem kAx1_at0_aux (u0 u2 v0 v1 x1 x2 y1 y2 : Bool) :
    ((!(x1 && x2 && ((u0 && (!x1 || y1) && u2) && (v0 && v1 && (!x2 || y2)))) || (y1 && y2)) &&
     (!(x1 && ((!x1 || y1) && v1)) || y1) &&
     (!(x2 && (u2 && (!x2 || y2))) || y2)) = true := by
  rw [kAx1_c1 u0 u2 v0 v1 x1 x2 y1 y2, kAx1_c2 v1 x1 y1, kAx1_c3 u2 x2 y2]
  rfl

private theorem kAx1_at1_bool (x1 y1 x2 y2 : Bool) :
    (!(x1 && ((!x1 || y1) && (!x2 || y2))) || y1) = true := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> rfl

private theorem kAx1_at2_bool (x2 y2 x1 y1 : Bool) :
    (!(x2 && ((!x1 || y1) && (!x2 || y2))) || y2) = true := by
  cases x2 <;> cases y2 <;> cases x1 <;> cases y1 <;> rfl

theorem kAx1 (φ ψ : Bool → KProp) :
    kimp (kand (kP φ) (kand (kimp (φ true) (ψ true)) (kimp (φ false) (ψ false)))) (kP ψ) = .top := by
  unfold kP
  refine eq_of_at ?_ ?_ ?_
  · rw [at0_kimp, at0_kand, at1_kand, at2_kand, at0_kP', at1_kP', at2_kP', at0_kP', at1_kP', at2_kP',
        at0_kand, at1_kand, at2_kand, at0_kimp, at1_kimp, at2_kimp, at0_kimp, at1_kimp, at2_kimp,
        kAx1_at0_aux]
    rfl
  · rw [at1_kimp, at1_kand, at1_kP', at1_kP', at1_kand, at1_kimp, at1_kimp, kAx1_at1_bool]
    rfl
  · rw [at2_kimp, at2_kand, at2_kP', at2_kP', at2_kand, at2_kimp, at2_kimp, kAx1_at2_bool]
    rfl

private theorem kAx2_aux (a b : KProp) :
    kiff (kP' (knot a) (knot b)) (knot (kP' a b)) = .top := by
  cases a <;> cases b <;> rfl

theorem kAx2 (φ : Bool → KProp) :
    kiff (kP fun x => knot (φ x)) (knot (kP φ)) = .top :=
  kAx2_aux (φ true) (φ false)

theorem kGod_true  : kGod true  = .s1 := rfl
theorem kGod_false : kGod false = .s2 := rfl

theorem kAx3 : kP kGod = .top := rfl

private theorem kAx4_aux (p : KProp) : kimp p p = .top := by
  cases p <;> rfl

theorem kAx4 (φ : Bool → KProp) : kimp (kP φ) (kP φ) = .top :=
  kAx4_aux (kP φ)

private theorem kNE_bool_left (a b c : Bool) : (!(a && c) || (a || b)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem kNE_bool_right (a b c : Bool) : (!(b && c) || (a || b)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem kNE_true_pair (pT pF : KProp) :
    (kimp (kess (fun b => cond b pT pF) true)
      (kor (cond true pT pF) (cond false pT pF))).at1 = true := by
  rw [at1_kimp, at1_kor]
  change (!(kand pT (kallPred fun ψ =>
    kimp (ψ true) (kand (kimp pT (ψ true)) (kimp pF (ψ false))))).at1 ||
    (pT.at1 || pF.at1)) = true
  rw [at1_kand]
  exact kNE_bool_left pT.at1 pF.at1 _

private theorem kNE_false_pair (pT pF : KProp) :
    (kimp (kess (fun b => cond b pT pF) false)
      (kor (cond true pT pF) (cond false pT pF))).at2 = true := by
  rw [at2_kimp, at2_kor]
  change (!(kand pF (kallPred fun ψ =>
    kimp (ψ false) (kand (kimp pT (ψ true)) (kimp pF (ψ false))))).at2 ||
    (pT.at2 || pF.at2)) = true
  rw [at2_kand]
  exact kNE_bool_right pT.at2 pF.at2 _

theorem kAx5 : kP kNE = .top := by
  have h1 : (kNE true).at1 = true := by
    unfold kNE kallPred
    apply at1_kall5_eq_true; intro pT
    apply at1_kall5_eq_true; intro pF
    exact kNE_true_pair pT pF
  have h2 : (kNE false).at2 = true := by
    unfold kNE kallPred
    apply at2_kall5_eq_true; intro pT
    apply at2_kall5_eq_true; intro pF
    exact kNE_false_pair pT pF
  unfold kP
  refine eq_of_at ?_ ?_ ?_
  · rw [at0_kP', h1, h2]; rfl
  · rw [at1_kP', h1]; rfl
  · rw [at2_kP', h2]; rfl

/-- In the 3-state Kripke model, all five axioms hold globally (`= .top`),
    yet `∃ x : Bool, kGod x` fails at `s0` (`= .s12`), while its `{t}`
    acceptability closure `¬ ¬ ∃ x : Bool, kGod x` holds (`= .top`). -/
theorem intuitionistic_witness_obstruction :
    (∀ φ ψ, kimp (kand (kP φ) (kand (kimp (φ true) (ψ true)) (kimp (φ false) (ψ false)))) (kP ψ) = .top) ∧
    (∀ φ, kiff (kP fun x => knot (φ x)) (knot (kP φ)) = .top) ∧
    kP kGod = .top ∧
    (∀ φ, kimp (kP φ) (kP φ) = .top) ∧
    kP kNE = .top ∧
    (kor (kGod true) (kGod false)).at0 = false ∧
    knot (knot (kor (kGod true) (kGod false))) = .top :=
  ⟨kAx1, kAx2, kAx3, kAx4, kAx5, rfl, rfl⟩

end KProp

/-! ## Part VI: Constructive Axiom Audit (Every Theorem Uses Zero Axioms) -/

#print axioms Prima.Sixteen3.le_i_trans
#print axioms Prima.Sixteen3.orders_independent
#print axioms Prima.Sixteen3.frobenius_two
#print axioms Prima.Sixteen3.frobenius_three
#print axioms Prima.Sixteen3.inc_idempotent
#print axioms Prima.PrimaVal.frobenius_two
#print axioms th1
#print axioms th2
#print axioms th3
#print axioms th4
#print axioms modal_collapse
#print axioms modal_collapse_regular_target
#print axioms th1_T
#print axioms th2_T
#print axioms th3_T
#print axioms th4_T
#print axioms modal_collapse_T
#print axioms axioms_consistent
#print axioms axioms_consistent_T
#print axioms god_coincidentia_of_glut
#print axioms god_classical_excludes_opposite
#print axioms god_is_coincidentia_in_ambient
#print axioms ambient_retains_B_and_N
#print axioms KProp.kAx1
#print axioms KProp.kAx2
#print axioms KProp.kAx3
#print axioms KProp.kAx4
#print axioms KProp.kAx5
#print axioms KProp.intuitionistic_witness_obstruction

end Imscribing.GodelOntological