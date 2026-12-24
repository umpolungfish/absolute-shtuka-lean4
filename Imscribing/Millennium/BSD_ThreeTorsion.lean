import Imscribing.Millennium.BSD_YStep
import Imscribing.Millennium.BSD_VariableChange

open Polynomial
open scoped Classical
open WeierstrassCurve
open Imscribing.Millennium.BSDDivisionEval
open Imscribing.Millennium.BSDResolution

namespace Imscribing.Millennium.BSDThreeTorsion

variable {K : Type*} [Field K] {a b : K}

lemma shortCurve_Δ : (shortCurve a b).Δ = -64 * a ^ 3 - 432 * b ^ 2 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, shortCurve]
  ring

lemma short_Ψ₃_eval (x : K) :
    ((shortCurve a b).Ψ₃).eval x = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 := by
  simp [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, shortCurve]
  ring

/-- Coprimality of `Ψ₂Sq` and `Ψ₃` on the short model, pointwise: a common root
    forces `Δ = 0`, via `(36x³+84ax+108b)·Ψ₂Sq(x) + (-48x²-64a)·Ψ₃(x) = -Δ`. -/
lemma short_Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero (h2 : (2 : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) {x : K}
    (hx : ((shortCurve a b).Ψ₃).eval x = 0) :
    ((shortCurve a b).Ψ₂Sq).eval x ≠ 0 := by
  intro h0
  rw [shortCurve_Ψ₂Sq_eval] at h0
  have h4 : (4 : K) ≠ 0 := by
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero h2 h2
  have hE2 : x ^ 3 + a * x + b = 0 := by
    have := (mul_eq_zero.mp h0).resolve_left h4
    exact this
  rw [short_Ψ₃_eval] at hx
  have hΔ0 : (-64 * a ^ 3 - 432 * b ^ 2 : K) = 0 := by
    linear_combination (-(4 * (36 * x ^ 3 + 84 * a * x + 108 * b))) * hE2
      + (48 * x ^ 2 + 64 * a) * hx
  rw [shortCurve_Δ] at hΔ
  exact hΔ hΔ0

lemma short_ψ_three_evalEval {x y : K} (heq : y ^ 2 = x ^ 3 + a * x + b) :
    ((shortCurve a b).ψ 3).evalEval x y = ((shortCurve a b).Ψ₃).eval x := by
  rw [short_ψ_evalEval a b heq 3, WeierstrassCurve.preΨ_three]
  simp [show ¬ Even (3 : ℤ) by decide]

lemma short_nonsingular_of_sq_eq (hΔ : (shortCurve a b).Δ ≠ 0) {x eps : K}
    (heps : eps ^ 2 = x ^ 3 + a * x + b) :
    (shortCurve a b).toAffine.Nonsingular x eps := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortCurve, heps]

lemma short_three_nsmul_eq_zero_of_Ψ₃_eval_eq_zero (h2 : (2 : K) ≠ 0)
    [(shortCurve a b).IsElliptic] {x eps : K}
    (heps : eps ^ 2 = x ^ 3 + a * x + b)
    (hx : ((shortCurve a b).Ψ₃).eval x = 0)
    (h : (shortCurve a b).toAffine.Nonsingular x eps) :
    (3 : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := by
  have hΔ : (shortCurve a b).Δ ≠ 0 :=
    (inferInstance : (shortCurve a b).IsElliptic).isUnit.ne_zero
  have hΨ2 : ((shortCurve a b).Ψ₂Sq).eval x ≠ 0 :=
    short_Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero h2 hΔ hx
  rw [shortCurve_Ψ₂Sq_eval] at hΨ2
  have hepsne : eps ≠ 0 := by
    intro hz
    apply hΨ2
    rw [hz] at heps
    simp [← heps]
  have h2eps : (2 : K) * eps ≠ 0 := mul_ne_zero h2 hepsne
  have hψ : ((shortCurve a b).ψ 3).evalEval x eps = 0 := by
    rw [short_ψ_three_evalEval heps, hx]
  have hz := (ψ_eq_zero_iff_zsmul_eq_zero a b h h2eps).mp hψ
  have hz' : (3 : ℤ) • WeierstrassCurve.Affine.Point.some h = 0 := hz
  exact_mod_cast hz'

/-- At a 2-torsion x-coordinate (`x0³ + a·x0 + b = 0`) with `Ψ₃(x0) ≠ 0`, every odd
    division polynomial is nonzero at `(x0, 0)`: even terms vanish since `y = 0`, and
    EDS(`2k+3`, `2`) propagates nonvanishing through the odd subsequence. -/
lemma short_ψ_odd_eval_ne_zero_of_cube_eq_zero {x0 : K}
    (hx0 : x0 ^ 3 + a * x0 + b = 0)
    (h3x : ((shortCurve a b).Ψ₃).eval x0 ≠ 0) :
    ∀ k : ℕ, ((shortCurve a b).ψ (2 * (k : ℤ) + 1)).evalEval x0 0 ≠ 0 := by
  have heq0 : (0 : K) ^ 2 = x0 ^ 3 + a * x0 + b := by simp [hx0]
  have heven : ∀ m : ℤ, Even m → ((shortCurve a b).ψ m).evalEval x0 0 = 0 := by
    intro m hm
    rw [short_ψ_evalEval a b heq0 m]
    simp [hm]
  have hW1 : ((shortCurve a b).ψ 1).evalEval x0 0 = 1 := by simp
  have hW3 : ((shortCurve a b).ψ 3).evalEval x0 0 ≠ 0 := by
    rw [short_ψ_three_evalEval heq0]
    exact h3x
  have key : ∀ k : ℕ, ((shortCurve a b).ψ (2 * (k : ℤ) + 1)).evalEval x0 0 ≠ 0 ∧
      ((shortCurve a b).ψ (2 * (k : ℤ) + 3)).evalEval x0 0 ≠ 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [show (2 * ((0 : ℕ) : ℤ) + 1) = (1 : ℤ) by norm_num, hW1]
        norm_num
      · rw [show (2 * ((0 : ℕ) : ℤ) + 3) = (3 : ℤ) by norm_num]
        exact hW3
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · have e : (2 * ((k + 1 : ℕ) : ℤ) + 1) = 2 * (k : ℤ) + 3 := by push_cast; ring
        rw [e]
        exact ih.2
      · have hEDS := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x0) (y := (0 : K))
          (2 * (k : ℤ) + 3) 2
        simp only [show (2 * (k : ℤ) + 3) + 2 = 2 * (k : ℤ) + 5 by ring,
          show (2 * (k : ℤ) + 3) - 2 = 2 * (k : ℤ) + 1 by ring,
          show (2 * (k : ℤ) + 3) + 1 = 2 * (k : ℤ) + 4 by ring,
          show (2 * (k : ℤ) + 3) - 1 = 2 * (k : ℤ) + 2 by ring,
          show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at hEDS
        rw [heven (2 * (k : ℤ) + 4) ⟨(k : ℤ) + 2, by ring⟩,
          heven (2 * (k : ℤ) + 2) ⟨(k : ℤ) + 1, by ring⟩,
          shortCurve_ψ₂_evalEval, hW1] at hEDS
        have hprod : ((shortCurve a b).ψ (2 * (k : ℤ) + 5)).evalEval x0 0 *
            ((shortCurve a b).ψ (2 * (k : ℤ) + 1)).evalEval x0 0 ≠ 0 := by
          rw [hEDS]
          simp only [mul_zero, zero_mul, zero_sub, mul_one]
          exact neg_ne_zero.mpr (mul_ne_zero hW3 (pow_ne_zero 2 ih.2))
        have e : (2 * ((k + 1 : ℕ) : ℤ) + 3) = 2 * (k : ℤ) + 5 := by push_cast; ring
        rw [e]
        exact (mul_ne_zero_iff.mp hprod).1
  exact fun k => (key k).1

lemma short_preΨ_odd_eval_ne_zero {x0 : K}
    (hx0 : x0 ^ 3 + a * x0 + b = 0)
    (h3x : ((shortCurve a b).Ψ₃).eval x0 ≠ 0) (k : ℕ) :
    ((shortCurve a b).preΨ (2 * (k : ℤ) + 1)).eval x0 ≠ 0 := by
  have heq0 : (0 : K) ^ 2 = x0 ^ 3 + a * x0 + b := by simp [hx0]
  have hψ := short_ψ_odd_eval_ne_zero_of_cube_eq_zero hx0 h3x k
  rw [short_ψ_evalEval a b heq0] at hψ
  have hne : ¬ Even (2 * (k : ℤ) + 1) := by
    rintro ⟨r, hr⟩
    omega
  simp [hne] at hψ
  exact hψ

/-- Coprimality of `Ψ₂Sq` with every odd `preΨ` on the short model, pointwise. -/
lemma short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero (h2 : (2 : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) {x0 : K} {k : ℕ}
    (hx : ((shortCurve a b).preΨ (2 * (k : ℤ) + 1)).eval x0 = 0) :
    ((shortCurve a b).Ψ₂Sq).eval x0 ≠ 0 := by
  intro h0
  rw [shortCurve_Ψ₂Sq_eval] at h0
  have h4 : (4 : K) ≠ 0 := by
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero h2 h2
  have hx0 : x0 ^ 3 + a * x0 + b = 0 := (mul_eq_zero.mp h0).resolve_left h4
  have h3x : ((shortCurve a b).Ψ₃).eval x0 ≠ 0 := by
    intro hz
    exact short_Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero h2 hΔ hz (by
      rw [shortCurve_Ψ₂Sq_eval, hx0]; simp)
  exact short_preΨ_odd_eval_ne_zero hx0 h3x k hx

section AlgClosed

variable [IsAlgClosed K]

noncomputable def shortY0 (a b x0 : K) : K :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (x0 ^ 3 + a * x0 + b) (n := 2) (by norm_num))

lemma shortY0_sq (x0 : K) : (shortY0 a b x0) ^ 2 = x0 ^ 3 + a * x0 + b :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (x0 ^ 3 + a * x0 + b) (n := 2) (by norm_num))

lemma short_Ψ₃_roots_card (h3 : (3 : K) ≠ 0) (hΔ : (shortCurve a b).Δ ≠ 0) :
    ((shortCurve a b).Ψ₃.roots.toFinset).card = 4 := by
  haveI : (shortCurve a b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hsep : ((shortCurve a b).Ψ₃).Separable :=
    Imscribing.Millennium.BSDDualFrameClosure.psiThree_separable K h3 _
  have hsplits : ((shortCurve a b).Ψ₃).Splits := by
    have h := IsAlgClosed.splits_codomain (f := RingHom.id K) (p := (shortCurve a b).Ψ₃)
    simpa using h
  have hcard : ((shortCurve a b).Ψ₃).roots.card = 4 := by
    rw [← hsplits.natDegree_eq_card_roots, WeierstrassCurve.natDegree_Ψ₃ _ h3]
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), hcard]

lemma short_Ψ₃_eval_eq_zero_of_mem_roots (h3 : (3 : K) ≠ 0) {x : K}
    (hx : x ∈ ((shortCurve a b).Ψ₃).roots.toFinset) :
    ((shortCurve a b).Ψ₃).eval x = 0 := by
  have hne : (shortCurve a b).Ψ₃ ≠ 0 := (shortCurve a b).Ψ₃_ne_zero h3
  rw [Multiset.mem_toFinset, mem_roots hne] at hx
  exact hx

lemma shortY0_ne_zero (h2 : (2 : K) ≠ 0) (hΔ : (shortCurve a b).Δ ≠ 0) {x : K}
    (hx : ((shortCurve a b).Ψ₃).eval x = 0) : shortY0 a b x ≠ 0 := by
  intro hz
  have hΨ2 := short_Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero h2 hΔ hx
  rw [shortCurve_Ψ₂Sq_eval, ← shortY0_sq, hz] at hΨ2
  simp at hΨ2

noncomputable def threeTorsionRev (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) [(shortCurve a b).IsElliptic] :
    Option (Σ s : {x // x ∈ ((shortCurve a b).Ψ₃).roots.toFinset}, Bool) →
      {P : (shortCurve a b).toAffine.Point // (3 : ℕ) • P = 0} :=
  fun Q => match Q with
  | none => ⟨0, by simp⟩
  | some ⟨s, bf⟩ =>
    ⟨WeierstrassCurve.Affine.Point.some (x := s.1)
        (y := if bf then shortY0 a b s.1 else -shortY0 a b s.1) (by
      apply short_nonsingular_of_sq_eq hΔ
      by_cases hb : bf = true <;> simp [hb, shortY0_sq]), by
      have hs0 : ((shortCurve a b).Ψ₃).eval s.1 = 0 :=
        short_Ψ₃_eval_eq_zero_of_mem_roots h3 s.2
      have heps : (if bf then shortY0 a b s.1 else -shortY0 a b s.1) ^ 2
          = s.1 ^ 3 + a * s.1 + b := by
        by_cases hb : bf = true <;> simp [hb, shortY0_sq]
      exact short_three_nsmul_eq_zero_of_Ψ₃_eval_eq_zero h2 heps hs0 _⟩

theorem card_three_torsion_short (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) :
    Nat.card {P : (shortCurve a b).toAffine.Point // (3 : ℕ) • P = 0} = 9 := by
  classical
  haveI : (shortCurve a b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hbij : Function.Bijective (threeTorsionRev h2 h3 hΔ) := by
    constructor
    · intro Q1 Q2 hab
      cases Q1 with
      | none =>
        cases Q2 with
        | none => rfl
        | some Q =>
          obtain ⟨s, bf⟩ := Q
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv.symm
      | some Q1 =>
        cases Q2 with
        | none =>
          obtain ⟨s, bf⟩ := Q1
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv
        | some Q2 =>
          obtain ⟨s1, bf1⟩ := Q1
          obtain ⟨s2, bf2⟩ := Q2
          have hv := congrArg Subtype.val hab
          simp only [threeTorsionRev, WeierstrassCurve.Affine.Point.some.injEq] at hv
          obtain ⟨hx, hy⟩ := hv
          have hs : s1 = s2 := Subtype.ext hx
          subst hs
          have hYne : shortY0 a b s1.1 ≠ 0 :=
            shortY0_ne_zero h2 hΔ (short_Ψ₃_eval_eq_zero_of_mem_roots h3 s1.2)
          have hbf : bf1 = bf2 := by
            cases bf1 <;> cases bf2
            · rfl
            · exfalso
              simp at hy
              exact hYne ((mul_eq_zero.mp (show (2 : K) * shortY0 a b s1.1 = 0 by
                linear_combination -hy)).resolve_left h2)
            · exfalso
              simp at hy
              exact hYne ((mul_eq_zero.mp (show (2 : K) * shortY0 a b s1.1 = 0 by
                linear_combination hy)).resolve_left h2)
            · rfl
          rw [hbf]
    · rintro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨none, Subtype.ext rfl⟩
      | some h =>
        rename_i x y
        have heq : y ^ 2 = x ^ 3 + a * x + b := by
          have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          simpa [shortCurve] using h1
        have h2y : (2 : K) * y ≠ 0 := by
          intro hz
          have hy0 : y = 0 := (mul_eq_zero.mp hz).resolve_left h2
          have hneg : WeierstrassCurve.Affine.Point.some h
              = -WeierstrassCurve.Affine.Point.some h := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            simp only [WeierstrassCurve.Affine.Point.some.injEq,
              WeierstrassCurve.Affine.negY]
            refine ⟨trivial, ?_⟩
            simp [shortCurve, hy0]
          have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := by
            rw [two_nsmul]
            nth_rewrite 1 [hneg]
            simp
          have h3eq : (3 : ℕ) • WeierstrassCurve.Affine.Point.some h
              = WeierstrassCurve.Affine.Point.some h := by
            rw [three_nsmul, ← two_nsmul, h2P, add_zero]
          rw [h3eq] at hP
          exact WeierstrassCurve.Affine.Point.some_ne_zero h hP
        have hPz : (3 : ℤ) • shortP a b x y h = 0 := by exact_mod_cast hP
        have hψ : ((shortCurve a b).ψ 3).evalEval x y = 0 :=
          (ψ_eq_zero_iff_zsmul_eq_zero a b h h2y).mpr hPz
        rw [short_ψ_three_evalEval heq] at hψ
        have hmem : x ∈ ((shortCurve a b).Ψ₃).roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots ((shortCurve a b).Ψ₃_ne_zero h3)]
          exact hψ
        have hsq : (shortY0 a b x) ^ 2 = y ^ 2 := by rw [shortY0_sq, heq]
        rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with hY | hY
        · refine ⟨some ⟨⟨x, hmem⟩, true⟩, ?_⟩
          apply Subtype.ext
          simp only [threeTorsionRev, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨trivial, by simp [hY]⟩
        · refine ⟨some ⟨⟨x, hmem⟩, false⟩, ?_⟩
          apply Subtype.ext
          simp only [threeTorsionRev, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨trivial, by simp [hY]⟩
  rw [Nat.card_congr (Equiv.ofBijective (threeTorsionRev h2 h3 hΔ) hbij).symm,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp [short_Ψ₃_roots_card h3 hΔ]

end AlgClosed

theorem card_three_torsion [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {P : W.toAffine.Point // (3 : ℕ) • P = 0} = 9 := by
  classical
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : Invertible (3 : K) := invertibleOfNonzero h3
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_isShortNF W
  haveI : (C • W).IsShortNF := hC
  have hEq : C • W = shortCurve (C • W).a₄ (C • W).a₆ := by
    rw [WeierstrassCurve.ext_iff]
    exact ⟨WeierstrassCurve.IsShortNF.a₁, WeierstrassCurve.IsShortNF.a₂,
      WeierstrassCurve.IsShortNF.a₃, rfl, rfl⟩
  have hΔ : (shortCurve (C • W).a₄ (C • W).a₆).Δ ≠ 0 := by
    rw [← hEq]
    exact (inferInstance : (C • W).IsElliptic).isUnit.ne_zero
  have e := variableChangePointAddEquiv W C
  have e2 : {P : (C • W).toAffine.Point // (3 : ℕ) • P = 0}
      ≃ {P : W.toAffine.Point // (3 : ℕ) • P = 0} :=
    { toFun := fun ⟨P, hP⟩ => ⟨e P, by rw [← map_nsmul, hP, map_zero]⟩
      invFun := fun ⟨P, hP⟩ => ⟨e.symm P, by
        apply e.injective
        rw [map_nsmul, AddEquiv.apply_symm_apply, hP, map_zero]⟩
      left_inv := fun ⟨P, hP⟩ => by simp
      right_inv := fun ⟨P, hP⟩ => by simp }
  rw [← Nat.card_congr e2, hEq]
  exact card_three_torsion_short h2 h3 hΔ

lemma natCast_ne_zero_algebraicClosure_zmod (p n : ℕ) [Fact p.Prime] (hn : ¬ p ∣ n) :
    ((n : AlgebraicClosure (ZMod p)) ≠ 0) := by
  intro h
  have hinj := FaithfulSMul.algebraMap_injective (ZMod p) (AlgebraicClosure (ZMod p))
  have h2 : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((n : ℕ) : ZMod p) = 0 := by
    rw [map_natCast]; exact_mod_cast h
  have h3 : ((n : ℕ) : ZMod p) = 0 := hinj (by simpa using h2)
  exact hn ((ZMod.natCast_eq_zero_iff n p).mp h3)

theorem card_three_torsion_baseChange (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    Nat.card {P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point // (3 : ℕ) • P = 0} = 9 := by
  have hdvd2 : ¬ p ∣ 2 := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have hdvd3 : ¬ p ∣ 3 := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have h2K : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p 2 hdvd2
    exact_mod_cast h
  have h3K : (3 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p 3 hdvd3
    exact_mod_cast h
  haveI : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).IsElliptic :=
    ⟨(inferInstance : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic).isUnit⟩
  exact card_three_torsion h2K h3K _

end Imscribing.Millennium.BSDThreeTorsion
