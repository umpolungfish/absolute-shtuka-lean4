import Imscribing.Millennium.BSD_W11a1_FunField
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Frobenius degree of the W11a1 function field (Stage 1 core)

Over a field `K` of characteristic `p ≠ 2`, with function field
`F = QExt (fw K) = K(x)[y]/(y² + y − (x³ − x²))`, we prove:

* `tauF`, the conjugation `y ↦ −y − 1` fixing `K(x)`;
* the `y`-coefficient of `y ^ p` in `F` is nonzero;
* `x ∉ K(x ^ p)`;
* `[F : K(x ^ p, y ^ p)] = p`, i.e. `deg Φ = p`.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open Polynomial IntermediateField

section Elems

variable {K : Type*} [Field K]

/-- The element `y` of the function field `K(x)[y]/(y² + y − (x³ − x²))`. -/
noncomputable def fyF (K : Type*) [Field K] : QExt (fw K) :=
  ((0, 1) : RatFunc K × RatFunc K)

/-- The embedding `K(x) ↪ K(x, y)`, `u ↦ u`. -/
noncomputable def embF (K : Type*) [Field K] : RatFunc K →+* QExt (fw K) where
  toFun u := ((u, 0) : RatFunc K × RatFunc K)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro a b; ext <;> simp
  map_mul' := by
    intro a b
    ext <;> simp [QExt.mul_fst, QExt.mul_snd]

@[simp] lemma embF_apply {K : Type*} [Field K] (u : RatFunc K) :
    embF K u = ((u, 0) : RatFunc K × RatFunc K) := rfl

lemma embF_injective {K : Type*} [Field K] : Function.Injective (embF K) := by
  intro a b h
  have h1 := congrArg (fun z : QExt (fw K) => (z : RatFunc K × RatFunc K).1) h
  simpa using h1

lemma embF_fst {K : Type*} [Field K] (u : RatFunc K) :
    ((embF K u : QExt (fw K)) : RatFunc K × RatFunc K).1 = u := rfl

lemma embF_snd {K : Type*} [Field K] (u : RatFunc K) :
    ((embF K u : QExt (fw K)) : RatFunc K × RatFunc K).2 = 0 := rfl

lemma fyF_sq_add (K : Type*) [Field K] :
    fyF K ^ 2 + fyF K = embF K (fw K) := by
  rw [pow_two]
  ext <;> simp [fyF, embF]

lemma sub_fst (a b : QExt (fw K)) :
    ((a - b : QExt (fw K)) : RatFunc K × RatFunc K).1
      = (a : RatFunc K × RatFunc K).1 - (b : RatFunc K × RatFunc K).1 := rfl

lemma sub_snd (a b : QExt (fw K)) :
    ((a - b : QExt (fw K)) : RatFunc K × RatFunc K).2
      = (a : RatFunc K × RatFunc K).2 - (b : RatFunc K × RatFunc K).2 := rfl

lemma fyF_fst (K : Type*) [Field K] :
    ((fyF K : QExt (fw K)) : RatFunc K × RatFunc K).1 = 0 := rfl

lemma fyF_snd (K : Type*) [Field K] :
    ((fyF K : QExt (fw K)) : RatFunc K × RatFunc K).2 = 1 := rfl

lemma negQ_fst (a : QExt (fw K)) :
    ((-a : QExt (fw K)) : RatFunc K × RatFunc K).1
      = -(a : RatFunc K × RatFunc K).1 := rfl

lemma negQ_snd (a : QExt (fw K)) :
    ((-a : QExt (fw K)) : RatFunc K × RatFunc K).2
      = -(a : RatFunc K × RatFunc K).2 := rfl

lemma oneQ_fst (K : Type*) [Field K] :
    ((1 : QExt (fw K)) : RatFunc K × RatFunc K).1 = 1 := rfl

lemma oneQ_snd (K : Type*) [Field K] :
    ((1 : QExt (fw K)) : RatFunc K × RatFunc K).2 = 0 := rfl

end Elems

section Instances

variable {K : Type*} [Field K] {p : ℕ} [hpr : Fact (Nat.Prime p)] [CharP K p]

lemma algebraMap_K_ratFunc_eq (c : K) :
    algebraMap K (RatFunc K) c = algebraMap (Polynomial K) (RatFunc K) (C c) := by
  rw [RatFunc.algebraMap_apply, Polynomial.C_eq_algebraMap]
  simp

lemma algebraMap_K_ratFunc_injective :
    Function.Injective (algebraMap K (RatFunc K)) := by
  intro a b h
  rw [algebraMap_K_ratFunc_eq, algebraMap_K_ratFunc_eq] at h
  exact Polynomial.C_injective (RatFunc.algebraMap_injective K h)

/-- The `K`-algebra structure on the function field, via `K(x) ↪ K(x, y)`. -/
noncomputable instance instAlgebraKF : Algebra K (QExt (fw K)) :=
  RingHom.toAlgebra ((embF K).comp (algebraMap K (RatFunc K)))

lemma embF_comp_algebraMap_injective :
    Function.Injective ((embF K).comp (algebraMap K (RatFunc K))) := by
  intro a b h
  exact algebraMap_K_ratFunc_injective (embF_injective h)

instance instCharP_QExt_fw : CharP (QExt (fw K)) p :=
  charP_of_injective_ringHom embF_comp_algebraMap_injective p

instance instCharP_RatFunc : CharP (RatFunc K) p :=
  charP_of_injective_ringHom algebraMap_K_ratFunc_injective p

end Instances

section Tau

variable {K : Type*} [Field K]

/-- The conjugation `u + v·y ↦ (u − v) − v·y` of `QExt (fw K)`, i.e. `y ↦ −y − 1`. -/
noncomputable def tauFun (K : Type*) [Field K] (z : QExt (fw K)) : QExt (fw K) :=
  (((z : RatFunc K × RatFunc K).1 - (z : RatFunc K × RatFunc K).2,
    -(z : RatFunc K × RatFunc K).2) : RatFunc K × RatFunc K)

/-- Conjugation as a ring homomorphism. -/
noncomputable def tauF (K : Type*) [Field K] : QExt (fw K) →+* QExt (fw K) where
  toFun := tauFun K
  map_zero' := by ext <;> simp [tauFun]
  map_one' := by ext <;> simp [tauFun]
  map_add' := by
    intro a b
    ext <;> simp [tauFun] <;> ring
  map_mul' := by
    intro a b
    ext <;> simp [tauFun, QExt.mul_fst, QExt.mul_snd] <;> ring

lemma tauF_fst (z : QExt (fw K)) :
    ((tauF K z : QExt (fw K)) : RatFunc K × RatFunc K).1
      = (z : RatFunc K × RatFunc K).1 - (z : RatFunc K × RatFunc K).2 := rfl

lemma tauF_snd (z : QExt (fw K)) :
    ((tauF K z : QExt (fw K)) : RatFunc K × RatFunc K).2
      = -((z : RatFunc K × RatFunc K).2) := rfl

lemma tauF_embF (u : RatFunc K) : tauF K (embF K u) = embF K u := by
  ext
  · rw [tauF_fst, embF_fst, embF_snd, sub_zero]
  · rw [tauF_snd, embF_snd, neg_zero]

lemma tauF_fyF : tauF K (fyF K) = -fyF K - 1 := by
  ext
  · rw [tauF_fst, fyF_fst, fyF_snd, sub_fst, negQ_fst, oneQ_fst, fyF_fst]
    ring
  · rw [tauF_snd, fyF_snd, sub_snd, negQ_snd, oneQ_snd, fyF_snd]
    ring

end Tau

section CharLemmas

variable {p : ℕ}

lemma neg_one_pow_char {R : Type*} [CommRing R] [ExpChar R p] : (-1 : R) ^ p = -1 := by
  have h := add_pow_expChar (-1 : R) (1 : R) p
  rw [show (-1 : R) + 1 = 0 from by ring, zero_pow (expChar_ne_zero (R := R) p), one_pow] at h
  linear_combination h.symm

lemma neg_pow_char {R : Type*} [CommRing R] [ExpChar R p] (a : R) : (-a) ^ p = -(a ^ p) := by
  rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_char, neg_one_mul]

lemma sub_pow_char {R : Type*} [CommRing R] [ExpChar R p] (a b : R) :
    (a - b) ^ p = a ^ p - b ^ p := by
  rw [sub_eq_add_neg, add_pow_expChar, neg_pow_char, sub_eq_add_neg]

lemma frob_inj_char {R : Type*} [CommRing R] [IsDomain R] [ExpChar R p] {a b : R}
    (h : a ^ p = b ^ p) : a = b := by
  have h1 : (a - b) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (expChar_ne_zero (R := R) p)).mp h1)

end CharLemmas

section YCoeff

variable {K : Type*} [Field K] {p : ℕ} [hpr : Fact (Nat.Prime p)] [CharP K p]

lemma two_ne_zero_of_char (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro hc
  have hc2 : ((2 : ℕ) : K) = 0 := by simpa using hc
  rw [CharP.cast_eq_zero_iff K p 2] at hc2
  have h1 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hc2
  have h2 : 2 ≤ p := hpr.out.two_le
  exact hp2 (by omega)

/-- The `y`-coefficient of `y ^ p` in the function field is nonzero. -/
lemma snd_fy_pow_p_ne_zero (hp2 : p ≠ 2) :
    ((fyF K ^ p : QExt (fw K)) : RatFunc K × RatFunc K).2 ≠ 0 := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_char hp2
  have h2R : (2 : RatFunc K) ≠ 0 := by
    have he : (algebraMap K (RatFunc K) (2 : K)) = (2 : RatFunc K) := map_natCast _ 2
    rw [← he]
    intro hc
    exact h2K (algebraMap_K_ratFunc_injective (by rw [map_zero]; exact hc))
  intro h0
  set z : QExt (fw K) := fyF K ^ p with hz
  have hzemb : z = embF K ((z : RatFunc K × RatFunc K).1) := by
    ext
    · rfl
    · rw [embF_snd]
      exact h0
  have h2 : tauF K z = z := by rw [hzemb, tauF_embF]
  have h3 : tauF K (fyF K ^ p) = -(fyF K ^ p) - 1 := by
    rw [map_pow, tauF_fyF]
    have e1 : (-fyF K - 1 : QExt (fw K)) = -(fyF K + 1) := by ring
    rw [e1, neg_pow_char, add_pow_char]
    ring
  have h4 : z + z + 1 = 0 := by
    have e := h3
    rw [← hz] at e
    rw [h2] at e
    linear_combination e
  have h5 : ((z : RatFunc K × RatFunc K).1 : RatFunc K)
      + (z : RatFunc K × RatFunc K).1 + 1 = 0 := by
    have := congrArg (fun w : QExt (fw K) => (w : RatFunc K × RatFunc K).1) h4
    simpa using this
  have h6 : ((z : RatFunc K × RatFunc K).1 : RatFunc K) = -1/2 := by
    have key : (2 : RatFunc K) * (z : RatFunc K × RatFunc K).1 = -1 := by
      linear_combination h5
    have hne : (2 : RatFunc K) ≠ 0 := h2R
    calc (z : RatFunc K × RatFunc K).1
        = (2 : RatFunc K)⁻¹ * ((2 : RatFunc K) * (z : RatFunc K × RatFunc K).1) :=
          (inv_mul_cancel_left₀ hne _).symm
      _ = (2 : RatFunc K)⁻¹ * (-1) := by rw [key]
      _ = -1/2 := by rw [neg_div, one_div, mul_neg_one]
  have e2 : ((-1/2 : RatFunc K) ^ p : RatFunc K) = -1/2 := by
    rw [show (-1/2 : RatFunc K) = -(1/2) from by ring, neg_pow_char, div_pow]
    have h22 : (2 : RatFunc K) ^ p = 2 := by
      have e4 : (2 : RatFunc K) = (1 + 1 : RatFunc K) := by norm_num
      rw [e4, add_pow_char]
      norm_num
    norm_num [h22]
  have h7 : fyF K ^ p = (embF K (-1/2 : RatFunc K)) ^ p := by
    rw [← hz, hzemb, h6, ← map_pow, e2]
  have h8 : fyF K = embF K (-1/2 : RatFunc K) := frob_inj_char h7
  apply fw_no_root K (-1/2 : RatFunc K)
  have h9 := fyF_sq_add K
  rw [h8] at h9
  have h10 : (((-1/2 : RatFunc K) ^ 2 + (-1/2 : RatFunc K) : RatFunc K)) = fw K := by
    apply embF_injective
    have e : embF K ((-1/2 : RatFunc K) ^ 2 + (-1/2 : RatFunc K))
        = (embF K (-1/2 : RatFunc K)) ^ 2 + embF K (-1/2 : RatFunc K) := by
      rw [map_add, map_pow]
    rw [e, h9]
  exact h10

end YCoeff

section Frob

/-- The ring hom `K[X] →+* K(x)`, `f ↦ f(x ^ p)`, underlying the Frobenius pullback. -/
noncomputable def phiF (K : Type*) [Field K] (p : ℕ) : Polynomial K →+* RatFunc K :=
  Polynomial.eval₂RingHom (algebraMap K (RatFunc K)) (fx K ^ p)

lemma phiF_eq_expand (K : Type*) [Field K] (p : ℕ) (_hp0 : 0 < p) (f : Polynomial K) :
    phiF K p f = algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p f) := by
  have hA : (algebraMap (Polynomial K) (RatFunc K)).comp
      (Polynomial.C : K →+* Polynomial K) = algebraMap K (RatFunc K) := by
    ext c
    exact (algebraMap_K_ratFunc_eq c).symm
  have h1 : (algebraMap (Polynomial K) (RatFunc K))
        (Polynomial.eval₂ (Polynomial.C) (X ^ p : Polynomial K) f)
      = Polynomial.eval₂ ((algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.C))
          (algebraMap (Polynomial K) (RatFunc K) (X ^ p : Polynomial K)) f :=
    Polynomial.hom_eval₂ _ _ _ _
  have h2 : algebraMap (Polynomial K) (RatFunc K) (X ^ p : Polynomial K) = fx K ^ p := by
    rw [map_pow]; rfl
  rw [hA, h2] at h1
  show Polynomial.eval₂ (algebraMap K (RatFunc K)) (fx K ^ p) f
      = algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.eval₂ (Polynomial.C) (X ^ p : Polynomial K) f)
  exact h1.symm

lemma phiF_injective (K : Type*) [Field K] (p : ℕ) (hp0 : 0 < p) :
    Function.Injective (phiF K p) := by
  intro a b h
  rw [phiF_eq_expand K p hp0, phiF_eq_expand K p hp0] at h
  exact Polynomial.expand_injective hp0 (RatFunc.algebraMap_injective K h)

/-- The Frobenius pullback `sigmaF` on `K(x)`: the embedding over which `K(x)/K(x^p)`
is the degree-`p` extension. -/
noncomputable def sigmaF (K : Type*) [Field K] (p : ℕ) [hpr : Fact (Nat.Prime p)] :
    RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (K := RatFunc K) (L := RatFunc K) (phiF_injective K p hpr.out.pos)

lemma sigmaF_algebraMap (K : Type*) [Field K] (p : ℕ) [hpr : Fact (Nat.Prime p)]
    (f : Polynomial K) :
    sigmaF K p (algebraMap (Polynomial K) (RatFunc K) f)
      = algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K p f) :=
  (IsFractionRing.lift_algebraMap (phiF_injective K p hpr.out.pos) f).trans
    (phiF_eq_expand K p hpr.out.pos f)

lemma sigmaF_fx (K : Type*) [Field K] (p : ℕ) [hpr : Fact (Nat.Prime p)] :
    sigmaF K p (fx K) = fx K ^ p := by
  have h := sigmaF_algebraMap K p (X : Polynomial K)
  show sigmaF K p (algebraMap (Polynomial K) (RatFunc K) (X : Polynomial K)) = _
  rw [h, Polynomial.expand_X, map_pow]
  rfl

lemma fx_not_mem_fieldRange_sigmaF (K : Type*) [Field K] (p : ℕ)
    [hpr : Fact (Nat.Prime p)] : fx K ∉ RingHom.fieldRange (sigmaF K p) := by
  intro h
  obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp h
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
  have hp0 : 0 < p := hpr.out.pos
  have hAdne : sigmaF K p (algebraMap (Polynomial K) (RatFunc K) d) ≠ 0 := by
    rw [sigmaF_algebraMap K p]
    refine RatFunc.algebraMap_ne_zero ?_
    rw [Ne, Polynomial.expand_eq_zero hp0]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdiv : sigmaF K p (algebraMap (Polynomial K) (RatFunc K) n)
      / sigmaF K p (algebraMap (Polynomial K) (RatFunc K) d) = fx K := by
    rw [← map_div₀, hnd, hr]
  have h3 : sigmaF K p (algebraMap (Polynomial K) (RatFunc K) n)
      = fx K * sigmaF K p (algebraMap (Polynomial K) (RatFunc K) d) :=
    (div_eq_iff hAdne).mp hdiv
  have hfx : fx K = algebraMap (Polynomial K) (RatFunc K) (X : Polynomial K) := rfl
  rw [sigmaF_algebraMap K p, sigmaF_algebraMap K p, hfx, ← map_mul] at h3
  have h5 : Polynomial.expand K p n = (X : Polynomial K) * Polynomial.expand K p d :=
    RatFunc.algebraMap_injective K h3
  have h6 : ∀ j : ℕ, d.coeff j = 0 := by
    intro j
    have e := congrArg (fun q : Polynomial K => Polynomial.coeff q (p * j + 1)) h5
    dsimp only at e
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_expand hp0,
      Polynomial.coeff_expand hp0] at e
    have hdvd : ¬ (p ∣ p * j + 1) := by
      intro hc
      have h9 : p ∣ 1 := by
        have h8 := Nat.dvd_sub hc (Nat.dvd_mul_right p j)
        rwa [Nat.add_sub_cancel_left] at h8
      have h10 : p = 1 := Nat.dvd_one.mp h9
      have h2p := hpr.out.two_le
      omega
    rw [if_neg hdvd, if_pos (Nat.dvd_mul_right p j), Nat.mul_div_cancel_left _ hp0] at e
    exact e.symm
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    (Polynomial.ext fun j => by rw [h6 j, Polynomial.coeff_zero])

end Frob


section Degree

variable (K : Type*) [Field K] (p : ℕ) [hpr : Fact (Nat.Prime p)] [CharP K p]

/-- The subfield `K(x ^ p)` of the function field. -/
noncomputable def EFrob : IntermediateField K (QExt (fw K)) :=
  IntermediateField.adjoin K {embF K (fx K ^ p)}

instance instCharP_EFrob : CharP ↥(EFrob K p) p :=
  Subfield.charP (EFrob K p).toSubfield p

lemma aeval_embF (t : RatFunc K) (r : Polynomial K) :
    aeval (embF K t) r = embF K (Polynomial.eval₂ (algebraMap K (RatFunc K)) t r) := by
  show Polynomial.eval₂ (algebraMap K (QExt (fw K))) (embF K t) r = _
  rw [show algebraMap K (QExt (fw K))
      = (embF K).comp (algebraMap K (RatFunc K)) from rfl]
  exact (Polynomial.hom_eval₂ r (algebraMap K (RatFunc K)) (embF K) t).symm

lemma aeval_embF_mem (t : RatFunc K) (r : Polynomial K) :
    aeval (embF K t) r ∈ RingHom.fieldRange (embF K) := by
  rw [aeval_embF]
  exact RingHom.mem_fieldRange_self (embF K) _

omit hpr [CharP K p] in
lemma EFrob_subset_fieldRange_embF :
    ∀ z ∈ EFrob K p, z ∈ RingHom.fieldRange (embF K) := by
  intro z hz
  obtain ⟨r, s, hz'⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz
  by_cases hs0 : aeval (embF K (fx K ^ p)) s = 0
  · rw [hz', hs0, div_zero]
    exact Subfield.zero_mem _
  · rw [hz']
    exact Subfield.div_mem (RingHom.fieldRange (embF K)) (aeval_embF_mem K (fx K ^ p) r)
      (aeval_embF_mem K (fx K ^ p) s)

lemma adjoin_singleton_subset_fieldRange_embF {K : Type*} [Field K]
    (S : IntermediateField K (QExt (fw K)))
    (hS : ∀ z ∈ S, z ∈ RingHom.fieldRange (embF K)) (t : RatFunc K) :
    ∀ z ∈ IntermediateField.adjoin S {embF K t}, z ∈ RingHom.fieldRange (embF K) := by
  intro z hz
  obtain ⟨r, s, hz'⟩ := (IntermediateField.mem_adjoin_simple_iff S z).mp hz
  have hgen : embF K t ∈ RingHom.fieldRange (embF K) :=
    RingHom.mem_fieldRange_self (embF K) t
  have hpow : ∀ i : ℕ, (embF K t) ^ i ∈ RingHom.fieldRange (embF K) :=
    fun i => Subfield.pow_mem (RingHom.fieldRange (embF K)) hgen i
  have hae : ∀ q : Polynomial ↥S, Polynomial.eval₂ (algebraMap ↥S (QExt (fw K))) (embF K t) q
      ∈ RingHom.fieldRange (embF K) := by
    intro q
    have hco : ∀ i : ℕ, (algebraMap ↥S (QExt (fw K)) (Polynomial.coeff q i))
        * (embF K t) ^ i ∈ RingHom.fieldRange (embF K) := by
      intro i
      refine Subfield.mul_mem (RingHom.fieldRange (embF K)) ?_ (hpow i)
      have hc : ((Polynomial.coeff q i : ↥S) : QExt (fw K)) ∈ S := (Polynomial.coeff q i).2
      rw [show algebraMap ↥S (QExt (fw K)) (Polynomial.coeff q i)
          = ((Polynomial.coeff q i : ↥S) : QExt (fw K)) from rfl]
      exact hS _ hc
    rw [Polynomial.eval₂_eq_sum_range]
    exact Subfield.sum_mem (RingHom.fieldRange (embF K)) (fun i _ => hco i)
  rw [hz']
  exact Subfield.div_mem (RingHom.fieldRange (embF K)) (hae r)
    ((show aeval (embF K t) s = Polynomial.eval₂ (algebraMap ↥S (QExt (fw K))) (embF K t) s
      from rfl) ▸ hae s)

/-- The intermediate field `K(x ^ p, x) = K(x)`. -/
noncomputable def EFrobX : IntermediateField ↥(EFrob K p) (QExt (fw K)) :=
  IntermediateField.adjoin (EFrob K p) {embF K (fx K)}

omit hpr [CharP K p] in
lemma EFrobX_subset_fieldRange_embF :
    ∀ z ∈ EFrobX K p, z ∈ RingHom.fieldRange (embF K) :=
  adjoin_singleton_subset_fieldRange_embF (EFrob K p)
    (EFrob_subset_fieldRange_embF K p) (fx K)

omit [CharP K p] in
lemma fx_not_mem_EFrob : embF K (fx K) ∉ EFrob K p := by
  intro hz
  obtain ⟨r, s, hz'⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp hz
  have heF : ∀ q : Polynomial K,
      embF K (eval₂ (algebraMap K (RatFunc K)) (fx K ^ p) q) = embF K (phiF K p q) :=
    fun q => rfl
  rw [aeval_embF K (fx K ^ p) r, aeval_embF K (fx K ^ p) s, heF r, heF s] at hz'
  refine fx_not_mem_fieldRange_sigmaF K p (RingHom.mem_fieldRange.mpr
    ⟨algebraMap (Polynomial K) (RatFunc K) r
      / algebraMap (Polynomial K) (RatFunc K) s, ?_⟩)
  apply embF_injective
  rw [map_div₀ (sigmaF K p), sigmaF_algebraMap K p r, sigmaF_algebraMap K p s,
    ← phiF_eq_expand K p hpr.out.pos r, ← phiF_eq_expand K p hpr.out.pos s,
    map_div₀ (embF K), hz']

omit hpr [CharP K p] in
lemma fyF_not_mem_EFrobX : fyF K ∉ EFrobX K p := by
  intro hz
  obtain ⟨u, hu⟩ := RingHom.mem_fieldRange.mp
    (EFrobX_subset_fieldRange_embF K p (fyF K) hz)
  have h4 : ((fyF K : QExt (fw K)) : RatFunc K × RatFunc K).2 = 0 := by
    rw [← hu, embF_snd]
  rw [fyF_snd] at h4
  exact one_ne_zero h4

lemma fw_eq_fx : fw K = fx K ^ 3 - fx K ^ 2 := by
  show algebraMap (Polynomial K) (RatFunc K) ((X : Polynomial K) ^ 3 - (X : Polynomial K) ^ 2)
    = (algebraMap (Polynomial K) (RatFunc K) (X : Polynomial K)) ^ 3
      - (algebraMap (Polynomial K) (RatFunc K) (X : Polynomial K)) ^ 2
  rw [map_sub, ← map_pow, ← map_pow]

omit hpr [CharP K p] in
lemma embF_fw_mem_EFrobX : embF K (fw K) ∈ EFrobX K p := by
  have hgen : (embF K (fx K)) ∈ (EFrobX K p).toSubfield :=
    (IntermediateField.mem_toSubfield _ _).mpr
      (IntermediateField.mem_adjoin_simple_self (↥(EFrob K p)) (embF K (fx K)))
  have h3 : (embF K (fx K)) ^ 3 ∈ EFrobX K p :=
    (IntermediateField.mem_toSubfield _ _).mp
      (Subfield.pow_mem (EFrobX K p).toSubfield hgen 3)
  have h2 : (embF K (fx K)) ^ 2 ∈ EFrobX K p :=
    (IntermediateField.mem_toSubfield _ _).mp
      (Subfield.pow_mem (EFrobX K p).toSubfield hgen 2)
  have hsub := IntermediateField.sub_mem (EFrobX K p) h3 h2
  have he : embF K (fw K) = (embF K (fx K)) ^ 3 - (embF K (fx K)) ^ 2 := by
    rw [congrArg (embF K) (fw_eq_fx K), map_sub, map_pow, map_pow]
  rw [he]
  exact hsub

lemma algebraMap_poly_eq_eval₂F (q : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) q
      = Polynomial.eval₂ (algebraMap K (RatFunc K)) (fx K) q := by
  have h := Polynomial.ringHom_ext
    (f := algebraMap (Polynomial K) (RatFunc K))
    (g := Polynomial.eval₂RingHom (algebraMap K (RatFunc K)) (fx K))
    (fun c => by
      show algebraMap (Polynomial K) (RatFunc K) (C c)
        = Polynomial.eval₂ (algebraMap K (RatFunc K)) (fx K) (C c)
      rw [Polynomial.eval₂_C]
      exact (algebraMap_K_ratFunc_eq c).symm)
    (by
      show algebraMap (Polynomial K) (RatFunc K) X
        = Polynomial.eval₂ (algebraMap K (RatFunc K)) (fx K) X
      rw [Polynomial.eval₂_X]
      rfl)
  exact congrArg (fun F : Polynomial K →+* RatFunc K => F q) h

omit hpr [CharP K p] in
lemma aeval_map_algebraMap_embF (q : Polynomial K) :
    aeval (embF K (fx K)) (q.map (algebraMap K ↥(EFrob K p)))
      = embF K (algebraMap (Polynomial K) (RatFunc K) q) := by
  have hr : embF K (algebraMap (Polynomial K) (RatFunc K) q)
      = Polynomial.eval₂ (algebraMap K (QExt (fw K))) (embF K (fx K)) q := by
    rw [show algebraMap K (QExt (fw K))
        = (embF K).comp (algebraMap K (RatFunc K)) from rfl,
      algebraMap_poly_eq_eval₂F K q]
    exact Polynomial.hom_eval₂ q (algebraMap K (RatFunc K)) (embF K) (fx K)
  rw [hr]
  show Polynomial.eval₂ (algebraMap ↥(EFrob K p) (QExt (fw K))) (embF K (fx K))
      (q.map (algebraMap K ↥(EFrob K p))) = _
  rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq K ↥(EFrob K p) (QExt (fw K))]

omit hpr [CharP K p] in
lemma fieldRange_embF_subset_EFrobX (u : RatFunc K) : embF K u ∈ EFrobX K p := by
  obtain ⟨n, d, hd, hud⟩ := IsFractionRing.div_surjective (A := Polynomial K) u
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hAd0 : algebraMap (Polynomial K) (RatFunc K) d ≠ 0 :=
    RatFunc.algebraMap_ne_zero hd0
  refine (IntermediateField.mem_adjoin_simple_iff (↥(EFrob K p)) _).mpr
    ⟨n.map (algebraMap K ↥(EFrob K p)), d.map (algebraMap K ↥(EFrob K p)), ?_⟩
  rw [aeval_map_algebraMap_embF, aeval_map_algebraMap_embF, ← hud, map_div₀ (embF K)]

/-- Every element of the function field is `a + b·y` with `a, b ∈ K(x)`. -/
lemma QExt_decompose (z : QExt (fw K)) :
    z = embF K z.1 + (embF K z.2) * fyF K := by
  ext <;> simp [QExt.add_fst, QExt.add_snd, QExt.mul_fst, QExt.mul_snd,
    fyF_fst, fyF_snd]

set_option synthInstance.maxHeartbeats 2000000 in
omit hpr [CharP K p] in
lemma mem_adjoin_EFrobX_fyF (z : QExt (fw K)) :
    z ∈ IntermediateField.adjoin ↥(EFrobX K p) {fyF K} := by
  rw [IntermediateField.mem_adjoin_simple_iff ↥(EFrobX K p) z]
  have h1 : embF K z.1 ∈ EFrobX K p := fieldRange_embF_subset_EFrobX K p z.1
  have h2 : embF K z.2 ∈ EFrobX K p := fieldRange_embF_subset_EFrobX K p z.2
  refine ⟨Polynomial.C (⟨embF K z.2, h2⟩ : ↥(EFrobX K p)) * Polynomial.X
      + Polynomial.C (⟨embF K z.1, h1⟩ : ↥(EFrobX K p)), 1, ?_⟩
  rw [map_add (aeval (fyF K)), map_mul (aeval (fyF K)), aeval_X, aeval_C, aeval_C, aeval_one,
    div_one,
    show (algebraMap ↥(EFrobX K p) (QExt (fw K))) (⟨embF K z.2, h2⟩ : ↥(EFrobX K p))
      = embF K z.2 from rfl,
    show (algebraMap ↥(EFrobX K p) (QExt (fw K))) (⟨embF K z.1, h1⟩ : ↥(EFrobX K p))
      = embF K z.1 from rfl]
  rw [add_comm (embF K z.2 * fyF K) (embF K z.1)]
  exact QExt_decompose K z

omit hpr [CharP K p] in
lemma adjoin_EFrobX_fyF_eq_top :
    IntermediateField.adjoin ↥(EFrobX K p) {fyF K} = ⊤ := by
  have hle : (⊤ : IntermediateField ↥(EFrobX K p) (QExt (fw K))) ≤
      IntermediateField.adjoin ↥(EFrobX K p) {fyF K} := by
    intro z _
    exact mem_adjoin_EFrobX_fyF K p z
  exact top_le_iff.mp hle

/-- Generic degree-two adjoin: if `z² + z = c` with `c` in the base and `z` not in the
base, then `[base⟮z⟯ : base] = 2`. -/
lemma finrank_adjoin_sq_eq_two {L E : Type*} [Field L] [Field E] [Algebra L E]
    (z c : E) (hzc : z ^ 2 + z = c) (hmem : c ∈ Set.range (algebraMap L E))
    (hnot : z ∉ Set.range (algebraMap L E)) :
    Module.finrank L (IntermediateField.adjoin L {z}) = 2 := by
  obtain ⟨a, ha⟩ := hmem
  have hd2 : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_C,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  have hm : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a).Monic := by
    show Polynomial.leadingCoeff (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a) = 1
    rw [show Polynomial.leadingCoeff (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a)
        = Polynomial.coeff (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a)
          (Polynomial.natDegree (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a))
        from rfl, hd2]
    simp [Polynomial.coeff_sub, Polynomial.coeff_X]
  have hz0 : Polynomial.eval₂ (algebraMap L E) z
      (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, ha, hzc, sub_self]
  have hint : IsIntegral L z :=
    ⟨Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a, hm, hz0⟩
  have hdvd : minpoly L z ∣ (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a) :=
    minpoly.dvd L z hz0
  have hpoly0 : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a) ≠ 0 := by
    intro hc
    have h1 : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a).coeff 2 = 1 := by
      simp [Polynomial.coeff_sub, Polynomial.coeff_X]
    rw [hc, Polynomial.coeff_zero] at h1
    exact one_ne_zero h1.symm
  have hle := Polynomial.natDegree_le_of_dvd hdvd hpoly0
  have hfr : Module.finrank L (IntermediateField.adjoin L {z})
      = (minpoly L z).natDegree := IntermediateField.adjoin.finrank hint
  have hne1 : (minpoly L z).natDegree ≠ 1 := by
    intro hc
    rw [hc] at hfr
    exact hnot (IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp hfr))
  have hne0 : (minpoly L z).natDegree ≠ 0 :=
    Nat.ne_of_gt (minpoly.natDegree_pos hint)
  omega

omit hpr [CharP K p] in
lemma finrank_EFrobX_adjoin_fyF :
    Module.finrank ↥(EFrobX K p)
      (IntermediateField.adjoin ↥(EFrobX K p) {fyF K}) = 2 := by
  refine finrank_adjoin_sq_eq_two (L := ↥(EFrobX K p)) (z := fyF K)
    (c := embF K (fw K)) ?_ ?_ ?_
  · exact fyF_sq_add K
  · refine ⟨⟨embF K (fw K), embF_fw_mem_EFrobX K p⟩, rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    exact fyF_not_mem_EFrobX K p (ha ▸ a.2)

lemma finrank_top_coe {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
  LinearEquiv.finrank_eq (Subalgebra.topEquiv (R := K) (A := L) :
    (⊤ : Subalgebra K L) ≃ₗ[K] L)

omit hpr [CharP K p] in
lemma finrank_EFrobX_F : Module.finrank ↥(EFrobX K p) (QExt (fw K)) = 2 := by
  have h2 := finrank_EFrobX_adjoin_fyF K p
  rw [adjoin_EFrobX_fyF_eq_top] at h2
  have h3 := finrank_top_coe (K := ↥(EFrobX K p)) (L := QExt (fw K))
  rw [← h3]
  exact h2

lemma finrank_EFrobX_EFrob : Module.finrank ↥(EFrob K p) ↥(EFrobX K p) = p := by
  set c₀ : ↥(EFrob K p) := ⟨embF K (fx K ^ p),
    IntermediateField.mem_adjoin_simple_self K (embF K (fx K ^ p))⟩ with hc₀
  have hint2 : Polynomial.eval₂ (algebraMap ↥(EFrob K p) (QExt (fw K))) (embF K (fx K))
      (Polynomial.X ^ p - Polynomial.C c₀) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C,
      show (algebraMap ↥(EFrob K p) (QExt (fw K))) c₀ = embF K (fx K ^ p) from rfl,
      ← map_pow, sub_self]
  have hint : IsIntegral ↥(EFrob K p) (embF K (fx K)) :=
    ⟨Polynomial.X ^ p - Polynomial.C c₀,
      Polynomial.monic_X_pow_sub_C _ (by have := hpr.out.pos; omega), hint2⟩
  have hfd : FiniteDimensional ↥(EFrob K p) ↥(EFrobX K p) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Fact p.Prime := hpr
  haveI : CharP ↥(EFrob K p) p :=
    charP_of_injective_algebraMap (algebraMap K ↥(EFrob K p)).injective p
  haveI hpi : IsPurelyInseparable ↥(EFrob K p) ↥(EFrobX K p) := by
    show IsPurelyInseparable ↥(EFrob K p)
      ↥(IntermediateField.adjoin ↥(EFrob K p) {embF K (fx K)})
    rw [IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem
      ↥(EFrob K p) (QExt (fw K)) p]
    refine ⟨1, ⟨embF K (fx K ^ p), IntermediateField.mem_adjoin_simple_self K _⟩, ?_⟩
    show (algebraMap ↥(EFrob K p) (QExt (fw K))) ⟨embF K (fx K ^ p), _⟩
      = (embF K (fx K)) ^ (p ^ 1)
    rw [show (algebraMap ↥(EFrob K p) (QExt (fw K))) ⟨embF K (fx K ^ p), _⟩
        = embF K (fx K ^ p) from rfl, ← map_pow, Nat.pow_one]
  obtain ⟨n, hn⟩ :=
    IsPurelyInseparable.finrank_eq_pow (F := ↥(EFrob K p)) (E := ↥(EFrobX K p)) p
  have hn1 : n ≠ 0 := by
    intro h0
    rw [h0, Nat.pow_zero] at hn
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
      ((IntermediateField.finrank_adjoin_simple_eq_one_iff).mp hn)
    exact fx_not_mem_EFrob K p (ha ▸ a.2)
  have hlow : p ≤ p ^ n := by
    have h2 := hpr.out.two_le
    have h9 : p ^ 1 ≤ p ^ n :=
      Nat.pow_le_pow_right (n := p) (by omega) (by omega)
    rwa [Nat.pow_one] at h9
  have hpoly0 : (Polynomial.X ^ p - Polynomial.C c₀) ≠ 0 := by
    have hp0 : p ≠ 0 := by have := hpr.out.two_le; omega
    intro hc
    have h1 : (Polynomial.X ^ p - Polynomial.C c₀).coeff p = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp [hp0]
    rw [hc, Polynomial.coeff_zero] at h1
    exact one_ne_zero h1.symm
  have hdeg : (Polynomial.X ^ p - Polynomial.C c₀).natDegree = p := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hnd : (minpoly ↥(EFrob K p) (embF K (fx K))).natDegree ≤ p := by
    have hd0 := Polynomial.natDegree_le_of_dvd
      (minpoly.dvd (↥(EFrob K p)) (embF K (fx K)) hint2) hpoly0
    rwa [hdeg] at hd0
  have hfr : Module.finrank ↥(EFrob K p) ↥(EFrobX K p)
      = (minpoly ↥(EFrob K p) (embF K (fx K))).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hun : p ^ n ≤ p := by
    rw [← hn, hfr]
    exact hnd
  exact hn.trans (Nat.le_antisymm hun hlow)

lemma fyF_pow_p_sq_add : (fyF K ^ p) ^ 2 + fyF K ^ p = embF K (fw K ^ p) := by
  have h1 : (fyF K ^ p) ^ 2 = (fyF K ^ 2) ^ p := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1, ← add_pow_expChar, fyF_sq_add K, map_pow]

lemma embF_fw_pow_mem_EFrob : embF K (fw K ^ p) ∈ EFrob K p := by
  have h3 : (embF K (fx K ^ p)) ^ 3 ∈ EFrob K p :=
    Subfield.pow_mem (EFrob K p).toSubfield
      (IntermediateField.mem_adjoin_simple_self K (embF K (fx K ^ p))) 3
  have h2 : (embF K (fx K ^ p)) ^ 2 ∈ EFrob K p :=
    Subfield.pow_mem (EFrob K p).toSubfield
      (IntermediateField.mem_adjoin_simple_self K (embF K (fx K ^ p))) 2
  have hsub := IntermediateField.sub_mem (EFrob K p) h3 h2
  have hfw : fw K ^ p = (fx K ^ p) ^ 3 - (fx K ^ p) ^ 2 := by
    rw [fw_eq_fx K, sub_pow_char,
      show (fx K ^ 3) ^ p = (fx K ^ p) ^ 3 from by rw [← pow_mul, ← pow_mul, mul_comm],
      show (fx K ^ 2) ^ p = (fx K ^ p) ^ 2 from by rw [← pow_mul, ← pow_mul, mul_comm]]
  have he : embF K (fw K ^ p) = (embF K (fx K ^ p)) ^ 3 - (embF K (fx K ^ p)) ^ 2 := by
    rw [congrArg (embF K) hfw, map_sub,
      map_pow (embF K) (fx K ^ p) 3, map_pow (embF K) (fx K ^ p) 2]
  rw [he]
  exact hsub

lemma fyF_pow_p_not_mem_EFrob (hp2 : p ≠ 2) : fyF K ^ p ∉ EFrob K p := by
  intro hz
  obtain ⟨u, hu⟩ := RingHom.mem_fieldRange.mp
    (EFrob_subset_fieldRange_embF K p (fyF K ^ p) hz)
  have h2 := congrArg (fun z : QExt (fw K) => (z : RatFunc K × RatFunc K).2) hu
  beta_reduce at h2
  rw [embF_snd] at h2
  exact snd_fy_pow_p_ne_zero hp2 h2.symm

/-- The intermediate field `K(x ^ p, y ^ p)`. -/
noncomputable def PhiStar : IntermediateField ↥(EFrob K p) (QExt (fw K)) :=
  IntermediateField.adjoin (EFrob K p) {fyF K ^ p}

lemma finrank_EFrob_PhiStar (hp2 : p ≠ 2) :
    Module.finrank ↥(EFrob K p) ↥(PhiStar K p) = 2 := by
  refine finrank_adjoin_sq_eq_two (L := ↥(EFrob K p)) (z := fyF K ^ p)
    (c := embF K (fw K ^ p)) ?_ ?_ ?_
  · exact fyF_pow_p_sq_add K p
  · refine ⟨⟨embF K (fw K ^ p), embF_fw_pow_mem_EFrob K p⟩, rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    exact fyF_pow_p_not_mem_EFrob K p hp2 (ha ▸ a.2)

/-- The main degree result: `[K(x, y) : K(x ^ p, y ^ p)] = p`, i.e. `deg Φ = p`. -/
lemma finrank_PhiStar_F (hp2 : p ≠ 2) :
    Module.finrank ↥(PhiStar K p) (QExt (fw K)) = p := by
  have hEFrobX : Module.finrank ↥(EFrob K p) ↥(EFrobX K p) = p := finrank_EFrobX_EFrob K p
  have hEFrobXF : Module.finrank ↥(EFrobX K p) (QExt (fw K)) = 2 := finrank_EFrobX_F K p
  have hPhi : Module.finrank ↥(EFrob K p) ↥(PhiStar K p) = 2 := finrank_EFrob_PhiStar K p hp2
  have t1 := Module.finrank_mul_finrank (F := ↥(EFrob K p)) (K := ↥(EFrobX K p))
    (A := QExt (fw K))
  have t2 := Module.finrank_mul_finrank (F := ↥(EFrob K p)) (K := ↥(PhiStar K p))
    (A := QExt (fw K))
  rw [hEFrobX, hEFrobXF] at t1
  rw [hPhi] at t2
  omega

end Degree

end Imscribing.Millennium.TrilatticeBSD
