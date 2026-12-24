import Imscribing.Millennium.BSD_W11a1_FunFieldFrob

/-!
# Function field Frobenius degree for a normalized cubic

Over a field `K` of characteristic `p ≠ 2`, let `F ∈ K[X]` be a cubic and
consider the function field `K(x)[y] / (y² − F(x))`, realized concretely as
pairs `(u, v) ∈ K(x) × K(x)` representing `u + v·y`.  The element `y` is not
in `K(x)` because `F` has odd degree, hence is not a square in `K(x)`.  We
prove `[K(x, y) : K(x^p, y^p)] = p`, the degree of the Frobenius pullback.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open Polynomial IntermediateField

section QFRing

variable {R : Type*} [CommRing R]

/-- The ring of `u + v·y` over `R` with `y² = w`, realized on `R × R`. -/
def QF (w : R) : Type _ := R × R

namespace QF

variable (w : R)

@[ext] lemma ext {z₁ z₂ : QF w} (h₁ : (z₁ : R × R).1 = (z₂ : R × R).1)
    (h₂ : (z₁ : R × R).2 = (z₂ : R × R).2) : z₁ = z₂ := Prod.ext h₁ h₂

instance : AddCommGroup (QF w) := inferInstanceAs (AddCommGroup (R × R))

instance : Module R (QF w) := inferInstanceAs (Module R (R × R))

@[simp] lemma add_fst (a b : QF w) :
    ((a + b : QF w) : R × R).1 = (a : R × R).1 + (b : R × R).1 := rfl

@[simp] lemma add_snd (a b : QF w) :
    ((a + b : QF w) : R × R).2 = (a : R × R).2 + (b : R × R).2 := rfl

@[simp] lemma neg_fst (a : QF w) :
    ((-a : QF w) : R × R).1 = -(a : R × R).1 := rfl

@[simp] lemma neg_snd (a : QF w) :
    ((-a : QF w) : R × R).2 = -(a : R × R).2 := rfl

/-- Multiplication: `(u₁ + v₁y)(u₂ + v₂y) = (u₁u₂ + w·v₁v₂) + (u₁v₂ + u₂v₁)y`. -/
def mulElt (a b : R × R) : R × R :=
  (a.1 * b.1 + w * a.2 * b.2, a.1 * b.2 + b.1 * a.2)

instance : Mul (QF w) := ⟨fun a b => mulElt w (a : R × R) (b : R × R)⟩

@[simp] lemma mul_fst (a b : QF w) :
    ((a * b : QF w) : R × R).1 = (a : R × R).1 * (b : R × R).1 + w * (a : R × R).2 * (b : R × R).2 :=
  rfl

@[simp] lemma mul_snd (a b : QF w) :
    ((a * b : QF w) : R × R).2 =
      (a : R × R).1 * (b : R × R).2 + (b : R × R).1 * (a : R × R).2 :=
  rfl

@[simp] lemma zero_fst : ((0 : QF w) : R × R).1 = 0 := rfl

@[simp] lemma zero_snd : ((0 : QF w) : R × R).2 = 0 := rfl

private def qpowAux {R : Type*} [CommRing R] (w : R) : ℕ → QF w → QF w
  | 0, _ => show QF w from (⟨1, 0⟩ : R × R)
  | n + 1, z => qpowAux w n z * z

instance : CommRing (QF w) where
  __ := inferInstanceAs (AddCommGroup (R × R))
  one := (⟨1, 0⟩ : R × R)
  zero_mul := by
    intro a; ext <;> simp only [mul_fst, mul_snd, add_fst, zero_fst, zero_snd] <;> ring
  mul_zero := by
    intro a; ext <;> simp only [mul_fst, mul_snd, add_fst, zero_fst, zero_snd] <;> ring
  one_mul := by
    intro a
    ext
    · show 1 * (a : R × R).1 + w * 0 * (a : R × R).2 = (a : R × R).1
      ring
    · show 1 * (a : R × R).2 + (a : R × R).1 * 0 = (a : R × R).2
      ring
  mul_one := by
    intro a
    ext
    · show (a : R × R).1 * 1 + w * (a : R × R).2 * 0 = (a : R × R).1
      ring
    · show (a : R × R).1 * 0 + 1 * (a : R × R).2 = (a : R × R).2
      ring
  mul_assoc := by
    intro a b c
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  mul_comm := by
    intro a b
    ext <;> simp only [mul_fst, mul_snd] <;> ring
  left_distrib := by
    intro a b c
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  right_distrib := by
    intro a b c
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  npow := qpowAux w
  npow_zero := by intros; rfl
  npow_succ := by intros; rfl

@[simp] lemma one_fst : ((1 : QF w) : R × R).1 = 1 := rfl

@[simp] lemma one_snd : ((1 : QF w) : R × R).2 = 0 := rfl

/-- The norm `u² − w·v²` of `u + v·y`. -/
def normElt (z : QF w) : R :=
  (z : R × R).1 * (z : R × R).1 - w * (z : R × R).2 * (z : R × R).2

end QF

end QFRing

section QFField

variable {R : Type*} [Field R]

namespace QF

lemma normElt_ne_zero {w : R} (hw : ∀ u : R, u * u ≠ w) (z : QF w) (hz : z ≠ 0) :
    QF.normElt w z ≠ 0 := by
  intro hN0
  by_cases hv : (z : R × R).2 = 0
  · have h1 : (z : R × R).1 * (z : R × R).1 = 0 := by
      simp only [QF.normElt, hv, mul_zero, sub_zero] at hN0
      exact hN0
    exact hz (Prod.ext (mul_self_eq_zero.mp h1) hv)
  · apply hw (-(z : R × R).1 / (z : R × R).2)
    simp only [QF.normElt] at hN0
    field_simp
    linear_combination hN0

/-- `QF w` is a field when `w` is not a square in `R`. -/
noncomputable def fieldOfNonsquare {w : R} (hw : ∀ u : R, u * u ≠ w) :
    Field (QF w) :=
  IsField.toField
    { exists_pair_ne := ⟨0, 1, fun h => (zero_ne_one (α := R)) (by
        simpa using congrArg (fun z : QF w => (z : R × R).1) h)⟩
      mul_comm := fun x y => mul_comm x y
      mul_inv_cancel := by
        intro a ha
        have hNne : QF.normElt w a ≠ 0 := QF.normElt_ne_zero hw a ha
        have hN : QF.normElt w a
            = (a : R × R).1 * (a : R × R).1 - w * (a : R × R).2 * (a : R × R).2 := rfl
        refine ⟨show QF w from ((QF.normElt w a)⁻¹ * (a : R × R).1,
          (QF.normElt w a)⁻¹ * -((a : R × R).2)), ?_⟩
        ext
        · simp only [QF.mul_fst, QF.one_fst]
          rw [show (a : R × R).1 * ((QF.normElt w a)⁻¹ * (a : R × R).1)
              + w * (a : R × R).2 * ((QF.normElt w a)⁻¹ * -((a : R × R).2))
              = (QF.normElt w a)⁻¹ * QF.normElt w a from by rw [hN]; ring]
          exact inv_mul_cancel₀ hNne
        · simp only [QF.mul_snd, QF.one_snd]
          ring }

end QF

end QFField

section Cubic

variable {K : Type*} [Field K] {F : Polynomial K} [Fact (F.natDegree = 3)]
  {p : ℕ} [hpr : Fact (Nat.Prime p)] [CharP K p]

/-- The cubic `F(x)` in `K(x)`. -/
noncomputable def wOfF (F : Polynomial K) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) F

lemma cubic_ne_zero (F : Polynomial K) [Fact (F.natDegree = 3)] : F ≠ 0 := by
  intro h
  have h3 : F.natDegree = 3 := Fact.out
  rw [h, Polynomial.natDegree_zero] at h3
  omega

/-- A cubic of odd degree is not a square in `K(x)`, by parity of polynomial
degree after clearing denominators. -/
lemma cubic_nonsquare (F : Polynomial K) [Fact (F.natDegree = 3)] :
    ∀ u : RatFunc K, u * u ≠ wOfF F := by
  intro u hu
  classical
  set a : Polynomial K := u.num with ha
  set b : Polynomial K := u.denom with hb
  have hb0 : b ≠ 0 := RatFunc.denom_ne_zero u
  have hF0 : F ≠ 0 := cubic_ne_zero F
  have hzab : (algebraMap (Polynomial K) (RatFunc K)) a
      / (algebraMap (Polynomial K) (RatFunc K)) b = u := by
    rw [ha, hb]
    exact RatFunc.num_div_denom u
  have hane : a ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by
      rw [← hzab, h0]
      simp
    rw [hu0, mul_zero] at hu
    exact (RatFunc.algebraMap_ne_zero hF0) hu.symm
  have hBne : (algebraMap (Polynomial K) (RatFunc K) b : RatFunc K) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hb0
  have e2 : (algebraMap (Polynomial K) (RatFunc K)) (a * a)
      = (algebraMap (Polynomial K) (RatFunc K)) (F * (b * b)) := by
    rw [map_mul, map_mul, map_mul]
    have e1 : ((algebraMap (Polynomial K) (RatFunc K)) a
        / (algebraMap (Polynomial K) (RatFunc K)) b)
        * ((algebraMap (Polynomial K) (RatFunc K)) a
        / (algebraMap (Polynomial K) (RatFunc K)) b)
        = (algebraMap (Polynomial K) (RatFunc K)) F := by
      rw [hzab]
      exact hu
    field_simp at e1
    linear_combination e1
  have hclear : a * a = F * (b * b) := (RatFunc.algebraMap_injective K) e2
  have hdegEq := congrArg Polynomial.natDegree hclear
  rw [Polynomial.natDegree_mul hane hane, Polynomial.natDegree_mul hF0
    (mul_ne_zero hb0 hb0), Polynomial.natDegree_mul hb0 hb0] at hdegEq
  have h3 : F.natDegree = 3 := Fact.out
  omega

noncomputable instance instFieldQF : Field (QF (wOfF F)) :=
  QF.fieldOfNonsquare (cubic_nonsquare F)

/-- The embedding `K(x) ↪ K(x, y)`, `u ↦ u`. -/
noncomputable def embQ (F : Polynomial K) : RatFunc K →+* QF (wOfF F) where
  toFun u := ((u, 0) : RatFunc K × RatFunc K)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro a b; ext <;> simp
  map_mul' := by
    intro a b
    ext <;> simp [QF.mul_fst, QF.mul_snd]

@[simp] lemma embQ_apply (F : Polynomial K) (u : RatFunc K) :
    embQ F u = ((u, 0) : RatFunc K × RatFunc K) := rfl

lemma embQ_injective (F : Polynomial K) : Function.Injective (embQ F) := by
  intro a b h
  have h1 := congrArg (fun z : QF (wOfF F) => (z : RatFunc K × RatFunc K).1) h
  simpa using h1

@[simp] lemma embQ_fst (F : Polynomial K) (u : RatFunc K) :
    ((embQ F u : QF (wOfF F)) : RatFunc K × RatFunc K).1 = u := rfl

@[simp] lemma embQ_snd (F : Polynomial K) (u : RatFunc K) :
    ((embQ F u : QF (wOfF F)) : RatFunc K × RatFunc K).2 = 0 := rfl

/-- The generator `y` of the function field. -/
noncomputable def fyQ (F : Polynomial K) : QF (wOfF F) :=
  ((0, 1) : RatFunc K × RatFunc K)

@[simp] lemma fyQ_fst (F : Polynomial K) :
    ((fyQ F : QF (wOfF F)) : RatFunc K × RatFunc K).1 = 0 := rfl

@[simp] lemma fyQ_snd (F : Polynomial K) :
    ((fyQ F : QF (wOfF F)) : RatFunc K × RatFunc K).2 = 1 := rfl

lemma fyQ_sq (F : Polynomial K) : fyQ F ^ 2 = embQ F (wOfF F) := by
  rw [pow_two]
  ext <;> simp [fyQ, embQ, QF.mul_fst, QF.mul_snd]

lemma fyQ_ne_zero (F : Polynomial K) : fyQ F ≠ 0 := by
  intro h
  have h2 := congrArg (fun z : QF (wOfF F) => (z : RatFunc K × RatFunc K).2) h
  simp at h2

/-- The `K`-algebra structure on the function field, via `K(x) ↪ K(x, y)`. -/
noncomputable instance instAlgebraKQ : Algebra K (QF (wOfF F)) :=
  RingHom.toAlgebra ((embQ F).comp (algebraMap K (RatFunc K)))

lemma embQ_comp_algebraMap_injective :
    Function.Injective (((embQ F).comp (algebraMap K (RatFunc K))) : K →+* QF (wOfF F)) :=
  (embQ_injective F).comp algebraMap_K_ratFunc_injective

instance instCharP_QF : CharP (QF (wOfF F)) p :=
  charP_of_injective_ringHom embQ_comp_algebraMap_injective p

/-- Conjugation `u + v·y ↦ u − v·y`. -/
noncomputable def tauQ (F : Polynomial K) : QF (wOfF F) →+* QF (wOfF F) where
  toFun z := (((z : RatFunc K × RatFunc K).1,
    -((z : RatFunc K × RatFunc K).2)) : RatFunc K × RatFunc K)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by
    intro a b
    ext <;> simp <;> ring
  map_mul' := by
    intro a b
    ext <;> simp [QF.mul_fst, QF.mul_snd] <;> ring

lemma tauQ_fst (F : Polynomial K) (z : QF (wOfF F)) :
    ((tauQ F z : QF (wOfF F)) : RatFunc K × RatFunc K).1
      = (z : RatFunc K × RatFunc K).1 := rfl

lemma tauQ_snd (F : Polynomial K) (z : QF (wOfF F)) :
    ((tauQ F z : QF (wOfF F)) : RatFunc K × RatFunc K).2
      = -((z : RatFunc K × RatFunc K).2) := rfl

lemma tauQ_embQ (F : Polynomial K) (u : RatFunc K) : tauQ F (embQ F u) = embQ F u := by
  ext <;> simp [tauQ_fst, tauQ_snd]

lemma tauQ_fyQ (F : Polynomial K) : tauQ F (fyQ F) = -fyQ F := by
  ext
  · rw [tauQ_fst, fyQ_fst, QF.neg_fst, fyQ_fst, neg_zero]
  · rw [tauQ_snd, fyQ_snd, QF.neg_snd, fyQ_snd]

lemma two_ne_zero_QF (F : Polynomial K) (hp2 : p ≠ 2) : (2 : QF (wOfF F)) ≠ 0 := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_char hp2
  have h2R : (2 : RatFunc K) ≠ 0 := by
    have he : (algebraMap K (RatFunc K) (2 : K)) = (2 : RatFunc K) := map_natCast _ 2
    rw [← he]
    intro hc
    exact h2K (algebraMap_K_ratFunc_injective (by rw [map_zero]; exact hc))
  intro hc
  apply h2R
  have h := congrArg (fun z : QF (wOfF F) => (z : RatFunc K × RatFunc K).1) hc
  have h2Q : ((2 : QF (wOfF F)) : RatFunc K × RatFunc K).1 = 2 := by
    have h2e : (2 : QF (wOfF F)) = embQ F (2 : RatFunc K) := by
      rw [← map_ofNat (embQ F) 2]
    rw [h2e, embQ_fst]
  beta_reduce at h
  rw [h2Q] at h
  simpa using h

/-- The `y`-coefficient of `y ^ p` is nonzero: conjugation sends `y ^ p` to
its negative and fixes `K(x)` pointwise. -/
lemma snd_fyQ_pow_p_ne_zero (F : Polynomial K) [Fact (F.natDegree = 3)] (hp2 : p ≠ 2) :
    ((fyQ F ^ p : QF (wOfF F)) : RatFunc K × RatFunc K).2 ≠ 0 := by
  intro h0
  set z : QF (wOfF F) := fyQ F ^ p with hz
  have hzemb : z = embQ F ((z : RatFunc K × RatFunc K).1) := by
    ext
    · rfl
    · rw [embQ_snd]
      exact h0
  have h2 : tauQ F z = z := by rw [hzemb, tauQ_embQ]
  have h3 : tauQ F (fyQ F ^ p) = -(fyQ F ^ p) := by
    rw [map_pow, tauQ_fyQ, neg_pow_char]
  rw [← hz] at h3
  rw [h2] at h3
  have h4 : (2 : QF (wOfF F)) * z = 0 := by
    have hzz : z + z = 0 := by linear_combination h3
    rw [two_mul]
    exact hzz
  rcases mul_eq_zero.mp h4 with h | h
  · exact two_ne_zero_QF F hp2 h
  · exact pow_ne_zero p (fyQ_ne_zero F) h

/-- The subfield `K(x ^ p)` of the function field. -/
noncomputable def EFrobQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) : IntermediateField K (QF (wOfF F)) :=
  IntermediateField.adjoin K {embQ F (fx K ^ p)}

lemma aeval_embQ (F : Polynomial K) [Fact (F.natDegree = 3)] (t : RatFunc K) (r : Polynomial K) :
    aeval (embQ F t) r
      = embQ F (Polynomial.eval₂ (algebraMap K (RatFunc K)) t r) := by
  show Polynomial.eval₂ (algebraMap K (QF (wOfF F))) (embQ F t) r = _
  rw [show algebraMap K (QF (wOfF F))
      = (embQ F).comp (algebraMap K (RatFunc K)) from rfl]
  exact (Polynomial.hom_eval₂ r (algebraMap K (RatFunc K)) (embQ F) t).symm

lemma aeval_embQ_mem (F : Polynomial K) [Fact (F.natDegree = 3)] (t : RatFunc K) (r : Polynomial K) :
    aeval (embQ F t) r ∈ RingHom.fieldRange (embQ F) := by
  rw [aeval_embQ]
  exact RingHom.mem_fieldRange_self (embQ F) _

lemma EFrobQ_subset_fieldRange (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    ∀ z ∈ EFrobQ F p, z ∈ RingHom.fieldRange (embQ F) := by
  intro z hz
  obtain ⟨r, s, hz'⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz
  by_cases hs0 : aeval (embQ F (fx K ^ p)) s = 0
  · rw [hz', hs0, div_zero]
    exact Subfield.zero_mem _
  · rw [hz']
    exact Subfield.div_mem (RingHom.fieldRange (embQ F)) (aeval_embQ_mem F _ r)
      (aeval_embQ_mem F _ s)

lemma adjoin_singleton_subset_fieldRange_embQ {K : Type*} [Field K]
    (F : Polynomial K) [Fact (F.natDegree = 3)] (S : IntermediateField K (QF (wOfF F)))
    (hS : ∀ z ∈ S, z ∈ RingHom.fieldRange (embQ F)) (t : RatFunc K) :
    ∀ z ∈ IntermediateField.adjoin S {embQ F t}, z ∈ RingHom.fieldRange (embQ F) := by
  intro z hz
  obtain ⟨r, s, hz'⟩ := (IntermediateField.mem_adjoin_simple_iff S z).mp hz
  have hgen : embQ F t ∈ RingHom.fieldRange (embQ F) :=
    RingHom.mem_fieldRange_self (embQ F) t
  have hpow : ∀ i : ℕ, (embQ F t) ^ i ∈ RingHom.fieldRange (embQ F) :=
    fun i => Subfield.pow_mem (RingHom.fieldRange (embQ F)) hgen i
  have hae : ∀ q : Polynomial ↥S, Polynomial.eval₂ (algebraMap ↥S (QF (wOfF F))) (embQ F t) q
      ∈ RingHom.fieldRange (embQ F) := by
    intro q
    have hco : ∀ i : ℕ, (algebraMap ↥S (QF (wOfF F)) (Polynomial.coeff q i))
        * (embQ F t) ^ i ∈ RingHom.fieldRange (embQ F) := by
      intro i
      refine Subfield.mul_mem (RingHom.fieldRange (embQ F)) ?_ (hpow i)
      have hc : ((Polynomial.coeff q i : ↥S) : QF (wOfF F)) ∈ S := (Polynomial.coeff q i).2
      rw [show algebraMap ↥S (QF (wOfF F)) (Polynomial.coeff q i)
          = ((Polynomial.coeff q i : ↥S) : QF (wOfF F)) from rfl]
      exact hS _ hc
    rw [Polynomial.eval₂_eq_sum_range]
    exact Subfield.sum_mem (RingHom.fieldRange (embQ F)) (fun i _ => hco i)
  rw [hz']
  exact Subfield.div_mem (RingHom.fieldRange (embQ F)) (hae r)
    ((show aeval (embQ F t) s = Polynomial.eval₂ (algebraMap ↥S (QF (wOfF F))) (embQ F t) s
      from rfl) ▸ hae s)

/-- The intermediate field `K(x ^ p, x) = K(x)`. -/
noncomputable def EFrobXQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    IntermediateField ↥(EFrobQ F p) (QF (wOfF F)) :=
  IntermediateField.adjoin (EFrobQ F p) {embQ F (fx K)}

lemma EFrobXQ_subset_fieldRange (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    ∀ z ∈ EFrobXQ F p, z ∈ RingHom.fieldRange (embQ F) :=
  adjoin_singleton_subset_fieldRange_embQ F (EFrobQ F p)
    (EFrobQ_subset_fieldRange F p) (fx K)

lemma fx_not_mem_EFrobQ (F : Polynomial K) [Fact (F.natDegree = 3)] :
    embQ F (fx K) ∉ EFrobQ F p := by
  intro hz
  obtain ⟨r, s, hz'⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp hz
  have heF : ∀ q : Polynomial K,
      embQ F (eval₂ (algebraMap K (RatFunc K)) (fx K ^ p) q) = embQ F (phiF K p q) :=
    fun q => rfl
  rw [aeval_embQ F (fx K ^ p) r, aeval_embQ F (fx K ^ p) s, heF r, heF s] at hz'
  refine fx_not_mem_fieldRange_sigmaF K p (RingHom.mem_fieldRange.mpr
    ⟨algebraMap (Polynomial K) (RatFunc K) r
      / algebraMap (Polynomial K) (RatFunc K) s, ?_⟩)
  apply embQ_injective
  rw [map_div₀ (sigmaF K p), sigmaF_algebraMap K p r, sigmaF_algebraMap K p s,
    ← phiF_eq_expand K p hpr.out.pos r, ← phiF_eq_expand K p hpr.out.pos s,
    map_div₀ (embQ F), hz']

lemma fyQ_not_mem_EFrobXQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    fyQ F ∉ EFrobXQ F p := by
  intro hz
  obtain ⟨u, hu⟩ := RingHom.mem_fieldRange.mp
    (EFrobXQ_subset_fieldRange F p (fyQ F) hz)
  have h4 : ((fyQ F : QF (wOfF F)) : RatFunc K × RatFunc K).2 = 0 := by
    rw [← hu, embQ_snd]
  rw [fyQ_snd] at h4
  exact one_ne_zero h4

lemma aeval_map_algebraMap_embQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) (q : Polynomial K) :
    aeval (embQ F (fx K)) (q.map (algebraMap K ↥(EFrobQ F p)))
      = embQ F (algebraMap (Polynomial K) (RatFunc K) q) := by
  have hr : embQ F (algebraMap (Polynomial K) (RatFunc K) q)
      = Polynomial.eval₂ (algebraMap K (QF (wOfF F))) (embQ F (fx K)) q := by
    rw [show algebraMap K (QF (wOfF F))
        = (embQ F).comp (algebraMap K (RatFunc K)) from rfl,
      algebraMap_poly_eq_eval₂F K q]
    exact Polynomial.hom_eval₂ q (algebraMap K (RatFunc K)) (embQ F) (fx K)
  rw [hr]
  show Polynomial.eval₂ (algebraMap ↥(EFrobQ F p) (QF (wOfF F))) (embQ F (fx K))
      (q.map (algebraMap K ↥(EFrobQ F p))) = _
  rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq K ↥(EFrobQ F p) (QF (wOfF F))]

lemma fieldRange_embQ_subset_EFrobXQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) (u : RatFunc K) :
    embQ F u ∈ EFrobXQ F p := by
  obtain ⟨n, d, hd, hud⟩ := IsFractionRing.div_surjective (A := Polynomial K) u
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hAd0 : algebraMap (Polynomial K) (RatFunc K) d ≠ 0 :=
    RatFunc.algebraMap_ne_zero hd0
  refine (IntermediateField.mem_adjoin_simple_iff (↥(EFrobQ F p)) _).mpr
    ⟨n.map (algebraMap K ↥(EFrobQ F p)), d.map (algebraMap K ↥(EFrobQ F p)), ?_⟩
  rw [aeval_map_algebraMap_embQ, aeval_map_algebraMap_embQ, ← hud, map_div₀ (embQ F)]

lemma embQ_wOfF_mem_EFrobXQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    embQ F (wOfF F) ∈ EFrobXQ F p :=
  fieldRange_embQ_subset_EFrobXQ F p _

/-- Every element of the function field is `a + b·y` with `a, b ∈ K(x)`. -/
lemma QF_decompose (F : Polynomial K) [Fact (F.natDegree = 3)] (z : QF (wOfF F)) :
    z = embQ F (z : RatFunc K × RatFunc K).1
      + (embQ F (z : RatFunc K × RatFunc K).2) * fyQ F := by
  ext <;> simp [QF.add_fst, QF.add_snd, QF.mul_fst, QF.mul_snd]

set_option synthInstance.maxHeartbeats 2000000 in
lemma mem_adjoin_EFrobXQ_fyQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) (z : QF (wOfF F)) :
    z ∈ IntermediateField.adjoin ↥(EFrobXQ F p) {fyQ F} := by
  rw [IntermediateField.mem_adjoin_simple_iff ↥(EFrobXQ F p) z]
  have h1 : embQ F (z : RatFunc K × RatFunc K).1 ∈ EFrobXQ F p :=
    fieldRange_embQ_subset_EFrobXQ F p _
  have h2 : embQ F (z : RatFunc K × RatFunc K).2 ∈ EFrobXQ F p :=
    fieldRange_embQ_subset_EFrobXQ F p _
  refine ⟨Polynomial.C (⟨embQ F (z : RatFunc K × RatFunc K).2, h2⟩ : ↥(EFrobXQ F p))
      * Polynomial.X
      + Polynomial.C (⟨embQ F (z : RatFunc K × RatFunc K).1, h1⟩ : ↥(EFrobXQ F p)), 1, ?_⟩
  rw [map_add (aeval (fyQ F)), map_mul (aeval (fyQ F)), aeval_X, aeval_C, aeval_C, aeval_one,
    div_one,
    show (algebraMap ↥(EFrobXQ F p) (QF (wOfF F)))
        (⟨embQ F (z : RatFunc K × RatFunc K).2, h2⟩ : ↥(EFrobXQ F p))
      = embQ F (z : RatFunc K × RatFunc K).2 from rfl,
    show (algebraMap ↥(EFrobXQ F p) (QF (wOfF F)))
        (⟨embQ F (z : RatFunc K × RatFunc K).1, h1⟩ : ↥(EFrobXQ F p))
      = embQ F (z : RatFunc K × RatFunc K).1 from rfl]
  rw [add_comm (embQ F (z : RatFunc K × RatFunc K).2 * fyQ F)]
  exact QF_decompose F z

lemma adjoin_EFrobXQ_fyQ_eq_top (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    IntermediateField.adjoin ↥(EFrobXQ F p) {fyQ F} = ⊤ := by
  have hle : (⊤ : IntermediateField ↥(EFrobXQ F p) (QF (wOfF F))) ≤
      IntermediateField.adjoin ↥(EFrobXQ F p) {fyQ F} := by
    intro z _
    exact mem_adjoin_EFrobXQ_fyQ F p z
  exact top_le_iff.mp hle

/-- Generic degree-two adjoin: if `z² = c` with `c` in the base and `z` not
in the base, then `[base⟮z⟯ : base] = 2`. -/
lemma finrank_adjoin_sq_eq_two_gen {L E : Type*} [Field L] [Field E] [Algebra L E]
    (z c : E) (hzc : z ^ 2 = c) (hmem : c ∈ Set.range (algebraMap L E))
    (hnot : z ∉ Set.range (algebraMap L E)) :
    Module.finrank L (IntermediateField.adjoin L {z}) = 2 := by
  obtain ⟨a, ha⟩ := hmem
  have hd2 : (Polynomial.X ^ 2 - Polynomial.C a).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hm : (Polynomial.X ^ 2 - Polynomial.C a).Monic :=
    Polynomial.monic_X_pow_sub_C a (by norm_num)
  have hz0 : Polynomial.eval₂ (algebraMap L E) z
      (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, ha, hzc, sub_self]
  have hint : IsIntegral L z :=
    ⟨Polynomial.X ^ 2 - Polynomial.C a, hm, hz0⟩
  have hdvd : minpoly L z ∣ (Polynomial.X ^ 2 - Polynomial.C a) :=
    minpoly.dvd L z hz0
  have hpoly0 : (Polynomial.X ^ 2 - Polynomial.C a) ≠ 0 := by
    intro hc
    have h1 : (Polynomial.X ^ 2 - Polynomial.C a).coeff 2 = 1 := by simp
    rw [hc, Polynomial.coeff_zero] at h1
    exact one_ne_zero h1.symm
  have hle := Polynomial.natDegree_le_of_dvd hdvd hpoly0
  rw [hd2] at hle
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

lemma finrank_top_coe_gen {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
  LinearEquiv.finrank_eq (Subalgebra.topEquiv (R := K) (A := L)).toLinearEquiv

lemma finrank_EFrobXQ_adjoin_fyQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    Module.finrank ↥(EFrobXQ F p)
      (IntermediateField.adjoin ↥(EFrobXQ F p) {fyQ F}) = 2 := by
  refine finrank_adjoin_sq_eq_two_gen (L := ↥(EFrobXQ F p)) (z := fyQ F)
    (c := embQ F (wOfF F)) ?_ ?_ ?_
  · exact fyQ_sq F
  · refine ⟨⟨embQ F (wOfF F), embQ_wOfF_mem_EFrobXQ F p⟩, rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    exact fyQ_not_mem_EFrobXQ F p (ha ▸ a.2)

lemma finrank_EFrobXQ_QF (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    Module.finrank ↥(EFrobXQ F p) (QF (wOfF F)) = 2 := by
  have h2 := finrank_EFrobXQ_adjoin_fyQ F p
  rw [adjoin_EFrobXQ_fyQ_eq_top] at h2
  have h3 := finrank_top_coe_gen (K := ↥(EFrobXQ F p)) (L := QF (wOfF F))
  rw [← h3]
  exact h2

lemma finrank_EFrobXQ_EFrobQ (F : Polynomial K) [Fact (F.natDegree = 3)] :
    Module.finrank ↥(EFrobQ F p) ↥(EFrobXQ F p) = p := by
  set c₀ : ↥(EFrobQ F p) := ⟨embQ F (fx K ^ p),
    IntermediateField.mem_adjoin_simple_self K (embQ F (fx K ^ p))⟩ with hc₀
  have hint2 : Polynomial.eval₂ (algebraMap ↥(EFrobQ F p) (QF (wOfF F))) (embQ F (fx K))
      (Polynomial.X ^ p - Polynomial.C c₀) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C,
      show (algebraMap ↥(EFrobQ F p) (QF (wOfF F))) c₀ = embQ F (fx K ^ p) from rfl,
      ← map_pow, sub_self]
  have hint : IsIntegral ↥(EFrobQ F p) (embQ F (fx K)) :=
    ⟨Polynomial.X ^ p - Polynomial.C c₀,
      Polynomial.monic_X_pow_sub_C _ (by have := hpr.out.pos; omega), hint2⟩
  have hfd : FiniteDimensional ↥(EFrobQ F p) ↥(EFrobXQ F p) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Fact p.Prime := hpr
  haveI : CharP ↥(EFrobQ F p) p :=
    charP_of_injective_algebraMap (algebraMap K ↥(EFrobQ F p)).injective p
  haveI hpi : IsPurelyInseparable ↥(EFrobQ F p) ↥(EFrobXQ F p) := by
    show IsPurelyInseparable ↥(EFrobQ F p)
      ↥(IntermediateField.adjoin ↥(EFrobQ F p) {embQ F (fx K)})
    rw [IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem
      ↥(EFrobQ F p) (QF (wOfF F)) p]
    refine ⟨1, ⟨embQ F (fx K ^ p), IntermediateField.mem_adjoin_simple_self K _⟩, ?_⟩
    show (algebraMap ↥(EFrobQ F p) (QF (wOfF F))) ⟨embQ F (fx K ^ p), _⟩
      = (embQ F (fx K)) ^ (p ^ 1)
    rw [show (algebraMap ↥(EFrobQ F p) (QF (wOfF F))) ⟨embQ F (fx K ^ p), _⟩
        = embQ F (fx K ^ p) from rfl, ← map_pow, Nat.pow_one]
  obtain ⟨n, hn⟩ :=
    IsPurelyInseparable.finrank_eq_pow (F := ↥(EFrobQ F p)) (E := ↥(EFrobXQ F p)) p
  have hn1 : n ≠ 0 := by
    intro h0
    rw [h0, Nat.pow_zero] at hn
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
      ((IntermediateField.finrank_adjoin_simple_eq_one_iff).mp hn)
    exact fx_not_mem_EFrobQ F (ha ▸ a.2)
  have hlow : p ≤ p ^ n := by
    have h2 := hpr.out.two_le
    have h9 : p ^ 1 ≤ p ^ n :=
      Nat.pow_le_pow_right (n := p) (by omega) (by omega)
    rwa [Nat.pow_one] at h9
  have hpoly0 : (Polynomial.X ^ p - Polynomial.C c₀) ≠ 0 := by
    have hp0 : p ≠ 0 := by have := hpr.out.pos; omega
    intro hc
    have h1 : (Polynomial.X ^ p - Polynomial.C c₀).coeff p = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp [hp0]
    rw [hc, Polynomial.coeff_zero] at h1
    exact one_ne_zero h1.symm
  have hdeg : (Polynomial.X ^ p - Polynomial.C c₀).natDegree = p := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hnd : (minpoly ↥(EFrobQ F p) (embQ F (fx K))).natDegree ≤ p := by
    have hd0 := Polynomial.natDegree_le_of_dvd
      (minpoly.dvd (↥(EFrobQ F p)) (embQ F (fx K)) hint2) hpoly0
    rwa [hdeg] at hd0
  have hfr : Module.finrank ↥(EFrobQ F p) ↥(EFrobXQ F p)
      = (minpoly ↥(EFrobQ F p) (embQ F (fx K))).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hun : p ^ n ≤ p := by
    rw [← hn, hfr]
    exact hnd
  exact hn.trans (Nat.le_antisymm hun hlow)

lemma wOfF_pow (F : Polynomial K) (p : ℕ) [CharP K p] [Fact (Nat.Prime p)] :
    wOfF F ^ p = Polynomial.eval₂ (algebraMap K (RatFunc K)) (fx K ^ p)
      (F.map (frobenius K p)) := by
  have hcomp : (frobenius (RatFunc K) p).comp (algebraMap K (RatFunc K))
      = (algebraMap K (RatFunc K)).comp (frobenius K p) := by
    ext c
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, frobenius_def, map_pow]
  have h1 : frobenius (RatFunc K) p (wOfF F) = wOfF F ^ p := rfl
  simp only [wOfF] at h1
  rw [algebraMap_poly_eq_eval₂F K F, Polynomial.hom_eval₂, hcomp] at h1
  rw [show frobenius (RatFunc K) p (fx K) = fx K ^ p from rfl] at h1
  rw [← Polynomial.eval₂_map] at h1
  rw [show wOfF F = Polynomial.eval₂ (algebraMap K (RatFunc K)) (fx K) F from
    algebraMap_poly_eq_eval₂F K F]
  exact h1.symm

lemma embQ_wOfF_pow_mem_EFrobQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ)
    [CharP K p] [Fact (Nat.Prime p)] :
    embQ F (wOfF F ^ p) ∈ EFrobQ F p := by
  rw [wOfF_pow F p, ← aeval_embQ F (fx K ^ p) (F.map (frobenius K p))]
  show aeval (embQ F (fx K ^ p)) (F.map (frobenius K p))
    ∈ IntermediateField.adjoin K {embQ F (fx K ^ p)}
  rw [IntermediateField.mem_adjoin_simple_iff]
  exact ⟨F.map (frobenius K p), 1, by simp⟩

lemma fyQ_pow_p_sq (F : Polynomial K) :
    (fyQ F ^ p) ^ 2 = embQ F (wOfF F ^ p) := by
  have h1 : (fyQ F ^ p) ^ 2 = (fyQ F ^ 2) ^ p := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1, fyQ_sq, map_pow]

lemma fyQ_pow_p_not_mem_EFrobQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP K p] (hp2 : p ≠ 2) : fyQ F ^ p ∉ EFrobQ F p := by
  intro hz
  obtain ⟨u, hu⟩ := RingHom.mem_fieldRange.mp
    (EFrobQ_subset_fieldRange F p (fyQ F ^ p) hz)
  have h2 := congrArg (fun z : QF (wOfF F) => (z : RatFunc K × RatFunc K).2) hu
  beta_reduce at h2
  rw [embQ_snd] at h2
  exact snd_fyQ_pow_p_ne_zero F hp2 h2.symm

/-- The intermediate field `K(x ^ p, y ^ p)`. -/
noncomputable def PhiStarQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ) :
    IntermediateField ↥(EFrobQ F p) (QF (wOfF F)) :=
  IntermediateField.adjoin (EFrobQ F p) {fyQ F ^ p}

lemma finrank_EFrobQ_PhiStarQ (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP K p] (hp2 : p ≠ 2) :
    Module.finrank ↥(EFrobQ F p) ↥(PhiStarQ F p) = 2 := by
  refine finrank_adjoin_sq_eq_two_gen (L := ↥(EFrobQ F p)) (z := fyQ F ^ p)
    (c := embQ F (wOfF F ^ p)) ?_ ?_ ?_
  · exact fyQ_pow_p_sq F
  · refine ⟨⟨embQ F (wOfF F ^ p), embQ_wOfF_pow_mem_EFrobQ F p⟩, rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    exact fyQ_pow_p_not_mem_EFrobQ F p hp2 (ha ▸ a.2)

/-- The main degree result: `[K(x, y) : K(x ^ p, y ^ p)] = p` for the
normalized cubic `y² = F(x)` over a field of characteristic `p ≠ 2`. -/
lemma finrank_PhiStarQ_QF (F : Polynomial K) [Fact (F.natDegree = 3)] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP K p] (hp2 : p ≠ 2) :
    Module.finrank ↥(PhiStarQ F p) (QF (wOfF F)) = p := by
  have hEFrobX : Module.finrank ↥(EFrobQ F p) ↥(EFrobXQ F p) = p :=
    finrank_EFrobXQ_EFrobQ F
  have hEFrobXF : Module.finrank ↥(EFrobXQ F p) (QF (wOfF F)) = 2 :=
    finrank_EFrobXQ_QF F p
  have hPhi : Module.finrank ↥(EFrobQ F p) ↥(PhiStarQ F p) = 2 :=
    finrank_EFrobQ_PhiStarQ F p hp2
  have t1 := Module.finrank_mul_finrank (F := ↥(EFrobQ F p)) (K := ↥(EFrobXQ F p))
    (A := QF (wOfF F))
  have t2 := Module.finrank_mul_finrank (F := ↥(EFrobQ F p)) (K := ↥(PhiStarQ F p))
    (A := QF (wOfF F))
  rw [hEFrobX, hEFrobXF] at t1
  rw [hPhi] at t2
  omega

end Cubic

end Imscribing.Millennium.TrilatticeBSD
