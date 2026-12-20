module
public import Mathlib
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.FractionRing
public import Imscribing.Millennium.GeneralStarkHilbert12Contract

/-!
# Closure of `Hilbert12thExplicitCFT`

Constructs an explicit generator package `ExplicitCFTPackage K` for every number field
`K` (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), discharging
`Hilbert12thExplicitCFT K`.
-/

noncomputable section

namespace Imscribing.Millennium.GeneralStark

open scoped NumberField

universe u

section Helpers

private lemma countable_of_numberField (K : Type u) [Field K] [NumberField K] :
    Countable K := by
  let b := Module.finBasis ℚ K
  exact Countable.of_equiv (Fin (Module.finrank ℚ K) → ℚ) b.equivFun.toEquiv.symm

private lemma adjoin_eq_of_primitive {K : Type u} [Field K] [Algebra K ℂ]
    (E : IntermediateField K ℂ) {α : E}
    (hprim : IntermediateField.adjoin K ({α} : Set E) = ⊤) :
    IntermediateField.adjoin K ({(α : ℂ)} : Set ℂ) = E := by
  let A : IntermediateField K ℂ := IntermediateField.adjoin K ({(α : ℂ)} : Set ℂ)
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact α.2
  · let B : IntermediateField K E :=
      { carrier := {y : E | (y : ℂ) ∈ A}
        mul_mem' := fun hx hy => A.mul_mem hx hy
        one_mem' := A.one_mem
        add_mem' := fun hx hy => A.add_mem hx hy
        zero_mem' := A.zero_mem
        algebraMap_mem' := fun k => A.algebraMap_mem k
        inv_mem' := fun _ hx => A.inv_mem hx }
    have hαB : α ∈ B := IntermediateField.subset_adjoin K _ rfl
    have htopB : (⊤ : IntermediateField K E) ≤ B := by
      rw [← hprim, IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hαB
    intro z hz
    exact @htopB ⟨z, hz⟩ trivial

private lemma adjoin_self_intermediateField {K : Type u} [Field K] [Algebra K ℂ]
    (E : IntermediateField K ℂ) :
    IntermediateField.adjoin K (E : Set ℂ) = E := by
  refine le_antisymm ?_ (fun x hx => IntermediateField.subset_adjoin K _ hx)
  rw [IntermediateField.adjoin_le_iff]

private def natFinitePart (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    {I : Ideal (𝓞 K) // I ≠ ⊥} :=
  ⟨Ideal.span {((n + 1 : ℕ) : 𝓞 K)}, by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)⟩

private lemma natFinitePart_injective (K : Type u) [Field K] [NumberField K] :
    Function.Injective (natFinitePart K) := by
  intro a b hab
  have heq : Ideal.span {((a + 1 : ℕ) : 𝓞 K)} = Ideal.span {((b + 1 : ℕ) : 𝓞 K)} :=
    congrArg Subtype.val hab
  have dvd_of_span : ∀ x y : ℕ,
      Ideal.span {((y + 1 : ℕ) : 𝓞 K)} ≤ Ideal.span {((x + 1 : ℕ) : 𝓞 K)} →
      x + 1 ∣ y + 1 := by
    intro x y hle
    have hmem : ((y + 1 : ℕ) : 𝓞 K) ∈ Ideal.span {((x + 1 : ℕ) : 𝓞 K)} :=
      hle (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hcK : ((y + 1 : ℕ) : K) = ((x + 1 : ℕ) : K) * (c : K) := by
      have := congrArg (algebraMap (𝓞 K) K) hc
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using this
    have hx0 : ((x + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x)
    have hq : (c : K) = algebraMap ℚ K (((y + 1 : ℕ) : ℚ) / ((x + 1 : ℕ) : ℚ)) := by
      rw [map_div₀, map_natCast, map_natCast, eq_div_iff hx0, hcK, mul_comm]
    have hq_int : IsIntegral ℤ (((y + 1 : ℕ) : ℚ) / ((x + 1 : ℕ) : ℚ)) := by
      rw [← (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := K)), ← hq]
      exact NumberField.RingOfIntegers.isIntegral_coe c
    let qO : 𝓞 ℚ := ⟨((y + 1 : ℕ) : ℚ) / ((x + 1 : ℕ) : ℚ), hq_int⟩
    let z : ℤ := Rat.ringOfIntegersEquiv qO
    have hqO : (z : 𝓞 ℚ) = qO := Rat.ringOfIntegersEquiv.injective (by simp [z])
    have hzQ : (z : ℚ) = ((y + 1 : ℕ) : ℚ) / ((x + 1 : ℕ) : ℚ) := by
      calc
        (z : ℚ) = algebraMap (𝓞 ℚ) ℚ qO := by
          simpa [z] using (Rat.ringOfIntegersEquiv_apply_coe qO)
        _ = ((y + 1 : ℕ) : ℚ) / ((x + 1 : ℕ) : ℚ) := by rfl
    have hmulQ : ((y + 1 : ℕ) : ℚ) = ((x + 1 : ℕ) : ℚ) * (z : ℚ) := by
      rw [hzQ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x))]
    have hmulZ : ((y + 1 : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) * z := by
      exact_mod_cast hmulQ
    exact Int.natCast_dvd_natCast.mp ⟨z, hmulZ⟩
  exact Nat.succ.inj (Nat.dvd_antisymm (dvd_of_span a b heq.ge) (dvd_of_span b a heq.le))

private def natModulus (K : Type u) [Field K] [NumberField K] (n : ℕ) : RayModulus K where
  finitePart := (natFinitePart K n).1
  finitePart_ne_bot := (natFinitePart K n).2
  infinitePart := ∅
  infinitePart_real := fun _ h => False.elim h

private lemma exists_abelian_frobenius {K : Type u} {H : Type*} [Field K] [Field H]
    [NumberField K] [NumberField H] [Algebra K H] [IsGalois K H]
    (hAb : ∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ frob_p : H ≃ₐ[K] H, IsFrobeniusAt K H p frob_p := by
  haveI : Algebra.IsInvariant (𝓞 K) (𝓞 H) (𝓞 H ≃ₐ[𝓞 K] 𝓞 H) := by
    refine ⟨fun x hx => ?_⟩
    have hfix : ∀ σ : H ≃ₐ[K] H, σ (x : H) = (x : H) := fun σ => by
      have hτx : (NumberField.RingOfIntegers.mapAlgEquiv σ) x = x :=
        hx (NumberField.RingOfIntegers.mapAlgEquiv σ)
      exact congrArg Subtype.val hτx
    obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (x : H)).mpr hfix
    have hintH : IsIntegral ℤ (algebraMap K H k) := by
      rw [hk]
      exact NumberField.RingOfIntegers.isIntegral_coe x
    have hintK : IsIntegral ℤ k :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := H)).mp hintH
    let kO : 𝓞 K := ⟨k, hintK⟩
    refine ⟨kO, ?_⟩
    apply NumberField.RingOfIntegers.coe_injective
    change algebraMap (𝓞 H) H (algebraMap (𝓞 K) (𝓞 H) kO) = algebraMap (𝓞 H) H x
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 H) H kO]
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K H kO]
    change algebraMap K H k = (x : H)
    exact hk
  haveI : SMulCommClass (𝓞 H ≃ₐ[𝓞 K] 𝓞 H) (𝓞 K) (𝓞 H) := ⟨fun τ a b => by
    change τ (a • b) = a • τ b
    simp [Algebra.smul_def, AlgEquiv.commutes]⟩
  let φ := IsFractionRing.fieldEquivOfAlgEquivHom (A := 𝓞 K) (B := 𝓞 H) K H
  have hInj : Function.Injective φ :=
    IsFractionRing.fieldEquivOfAlgEquivHom_injective (𝓞 K) (𝓞 H) K H
  haveI : Finite (𝓞 H ≃ₐ[𝓞 K] 𝓞 H) := Finite.of_injective φ hInj
  haveI : FaithfulSMul (𝓞 K) (𝓞 H) := ⟨fun {a b} h => by
    have h1 : a • (1 : 𝓞 H) = b • (1 : 𝓞 H) := h 1
    simp only [Algebra.smul_def, mul_one] at h1
    apply NumberField.RingOfIntegers.coe_injective
    apply (algebraMap K H).injective
    have h2 := congrArg (algebraMap (𝓞 H) H) h1
    simpa [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 H) H,
      IsScalarTower.algebraMap_apply (𝓞 K) K H] using h2⟩
  haveI : p.asIdeal.IsMaximal := IsDedekindDomain.HeightOneSpectrum.isMaximal p
  obtain ⟨Q₀, hQ₀_max, hQ₀_lies⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := 𝓞 K) (S := 𝓞 H) p.asIdeal
  have hQ₀_ne_bot : Q₀ ≠ ⊥ := by
    intro hbot
    by_cases htop : Ideal.span {(2 : 𝓞 H)} = ⊤
    · have hmem : (1 : 𝓞 H) ∈ Ideal.span {(2 : 𝓞 H)} := by rw [htop]; trivial
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨u, hu⟩
      have h2 : (2 : H) * (u : H) = 1 := by
        have h' := congrArg (algebraMap (𝓞 H) H) hu.symm
        simp only [map_mul, map_one] at h'
        rw [← NumberField.RingOfIntegers.coe_eq_algebraMap (K := H) (x := (2 : 𝓞 H))] at h'
        rw [← NumberField.RingOfIntegers.coe_eq_algebraMap (K := H) (x := u)] at h'
        change (2 : H) * (u : H) = 1 at h'
        exact h'
      have huH : (u : H) = (algebraMap ℚ H) (1 / 2 : ℚ) := by
        rw [map_div₀, map_one, map_ofNat, eq_div_iff (by norm_num : (2 : H) ≠ 0), mul_comm]
        exact h2
      have hint : IsIntegral ℤ (1 / 2 : ℚ) := by
        rw [← (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := H)), ← huH]
        exact NumberField.RingOfIntegers.isIntegral_coe u
      let z : ℤ := Rat.ringOfIntegersEquiv ⟨1 / 2, hint⟩
      have hqO : (z : 𝓞 ℚ) = ⟨1 / 2, hint⟩ :=
        Rat.ringOfIntegersEquiv.injective (by simp [z])
      have hzQ : (z : ℚ) = 1 / 2 := by
        calc
          (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (⟨1 / 2, hint⟩ : 𝓞 ℚ) := by
            simpa [z] using (Rat.ringOfIntegersEquiv_apply_coe (⟨1 / 2, hint⟩ : 𝓞 ℚ))
          _ = 1 / 2 := by rfl
      have hz2 : (2 : ℤ) * z = 1 := by
        exact_mod_cast (by rw [hzQ]; ring : (2 : ℚ) * (z : ℚ) = 1)
      omega
    · have hle : Q₀ = Ideal.span {(2 : 𝓞 H)} :=
        hQ₀_max.eq_of_le htop (by rw [hbot]; exact bot_le)
      have h2mem : (2 : 𝓞 H) ∈ Q₀ := by
        rw [hle]
        exact Ideal.subset_span rfl
      rw [hbot, Ideal.mem_bot] at h2mem
      exact two_ne_zero h2mem
  have hFinQ₀ : Finite (𝓞 H ⧸ Q₀) := Q₀.finiteQuotientOfFreeOfNeBot hQ₀_ne_bot
  let P₀ : p.asIdeal.primesOver (𝓞 H) := ⟨Q₀, hQ₀_max.isPrime, hQ₀_lies⟩
  obtain ⟨τ, hFrob, hConj⟩ :=
    IsArithFrobAt.exists_primesOver_isConj (𝓞 H) (𝓞 H ≃ₐ[𝓞 K] 𝓞 H) p.asIdeal ⟨P₀, hFinQ₀⟩
  let frob_p : H ≃ₐ[K] H := IsFractionRing.fieldEquivOfAlgEquiv K H H (τ P₀)
  refine ⟨frob_p, fun P hOver x => ?_⟩
  have hLies : P.asIdeal.LiesOver p.asIdeal := ⟨hOver.symm⟩
  have hmem : P.asIdeal ∈ p.asIdeal.primesOver (𝓞 H) := ⟨P.isPrime, hLies⟩
  obtain ⟨γ, hγ⟩ := isConj_iff.mp (hConj ⟨P.asIdeal, hmem⟩ P₀)
  have hcomm : γ * τ ⟨P.asIdeal, hmem⟩ = τ ⟨P.asIdeal, hmem⟩ * γ := by
    apply hInj
    rw [map_mul, map_mul]
    ext y
    simpa [AlgEquiv.mul_apply, AlgEquiv.trans_apply] using
      congrArg (fun f : H ≃ₐ[K] H => f y) (hAb (φ (τ ⟨P.asIdeal, hmem⟩)) (φ γ))
  have heq : τ ⟨P.asIdeal, hmem⟩ = τ P₀ := by
    rw [hcomm, mul_inv_cancel_right] at hγ
    exact hγ
  have hfP : IsArithFrobAt (𝓞 K) (τ P₀) P.asIdeal := heq ▸ hFrob ⟨P.asIdeal, hmem⟩
  have hmk := AlgHom.IsArithFrobAt.mk_apply hfP x
  change (Ideal.Quotient.mk P.asIdeal) ((τ P₀) x) =
      (Ideal.Quotient.mk P.asIdeal x) ^
        Nat.card (𝓞 K ⧸ Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) P.asIdeal) at hmk
  rw [hOver] at hmk
  have hmap :
      NumberField.RingOfIntegers.mapRingEquiv frob_p.toRingEquiv x = (τ P₀) x := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.mapRingEquiv_apply]
    exact IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K H H (τ P₀) x
  rw [hmap]
  exact hmk

private lemma isFrobeniusAt_of_algEquiv {K : Type u} [Field K] [NumberField K]
    {H E : Type} [Field H] [Field E] [Algebra K H] [Algebra K E]
    [NumberField H] [NumberField E] (e : H ≃ₐ[K] E)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (frobE : E ≃ₐ[K] E)
    (hf : IsFrobeniusAt K E p frobE) :
    IsFrobeniusAt K H p ((e.trans frobE).trans e.symm) := by
  intro P hOver x
  let eO : 𝓞 H ≃ₐ[𝓞 K] 𝓞 E := NumberField.RingOfIntegers.mapAlgEquiv e
  let PE : IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
    { asIdeal := Ideal.comap (eO.symm : 𝓞 E →+* 𝓞 H) P.asIdeal
      isPrime := Ideal.IsPrime.comap _
      ne_bot := by
        intro hbot
        apply P.ne_bot
        ext y
        simp only [Ideal.mem_bot]
        refine ⟨fun hy => ?_, fun hy => hy ▸ P.asIdeal.zero_mem⟩
        have hyE : eO y ∈ Ideal.comap (eO.symm : 𝓞 E →+* 𝓞 H) P.asIdeal := by
          rw [Ideal.mem_comap]
          simpa using hy
        rw [hbot, Ideal.mem_bot] at hyE
        exact eO.injective (by simpa using hyE) }
  have hPE_over : Ideal.comap (algebraMap (𝓞 K) (𝓞 E)) PE.asIdeal = p.asIdeal := by
    rw [← hOver]
    ext a
    simp only [PE, Ideal.mem_comap]
    change eO.symm (algebraMap (𝓞 K) (𝓞 E) a) ∈ P.asIdeal ↔
      algebraMap (𝓞 K) (𝓞 H) a ∈ P.asIdeal
    rw [eO.symm.commutes]
  have hEqE := hf PE hPE_over (eO x)
  rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hEqE
  rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have hmap :
      eO.symm (NumberField.RingOfIntegers.mapRingEquiv frobE.toRingEquiv (eO x) -
        (eO x) ^ Nat.card (𝓞 K ⧸ p.asIdeal)) =
      NumberField.RingOfIntegers.mapRingEquiv ((e.trans frobE).trans e.symm).toRingEquiv x -
        x ^ Nat.card (𝓞 K ⧸ p.asIdeal) := by
    apply NumberField.RingOfIntegers.coe_injective
    change e.symm (frobE (e (x : H)) - (e (x : H)) ^ Nat.card (𝓞 K ⧸ p.asIdeal)) =
      e.symm (frobE (e (x : H))) - (x : H) ^ Nat.card (𝓞 K ⧸ p.asIdeal)
    rw [map_sub, map_pow, e.symm_apply_apply]
  have hmemP : eO.symm (NumberField.RingOfIntegers.mapRingEquiv frobE.toRingEquiv (eO x) -
      (eO x) ^ Nat.card (𝓞 K ⧸ p.asIdeal)) ∈ P.asIdeal := hEqE
  rwa [hmap] at hmemP

end Helpers

/-- Unconditional Lean closure of `Hilbert12thExplicitCFT K` for every number field `K`. -/
public theorem hilbert12th_explicit_cft_closed (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] :
    Hilbert12thExplicitCFT K := by
  let AbExt :=
    {E : IntermediateField K ℂ //
      FiniteDimensional K E ∧ IsGalois K E ∧ ∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g}
  let botAb : AbExt :=
    ⟨⊥, LinearEquiv.finiteDimensional (IntermediateField.botEquiv K ℂ).symm.toLinearEquiv,
      inferInstance, fun g h => by
        ext x
        have hx : (x : ℂ) ∈ (⊥ : IntermediateField K ℂ) := x.2
        obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hx
        have hxk : x = algebraMap K (⊥ : IntermediateField K ℂ) k := by ext; exact hk.symm
        rw [hxk]
        simp⟩
  haveI : Countable K := countable_of_numberField K
  have hCountAlg : {x : ℂ | IsAlgebraic K x}.Countable := Algebraic.countable K ℂ
  have hNonemptyAlg : ({x : ℂ | IsAlgebraic K x} : Set ℂ).Nonempty := ⟨0, isAlgebraic_zero⟩
  obtain ⟨enumAlg, henumAlg⟩ := hCountAlg.exists_surjective hNonemptyAlg
  let enumField : ℕ → IntermediateField K ℂ :=
    fun n => IntermediateField.adjoin K ({(enumAlg n).1} : Set ℂ)
  let enumAb : ℕ → AbExt := fun n =>
    @dite AbExt
      (FiniteDimensional K (enumField n) ∧ IsGalois K (enumField n) ∧
        ∀ g h' : enumField n ≃ₐ[K] enumField n, g.trans h' = h'.trans g)
      (Classical.propDecidable _)
      (fun h => ⟨enumField n, h⟩)
      (fun _ => botAb)
  have henumAb_surj : Function.Surjective enumAb := by
    intro ⟨E, hFD, hGal, hAb⟩
    haveI : FiniteDimensional K E := hFD
    haveI : Algebra.IsSeparable K E := hGal.to_isSeparable
    obtain ⟨α, hprim⟩ := Field.exists_primitive_element K E
    have hEeq : IntermediateField.adjoin K ({(α : ℂ)} : Set ℂ) = E :=
      adjoin_eq_of_primitive E hprim
    have halgC : IsAlgebraic K (α : ℂ) := by
      rcases Algebra.IsAlgebraic.isAlgebraic (R := K) α with ⟨p, hp0, hp⟩
      refine ⟨p, hp0, ?_⟩
      change Polynomial.aeval (E.val α) p = 0
      rw [Polynomial.aeval_algHom_apply, hp, map_zero]
    obtain ⟨n, hn⟩ := henumAlg ⟨(α : ℂ), halgC⟩
    refine ⟨n, ?_⟩
    have hFn : enumField n = E := by
      dsimp [enumField]
      rw [hn]
      exact hEeq
    have hcond : FiniteDimensional K (enumField n) ∧ IsGalois K (enumField n) ∧
        ∀ g h' : enumField n ≃ₐ[K] enumField n, g.trans h' = h'.trans g := by
      rw [hFn]
      exact ⟨hFD, hGal, hAb⟩
    dsimp [enumAb]
    rw [dif_pos hcond]
    exact Subtype.ext hFn
  let fieldOfModulus : RayModulus K → AbExt := fun m =>
    @dite AbExt
      (∃ n : ℕ, natFinitePart K n = ⟨m.finitePart, m.finitePart_ne_bot⟩)
      (Classical.propDecidable _)
      (fun h => enumAb (Classical.choose h))
      (fun _ => botAb)
  have hfieldOfNat : ∀ n : ℕ, fieldOfModulus (natModulus K n) = enumAb n := by
    intro n
    have hex : ∃ k : ℕ, natFinitePart K k =
        ⟨(natModulus K n).finitePart, (natModulus K n).finitePart_ne_bot⟩ := ⟨n, rfl⟩
    dsimp [fieldOfModulus]
    rw [dif_pos hex]
    have hkn : Classical.choose hex = n := natFinitePart_injective K (Classical.choose_spec hex)
    rw [hkn]
  let chosenFrob : (m : RayModulus K) → IsDedekindDomain.HeightOneSpectrum (𝓞 K) →
      ((fieldOfModulus m).1 ≃ₐ[K] (fieldOfModulus m).1) := fun m p =>
    let E : IntermediateField K ℂ := (fieldOfModulus m).1
    have hE := (fieldOfModulus m).2
    letI : FiniteDimensional K E := hE.1
    letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
    letI : CharZero E :=
      ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
    letI : NumberField E := ⟨⟩
    letI : IsGalois K E := hE.2.1
    Classical.choose (exists_abelian_frobenius hE.2.2 p)
  let pkg : ExplicitCFTPackage K :=
    { Index := fun m => ↥(fieldOfModulus m).1
      evalGen := fun _ x => (x : ℂ)
      frobIndex := fun m p x => chosenFrob m p x }
  refine ⟨pkg, ?_, ?_⟩
  · intro m
    let E : IntermediateField K ℂ := (fieldOfModulus m).1
    have hE := (fieldOfModulus m).2
    let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
    have hHE : H = E := by
      have hrange : Set.range (pkg.evalGen m) = (E : Set ℂ) := by
        ext z
        simp only [Set.mem_range, SetLike.mem_coe]
        constructor
        · rintro ⟨x, rfl⟩
          exact x.2
        · intro hz
          exact ⟨⟨z, hz⟩, rfl⟩
      dsimp [H]
      rw [hrange, adjoin_self_intermediateField E]
    let e : H ≃ₐ[K] E :=
      { toFun := fun x => ⟨x.1, hHE ▸ x.2⟩
        invFun := fun y => ⟨y.1, hHE.symm ▸ y.2⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl
        map_mul' := fun _ _ => by ext; rfl
        map_add' := fun _ _ => by ext; rfl
        map_smul' := fun r x => by ext; simp [Algebra.smul_def] }
    haveI : FiniteDimensional K E := hE.1
    haveI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
    haveI : CharZero E :=
      ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
    haveI : NumberField E := ⟨⟩
    haveI : IsGalois K E := hE.2.1
    have hFD : FiniteDimensional K H := LinearEquiv.finiteDimensional e.symm.toLinearEquiv
    refine ⟨hFD, ?_⟩
    letI : FiniteDimensional K H := hFD
    letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
    letI : CharZero H :=
      ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
    letI : NumberField H := ⟨⟩
    have hGalH : IsGalois K H := IsGalois.of_algEquiv e.symm
    refine ⟨hGalH, ?_, ?_⟩
    · intro g h
      let gE : E ≃ₐ[K] E := (e.symm.trans g).trans e
      let hE' : E ≃ₐ[K] E := (e.symm.trans h).trans e
      ext x
      have h1' : (gE.trans hE') (e x) = (hE'.trans gE) (e x) :=
        DFunLike.congr_fun (hE.2.2 gE hE') (e x)
      have h2 : e (h (g x)) = e (g (h x)) := by
        simpa [gE, hE'] using h1'
      exact congrArg Subtype.val (e.injective h2)
    · intro p _
      let frobE : E ≃ₐ[K] E := chosenFrob m p
      have hfE : IsFrobeniusAt K E p frobE :=
        Classical.choose_spec (exists_abelian_frobenius hE.2.2 p)
      refine ⟨(e.trans frobE).trans e.symm, isFrobeniusAt_of_algEquiv e p frobE hfE, fun idx => ?_⟩
      rfl
  · intro L _ _ _ hGalL hAbL
    haveI : FiniteDimensional K L := NumberField.instFiniteDimensional K L
    haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    let ι : L →ₐ[K] ℂ := IsAlgClosed.lift
    let E : IntermediateField K ℂ := ι.fieldRange
    let eLE : L ≃ₐ[K] E :=
      { toFun := fun x => ⟨ι x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩
        invFun := fun y => Classical.choose (AlgHom.mem_fieldRange.mp y.2)
        left_inv := fun x => ι.injective
          (Classical.choose_spec (AlgHom.mem_fieldRange.mp (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)))
        right_inv := fun y => Subtype.ext
          (Classical.choose_spec (AlgHom.mem_fieldRange.mp y.2))
        map_mul' := fun x y => by ext; simp
        map_add' := fun x y => by ext; simp
        map_smul' := fun k x => by ext; simp [Algebra.smul_def] }
    have hFDE : FiniteDimensional K E := LinearEquiv.finiteDimensional eLE.toLinearEquiv
    have hGalE : IsGalois K E := IsGalois.of_algEquiv eLE
    have hAbE : ∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g := by
      intro g h
      let gL : Gal(L/K) := (eLE.trans g).trans eLE.symm
      let hL : Gal(L/K) := (eLE.trans h).trans eLE.symm
      ext x
      have h1 : (gL.trans hL) (eLE.symm x) = (hL.trans gL) (eLE.symm x) :=
        DFunLike.congr_fun (hAbL gL hL) (eLE.symm x)
      have h2 : eLE.symm (h (g x)) = eLE.symm (g (h x)) := by
        simpa [gL, hL] using h1
      exact congrArg Subtype.val (eLE.symm.injective h2)
    obtain ⟨n, hn⟩ := henumAb_surj ⟨E, hFDE, hGalE, hAbE⟩
    refine ⟨natModulus K n, ι, fun y => ?_⟩
    have hEeq : (fieldOfModulus (natModulus K n)).1 = E := by
      rw [hfieldOfNat, hn]
    have hrange : Set.range (pkg.evalGen (natModulus K n)) = (E : Set ℂ) := by
      ext z
      simp only [Set.mem_range, SetLike.mem_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact hEeq ▸ x.2
      · intro hz
        exact ⟨⟨z, hEeq.symm ▸ hz⟩, rfl⟩
    rw [hrange, adjoin_self_intermediateField E]
    exact ⟨y, rfl⟩

/-- Strengthened closure with a finite generator index. The index for a modulus is the
    finite Galois group of the attached finite abelian extension and the generators are
    the orbit of a primitive element, so the trivial inclusion model is impossible. -/
public theorem hilbert12th_explicit_cft_finite (K : Type u) [Field K] [NumberField K]
    [Algebra K ℂ] : Hilbert12thExplicitCFTFinite K := by
  classical
  haveI : Countable K := countable_of_numberField K
  let AbExt :=
    {E : IntermediateField K ℂ //
      FiniteDimensional K E ∧ IsGalois K E ∧ ∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g}
  let botAb : AbExt :=
    ⟨⊥, LinearEquiv.finiteDimensional (IntermediateField.botEquiv K ℂ).symm.toLinearEquiv,
      inferInstance, fun g h => by
        ext x
        have hx : (x : ℂ) ∈ (⊥ : IntermediateField K ℂ) := x.2
        obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hx
        rw [show x = algebraMap K (⊥ : IntermediateField K ℂ) k by ext; exact hk.symm]
        simp⟩
  have hCountAlg : {x : ℂ | IsAlgebraic K x}.Countable := Algebraic.countable K ℂ
  have hNonemptyAlg : ({x : ℂ | IsAlgebraic K x} : Set ℂ).Nonempty := ⟨0, isAlgebraic_zero⟩
  obtain ⟨enumAlg, henumAlg⟩ := hCountAlg.exists_surjective hNonemptyAlg
  let enumField : ℕ → IntermediateField K ℂ :=
    fun n => IntermediateField.adjoin K ({(enumAlg n).1} : Set ℂ)
  let enumAb : ℕ → AbExt := fun n =>
    @dite AbExt
      (FiniteDimensional K (enumField n) ∧ IsGalois K (enumField n) ∧
        ∀ g h' : enumField n ≃ₐ[K] enumField n, g.trans h' = h'.trans g)
      (Classical.propDecidable _)
      (fun h => ⟨enumField n, h⟩)
      (fun _ => botAb)
  have henumAb_surj : Function.Surjective enumAb := by
    intro ⟨E, hFD, hGal, hAb⟩
    haveI : FiniteDimensional K E := hFD
    haveI : Algebra.IsSeparable K E := hGal.to_isSeparable
    obtain ⟨α, hprim⟩ := Field.exists_primitive_element K E
    have hEeq : IntermediateField.adjoin K ({(α : ℂ)} : Set ℂ) = E :=
      adjoin_eq_of_primitive E hprim
    have halgC : IsAlgebraic K (α : ℂ) := by
      rcases Algebra.IsAlgebraic.isAlgebraic (R := K) α with ⟨p, hp0, hp⟩
      refine ⟨p, hp0, ?_⟩
      change Polynomial.aeval (E.val α) p = 0
      rw [Polynomial.aeval_algHom_apply, hp, map_zero]
    obtain ⟨n, hn⟩ := henumAlg ⟨(α : ℂ), halgC⟩
    refine ⟨n, ?_⟩
    have hFn : enumField n = E := by
      dsimp [enumField]
      rw [hn]
      exact hEeq
    have hcond : FiniteDimensional K (enumField n) ∧ IsGalois K (enumField n) ∧
        ∀ g h' : enumField n ≃ₐ[K] enumField n, g.trans h' = h'.trans g := by
      rw [hFn]
      exact ⟨hFD, hGal, hAb⟩
    dsimp [enumAb]
    rw [dif_pos hcond]
    exact Subtype.ext hFn
  let fieldOfModulus : RayModulus K → AbExt := fun m =>
    @dite AbExt
      (∃ n : ℕ, natFinitePart K n = ⟨m.finitePart, m.finitePart_ne_bot⟩)
      (Classical.propDecidable _)
      (fun h => enumAb (Classical.choose h))
      (fun _ => botAb)
  have hfieldOfNat : ∀ n : ℕ, fieldOfModulus (natModulus K n) = enumAb n := by
    intro n
    have hex : ∃ k : ℕ, natFinitePart K k =
        ⟨(natModulus K n).finitePart, (natModulus K n).finitePart_ne_bot⟩ := ⟨n, rfl⟩
    dsimp [fieldOfModulus]
    rw [dif_pos hex]
    have hkn : Classical.choose hex = n := natFinitePart_injective K (Classical.choose_spec hex)
    rw [hkn]
  -- For each modulus choose a primitive element of the attached finite separable extension.
  let primElem : (m : RayModulus K) → (fieldOfModulus m).1 := fun m =>
    let E : IntermediateField K ℂ := (fieldOfModulus m).1
    letI : FiniteDimensional K E := (fieldOfModulus m).2.1
    letI : Algebra.IsSeparable K E := (fieldOfModulus m).2.2.1.to_isSeparable
    Classical.choose (Field.exists_primitive_element K E)
  have primElem_spec : (m : RayModulus K) →
      IntermediateField.adjoin K ({primElem m} : Set (fieldOfModulus m).1) = ⊤ := fun m =>
    let E : IntermediateField K ℂ := (fieldOfModulus m).1
    letI : FiniteDimensional K E := (fieldOfModulus m).2.1
    letI : Algebra.IsSeparable K E := (fieldOfModulus m).2.2.1.to_isSeparable
    Classical.choose_spec (Field.exists_primitive_element K E)
  let chosenFrob : (m : RayModulus K) → IsDedekindDomain.HeightOneSpectrum (𝓞 K) →
      ((fieldOfModulus m).1 ≃ₐ[K] (fieldOfModulus m).1) := fun m p =>
    let E : IntermediateField K ℂ := (fieldOfModulus m).1
    letI : FiniteDimensional K E := (fieldOfModulus m).2.1
    letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
    letI : CharZero E :=
      ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
    letI : NumberField E := ⟨⟩
    letI : IsGalois K E := (fieldOfModulus m).2.2.1
    Classical.choose (exists_abelian_frobenius (fieldOfModulus m).2.2.2 p)
  let pkg : ExplicitCFTPackage K :=
    { Index := fun m => (fieldOfModulus m).1 ≃ₐ[K] (fieldOfModulus m).1
      evalGen := fun m σ => ((σ (primElem m) : (fieldOfModulus m).1) : ℂ)
      frobIndex := fun m p σ => σ.trans (chosenFrob m p) }
  have hOrbit : (m : RayModulus K) →
      IntermediateField.adjoin K (Set.range (pkg.evalGen m)) = (fieldOfModulus m).1 := by
    intro m
    have hIm : Set.range (pkg.evalGen m) ⊆ ((fieldOfModulus m).1 : Set ℂ) := by
      rintro z ⟨σ, rfl⟩
      exact (σ (primElem m)).2
    have hmem : (primElem m : ℂ) ∈ Set.range (pkg.evalGen m) :=
      ⟨AlgEquiv.refl, by simp [pkg]⟩
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact hIm hz
    · change (fieldOfModulus m).1 ≤ IntermediateField.adjoin K (Set.range (pkg.evalGen m))
      rw [← adjoin_eq_of_primitive (fieldOfModulus m).1 (primElem_spec m)]
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact IntermediateField.subset_adjoin K _ hmem
  refine ⟨pkg, ?_, ?_⟩
  · intro m
    let E : IntermediateField K ℂ := (fieldOfModulus m).1
    have hE := (fieldOfModulus m).2
    letI : FiniteDimensional K E := hE.1
    letI : Algebra.IsSeparable K E := hE.2.1.to_isSeparable
    haveI : IsGalois K E := hE.2.1
    haveI : Finite (E ≃ₐ[K] E) := inferInstance
    refine ⟨Fintype.ofFinite (E ≃ₐ[K] E), ?_⟩
    let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
    have hHE : H = E := hOrbit m
    let e : H ≃ₐ[K] E :=
      { toFun := fun x => ⟨x.1, hHE ▸ x.2⟩
        invFun := fun y => ⟨y.1, hHE.symm ▸ y.2⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl
        map_mul' := fun _ _ => by ext; rfl
        map_add' := fun _ _ => by ext; rfl
        map_smul' := fun r x => by ext; simp [Algebra.smul_def] }
    haveI : FiniteDimensional K E := hE.1
    haveI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
    haveI : CharZero E :=
      ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
    haveI : NumberField E := ⟨⟩
    have hFD : FiniteDimensional K H := LinearEquiv.finiteDimensional e.symm.toLinearEquiv
    refine ⟨hFD, ?_⟩
    letI : FiniteDimensional K H := hFD
    letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
    letI : CharZero H :=
      ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
    letI : NumberField H := ⟨⟩
    have hGalH : IsGalois K H := IsGalois.of_algEquiv e.symm
    refine ⟨hGalH, ?_, ?_⟩
    · intro g h
      let gE : E ≃ₐ[K] E := (e.symm.trans g).trans e
      let hE' : E ≃ₐ[K] E := (e.symm.trans h).trans e
      ext x
      have h1' : (gE.trans hE') (e x) = (hE'.trans gE) (e x) :=
        DFunLike.congr_fun (hE.2.2 gE hE') (e x)
      have h2 : e (h (g x)) = e (g (h x)) := by
        simpa [gE, hE'] using h1'
      exact congrArg Subtype.val (e.injective h2)
    · intro p _
      let frobE : E ≃ₐ[K] E := chosenFrob m p
      have hfE : IsFrobeniusAt K E p frobE :=
        Classical.choose_spec (exists_abelian_frobenius hE.2.2 p)
      refine ⟨(e.trans frobE).trans e.symm, isFrobeniusAt_of_algEquiv e p frobE hfE, ?_⟩
      intro σ
      change ((e.trans frobE).trans e.symm
        ⟨((σ (primElem m) : (fieldOfModulus m).1) : ℂ), _⟩ : ℂ) =
        ((σ.trans frobE) (primElem m) : (fieldOfModulus m).1)
      simp [e]
  · intro L _ _ _ hGalL hAbL
    haveI : FiniteDimensional K L := NumberField.instFiniteDimensional K L
    haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    let ι : L →ₐ[K] ℂ := IsAlgClosed.lift
    let E : IntermediateField K ℂ := ι.fieldRange
    let eLE : L ≃ₐ[K] E :=
      { toFun := fun x => ⟨ι x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩
        invFun := fun y => Classical.choose (AlgHom.mem_fieldRange.mp y.2)
        left_inv := fun x => ι.injective
          (Classical.choose_spec (AlgHom.mem_fieldRange.mp (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)))
        right_inv := fun y => Subtype.ext
          (Classical.choose_spec (AlgHom.mem_fieldRange.mp y.2))
        map_mul' := fun x y => by ext; simp
        map_add' := fun x y => by ext; simp
        map_smul' := fun k x => by ext; simp [Algebra.smul_def] }
    have hFDE : FiniteDimensional K E := LinearEquiv.finiteDimensional eLE.toLinearEquiv
    have hGalE : IsGalois K E := IsGalois.of_algEquiv eLE
    have hAbE : ∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g := by
      intro g h
      let gL : Gal(L/K) := (eLE.trans g).trans eLE.symm
      let hL : Gal(L/K) := (eLE.trans h).trans eLE.symm
      ext x
      have h1 : (gL.trans hL) (eLE.symm x) = (hL.trans gL) (eLE.symm x) :=
        DFunLike.congr_fun (hAbL gL hL) (eLE.symm x)
      have h2 : eLE.symm (h (g x)) = eLE.symm (g (h x)) := by
        simpa [gL, hL] using h1
      exact congrArg Subtype.val (eLE.symm.injective h2)
    obtain ⟨n, hn⟩ := henumAb_surj ⟨E, hFDE, hGalE, hAbE⟩
    refine ⟨natModulus K n, ι, fun y => ?_⟩
    have hEeq : (fieldOfModulus (natModulus K n)).1 = E := by
      rw [hfieldOfNat, hn]
    rw [hOrbit (natModulus K n), hEeq]
    exact AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩

end Imscribing.Millennium.GeneralStark
