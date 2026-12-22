import Mathlib

/-!
# Locally finite free sheaves and non-free bundles (lift 3)

Algebraic core of lift 3 in the Scholze definition audit: locally finite free
bundles on the affine base, gluing over a comaximal pair of basic opens, and a
concrete non-free rank-one bundle.

A vector bundle on the affine shadow of an adic space is represented by a
finite projective module. Local freeness is stated by localizing at every prime
ideal; the gluing construction patches rank-one free modules on `D(f)` and
`D(g)` along a transition unit on `D(fg)`; the ideal `(2, 1 + √-5)` of
`ℤ[√-5]` gives a locally free rank-one bundle that is not globally free.
-/

namespace ScholzeLocallyFree

open Module Ideal
open scoped Pointwise nonZeroDivisors

/-! ## Part I: locally finite free modules -/

/-- A module is locally free of rank `n` if its localization at every prime
    ideal admits a basis indexed by `Fin n`. -/
def LocallyFreeRank (R : Type*) [CommRing R] (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime],
    Nonempty (Basis (Fin n) (Localization.AtPrime P)
      (LocalizedModule P.primeCompl M))

/-- A finite free module is locally free of the same rank. -/
theorem locallyFreeRank_of_basis {R : Type*} [CommRing R] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (b : Basis (Fin n) R M) :
    LocallyFreeRank R n M := by
  intro P hP
  exact ⟨b.ofIsLocalizedModule (Localization.AtPrime P) P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl M)⟩

/-- An invertible module is locally free of rank one: its localization at any
    prime is invertible over the local ring `R_P`, hence free of rank one. -/
theorem locallyFreeRank_one_of_invertible {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    LocallyFreeRank R 1 M := by
  intro P hP
  let A := Localization.AtPrime P
  let MP := LocalizedModule P.primeCompl M
  letI : IsLocalRing A := inferInstance
  letI : Module.Invertible A MP :=
    Module.Invertible.of_isLocalization P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)
  letI : Module.Free A MP := free_of_flat_of_isLocalRing
  let ι := Module.Free.ChooseBasisIndex A MP
  let b : Basis ι A MP := Module.Free.chooseBasis A MP
  have hcard : Fintype.card ι = 1 := by
    rw [← Module.finrank_eq_card_basis b]
    exact Module.Invertible.finrank_eq_one A MP
  let e : ι ≃ Fin 1 := (Fintype.equivFin ι).trans (finCongr hcard)
  exact ⟨b.reindex e⟩

/-! ## Part II: gluing over a comaximal pair of basic opens -/

section Glue

variable {R : Type*} [CommRing R]

/-- The structural map `R_f → R_{fg}`, using that `f` is invertible in `R_{fg}`
    with inverse `g/(fg)`. -/
noncomputable def awayLeft (f g : R) :
    Localization.Away f →+* Localization.Away (f * g) := by
  let A := Localization.Away (f * g)
  have hfg : IsUnit (algebraMap R A (f * g)) :=
    IsLocalization.map_units (M := Submonoid.powers (f * g)) (S := A)
      ⟨f * g, ⟨1, by simp⟩⟩
  have hf : IsUnit (algebraMap R A f) := by
    rw [map_mul] at hfg
    exact isUnit_of_mul_isUnit_left hfg
  exact Localization.awayLift (algebraMap R A) f hf

/-- The structural map `R_g → R_{fg}`. -/
noncomputable def awayRight (f g : R) :
    Localization.Away g →+* Localization.Away (f * g) := by
  let A := Localization.Away (f * g)
  have hfg : IsUnit (algebraMap R A (f * g)) :=
    IsLocalization.map_units (M := Submonoid.powers (f * g)) (S := A)
      ⟨f * g, ⟨1, by simp⟩⟩
  have hg : IsUnit (algebraMap R A g) := by
    rw [map_mul] at hfg
    exact isUnit_of_mul_isUnit_right hfg
  exact Localization.awayLift (algebraMap R A) g hg

theorem awayLeft_algebraMap (f g r : R) :
    awayLeft f g (algebraMap R (Localization.Away f) r) =
      algebraMap R (Localization.Away (f * g)) r := by
  simp [awayLeft, Localization.awayLift]

theorem awayRight_algebraMap (f g r : R) :
    awayRight f g (algebraMap R (Localization.Away g) r) =
      algebraMap R (Localization.Away (f * g)) r := by
  simp [awayRight, Localization.awayLift]

/-- The Čech gluing of the free rank-one bundles on `D(f)` and `D(g)` along
    the transition unit `u` on `D(fg) = D(f) ∩ D(g)`. -/
def glueRankOne (f g : R) (u : (Localization.Away (f * g))ˣ) :
    Submodule R (Localization.Away f × Localization.Away g) where
  carrier := {v | awayLeft f g v.1 * (u : Localization.Away (f * g)) =
      awayRight f g v.2}
  zero_mem' := by
    change awayLeft f g 0 * (u : Localization.Away (f * g)) = awayRight f g 0
    simp
  add_mem' := by
    intro a b ha hb
    rcases a with ⟨x₁, y₁⟩
    rcases b with ⟨x₂, y₂⟩
    change awayLeft f g x₁ * (u : Localization.Away (f * g)) = awayRight f g y₁ at ha
    change awayLeft f g x₂ * (u : Localization.Away (f * g)) = awayRight f g y₂ at hb
    change awayLeft f g (x₁ + x₂) * (u : Localization.Away (f * g)) = awayRight f g (y₁ + y₂)
    rw [map_add, map_add, add_mul, ha, hb]
  smul_mem' := by
    intro r a ha
    rcases a with ⟨x, y⟩
    change awayLeft f g (r • x) * (u : Localization.Away (f * g)) =
      awayRight f g (r • y)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      awayLeft_algebraMap, awayRight_algebraMap]
    rw [mul_assoc, ha]

end Glue

/-! ## Part III: a concrete locally free rank-one bundle that is not free -/

namespace ZsqrtNegFive

/-- The ring `ℤ[√-5]`. -/
abbrev R : Type := ℤ√(-5)

/-- The element `√-5`. -/
def sqrtd : R := Zsqrtd.sqrtd

@[simp] theorem sqrtd_mul_sqrtd : sqrtd * sqrtd = (-5 : R) := by
  ext <;> norm_num [sqrtd]

theorem one_add_sqrtd_mul_one_sub_sqrtd : (1 + sqrtd) * (1 - sqrtd) = (6 : R) := by
  ext <;> norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul, sqrtd]

/-- The nonprincipal invertible ideal `(2, 1 + √-5)`. -/
def I : Ideal R := Ideal.span ({(2 : R), 1 + sqrtd} : Set R)

/-- Its inverse up to the principal ideal `(2)`: `(2, 1 - √-5)`. -/
def J : Ideal R := Ideal.span ({(2 : R), 1 - sqrtd} : Set R)

theorem I_mul_J : I * J = Ideal.span ({(2 : R)} : Set R) := by
  have hIJ : I * J = Ideal.span
      (({(2 : R), 1 + sqrtd} : Set R) * ({(2 : R), 1 - sqrtd} : Set R)) := by
    unfold I J
    exact Ideal.span_mul_span' _ _
  rw [hIJ]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (Ideal.mem_span_singleton'.mpr ⟨2, by ring⟩)
    · exact (Ideal.mem_span_singleton'.mpr ⟨1 - sqrtd, by ring⟩)
    · exact (Ideal.mem_span_singleton'.mpr ⟨1 + sqrtd, by ring⟩)
    · exact (Ideal.mem_span_singleton'.mpr ⟨3, by
        change (3 : R) * 2 = (1 + sqrtd) * (1 - sqrtd)
        rw [one_add_sqrtd_mul_one_sub_sqrtd]
        norm_num⟩)
  · rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    have h4 : (4 : R) ∈ Ideal.span
        (({(2 : R), 1 + sqrtd} : Set R) * ({(2 : R), 1 - sqrtd} : Set R)) :=
      Ideal.subset_span ⟨(2 : R), by simp, (2 : R), by simp, by norm_num⟩
    have h6 : (6 : R) ∈ Ideal.span
        (({(2 : R), 1 + sqrtd} : Set R) * ({(2 : R), 1 - sqrtd} : Set R)) := by
      rw [← one_add_sqrtd_mul_one_sub_sqrtd]
      exact Ideal.subset_span ⟨1 + sqrtd, by simp, 1 - sqrtd, by simp, rfl⟩
    have h2 : (6 : R) - 4 = 2 := by norm_num
    rw [← h2]
    exact Ideal.sub_mem _ h6 h4

/-- The ring homomorphism `ℤ[√-5] → ZMod 2` sending `√-5` to `1`. -/
def toF2 : R →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

@[simp] theorem toF2_sqrtd : toF2 sqrtd = 1 := by
  simp [toF2, sqrtd]

theorem one_not_mem_I : (1 : R) ∉ I := by
  intro h1
  have hmem : I ≤ RingHom.ker toF2 := by
    rw [I, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change toF2 (2 : R) = 0
      change (2 : ZMod 2) = 0
      decide
    · change toF2 (1 + sqrtd) = 0
      change (1 + 1 : ZMod 2) = 0
      decide
  have : toF2 1 = 0 := hmem h1
  norm_num at this

/-- `I` is not a principal ideal. -/
theorem I_not_isPrincipal : ¬ I.IsPrincipal := by
  intro hprin
  rcases hprin.principal with ⟨g, hg⟩
  have h2I : (2 : R) ∈ I := Ideal.subset_span (by simp [I])
  have hsI : (1 + sqrtd : R) ∈ I := Ideal.subset_span (by simp [I])
  rw [hg] at h2I hsI
  obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton'.mp h2I)
  obtain ⟨b, hb⟩ := (Ideal.mem_span_singleton'.mp hsI)
  have hnorm_two : Zsqrtd.norm (2 : R) = 4 := by norm_num [Zsqrtd.norm]
  have hnorm2' : a.norm * g.norm = 4 := by
    have := congrArg Zsqrtd.norm ha
    rwa [Zsqrtd.norm_mul, hnorm_two] at this
  have hnorm2 : g.norm ∣ 4 := ⟨a.norm, by rw [mul_comm]; exact hnorm2'.symm⟩
  have hnorm_s : (1 + sqrtd : R).norm = 6 := by norm_num [Zsqrtd.norm, sqrtd]
  have hnorm6' : b.norm * g.norm = 6 := by
    have := congrArg Zsqrtd.norm hb
    simpa [Zsqrtd.norm_mul, hnorm_s] using this
  have hnorm6 : g.norm ∣ 6 := ⟨b.norm, by rw [mul_comm]; exact hnorm6'.symm⟩
  have hnorm_dvd2 : g.norm ∣ 2 := by
    have h := dvd_sub hnorm6 hnorm2
    norm_num at h ⊢
    exact h
  have hgnonneg : 0 ≤ g.norm := Zsqrtd.norm_nonneg (by norm_num) g
  have hgne : g ≠ 0 := by
    intro hgz
    subst g
    simp [I] at hg h2I hsI
  have hnormne : g.norm ≠ 0 := by
    exact mt (Zsqrtd.norm_eq_zero_iff (by norm_num) g).mp hgne
  have hnat : g.norm.natAbs ∣ 2 := by
    simpa using (Int.natAbs_dvd_natAbs.mpr hnorm_dvd2)
  have hnorm_cases : g.norm = 1 ∨ g.norm = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hnat with h | h
    · left
      calc g.norm = (g.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hgnonneg).symm
        _ = 1 := by rw [h]; norm_num
    · right
      calc g.norm = (g.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hgnonneg).symm
        _ = 2 := by rw [h]; norm_num
  rcases hnorm_cases with hnorm1 | hnorm2'
  · have hunit : IsUnit g := (Zsqrtd.norm_eq_one_iff' (by norm_num) g).mp hnorm1
    have htop : I = ⊤ := by
      rw [hg]
      exact (Ideal.span_singleton_eq_top).mpr hunit
    have h1I : (1 : R) ∈ I := by rw [htop]; trivial
    exact one_not_mem_I h1I
  · have hnorm_def : g.norm = g.re * g.re + 5 * (g.im * g.im) := by
      rw [Zsqrtd.norm_def]
      ring
    have hreim : g.re * g.re + 5 * (g.im * g.im) = 2 := by
      rw [hnorm_def] at hnorm2'
      exact hnorm2'
    have him0 : g.im = 0 := by
      by_contra him
      have himpos : 0 < g.im * g.im := mul_self_pos.mpr him
      have hre_nonneg : 0 ≤ g.re * g.re := mul_self_nonneg g.re
      nlinarith
    have hre2 : g.re * g.re = 2 := by
      rw [him0] at hreim
      norm_num at hreim
      exact hreim
    have hre_le : g.re ≤ 2 := by nlinarith [sq_nonneg (g.re - 2)]
    have hre_ge : -2 ≤ g.re := by nlinarith [sq_nonneg (g.re + 2)]
    interval_cases g.re <;> norm_num at hre2

/-! ### Invertibility, local freeness, and non-freeness of `I` -/

/-- `ℤ[√-5]` is a domain by the norm. -/
instance instNoZeroDivisorsR : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hnorm : a.norm * b.norm = 0 := by
      have := congrArg Zsqrtd.norm hab
      simpa [Zsqrtd.norm_mul, Zsqrtd.norm_zero] using this
    have hcases : a.norm = 0 ∨ b.norm = 0 := mul_eq_zero.mp hnorm
    rcases hcases with ha | hb
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp ha)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp hb)

instance instIsDomainR : IsDomain R := NoZeroDivisors.to_isDomain R

/-- The fraction field of `ℤ[√-5]`. -/
abbrev K := FractionRing R

noncomputable instance instFieldK : Field K := FractionRing.field R

/-- `I` is an invertible fractional ideal, with inverse `(1/2)J`; the
    relation `I·J = (2)` makes `I · (1/2)J = 1`. -/
noncomputable def IfracUnit : (FractionalIdeal R⁰ K)ˣ := by
  have hIJfrac : (I : FractionalIdeal R⁰ K) * (J : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (2 : R)) := by
    rw [← FractionalIdeal.coeIdeal_mul, I_mul_J,
      FractionalIdeal.coeIdeal_span_singleton]
  have h2_ne : algebraMap R K (2 : R) ≠ 0 := by
    intro h
    have h2 : (2 : R) = 0 := (IsFractionRing.injective R K) (by simpa using h)
    norm_num at h2
  refine Units.mkOfMulEqOne (I : FractionalIdeal R⁰ K)
    (FractionalIdeal.spanSingleton R⁰ ((2 : K)⁻¹) * (J : FractionalIdeal R⁰ K)) ?_
  calc
    (I : FractionalIdeal R⁰ K) *
        (FractionalIdeal.spanSingleton R⁰ ((2 : K)⁻¹) * (J : FractionalIdeal R⁰ K))
      = FractionalIdeal.spanSingleton R⁰ ((2 : K)⁻¹) *
          ((I : FractionalIdeal R⁰ K) * (J : FractionalIdeal R⁰ K)) := by ac_rfl
    _ = FractionalIdeal.spanSingleton R⁰ ((2 : K)⁻¹) *
          FractionalIdeal.spanSingleton R⁰ (algebraMap R K (2 : R)) := by rw [hIJfrac]
    _ = FractionalIdeal.spanSingleton R⁰ (((2 : K)⁻¹) * algebraMap R K (2 : R)) := by
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
    _ = 1 := by
          have h2cast : (2 : K) = algebraMap R K (2 : R) :=
            (map_ofNat (algebraMap R K) 2).symm
          rw [h2cast, inv_mul_cancel₀ h2_ne, FractionalIdeal.spanSingleton_one]

/-- `I` as an invertible `R`-submodule of its fraction field. -/
noncomputable def IfracSubmoduleUnit : (Submodule R K)ˣ :=
  Units.map (FractionalIdeal.coeSubmoduleHom (R := R) (S := R⁰) (P := K)).toMonoidHom
    IfracUnit

/-- The integral ideal `I` is linearly equivalent to its image in `K`. -/
noncomputable def idealEquivCoe :
    I ≃ₗ[R] ((I : FractionalIdeal R⁰ K) : Submodule R K) where
  toFun x := ⟨algebraMap R K x.1, (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨Classical.choose ((FractionalIdeal.mem_coeIdeal R⁰).mp y.2),
      (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal R⁰).mp y.2)).1⟩
  left_inv x := by
    apply Subtype.ext
    exact (IsFractionRing.injective R K)
      (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal R⁰).mp
        ((FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨x.1, x.2, rfl⟩ :
          algebraMap R K x.1 ∈ (I : FractionalIdeal R⁰ K)))).2
  right_inv y := by
    apply Subtype.ext
    exact (Classical.choose_spec ((FractionalIdeal.mem_coeIdeal R⁰).mp y.2)).2
  map_add' x y := by
    ext
    simp
  map_smul' r x := by
    ext
    simp [Algebra.smul_def]

/-- `I` is an invertible `R`-module, hence finite projective of rank one. -/
noncomputable instance I_invertible : Module.Invertible R I := by
  letI : Module.Invertible R ((IfracSubmoduleUnit : Submodule R K)) := inferInstance
  have hsub : ((I : FractionalIdeal R⁰ K) : Submodule R K) =
      (IfracSubmoduleUnit : Submodule R K) := rfl
  let e : I ≃ₗ[R] (IfracSubmoduleUnit : Submodule R K) :=
    idealEquivCoe.trans (LinearEquiv.ofEq _ _ hsub)
  exact Module.Invertible.congr e.symm

/-- The rank-one bundle `I` is locally free of rank one at every prime. -/
theorem I_locallyFreeRank_one : LocallyFreeRank R 1 I :=
  locallyFreeRank_one_of_invertible

/-- The rank-one bundle `I` is finite projective. -/
theorem I_finite : Module.Finite R I := inferInstance

/-- The rank-one bundle `I` is projective. -/
theorem I_projective : Projective R I := inferInstance

/-- The invertible bundle `I` is not free: an invertible free module is
    isomorphic to `R`, which would make the ideal `I` principal. -/
theorem I_not_free : ¬ Module.Free R I := by
  intro hfree
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := R) (M := I)).mp hfree
  let g : R := e.symm 1
  have hprin : I = Ideal.span ({g} : Set R) := by
    simpa [g] using (Submodule.eq_span_singleton_of_surjective e.symm.surjective)
  exact I_not_isPrincipal ⟨⟨g, hprin⟩⟩

end ZsqrtNegFive

#print axioms LocallyFreeRank
#print axioms locallyFreeRank_of_basis
#print axioms locallyFreeRank_one_of_invertible
#print axioms glueRankOne
#print axioms ZsqrtNegFive.I_mul_J
#print axioms ZsqrtNegFive.one_not_mem_I
#print axioms ZsqrtNegFive.I_not_isPrincipal
#print axioms ZsqrtNegFive.IfracUnit
#print axioms ZsqrtNegFive.I_invertible
#print axioms ZsqrtNegFive.I_locallyFreeRank_one
#print axioms ZsqrtNegFive.I_finite
#print axioms ZsqrtNegFive.I_projective
#print axioms ZsqrtNegFive.I_not_free

end ScholzeLocallyFree
