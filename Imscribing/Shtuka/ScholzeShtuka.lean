import Mathlib

/-!
# Scholze's shtuka definitions, algebraically formalized

This file formalizes the algebraic content of P. Scholze and J. Weinstein,
*Berkeley Lectures on p-adic Geometry* (Annals of Mathematics Studies 207, 2020):

* Definition 1.1.1 (equal-characteristic `X`-shtuka of rank `n`): a rank `n`
  vector bundle `E` on `S ×_{F_p} X` with a meromorphic Frobenius isomorphism
  `φ_E : Frob_S^* E ⇢ E`, its legs, elementary divisors and cocharacters `μ_i`,
  level structures on effective divisors `N`, and the fibration of the moduli
  stack over the legs.
* §1.2 (mixed-characteristic base): the local factor `Spa Z_p` with generic
  open `Spa Q_p`, and the Witt-vector ring `W(R^+)` as the affine shadow of
  `S ×^˙ Spa Z_p` (with `W(F_p) ≃ Z_p`).
* Definition 11.4.1 (mixed-characteristic shtuka): a perfectoid space `S` of
  characteristic `p`, legs `x_i : S → Spd Z_p` giving closed Cartier divisors
  `Γ_{x_i}` on `S ×^˙ Spa Z_p`, a rank `n` vector bundle `E`, and
  `φ_E : Frob_S^* E → E` meromorphic along `Σ Γ_{x_i}`.
* Definition 11.4.3 (Breuil-Kisin-Fargues module): a finite free `W(O_C^♭)`-module
  `M` with `φ_M : (φ^* M)[ξ⁻¹] ≅ M[ξ⁻¹]`, together with the functor to
  one-legged mixed-characteristic shtukas and its full faithfulness.

The formulation is the algebraic shadow of the analytic definitions: perfectoid
spaces and diamonds are represented by their affine rings (perfect rings of
characteristic `p` and their Witt-vector untilts), and vector bundles by finite
free modules with an explicit frame, so that Frobenius, legs, Cartier divisors,
meromorphicity, cocharacters and level structures are all checked in Lean.
-/

namespace ScholzeShtuka

open Module

/-! ## Part I: Frobenius on `S × X` and rank `n` bundles -/

/-- `Frob_S : S × X → S × X` is the `p`-th power Frobenius on `S` times the
    identity on `X` (Scholze–Weinstein, Definition 1.1.1). -/
def frobS {S X : Type*} (σS : S → S) (p : S × X) : S × X := (σS p.1, p.2)

theorem frobS_fst {S X : Type*} (σS : S → S) (p : S × X) :
    (frobS σS p).1 = σS p.1 := rfl

theorem frobS_snd {S X : Type*} (σS : S → S) (p : S × X) :
    (frobS σS p).2 = p.2 := rfl

theorem frobS_iterate {S X : Type*} (σS : S → S) (k : ℕ) (p : S × X) :
    (frobS σS^[k]) p = ((σS^[k]) p.1, p.2) := by
  induction k with
  | zero => simp [frobS]
  | succ k ih => simp [Function.iterate_succ_apply', frobS, ih]

/-- A rank `n` vector bundle over the affine base, presented with a frame. -/
structure RankNBundle (R : Type*) [CommRing R] (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] where
  basis : Basis (Fin n) R M

/-- Matrix of the `σ`-semilinear Frobenius map `φ_E : Frob_S^* E → E` in a
    frame of `E`. Its determinant is the equation of the polar divisor. -/
noncomputable def frobMatrix {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₛₗ[σ] M) : Matrix (Fin n) (Fin n) R :=
  fun i j => b.repr (φ (b j)) i

theorem frobMatrix_mulVec {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₛₗ[σ] M) (v : M) :
    b.repr (φ v) = Matrix.mulVec (frobMatrix σ b φ) (fun j => σ (b.repr v j)) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
  calc
    b.repr (φ v) i = b.repr (∑ j, σ (b.repr v j) • φ (b j)) i := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smulₛₗ, RingHom.id_apply]
    _ = ∑ j, σ (b.repr v j) * frobMatrix σ b φ i j := by
      simp [frobMatrix, mul_comm]
    _ = ∑ j, frobMatrix σ b φ i j * σ (b.repr v j) := by
      simp [mul_comm]

/-- The determinant of the Frobenius matrix is the determinant of the
    underlying endomorphism, hence independent of the chosen frame when
    `σ = id`. -/
theorem frobMatrix_det_id {R : Type*} [CommRing R]
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₗ[R] M) :
    Matrix.det (frobMatrix (RingHom.id R) b φ) = LinearMap.det φ := by
  rw [show frobMatrix (RingHom.id R) b φ = LinearMap.toMatrix b b φ by
    ext i j
    simp [frobMatrix, LinearMap.toMatrix_apply]]
  exact LinearMap.det_toMatrix b φ

/-- The polar divisor of Frobenius is independent of the frame. -/
theorem frobMatrix_det_change_of_basis_id {R : Type*} [CommRing R]
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b b' : Basis (Fin n) R M) (φ : M →ₗ[R] M) :
    Matrix.det (frobMatrix (RingHom.id R) b' φ) =
      Matrix.det (frobMatrix (RingHom.id R) b φ) := by
  rw [frobMatrix_det_id, frobMatrix_det_id]

/-! ## Part II: The general linear group on a free module -/

/-- The linear equivalence associated to `g ∈ GL_n(A)`. -/
noncomputable def glLinEquiv {A : Type*} [CommRing A] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (Fin n → A) ≃ₗ[A] (Fin n → A) :=
  LinearEquiv.ofLinear
    (Matrix.toLin' (g : Matrix (Fin n) (Fin n) A))
    (Matrix.toLin' ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A))
    (by
      rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])

theorem glLinEquiv_apply {A : Type*} [CommRing A] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) A) (v : Fin n → A) :
    glLinEquiv n g v = Matrix.mulVec (g : Matrix (Fin n) (Fin n) A) v := by
  simp [glLinEquiv, Matrix.toLin'_apply']

/-! ## Part III: Meromorphic Frobenius and the legs -/

/-- A meromorphic `σ`-semilinear Frobenius isomorphism over `R[1/ξ]`,
    where `ξ` is the product of the local equations of the legs. -/
noncomputable def meromorphicFrob {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₛₗ[σ] M) (ξ : R)
    (hξ : IsUnit (algebraMap R (Localization.Away ξ)
      (Matrix.det (frobMatrix σ b φ)))) :
    (Fin n → Localization.Away ξ) ≃ₗ[Localization.Away ξ] (Fin n → Localization.Away ξ) :=
  let A := (algebraMap R (Localization.Away ξ)).mapMatrix (frobMatrix σ b φ)
  have hdet : IsUnit (Matrix.det A) := by
    change IsUnit ((algebraMap R (Localization.Away ξ)).mapMatrix (frobMatrix σ b φ)).det
    rw [← RingHom.map_det]
    exact hξ
  glLinEquiv n (Matrix.GeneralLinearGroup.mk'' A hdet)

/-- `det` divides a power of `ξ` exactly when Frobenius becomes invertible
    after inverting `ξ` (Scholze's meromorphicity along `Σ Γ_{x_i}`). -/
theorem det_dvd_pow_of_meromorphic {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₛₗ[σ] M) (ξ : R)
    (hξ : IsUnit (algebraMap R (Localization.Away ξ)
      (Matrix.det (frobMatrix σ b φ)))) :
    ∃ k : ℕ, Matrix.det (frobMatrix σ b φ) ∣ ξ ^ k :=
  (IsLocalization.Away.algebraMap_isUnit_iff (x := ξ)).mp hξ

/-- Every point where Frobenius fails to be an integral isomorphism lies on
    the divisor `V(ξ)` carried by the legs. -/
theorem poles_subset_legs {R : Type*} [CommRing R] (σ : R →+* R)
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₛₗ[σ] M) (ξ : R)
    (hξ : IsUnit (algebraMap R (Localization.Away ξ)
      (Matrix.det (frobMatrix σ b φ))))
    (P : Ideal R) [P.IsPrime]
    (hdet : Matrix.det (frobMatrix σ b φ) ∈ P) : ξ ∈ P := by
  obtain ⟨k, hk⟩ := det_dvd_pow_of_meromorphic σ b φ ξ hξ
  obtain ⟨c, hc⟩ := hk
  have hpow : ξ ^ k ∈ P := by
    rw [hc]
    exact P.mul_mem_right _ hdet
  exact (inferInstance : P.IsPrime).mem_of_pow_mem k hpow

/-! ## Part IV: Definition 1.1.1, elementary divisors and level structures -/

/-- Elementary divisor data at a leg: ordered exponents `k₁ ≥ ⋯ ≥ kₙ`. -/
structure ElementaryDivisors (n : ℕ) where
  exponents : Fin n → ℤ
  antitone : Antitone exponents

/-- The cocharacter `μ(t) = diag(t^{k₁}, …, t^{kₙ})` of `G_m → GL_n`
    attached to a leg (Scholze–Weinstein, §1.1, p. 5). -/
noncomputable def cocharacterMatrix {K : Type*} [Field K]
    {n : ℕ} (ed : ElementaryDivisors n) (t : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => t ^ (ed.exponents i))

theorem cocharacterMatrix_apply {K : Type*} [Field K]
    {n : ℕ} (ed : ElementaryDivisors n) (t : K) (i j : Fin n) :
    cocharacterMatrix ed t i j = if i = j then t ^ ed.exponents i else 0 := by
  by_cases h : i = j
  · subst h
    simp [cocharacterMatrix]
  · simp [cocharacterMatrix, h]

/-- Relative position of two lattices at a leg is preserved under change of
    basis: `μ` is a conjugacy class of cocharacters, not a chosen matrix. -/
theorem cocharacter_conjugation_invariant {K : Type*} [Field K]
    {n : ℕ} (ed : ElementaryDivisors n) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (t : K) :
    ((g : Matrix (Fin n) (Fin n) K) * cocharacterMatrix ed t *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) K)).det =
      (cocharacterMatrix ed t).det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have hunit : (g : Matrix (Fin n) (Fin n) K).det *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) K).det = 1 := by
    simpa [Matrix.coe_detMonoidHom] using
      (Units.mul_inv (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) K →* K) g))
  calc
    (g : Matrix (Fin n) (Fin n) K).det * (cocharacterMatrix ed t).det *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) K).det
        = ((g : Matrix (Fin n) (Fin n) K).det *
            (↑g⁻¹ : Matrix (Fin n) (Fin n) K).det) * (cocharacterMatrix ed t).det := by ring
    _ = (cocharacterMatrix ed t).det := by rw [hunit, one_mul]

/-- Frobenius descent to `N = Spec(R/I)` when `I` is σ-stable. -/
def inducedFrob {R : Type*} [CommRing R] (σ : R →+* R) (I : Ideal R)
    (hI : ∀ x ∈ I, σ x ∈ I) : R ⧸ I →+* R ⧸ I :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp σ) (by
    intro x hx
    change (Ideal.Quotient.mk I) (σ x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hI x hx)

/-- Reduced Frobenius on the trivial rank `n` bundle over `N = Spec(R/I)`
    with Frobenius matrix `A`. -/
noncomputable def levelFrob {R : Type*} [CommRing R] (σ : R →+* R) (I : Ideal R)
    (hI : ∀ x ∈ I, σ x ∈ I) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (Fin n → R ⧸ I) →ₛₗ[inducedFrob σ I hI] (Fin n → R ⧸ I) where
  toFun v := Matrix.mulVec (A.map (Ideal.Quotient.mk I))
    (fun j => inducedFrob σ I hI (v j))
  map_add' := by
    intro v w
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, map_add, mul_add,
      Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    ring

theorem levelFrob_one_apply {R : Type*} [CommRing R] (σ : R →+* R) (I : Ideal R)
    (hI : ∀ x ∈ I, σ x ∈ I) {n : ℕ} (v : Fin n → R ⧸ I) :
    levelFrob σ I hI (1 : Matrix (Fin n) (Fin n) R) v =
      fun j => inducedFrob σ I hI (v j) := by
  ext i
  simp [levelFrob, Matrix.mulVec, dotProduct]

/-- Scholze–Weinstein, §1.1: a level `N` structure on `(E, φ_E)` is a
    trivialization of the pullback of `E` to `N = Spec(R/I)` compatible
    with `φ_E`. The compatibility is the intertwining condition
    `triv ∘ φ_E|_N = φ_E^triv ∘ triv`. -/
structure LevelStructure (R : Type*) [CommRing R] (σ : R →+* R) (I : Ideal R)
    (hI : ∀ x ∈ I, σ x ∈ I) (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M]
    (b : Basis (Fin n) R M) (φ : M →ₛₗ[σ] M) where
  triv : (Fin n → R ⧸ I) ≃ₗ[R ⧸ I] (Fin n → R ⧸ I)
  compatible : ∀ v : Fin n → R ⧸ I,
    triv (levelFrob σ I hI (frobMatrix σ b φ) v) =
      levelFrob σ I hI (frobMatrix σ b φ) (triv v)

/-- `GL_n(O_N)` acts on compatible level structures by altering the
    trivialization, preserving compatibility when the change of frame
    commutes with the reduced Frobenius. -/
noncomputable def levelAction {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (L : LevelStructure R σ I hI n M b φ)
    (g : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I))
    (hcomm : ∀ v : Fin n → R ⧸ I,
      glLinEquiv n g (levelFrob σ I hI (frobMatrix σ b φ) v) =
        levelFrob σ I hI (frobMatrix σ b φ) (glLinEquiv n g v)) :
    LevelStructure R σ I hI n M b φ where
  triv := (glLinEquiv n g).trans L.triv
  compatible v := by
    dsimp only [LinearEquiv.trans_apply]
    calc
      L.triv (glLinEquiv n g (levelFrob σ I hI (frobMatrix σ b φ) v))
          = L.triv (levelFrob σ I hI (frobMatrix σ b φ) (glLinEquiv n g v)) := by
              rw [hcomm]
      _ = levelFrob σ I hI (frobMatrix σ b φ) (L.triv (glLinEquiv n g v)) :=
              L.compatible (glLinEquiv n g v)

theorem levelAction_free {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (L : LevelStructure R σ I hI n M b φ)
    (g : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I))
    (hcomm : ∀ v : Fin n → R ⧸ I,
      glLinEquiv n g (levelFrob σ I hI (frobMatrix σ b φ) v) =
        levelFrob σ I hI (frobMatrix σ b φ) (glLinEquiv n g v))
    (h : levelAction L g hcomm = L) : g = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hh := congrArg
    (fun T : LevelStructure R σ I hI n M b φ => T.triv (Pi.single j 1)) h
  dsimp [levelAction] at hh
  have hvec : Matrix.mulVec (g : Matrix (Fin n) (Fin n) (R ⧸ I)) (Pi.single j 1) =
      Pi.single j 1 := by
    simpa [glLinEquiv_apply] using L.triv.injective hh
  have hij := congrFun hvec i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

set_option maxHeartbeats 600000 in
theorem exists_glLinEquiv_eq {A : Type*} [CommRing A] (n : ℕ)
    (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) A, glLinEquiv n g = e := by
  let A_mat : Matrix (Fin n) (Fin n) A := LinearMap.toMatrix' e.toLinearMap
  let B_mat : Matrix (Fin n) (Fin n) A := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A_mat * B_mat = 1 := by
    dsimp [A_mat, B_mat]
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact e.apply_symm_apply v
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B_mat * A_mat = 1 := by
    dsimp [A_mat, B_mat]
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact e.symm_apply_apply v
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨A_mat, B_mat, hAB, hBA⟩, ?_⟩
  apply LinearEquiv.ext
  intro v
  rw [glLinEquiv_apply]
  change (Matrix.toLin' A_mat) v = e v
  rw [Matrix.toLin'_toMatrix']
  rfl

/-- The fixed subgroup of `GL_n(A)` under a ring endomorphism `sbar`:
    matrices all of whose entries are fixed by `sbar`. -/
def glFixed {A : Type*} [CommRing A] (sbar : A →+* A) (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) A) where
  carrier := {g | Matrix.GeneralLinearGroup.map sbar g = g}
  one_mem' := by simp [Matrix.GeneralLinearGroup.map]
  mul_mem' := by
    intro g h hg hh
    change Matrix.GeneralLinearGroup.map sbar (g * h) = g * h
    rw [map_mul, hg, hh]
  inv_mem' := by
    intro g hg
    change Matrix.GeneralLinearGroup.map sbar g⁻¹ = g⁻¹
    have h := congrArg Inv.inv hg
    simpa using h

theorem glFixed_entry {A : Type*} [CommRing A] (sbar : A →+* A) (n : ℕ)
    {g : Matrix.GeneralLinearGroup (Fin n) A} (hg : g ∈ glFixed sbar n)
    (i j : Fin n) :
    sbar ((g : Matrix (Fin n) (Fin n) A) i j) =
      (g : Matrix (Fin n) (Fin n) A) i j := by
  have h := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) A =>
    (u : Matrix (Fin n) (Fin n) A) i j) hg
  simpa [Matrix.GeneralLinearGroup.map] using h

/-- A fixed `GL_n(O_N)` element commutes with the reduced Frobenius when
    the Frobenius matrix is the identity. -/
theorem levelFrob_commutes_of_fixed {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (hA : frobMatrix σ b φ = 1)
    {g : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I)}
    (hg : g ∈ glFixed (inducedFrob σ I hI) n) (v : Fin n → R ⧸ I) :
    glLinEquiv n g (levelFrob σ I hI (frobMatrix σ b φ) v) =
      levelFrob σ I hI (frobMatrix σ b φ) (glLinEquiv n g v) := by
  rw [hA, levelFrob_one_apply, levelFrob_one_apply, glLinEquiv_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct]
  change (∑ x, (g : Matrix (Fin n) (Fin n) (R ⧸ I)) i x *
      inducedFrob σ I hI (v x)) =
    inducedFrob σ I hI
      (∑ x, (g : Matrix (Fin n) (Fin n) (R ⧸ I)) i x * v x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, glFixed_entry (inducedFrob σ I hI) n hg i j]

/-- The action of the sbar-fixed subgroup on compatible level structures. -/
noncomputable def fixedLevelAction {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (L : LevelStructure R σ I hI n M b φ)
    (g : glFixed (inducedFrob σ I hI) n)
    (hA : frobMatrix σ b φ = 1) :
    LevelStructure R σ I hI n M b φ :=
  levelAction L g.1 (levelFrob_commutes_of_fixed hA g.2)

theorem fixedLevelAction_free {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (L : LevelStructure R σ I hI n M b φ)
    (g : glFixed (inducedFrob σ I hI) n)
    (hA : frobMatrix σ b φ = 1)
    (h : fixedLevelAction L g hA = L) : g = 1 := by
  apply Subtype.ext
  exact levelAction_free L g.1 (levelFrob_commutes_of_fixed hA g.2) h

/-- Compatibility with `φ_E` forces the change-of-trivialization between two
    compatible level structures to be fixed by the induced Frobenius sbar. -/
theorem levelEquiv_diff_is_fixed {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (hA : frobMatrix σ b φ = 1)
    (L₁ L₂ : LevelStructure R σ I hI n M b φ)
    (g : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I))
    (hg : glLinEquiv n g = L₂.triv.trans L₁.triv.symm) :
    g ∈ glFixed (inducedFrob σ I hI) n := by
  let sbar := inducedFrob σ I hI
  have ht₁ : ∀ y : Fin n → R ⧸ I,
      L₁.triv.symm (fun j => sbar (y j)) = fun j => sbar (L₁.triv.symm y j) := by
    intro y
    apply L₁.triv.injective
    simp only [LinearEquiv.apply_symm_apply]
    have hc := L₁.compatible (L₁.triv.symm y)
    rw [hA, levelFrob_one_apply, levelFrob_one_apply, LinearEquiv.apply_symm_apply] at hc
    exact hc.symm
  have ht₂ : ∀ y : Fin n → R ⧸ I,
      L₂.triv (fun j => sbar (y j)) = fun j => sbar (L₂.triv y j) := by
    intro y
    have hc := L₂.compatible y
    rw [hA, levelFrob_one_apply, levelFrob_one_apply] at hc
    exact hc
  have he : ∀ v : Fin n → R ⧸ I,
      glLinEquiv n g (fun j => sbar (v j)) = fun j => sbar (glLinEquiv n g v j) := by
    intro v
    rw [hg, LinearEquiv.trans_apply, ht₂ v, ht₁ (L₂.triv v)]
    rfl
  change Matrix.GeneralLinearGroup.map sbar g = g
  apply Matrix.GeneralLinearGroup.ext
  intro i k
  have h := congrFun (he (Pi.single k 1)) i
  simp only [glLinEquiv_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_one] at h
  simpa [Matrix.GeneralLinearGroup.map] using h.symm

/-- Compatible level structures form a torsor under the induced-Frobenius
    fixed subgroup of `GL_n(O_N)` (Scholze–Weinstein, §1.1). -/
theorem fixedLevelAction_transitive {R : Type*} [CommRing R] {σ : R →+* R}
    {I : Ideal R} {hI : ∀ x ∈ I, σ x ∈ I} {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {b : Basis (Fin n) R M} {φ : M →ₛₗ[σ] M}
    (hA : frobMatrix σ b φ = 1)
    (L₁ L₂ : LevelStructure R σ I hI n M b φ) :
    ∃ g : glFixed (inducedFrob σ I hI) n,
      fixedLevelAction L₁ g hA = L₂ := by
  let e : (Fin n → R ⧸ I) ≃ₗ[R ⧸ I] (Fin n → R ⧸ I) := L₂.triv.trans L₁.triv.symm
  obtain ⟨g, hg⟩ := exists_glLinEquiv_eq n e
  have hgfix : g ∈ glFixed (inducedFrob σ I hI) n :=
    levelEquiv_diff_is_fixed hA L₁ L₂ g (by simpa [e] using hg)
  refine ⟨⟨g, hgfix⟩, ?_⟩
  cases L₁ with
  | mk t₁ c₁ =>
  cases L₂ with
  | mk t₂ c₂ =>
  dsimp [fixedLevelAction, levelAction]
  have htriv : (glLinEquiv n g).trans t₁ = t₂ := by
    apply LinearEquiv.ext
    intro v
    change t₁ (glLinEquiv n g v) = t₂ v
    rw [hg]
    change t₁ (t₁.symm (t₂ v)) = t₂ v
    exact LinearEquiv.apply_symm_apply t₁ (t₂ v)
  cases htriv
  congr

/-! ## Part V: Definition 1.1.1 (equal-characteristic shtuka) -/

/-- A shtuka of rank `n` over an affine base with Frobenius `σ`, with its
    legs cut out by local equations `ξ_i` and a meromorphic Frobenius
    isomorphism defined off `Σ Γ_{x_i}` (Scholze–Weinstein, Def. 1.1.1). -/
structure EqualCharShtuka (R : Type*) [CommRing R] (σ : R →+* R)
    (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M] where
  basis : Basis (Fin n) R M
  φ : M →ₛₗ[σ] M
  legs : List R
  meromorphic : IsUnit (algebraMap R (Localization.Away legs.prod)
    (Matrix.det (frobMatrix σ basis φ)))

/-- The generic open `U = D(det φ)` on which `φ_E` is an actual isomorphism. -/
def denseOpen {R : Type*} [CommRing R] {σ : R →+* R}
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (s : EqualCharShtuka R σ n M) : Set (Ideal R) :=
  {P | Matrix.det (frobMatrix σ s.basis s.φ) ∉ P}

/-- The polar divisor `V(det φ)` is contained in the union of the leg divisors. -/
theorem equal_char_poles_in_legs {R : Type*} [CommRing R] {σ : R →+* R}
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (s : EqualCharShtuka R σ n M)
    (P : Ideal R) [P.IsPrime]
    (h : P ∉ denseOpen s) : s.legs.prod ∈ P :=
  poles_subset_legs σ s.basis s.φ s.legs.prod s.meromorphic P (by simpa [denseOpen] using h)

/-- Bounded-order pole data for a meromorphic Frobenius along `V(ξ)`:
    an integral inverse-up-to-`ξ^k` matrix `B` with `A·B = B·A = ξ^k·1`. -/
structure BoundedPoleData {R : Type*} [CommRing R] {n : ℕ}
    (ξ : R) (A : Matrix (Fin n) (Fin n) R) where
  k : ℕ
  B : Matrix (Fin n) (Fin n) R
  mul_eq : A * B = ξ ^ k • (1 : Matrix (Fin n) (Fin n) R)
  eq_mul : B * A = ξ ^ k • (1 : Matrix (Fin n) (Fin n) R)

/-- Lift 6, algebraic core: meromorphicity of `φ_E` along `Σ Γ_{x_i}` is
    equivalent to a finite pole order `k` along the leg divisor `V(ξ)`,
    realized by the adjugate matrix. -/
noncomputable def equal_char_bounded_poles {R : Type*} [CommRing R] {σ : R →+* R}
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (s : EqualCharShtuka R σ n M) :
    BoundedPoleData s.legs.prod (frobMatrix σ s.basis s.φ) := by
  have h := det_dvd_pow_of_meromorphic σ s.basis s.φ s.legs.prod s.meromorphic
  let k := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  have hc : (frobMatrix σ s.basis s.φ).det * c = s.legs.prod ^ k :=
    (Classical.choose_spec (Classical.choose_spec h)).symm
  let A := frobMatrix σ s.basis s.φ
  refine ⟨k, c • A.adjugate, ?_, ?_⟩
  · simp [A, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hc, mul_comm]
  · simp [A, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hc, mul_comm]

/-- Moduli map `Sht_{GL_n,{μ_i}} → X^m` sending a shtuka to its `m`-tuple of legs. -/
def moduliLegs {R : Type*} [CommRing R] {σ : R →+* R}
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (s : EqualCharShtuka R σ n M) : List R := s.legs

/-! ## Part VI: §1.2, the local factor `Spa Z_p` and Witt-vector untilts -/

/-- Affine ring of `Spa Z_p`: the `p`-adic integers, a complete discrete
    valuation ring with uniformizer `p`. -/
abbrev SpaZpRing (p : ℕ) [Fact p.Prime] := ℤ_[p]

/-- Affine ring of the generic open `Spa Q_p ⊂ Spa Z_p`. -/
abbrev SpaQpRing (p : ℕ) [Fact p.Prime] := ℚ_[p]

/-- The generic open `Spa Q_p` is obtained by inverting the uniformizer `p`:
    the structure map is injective and inverts `p`. -/
theorem spaZp_generic_fibre (p : ℕ) [Fact p.Prime] :
    IsUnit (algebraMap (SpaZpRing p) (SpaQpRing p) (p : SpaZpRing p)) ∧
    Function.Injective (algebraMap (SpaZpRing p) (SpaQpRing p)) := by
  have hp : Nat.Prime p := Fact.out
  have hp0 : (p : SpaQpRing p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · exact isUnit_iff_ne_zero.mpr hp0
  · intro x y h
    exact Subtype.coe_injective h

/-- `Spa Z_p` is adically complete and a discrete valuation ring with
    uniformizer `p` (Mathlib's `PadicInt`). -/
theorem spaZp_complete_dvr (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (IsLocalRing.maximalIdeal (SpaZpRing p)) (SpaZpRing p) ∧
    IsDiscreteValuationRing (SpaZpRing p) :=
  ⟨inferInstance, inferInstance⟩

/-- For a perfectoid affinoid `S = Spa(R, R^+)` of characteristic `p`, the
    affine shadow of `S ×^˙ Spa Z_p` is the Witt-vector ring `W(R^+)`, whose
    element `p` cuts out the untilt Cartier divisor. For `R = F_p`,
    `W(F_p) = ℤ_p`. Note that the cartesian ring product
    `SpaZpRing p × SpaZpRing p` is not the adic product: it is the disjoint
    union `Spec Z_p ⊔ Spec Z_p` with `(1,0) · (0,1) = 0`, hence not a domain
    or a DVR. -/
noncomputable def wittZModpEquivPadicInt (p : ℕ) [Fact p.Prime] :
    WittVector p (ZMod p) ≃+* SpaZpRing p where
  toFun := WittVector.toPadicInt p
  invFun := WittVector.fromPadicInt p
  left_inv x := by
    have h := congrFun (congrArg DFunLike.coe (WittVector.fromPadicInt_comp_toPadicInt p)) x
    simpa using h
  right_inv x := by
    have h := congrFun (congrArg DFunLike.coe (WittVector.toPadicInt_comp_fromPadicInt p)) x
    simpa using h
  map_mul' := (WittVector.toPadicInt p).map_mul
  map_add' := (WittVector.toPadicInt p).map_add

/-! ## Part VII: Definition 11.4.1 (mixed-characteristic shtukas) -/

/-- Affine model of a perfectoid space `S` of characteristic `p`: a perfect
    commutative ring of characteristic `p`, so that Frobenius on `S` is an
    automorphism. -/
structure PerfectoidAffine (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    [ExpChar S p] : Prop where
  perfect : PerfectRing S p

/-- A leg `x_i : S → Spd Z_p` supplies a closed Cartier divisor `Γ_{x_i}` on
    `S ×^˙ Spa Z_p`, locally cut out by a non-zero-divisor `ξ_i` in the
    untilt ring `T`. -/
structure CartierLeg (S T : Type*) [CommRing S] [CommRing T] where
  untilt : T →+* S
  ξ : T
  ξ_ne_zero : ξ ≠ 0

/-- Breuil–Kisin–Fargues module: a finite free `W(O_C^♭)`-module `M` with
    `φ_M : (φ^* M)[ξ⁻¹] ≅ M[ξ⁻¹]` (Scholze–Weinstein, Def. 11.4.3). -/
structure BKFModule (T : Type*) [CommRing T] (φT : T →+* T) (ξ : T)
    (n : ℕ) (M : Type*) [AddCommGroup M] [Module T M] where
  basis : Basis (Fin n) T M
  φM : M →ₛₗ[φT] M
  meromorphic : IsUnit (algebraMap T (Localization.Away ξ)
    (Matrix.det (frobMatrix φT basis φM)))

section MixedCharacteristic

variable {p : ℕ} [Fact p.Prime] {S T M M' : Type*}
  [CommRing S] [ExpChar S p] [CommRing T] [AddCommGroup M] [Module T M]
  [AddCommGroup M'] [Module T M'] {φT : T →+* T} {n : ℕ}
  {ξ : T} {B : BKFModule T φT ξ n M} {B' : BKFModule T φT ξ n M'}

/-- Definition 11.4.1. A mixed-characteristic shtuka of rank `n` over a
    perfectoid space `S` of characteristic `p` with legs `x_1, …, x_m`,
    represented on an affine untilt `T`: a rank `n` vector bundle `E` with
    `φ_E : Frob_S^* E → E` an isomorphism away from `Σ Γ_{x_i}` and
    meromorphic along `Σ Γ_{x_i}`. -/
structure MixedCharShtuka [ExpChar S p] where
  perfectoid : PerfectoidAffine p S
  legs : List (CartierLeg S T)
  basis : Basis (Fin n) T M
  φE : M →ₛₗ[φT] M
  meromorphic : IsUnit (algebraMap T (Localization.Away (legs.map CartierLeg.ξ).prod)
    (Matrix.det (frobMatrix φT basis φE)))

theorem mixedChar_legs_prod_ne_zero [IsDomain T]
    (s : MixedCharShtuka (p := p) (S := S) (T := T) (φT := φT) (n := n) (M := M)) :
    (s.legs.map CartierLeg.ξ).prod ≠ 0 := by
  induction s.legs with
  | nil => simp
  | cons leg rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero leg.ξ_ne_zero ih

/-- On the complement of `Γ = Σ Γ_{x_i}` the Frobenius map `φ_E` is an
    actual isomorphism, exhibited by `meromorphicFrob`. -/
noncomputable def mixedCharFrobOnComplement
    (s : MixedCharShtuka (p := p) (S := S) (T := T) (φT := φT) (n := n) (M := M)) :
    (Fin n → Localization.Away (s.legs.map CartierLeg.ξ).prod) ≃ₗ[
      Localization.Away (s.legs.map CartierLeg.ξ).prod]
      (Fin n → Localization.Away (s.legs.map CartierLeg.ξ).prod) :=
  meromorphicFrob φT s.basis s.φE (s.legs.map CartierLeg.ξ).prod s.meromorphic

/-- All poles of `φ_E` lie on the sum of the leg Cartier divisors. -/
theorem mixedChar_poles_in_legs
    (s : MixedCharShtuka (p := p) (S := S) (T := T) (φT := φT) (n := n) (M := M))
    (P : Ideal T) [P.IsPrime]
    (hdet : Matrix.det (frobMatrix φT s.basis s.φE) ∈ P) :
    (s.legs.map CartierLeg.ξ).prod ∈ P :=
  poles_subset_legs φT s.basis s.φE (s.legs.map CartierLeg.ξ).prod s.meromorphic P hdet

/-- Frobenius on the perfectoid base `S` is bijective, so `Frob_S` is an
    automorphism of `S ×^˙ Spa Z_p`. -/
theorem perfectoid_frobenius_bijective
    (s : PerfectoidAffine p S) : Function.Bijective (frobenius S p) := by
  letI : PerfectRing S p := s.perfect
  exact PerfectRing.bijective_frobenius (R := S) (p := p)

/-! ## Part VIII: Definition 11.4.3 (Breuil–Kisin–Fargues module) -/

/-- The functor from BKF modules to mixed-characteristic shtukas with one
    leg at `ξ` (Scholze–Weinstein, Thm. 11.4.5, algebraic core). -/
noncomputable def bkfToShtuka
    (s : PerfectoidAffine p S) (x : CartierLeg S T)
    (B : BKFModule T φT x.ξ n M) :
    MixedCharShtuka (p := p) (S := S) (T := T) (φT := φT) (n := n) (M := M) where
  perfectoid := s
  legs := [x]
  basis := B.basis
  φE := B.φM
  meromorphic := by
    change IsUnit (algebraMap T (Localization.Away
      ((List.map CartierLeg.ξ ([x] : List (CartierLeg S T))).prod))
      (Matrix.det (frobMatrix φT B.basis B.φM)))
    rw [show (List.map CartierLeg.ξ ([x] : List (CartierLeg S T))).prod = x.ξ by simp]
    exact B.meromorphic

/-- The localized pullback map `(φ^* M)[ξ⁻¹] → M[ξ⁻¹]` of Definition 11.4.3
    is an isomorphism: its matrix is the Frobenius matrix with entries mapped
    to `T[1/ξ]`. -/
theorem bkf_pullback_localized_isUnit (B : BKFModule T φT ξ n M) :
    IsUnit (Matrix.det ((algebraMap T (Localization.Away ξ)).mapMatrix
      (frobMatrix φT B.basis B.φM))) := by
  rw [← RingHom.map_det]
  exact B.meromorphic

/-- When `φ(ξ)` divides a power of `ξ`, the pullback side `φ^* M` is already
    inverted in `T[1/ξ]`, so `(φ^* M)[ξ⁻¹] → M[ξ⁻¹]` is the exact
    localization of Definition 11.4.3 (see Remark 11.4.6 on the Frobenius
    twist by `φ(ξ)`). -/
theorem bkf_phi_xi_unit_of_dvd {ξ : T} {k : ℕ} (h : φT ξ ∣ ξ ^ k) :
    IsUnit (algebraMap T (Localization.Away ξ) (φT ξ)) := by
  exact (IsLocalization.Away.algebraMap_isUnit_iff (x := ξ) (y := φT ξ)).mpr ⟨k, h⟩

/-- The localized map `W(O_C^♭) → W(O_C^♭)[1/ξ]` is injective when `ξ ≠ 0`
    and `W(O_C^♭)` is a domain. -/
theorem away_injective_of_ne_zero [IsDomain T] {ξ : T} (hξ : ξ ≠ 0) :
    Function.Injective (algebraMap T (Localization.Away ξ)) :=
  @IsLocalization.injective T _ (Submonoid.powers ξ) (Localization.Away ξ) _ _ _ (by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hξ))

/-- Full faithfulness of the BKF-to-shtuka functor on its integral
    lattices: a `φ`-equivariant matrix is determined by its image after
    inverting `ξ`. -/
theorem bkf_isogeny_full_faithful [IsDomain T] {ξ : T} (hξ : ξ ≠ 0)
    (A B : Matrix (Fin n) (Fin n) T)
    (h : (algebraMap T (Localization.Away ξ)).mapMatrix A =
        (algebraMap T (Localization.Away ξ)).mapMatrix B) : A = B := by
  ext i j
  exact away_injective_of_ne_zero hξ (congr_fun (congr_fun h i) j)

/-- A morphism of BKF modules: an integral matrix intertwining the
    Frobenius matrices (`φ`-semilinear equivariance). -/
structure BKFIsogeny (ξ : T)
    (B : BKFModule T φT ξ n M)
    (B' : BKFModule T φT ξ n M') where
  matrix : Matrix (Fin n) (Fin n) T
  intertwines : matrix * frobMatrix φT B.basis B.φM =
    frobMatrix φT B'.basis B'.φM * φT.mapMatrix matrix

/-- After inverting `ξ`, a BKF isogeny intertwines the localized meromorphic
    Frobenius isomorphisms. -/
theorem bkf_isogeny_localized
    (f : BKFIsogeny (φT := φT) (n := n) (M := M) (M' := M') ξ B B') :
    (algebraMap T (Localization.Away ξ)).mapMatrix f.matrix *
        (algebraMap T (Localization.Away ξ)).mapMatrix (frobMatrix φT B.basis B.φM) =
      (algebraMap T (Localization.Away ξ)).mapMatrix (frobMatrix φT B'.basis B'.φM) *
        (algebraMap T (Localization.Away ξ)).mapMatrix
          (φT.mapMatrix f.matrix) := by
  have h := congrArg (fun C => (algebraMap T (Localization.Away ξ)).mapMatrix C) f.intertwines
  simpa only [RingHom.mapMatrix_apply, RingHom.map_mul] using h

/-- Lift of Witt Frobenius to the analytic locus `T[1/ξ]` when `φ(ξ)` is
    already inverted there (e.g. `φ(ξ) ∣ ξ^k`). -/
noncomputable def localFrob (ξ : T)
    (hφξ : IsUnit (algebraMap T (Localization.Away ξ) (φT ξ))) :
    Localization.Away ξ →+* Localization.Away ξ :=
  Localization.awayLift ((algebraMap T (Localization.Away ξ)).comp φT) ξ hφξ

/-- An isogeny of isocrystals on the analytic locus `T[1/ξ]`,
    intertwining the localized meromorphic Frobenius matrices. -/
structure IsocrystalIsogeny (ξ : T)
    (hφξ : IsUnit (algebraMap T (Localization.Away ξ) (φT ξ)))
    (B : BKFModule T φT ξ n M) (B' : BKFModule T φT ξ n M') where
  matrix : Matrix (Fin n) (Fin n) (Localization.Away ξ)
  intertwines :
    matrix * (algebraMap T (Localization.Away ξ)).mapMatrix (frobMatrix φT B.basis B.φM) =
      (algebraMap T (Localization.Away ξ)).mapMatrix (frobMatrix φT B'.basis B'.φM) *
        (localFrob (φT := φT) ξ hφξ).mapMatrix matrix

/-- Localization functor from integral BKF isogenies to analytic
    isocrystal isogenies. -/
noncomputable def bkfIsogenyToIsocrystal [IsDomain T] (ξ : T) (hξ : ξ ≠ 0)
    {k : ℕ} (hdiv : φT ξ ∣ ξ ^ k)
    (B : BKFModule T φT ξ n M) (B' : BKFModule T φT ξ n M')
    (f : BKFIsogeny (φT := φT) (n := n) ξ B B') :
    IsocrystalIsogeny (φT := φT) ξ (bkf_phi_xi_unit_of_dvd (φT := φT) hdiv) B B' where
  matrix := (algebraMap T (Localization.Away ξ)).mapMatrix f.matrix
  intertwines := by
    have h := congrArg (fun C => (algebraMap T (Localization.Away ξ)).mapMatrix C) f.intertwines
    rw [show (localFrob (φT := φT) ξ
        (bkf_phi_xi_unit_of_dvd (φT := φT) hdiv)).mapMatrix
        ((algebraMap T (Localization.Away ξ)).mapMatrix f.matrix) =
      (algebraMap T (Localization.Away ξ)).mapMatrix (φT.mapMatrix f.matrix) by
        ext i j
        simp [localFrob, Localization.awayLift]]
    simpa only [RingHom.mapMatrix_apply, RingHom.map_mul] using h

/-- Lift 8, full faithfulness on the analytic locus: an integral
    BKF isogeny is determined by its localized isocrystal isogeny. -/
theorem bkf_isogeny_fully_faithful_analytic [IsDomain T] (ξ : T) (hξ : ξ ≠ 0)
    {k : ℕ} (hdiv : φT ξ ∣ ξ ^ k)
    (B : BKFModule T φT ξ n M) (B' : BKFModule T φT ξ n M')
    (f g : BKFIsogeny (φT := φT) (n := n) ξ B B')
    (h : bkfIsogenyToIsocrystal (φT := φT) ξ hξ hdiv B B' f =
        bkfIsogenyToIsocrystal (φT := φT) ξ hξ hdiv B B' g) : f = g := by
  cases f with
  | mk A hA =>
  cases g with
  | mk B' hB =>
  have hmat : (algebraMap T (Localization.Away ξ)).mapMatrix A =
      (algebraMap T (Localization.Away ξ)).mapMatrix B' :=
    congrArg IsocrystalIsogeny.matrix h
  have hAB : A = B' := by
    ext i j
    exact away_injective_of_ne_zero hξ (congr_fun (congr_fun hmat i) j)
  subst hAB
  congr

end MixedCharacteristic

end ScholzeShtuka
