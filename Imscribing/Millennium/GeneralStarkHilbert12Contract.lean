module
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.Galois.Basic

/-!
# General Stark Conjectures & Hilbert's 12th Problem: Hardened Contracts
Formal contracts over arbitrary number fields `K`:
1. `AbelianStarkConjectureRank1`: Rank-1 abelian Stark for arbitrary `K`, `L/K`, `S ⊇ S_∞ ∪ Ram(L/K)`,
   split-completely `v₀ ∈ S`, `wL = NumberField.Units.torsionOrder L`, and `AbelianLFunctionData`
   uniquely pinned by its `S`-incomplete Artin Euler product on `1 < s.re`.
2. `RubinStarkConjecture`: Arbitrary rank `r ≥ 0` (`ℤ[Gal(L/K)]` at `r = 0`; exact `(S, T)`-unit
   group `U_{L,S,T}`, `r × r` exterior regulator `rubinRegulator`, Rubin integrality lattice
   modulo `denom`, and `(S, T)`-modified `Θ_{L/K,S,T}^{(r)}(0) / r!` for `1 ≤ r`).
3. `Hilbert12thExplicitCFT` & `Hilbert12thExplicitCFT_Hardened`: Constructive generation
   `H = K(evalGen m)` of `K^ab` + genuine residue-field Frobenius reciprocity at every prime
   `p ∤ m.finitePart`.
-/

@[expose] public section

noncomputable section

namespace Imscribing.Millennium.GeneralStark

open scoped NumberField

universe u v

/-- A place of a number field `K`: either a finite height-1 prime of `𝓞 K` or an infinite place. -/
inductive Place (K : Type u) [Field K] [NumberField K]
  | finite (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  | infinite (w : NumberField.InfinitePlace K)

/-- Restriction of a place of `L` down to `K`. -/
def PlaceLiesOver {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] : Place L → Place K → Prop
  | .finite w, .finite p => Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal = p.asIdeal
  | .infinite w, .infinite v => NumberField.InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = v
  | _, _ => False

/-- Normalized absolute value `‖·‖_v` at a place `v` of `K` (product formula normalization). -/
noncomputable def placeAbs {K : Type u} [Field K] [NumberField K] :
    Place K → K → ℝ
  | .finite v, x =>
    open Classical in
    let val : WithZero (Multiplicative ℤ) := (v.adicValued (K := K)).v x
    if h : val = 0 then 0
    else (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^ (WithZero.unzero h).toAdd
  | .infinite w, x =>
    open Classical in
    if w.IsReal then w x else (w x) ^ 2

theorem placeAbs_one {K : Type u} [Field K] [NumberField K] (v : Place K) :
    placeAbs v (1 : K) = 1 := by
  cases v with
  | finite p =>
    have h1 : (p.adicValued (K := K)).v (1 : K) = 1 := (p.adicValued (K := K)).v.map_one
    have hne : (p.adicValued (K := K)).v (1 : K) ≠ 0 := by rw [h1]; exact one_ne_zero
    simp only [placeAbs, hne, ↓reduceDIte]
    have hunz : WithZero.unzero hne = 1 := by
      rw [← WithZero.coe_inj, WithZero.coe_unzero, h1, WithZero.coe_one]
    rw [hunz, toAdd_one, zpow_zero]
  | infinite w =>
    simp only [placeAbs, map_one, one_pow, ite_self]

theorem placeAbs_pos {K : Type u} [Field K] [NumberField K] (v : Place K) (x : Kˣ) :
    0 < placeAbs v (x : K) := by
  cases v with
  | finite p =>
    have hv0 : (p.adicValued (K := K)).v (x : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact x.ne_zero
    haveI : Finite (𝓞 K ⧸ p.asIdeal) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
    have hc : (0 : ℝ) < Nat.card (𝓞 K ⧸ p.asIdeal) := Nat.cast_pos.mpr Nat.card_pos
    simp only [placeAbs, hv0, ↓reduceDIte]
    exact zpow_pos hc _
  | infinite w =>
    have hwpos : 0 < w (x : K) := AbsoluteValue.pos w.1 x.ne_zero
    simp only [placeAbs]
    split_ifs <;> positivity

theorem placeAbs_mul {K : Type u} [Field K] [NumberField K] (v : Place K) (x y : Kˣ) :
    placeAbs v ((x * y : Kˣ) : K) = placeAbs v (x : K) * placeAbs v (y : K) := by
  cases v with
  | finite p =>
    have hx0 : (p.adicValued (K := K)).v (x : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact x.ne_zero
    have hy0 : (p.adicValued (K := K)).v (y : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact y.ne_zero
    have hxy0 : (p.adicValued (K := K)).v ((x * y : Kˣ) : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact (x * y).ne_zero
    haveI : Finite (𝓞 K ⧸ p.asIdeal) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
    have hc : (0 : ℝ) < Nat.card (𝓞 K ⧸ p.asIdeal) := Nat.cast_pos.mpr Nat.card_pos
    have hunz : WithZero.unzero hxy0 = WithZero.unzero hx0 * WithZero.unzero hy0 := by
      rw [← WithZero.coe_inj, WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero,
        WithZero.coe_unzero, Units.val_mul]
      exact (p.adicValued (K := K)).v.map_mul _ _
    simp only [placeAbs, hx0, hy0, hxy0, ↓reduceDIte]
    rw [hunz, toAdd_mul, zpow_add₀ hc.ne']
  | infinite w =>
    simp only [placeAbs, Units.val_mul, map_mul]
    split_ifs <;> ring

/-- Unramifiedness of a finite prime `p` of `K` in `L`. -/
def IsUnramifiedAt (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
    P.asIdeal.ramificationIdx (𝓞 K) = 1

/-- Complete splitting of a place `v` of `K` in `L` (`e = 1, f = 1` at finite primes;
    unramifiedness at infinite places). -/
def PlaceSplitsCompletely (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] : Place K → Prop
  | .finite p =>
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
      P.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        P.asIdeal.inertiaDeg (𝓞 K) = 1
  | .infinite v =>
    ∀ w : NumberField.InfinitePlace L,
      w.comap (algebraMap K L) = v → w.IsUnramified K

/-- Genuine arithmetic Frobenius characterization: `frob_p ∈ Gal(L/K)` induces `x ↦ x^(N p)`
    modulo every prime `P` of `𝓞 L` lying over `p`. -/
def IsFrobeniusAt (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (frob_p : L ≃ₐ[K] L) : Prop :=
  ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
    ∀ x : 𝓞 L,
      Ideal.Quotient.mk P.asIdeal
        (NumberField.RingOfIntegers.mapRingEquiv frob_p.toRingEquiv x) =
      (Ideal.Quotient.mk P.asIdeal x) ^ (Nat.card (𝓞 K ⧸ p.asIdeal))

/-- Ray modulus `𝔭 = (𝔭₀, 𝔭_∞)` of `K`: an integral ideal `𝔭₀ ⊆ 𝓞 K` and a set of real places. -/
structure RayModulus (K : Type u) [Field K] [NumberField K] where
  finitePart : Ideal (𝓞 K)
  finitePart_ne_bot : finitePart ≠ ⊥
  infinitePart : Set (NumberField.InfinitePlace K)
  infinitePart_real : ∀ w ∈ infinitePart, w.IsReal

/-- Pinned interface for the `S`-incomplete Artin `L`-function `L_{K,S}(s, χ)` attached to
    a 1-dimensional Galois character `χ : Gal(L/K) →* ℂˣ` and finite place set `S`:
    analytic on `ℂ \ {1}` (with at most a pole at `s = 1`), meromorphic at `0`, and
    equal to the genuine `S`-incomplete Artin Euler product for `1 < s.re`. -/
structure AbelianLFunctionData (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S : Finset (Place K)) where
  eval : (Gal(L/K) →* ℂˣ) → ℂ → ℂ
  meromorphic : ∀ χ, MeromorphicAt (eval χ) 0
  pole_order : (Gal(L/K) →* ℂˣ) → ℕ
  analytic_cleared : ∀ χ, AnalyticOnNhd ℂ (fun s => (s - 1) ^ pole_order χ * eval χ s) Set.univ
  euler_product : ∀ (χ : Gal(L/K) →* ℂˣ) (s : ℂ), 1 < s.re →
    ∃ frob : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} → Gal(L/K),
      (∀ p, IsFrobeniusAt K L p.1 (frob p)) ∧
      HasProd (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} =>
        (1 - (χ (frob p) : ℂ) * (Nat.card (𝓞 K ⧸ p.1.asIdeal) : ℂ) ^ (-s))⁻¹) (eval χ s)
  order_at_zero : (Gal(L/K) →* ℂˣ) → ℕ
  leading_coeff : (Gal(L/K) →* ℂˣ) → ℂ

/-- Pinned interface for the `(S, T)`-modified Artin `L`-function
    `Θ_{L/K,S,T}(s, χ) = ∏_{q ∈ T} (1 - χ(Frob_q) N(q)^{1-s}) · L_{K,S}(s, χ)`. -/
structure RubinModifiedLFunctionData (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S T : Finset (Place K)) where
  eval : (Gal(L/K) →* ℂˣ) → ℂ → ℂ
  entire : ∀ χ, AnalyticOnNhd ℂ (eval χ) Set.univ
  euler_product_ST : ∀ (χ : Gal(L/K) →* ℂˣ) (s : ℂ), 1 < s.re →
    ∃ (frobS : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} → Gal(L/K))
      (frobT : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Gal(L/K))
      (L_S_val : ℂ),
      (∀ p, IsFrobeniusAt K L p.1 (frobS p)) ∧
      (∀ q, Place.finite q ∈ T → IsFrobeniusAt K L q (frobT q)) ∧
      HasProd (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} =>
        (1 - (χ (frobS p) : ℂ) * (Nat.card (𝓞 K ⧸ p.1.asIdeal) : ℂ) ^ (-s))⁻¹) L_S_val ∧
      eval χ s =
        (∏ q ∈ T,
          match q with
          | .finite q₀ =>
            1 - (χ (frobT q₀) : ℂ) * (Nat.card (𝓞 K ⧸ q₀.asIdeal) : ℂ) ^ (1 - s)
          | .infinite _ => 1) * L_S_val

/-- Uniqueness of the `S`-incomplete Artin `L`-function and all its derivatives at `s = 0`
    once the Euler factors coincide on `1 < s.re`. -/
theorem abelianLFunctionData_unique {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {S : Finset (Place K)}
    (D₁ D₂ : AbelianLFunctionData K L S) (χ : Gal(L/K) →* ℂˣ)
    (hagree : ∀ s : ℂ, 1 < s.re → D₁.eval χ s = D₂.eval χ s) :
    (∀ s : ℂ, s ≠ 1 → D₁.eval χ s = D₂.eval χ s) ∧
      (∀ n : ℕ, iteratedDeriv n (D₁.eval χ) 0 = iteratedDeriv n (D₂.eval χ) 0) := by
  let k := max (D₁.pole_order χ) (D₂.pole_order χ)
  let F₁ : ℂ → ℂ := fun s => (s - 1) ^ k * D₁.eval χ s
  let F₂ : ℂ → ℂ := fun s => (s - 1) ^ k * D₂.eval χ s
  have hpow₁ : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) ^ (k - D₁.pole_order χ)) Set.univ :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).pow _)
  have hpow₂ : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) ^ (k - D₂.pole_order χ)) Set.univ :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).pow _)
  have ha₁ : AnalyticOnNhd ℂ F₁ Set.univ := by
    have hsplit : F₁ = fun s =>
        (s - 1) ^ (k - D₁.pole_order χ) * ((s - 1) ^ D₁.pole_order χ * D₁.eval χ s) := by
      ext s
      have hk : k - D₁.pole_order χ + D₁.pole_order χ = k :=
        Nat.sub_add_cancel (le_max_left _ _)
      dsimp only [F₁]
      rw [← mul_assoc, ← pow_add, hk]
    rw [hsplit]
    exact hpow₁.mul (D₁.analytic_cleared χ)
  have ha₂ : AnalyticOnNhd ℂ F₂ Set.univ := by
    have hsplit : F₂ = fun s =>
        (s - 1) ^ (k - D₂.pole_order χ) * ((s - 1) ^ D₂.pole_order χ * D₂.eval χ s) := by
      ext s
      have hk : k - D₂.pole_order χ + D₂.pole_order χ = k :=
        Nat.sub_add_cancel (le_max_right _ _)
      dsimp only [F₂]
      rw [← mul_assoc, ← pow_add, hk]
    rw [hsplit]
    exact hpow₂.mul (D₂.analytic_cleared χ)
  have hU_open : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : {s : ℂ | (1 : ℝ) < s.re} ∈ nhds (2 : ℂ) :=
    hU_open.mem_nhds (by norm_num)
  have hev : ∀ᶠ s in nhds (2 : ℂ), F₁ s = F₂ s := by
    refine Filter.mem_of_superset hU_nhds fun s hs => ?_
    change F₁ s = F₂ s
    dsimp only [F₁, F₂]
    rw [hagree s hs]
  have hFeq : F₁ = F₂ :=
    ha₁.eq_of_frequently_eq ha₂ (hev.filter_mono nhdsWithin_le_nhds).frequently
  have heval : ∀ s : ℂ, s ≠ 1 → D₁.eval χ s = D₂.eval χ s := by
    intro s hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hmul := congrFun hFeq s
    exact mul_left_cancel₀ (pow_ne_zero k hsub) hmul
  refine ⟨heval, fun n => ?_⟩
  have hnbhd : {s : ℂ | s ≠ 1} ∈ nhds (0 : ℂ) :=
    isOpen_ne.mem_nhds (by norm_num)
  have hevq : D₁.eval χ =ᶠ[nhds (0 : ℂ)] D₂.eval χ :=
    Filter.mem_of_superset hnbhd fun s hs => heval s hs
  exact hevq.iteratedDeriv_eq n

/-- Exact `(S, T)`-modified unit group `U_{L,S,T}` (pinned to all `S`-units congruent
    to `1` modulo every prime over `T`, `Gal(L/K)`-stable, and torsion-free). -/
structure STUnits (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    (S T : Finset (Place K)) where
  carrier : Subgroup Lˣ
  is_S_unit : ∀ u ∈ carrier, ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
    (w.adicValued (K := L)).v (u : L) = 1
  congruent_one_mod_T : ∀ u ∈ carrier, ∀ (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    Place.finite q ∈ T →
    ∀ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q.asIdeal = q.asIdeal →
      (Q.adicValued (K := L)).v ((u : L) - 1) < 1
  maximal_ST : ∀ u : Lˣ,
    (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
      (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
      (w.adicValued (K := L)).v (u : L) = 1) →
    (∀ (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), Place.finite q ∈ T →
      ∀ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q.asIdeal = q.asIdeal →
        (Q.adicValued (K := L)).v ((u : L) - 1) < 1) →
    u ∈ carrier
  galois_stable : ∀ (σ : Gal(L/K)) (u : Lˣ),
    u ∈ carrier → Units.map (σ : L →* L) u ∈ carrier
  torsion_free : ∀ u ∈ carrier, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1

/-- Logarithmic regulator vector map `u ↦ (∑ σ, χ(σ) log ‖σ(u)‖_{w_i})_{i < r}`. -/
noncomputable def rubinLogMap {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (w : Fin r → Place L)
    (U : Subgroup Lˣ) (χ : Gal(L/K) →* ℂˣ) :
    Additive U →+ (Fin r → ℂ) where
  toFun u i := ∑ σ : Gal(L/K), (χ σ : ℂ) *
    (Real.log (placeAbs (w i) (σ ((u.toMul : Lˣ) : L))) : ℂ)
  map_zero' := by
    ext i
    simp [placeAbs_one]
  map_add' u₁ u₂ := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmul : σ (((Additive.toMul (u₁ + u₂) : U) : Lˣ) : L) =
        ((Units.map (σ : L →* L) (Additive.toMul u₁ : U).1 *
          Units.map (σ : L →* L) (Additive.toMul u₂ : U).1 : Lˣ) : L) := by
      simp [toMul_add, map_mul]
    rw [hmul, placeAbs_mul]
    rw [Real.log_mul (placeAbs_pos _ _).ne' (placeAbs_pos _ _).ne']
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    push_cast
    ring

section RubinMaps

/-- Alternating `ℤ`-multilinear determinant pairing for the Rubin–Stark regulator. -/
noncomputable def rubinAltMap {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (w : Fin r → Place L)
    (U : Subgroup Lˣ) (χ : Gal(L/K) →* ℂˣ) :
    (Additive U) [⋀^Fin r]→ₗ[ℤ] ℂ :=
  let detC : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  let detZ : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℤ] ℂ :=
    { toFun := detC
      map_update_add' := fun m i x y => detC.map_update_add m i x y
      map_update_smul' := fun m i c x => by
        have hsm : c • x = (c : ℂ) • x := by ext k; simp [zsmul_eq_mul]
        rw [hsm]
        simp [zsmul_eq_mul]
      map_eq_zero_of_eq' := fun v i j h hij => detC.map_eq_zero_of_eq v h hij }
  detZ.compLinearMap (rubinLogMap w U χ).toIntLinearMap

/-- Canonical Rubin–Stark `r`-th exterior regulator `⋀[ℤ]^r U → ℂ`. -/
noncomputable def rubinRegulator {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (w : Fin r → Place L)
    (U : Subgroup Lˣ) (ε_r : ⋀[ℤ]^r (Additive U)) (χ : Gal(L/K) →* ℂˣ) : ℂ :=
  open Classical in
  ExteriorAlgebra.liftAlternating
    (fun k => if hk : k = r then hk ▸ rubinAltMap w U χ else 0)
    (ε_r : ExteriorAlgebra ℤ (Additive U))

/-- Galois action on `Additive U.carrier` for a `Gal(L/K)`-stable unit subgroup. -/
noncomputable def galActAdditive {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {S T : Finset (Place K)}
    (U : STUnits K L S T) (σ : Gal(L/K)) :
    Additive U.carrier →+ Additive U.carrier where
  toFun u := Additive.ofMul ⟨Units.map (σ : L →* L) (u.toMul : U.carrier).1,
    U.galois_stable σ _ (u.toMul : U.carrier).2⟩
  map_zero' := by ext; simp
  map_add' u₁ u₂ := by ext; simp [toMul_add, map_mul]

/-- Alternating `ℤ`-multilinear pairing representing the `g`-coefficient of
    `(φ_1 ∧ ... ∧ φ_r)(u_1 ∧ ... ∧ u_r)` in `ℤ[Gal(L/K)]` for `ψ_i ∈ Hom_ℤ(U, ℤ)`. -/
noncomputable def rubinDualAlt {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    {r : ℕ} {S T : Finset (Place K)}
    (U : STUnits K L S T) (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)) :
    (Additive U.carrier) [⋀^Fin r]→ₗ[ℤ] ℤ :=
  let detZ : (Fin r → ℤ) [⋀^Fin r]→ₗ[ℤ] ℤ := Matrix.detRowAlternating
  letI := Classical.decEq Gal(L/K)
  ∑ h ∈ Finset.univ.filter (fun h : Fin r → Gal(L/K) => (List.ofFn h).prod = g),
    detZ.compLinearMap
      { toFun := fun u i => ψ i (galActAdditive U (h i)⁻¹ u)
        map_add' := fun u₁ u₂ => by ext i; simp [map_add]
        map_smul' := fun c u => by ext i; simp [map_zsmul] }

/-- Evaluates the `g`-coefficient of the `ℤ[G]`-dual contraction on `ε_r ∈ ⋀[ℤ]^r U`. -/
noncomputable def rubinDualEval {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    {r : ℕ} {S T : Finset (Place K)}
    (U : STUnits K L S T) (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K))
    (ε_r : ⋀[ℤ]^r (Additive U.carrier)) : ℤ :=
  open Classical in
  ExteriorAlgebra.liftAlternating
    (fun k => if hk : k = r then hk ▸ rubinDualAlt U ψ g else 0)
    (ε_r : ExteriorAlgebra ℤ (Additive U.carrier))

end RubinMaps

/-- **1. General Rank-1 Abelian Stark Conjecture** over an arbitrary number field `K`. -/
def AbelianStarkConjectureRank1
    (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
    [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g)
    (S : Finset (Place K)) (LData : AbelianLFunctionData K L S)
    (v₀ : Place K) (_ : v₀ ∈ S) (_ : PlaceSplitsCompletely K L v₀)
    (w₀ : Place L) (_ : PlaceLiesOver w₀ v₀),
    (∀ w : NumberField.InfinitePlace K, Place.infinite w ∈ S) →
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ¬ IsUnramifiedAt K L p → Place.finite p ∈ S) →
    2 ≤ S.card →
    let wL : ℕ := NumberField.Units.torsionOrder L
    ∃ ε : Lˣ,
      (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
        (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
        (w.adicValued (K := L)).v (ε : L) = 1) ∧
      (∀ χ : Gal(L/K) →* ℂˣ,
        deriv (LData.eval χ) 0 =
          - (1 / (wL : ℂ)) * ∑ σ : Gal(L/K),
            (χ σ : ℂ) * (Real.log (placeAbs w₀ (σ (ε : L))) : ℂ)) ∧
      (∃ (E : Type u) (_ : Field E) (_ : Algebra L E) (_ : Algebra K E)
        (_ : IsScalarTower K L E) (_ : IsGalois K E),
        (∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g) ∧
        (∃ root : E, root ^ wL = algebraMap L E (ε : L)))

/-- **2. General Rubin–Stark Conjecture (Rank `r ≥ 0`)** over arbitrary number field `K`.
    - For `r = 0`: `Θ_{L/K,S,T}(0) ∈ ℤ[Gal(L/K)]` (`⋀_{ℤ[G]}^0 U = ℤ[G]`).
    - For `1 ≤ r`: exact `(S, T)`-units `U_{L,S,T}`, `r` distinct split places `vᵢ ∈ S`
      (with lifts `wᵢ ∣ vᵢ`), Rubin's integrality lattice `denom⁻¹ • ε_r ∈ Λ_{L/K,S,T}^r`,
      and `r × r` exterior regulator matching `Θ_{L/K,S,T}^{(r)}(0, χ) / r!`. -/
def RubinStarkConjecture
    (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
    [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g)
    (r : ℕ) (S T : Finset (Place K))
    (_ : Disjoint S T)
    (_ : ∀ w : NumberField.InfinitePlace K, Place.infinite w ∈ S)
    (_ : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ¬ IsUnramifiedAt K L p → Place.finite p ∈ S)
    (_ : r + 1 ≤ S.card)
    (v : Fin r → Place K) (_ : Function.Injective v)
    (_ : ∀ i, v i ∈ S ∧ PlaceSplitsCompletely K L (v i))
    (w : Fin r → Place L) (_ : ∀ i, PlaceLiesOver (w i) (v i))
    (U : STUnits K L S T)
    (LData_ST : RubinModifiedLFunctionData K L S T),
    if r = 0 then
      ∃ θ : Gal(L/K) → ℤ,
        ∀ χ : Gal(L/K) →* ℂˣ,
          (∑ g : Gal(L/K), (θ g : ℂ) * (χ g : ℂ)) = LData_ST.eval χ 0
    else
      ∃ (denom : ℕ) (ε_r : ⋀[ℤ]^r (Additive U.carrier)),
        0 < denom ∧
        (∀ (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)),
          (denom : ℤ) ∣ rubinDualEval U ψ g ε_r) ∧
        (∀ χ : Gal(L/K) →* ℂˣ,
          (Nat.factorial r : ℂ) * ((denom : ℂ)⁻¹ * rubinRegulator w U.carrier ε_r χ) =
            iteratedDeriv r (LData_ST.eval χ) 0)

/-- **3. Hilbert's 12th Problem (Explicit Class Field Theory for Arbitrary `K`)**. -/
structure ExplicitCFTPackage (K : Type u) [Field K] [NumberField K]
    [Algebra K ℂ] where
  Index : RayModulus K → Type
  evalGen : (m : RayModulus K) → Index m → ℂ
  frobIndex : (m : RayModulus K) →
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Index m → Index m

def Hilbert12thExplicitCFT
    (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  ∃ pkg : ExplicitCFTPackage K,
    (∀ (m : RayModulus K),
      let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
      have hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H :=
        fun idx => IntermediateField.subset_adjoin K _ ⟨idx, rfl⟩
      ∃ (hFD : FiniteDimensional K H),
        letI : FiniteDimensional K H := hFD
        letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
        letI : CharZero H :=
          ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
        letI : NumberField H := ⟨⟩
        ∃ (_ : IsGalois K H),
          (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
          (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
            ¬ (m.finitePart ≤ p.asIdeal) →
            ∃ frob_p : H ≃ₐ[K] H,
              IsFrobeniusAt K H p frob_p ∧
              ∀ idx : pkg.Index m,
                (frob_p ⟨pkg.evalGen m idx, hMem idx⟩ : ℂ) =
                  pkg.evalGen m (pkg.frobIndex m p idx))) ∧
    (∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
      [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g),
      ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
        ∀ y : L, ι y ∈ IntermediateField.adjoin K (Set.range (pkg.evalGen m)))

/-- Strengthened explicit-CFT contract. The generator index type is required to be
    finite, so the trivial model with the entire infinite ray class field as index and
    inclusion as `evalGen` is excluded. A witness is a finite Galois orbit of a primitive
    element, and `frobIndex` is composition with residue-field Frobenius. -/
def Hilbert12thExplicitCFTFinite
    (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  ∃ pkg : ExplicitCFTPackage K,
    (∀ (m : RayModulus K),
      ∃ (_ : Fintype (pkg.Index m)),
      let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
      have hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H :=
        fun idx => IntermediateField.subset_adjoin K _ ⟨idx, rfl⟩
      ∃ (hFD : FiniteDimensional K H),
        letI : FiniteDimensional K H := hFD
        letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
        letI : CharZero H :=
          ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
        letI : NumberField H := ⟨⟩
        ∃ (_ : IsGalois K H),
          (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
          (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
            ¬ (m.finitePart ≤ p.asIdeal) →
            ∃ frob_p : H ≃ₐ[K] H,
              IsFrobeniusAt K H p frob_p ∧
              ∀ idx : pkg.Index m,
                (frob_p ⟨pkg.evalGen m idx, hMem idx⟩ : ℂ) =
                  pkg.evalGen m (pkg.frobIndex m p idx))) ∧
    (∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
      [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g),
      ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
        ∀ y : L, ι y ∈ IntermediateField.adjoin K (Set.range (pkg.evalGen m)))

/-- Principal ray-modulus membership `α ≡ 1 (mod* m)` for `α ∈ 𝓞 K`. -/
def IsRayPrincipalUnit {K : Type u} [Field K] [NumberField K]
    (m : RayModulus K) (α : 𝓞 K) : Prop :=
  α ≠ 0 ∧
  α - 1 ∈ m.finitePart ∧
  IsCoprime (Ideal.span {α}) m.finitePart ∧
  (∀ w ∈ m.infinitePart, 0 < (w.embedding (α : K)).re)

/-- Hardened Hilbert 12th Contract enforcing finite/infinite unramifiedness outside `m`
    and Artin ray-class kernel triviality on `frobIndex`. -/
def Hilbert12thExplicitCFT_Hardened
    (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  ∃ pkg : ExplicitCFTPackage K,
    (∀ (m : RayModulus K),
      let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
      have hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H :=
        fun idx => IntermediateField.subset_adjoin K _ ⟨idx, rfl⟩
      ∃ (hFD : FiniteDimensional K H),
        letI : FiniteDimensional K H := hFD
        letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
        letI : CharZero H :=
          ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
        letI : NumberField H := ⟨⟩
        ∃ (_ : IsGalois K H),
          (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
          (∀ v : NumberField.InfinitePlace K, v ∉ m.infinitePart →
            ∀ w : NumberField.InfinitePlace H, w.comap (algebraMap K H) = v → w.IsUnramified K) ∧
          (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
            ¬ (m.finitePart ≤ p.asIdeal) →
            IsUnramifiedAt K H p ∧
            ∃ frob_p : H ≃ₐ[K] H,
              IsFrobeniusAt K H p frob_p ∧
              ∀ idx : pkg.Index m,
                (frob_p ⟨pkg.evalGen m idx, hMem idx⟩ : ℂ) =
                  pkg.evalGen m (pkg.frobIndex m p idx)) ∧
          (∀ (α : 𝓞 K) (ps : List (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
            IsRayPrincipalUnit m α →
            (ps.map (fun p => p.asIdeal)).prod = Ideal.span {α} →
            ∀ idx : pkg.Index m,
              pkg.evalGen m (ps.foldl (fun acc p => pkg.frobIndex m p acc) idx) =
                pkg.evalGen m idx)) ∧
    (∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
      [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g),
      ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
        ∀ y : L, ι y ∈ IntermediateField.adjoin K (Set.range (pkg.evalGen m)))

end Imscribing.Millennium.GeneralStark

end
