import Imscribing.Millennium.BSD
import Imscribing.Millennium.BSD_GeneralDescent
import Imscribing.Millennium.BSD_VariableChange
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# General 2-Descent & Mordell-Weil Bridge

1. Proves `finite_commGroup_mod_squares_of_fg`: for any finitely generated
   `CommGroup G`, `G ⧸ (sqHom G).range` is `Finite`.
2. Specializes to `finite_units_mod_squares`: `(RingOfIntegers K)ˣ ⧸ sq` is
   `Finite` for any `[Field K] [NumberField K]`.
3. Proves `mordell_weil_of_short_integral_weak`: reduces global `AddGroup.FG`
   for every elliptic curve `W / ℚ` to `Finite (E_mod_pn Mℚ 2 1)` on short
   integral Weierstrass models `y^2 = x^3 + A x + B`.
-/

namespace Imscribing.Millennium.BSDResolution

open Imscribing.Millennium.TrilatticeBSD

noncomputable def sqHom (G : Type*) [CommGroup G] : G →* G where
  toFun := fun x => x ^ 2
  map_one' := one_pow 2
  map_mul' := fun x y => mul_pow x y 2

theorem finite_commGroup_mod_squares_of_fg (G : Type*) [CommGroup G] [Monoid.FG G] :
    Finite (G ⧸ (sqHom G).range) := by
  classical
  rcases (Monoid.fg_iff (M := G)).mp inferInstance with ⟨Sset, hSset, hSfin⟩
  let S : Finset G := hSfin.toFinset
  have hS : Submonoid.closure (S : Set G) = ⊤ := by
    simpa [S, hSfin.coe_toFinset] using hSset
  let sqG := (sqHom G).range
  let img : Finset (G ⧸ sqG) := S.powerset.image (fun T => QuotientGroup.mk (∏ t ∈ T, t))
  have hcover : ∀ g : G, (QuotientGroup.mk g : G ⧸ sqG) ∈ img := by
    intro g
    have hg : g ∈ Submonoid.closure (S : Set G) := hS.symm ▸ Submonoid.mem_top g
    induction hg using Submonoid.closure_induction with
    | mem s hs =>
      refine Finset.mem_image.mpr ⟨{s}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hs), ?_⟩
      simp
    | one =>
      refine Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      simp
    | mul x y _ _ ihx ihy =>
      rcases Finset.mem_image.mp ihx with ⟨Tx, hTxS, hTx⟩
      rcases Finset.mem_image.mp ihy with ⟨Ty, hTyS, hTy⟩
      rw [Finset.mem_powerset] at hTxS hTyS
      let T : Finset G := (Tx \ Ty) ∪ (Ty \ Tx)
      have hTS : T ⊆ S := Finset.union_subset (Finset.sdiff_subset.trans hTxS) (Finset.sdiff_subset.trans hTyS)
      refine Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hTS, ?_⟩
      have hdisj : Disjoint (Tx \ Ty) (Ty \ Tx) := disjoint_sdiff_sdiff
      have hTx_split : (∏ t ∈ Tx \ Ty, t) * (∏ t ∈ Tx ∩ Ty, t) = ∏ t ∈ Tx, t := by
        have hsub : Tx ∩ Ty ⊆ Tx := Finset.inter_subset_left
        have hsdiff : Tx \ (Tx ∩ Ty) = Tx \ Ty := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        simpa [hsdiff] using Finset.prod_sdiff hsub
      have hTy_split : (∏ t ∈ Ty \ Tx, t) * (∏ t ∈ Tx ∩ Ty, t) = ∏ t ∈ Ty, t := by
        have hsub : Tx ∩ Ty ⊆ Ty := Finset.inter_subset_right
        have hsdiff : Ty \ (Tx ∩ Ty) = Ty \ Tx := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        simpa [hsdiff] using Finset.prod_sdiff hsub
      have hT_prod : (∏ t ∈ T, t) = (∏ t ∈ Tx \ Ty, t) * (∏ t ∈ Ty \ Tx, t) :=
        Finset.prod_union hdisj
      have hmul_eq : (∏ t ∈ Tx, t) * (∏ t ∈ Ty, t) =
          (∏ t ∈ T, t) * (∏ t ∈ Tx ∩ Ty, t) ^ 2 := by
        rw [← hTx_split, ← hTy_split, hT_prod, pow_two]
        ac_rfl
      have hq_sq : (QuotientGroup.mk ((∏ t ∈ Tx ∩ Ty, t) ^ 2) : G ⧸ sqG) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨∏ t ∈ Tx ∩ Ty, t, rfl⟩
      calc (QuotientGroup.mk (∏ t ∈ T, t) : G ⧸ sqG)
          = QuotientGroup.mk (∏ t ∈ T, t) * QuotientGroup.mk ((∏ t ∈ Tx ∩ Ty, t) ^ 2) := by
              rw [hq_sq, mul_one]
        _ = QuotientGroup.mk ((∏ t ∈ T, t) * (∏ t ∈ Tx ∩ Ty, t) ^ 2) := by
              rw [QuotientGroup.mk_mul]
        _ = QuotientGroup.mk ((∏ t ∈ Tx, t) * (∏ t ∈ Ty, t)) := by rw [hmul_eq]
        _ = QuotientGroup.mk (∏ t ∈ Tx, t) * QuotientGroup.mk (∏ t ∈ Ty, t) := by
              rw [QuotientGroup.mk_mul]
        _ = QuotientGroup.mk x * QuotientGroup.mk y := by rw [hTx, hTy]
        _ = QuotientGroup.mk (x * y) := by rw [QuotientGroup.mk_mul]
  refine Set.finite_univ_iff.mp (img.finite_toSet.subset ?_)
  intro q _
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  exact hcover g

theorem finite_units_mod_squares (K : Type*) [Field K] [NumberField K] :
    Finite ((NumberField.RingOfIntegers K)ˣ ⧸ (sqHom (NumberField.RingOfIntegers K)ˣ).range) :=
  finite_commGroup_mod_squares_of_fg _

theorem mordell_weil_of_short_integral_weak
    (hWeakShort : ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      let M : WeierstrassCurve ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }
      let Mℚ : WeierstrassCurve ℚ := M.map (Int.castRingHom ℚ)
      ∀ [Mℚ.IsElliptic], Finite (E_mod_pn Mℚ 2 1)) :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      AddGroup.FG (_root_.Millennium.BSD.MordellWeilGroup W) := by
  intro W _
  rcases shortIntegralModel_exists W with ⟨A, B, C, hCW, hΔ, hEll⟩
  let M : WeierstrassCurve ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }
  let Mℚ : WeierstrassCurve ℚ := M.map (Int.castRingHom ℚ)
  haveI : Mℚ.IsElliptic := hEll
  haveI : (C • W).IsElliptic := by rw [hCW]; exact hEll
  have hFinM : Finite (E_mod_pn Mℚ 2 1) := hWeakShort A B hΔ
  have hFinCW : Finite (E_mod_pn (C • W) 2 1) := by
    have htransport : ∀ {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) [W₁.IsElliptic] [W₂.IsElliptic],
        Finite (E_mod_pn W₁ 2 1) → Finite (E_mod_pn W₂ 2 1) := by
      intro W₁ W₂ h _ _ hF
      subst h
      simpa using hF
    exact htransport hCW.symm hFinM
  have hFinW : Finite (E_mod_pn W 2 1) :=
    (finite_eModPn_iff_of_variableChange W C 2 1).mp hFinCW
  exact mordellWeil_fg_of_weak W hFinW

end Imscribing.Millennium.BSDResolution
