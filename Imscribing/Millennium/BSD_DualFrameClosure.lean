import Imscribing.Millennium.BSD_Universal_Components
import Imscribing.Millennium.BSD_Unconditional
import Imscribing.Millennium.BSD_Global_Bridge
import Imscribing.Millennium.BSD_W11a1_ModularityBridge
import Imscribing.Millennium.BSD_W11a1_PointCountCharSum
import Imscribing.Millennium.BSD_Witness
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.EulerProduct.Basic

open Imscribing.Millennium
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.BSDResolution
open Imscribing.Millennium.BSDGlobalBridge
open Filter Topology
open scoped Classical

namespace Imscribing.Millennium.BSDDualFrameClosure

/-! ## Quotient equivalences for the prime-power level decomposition -/

theorem range_mulByNatHom_prod {A B : Type} [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    (mulByNatHom (A × B) k).range =
      ((mulByNatHom A k).range).prod ((mulByNatHom B k).range) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    have h1 : k • x = a := congrArg Prod.fst h
    have h2 : k • y = b := congrArg Prod.snd h
    exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx' : k • x = a := hx
    have hy' : k • y = b := hy
    exact ⟨(x, y), by show k • (x, y) = (a, b); rw [Prod.smul_mk, hx', hy']⟩

theorem mk_eq_zero_of_mem_range {A : Type} [AddCommGroup A] (k : ℕ) {x : A}
    (hx : x ∈ (mulByNatHom A k).range) :
    (QuotientAddGroup.mk' (mulByNatHom A k).range) x = 0 := by
  rw [QuotientAddGroup.mk'_apply]
  have h : (↑x : A ⧸ (mulByNatHom A k).range) = ↑(0 : A) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hx)
  simpa using h

noncomputable def prodQuotientEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    ((A × B) ⧸ (mulByNatHom (A × B) k).range) ≃+
      (A ⧸ (mulByNatHom A k).range) × (B ⧸ (mulByNatHom B k).range) := by
  classical
  have hker : (mulByNatHom (A × B) k).range ≤
      (((QuotientAddGroup.mk' (mulByNatHom A k).range).prodMap
        (QuotientAddGroup.mk' (mulByNatHom B k).range))).ker := by
    intro x hx
    rw [range_mulByNatHom_prod] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_prodMap]
    exact Prod.ext (mk_eq_zero_of_mem_range k hx1) (mk_eq_zero_of_mem_range k hx2)
  refine AddEquiv.ofBijective
    (QuotientAddGroup.lift _
      ((QuotientAddGroup.mk' (mulByNatHom A k).range).prodMap
        (QuotientAddGroup.mk' (mulByNatHom B k).range)) hker) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨⟨a1, b1⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (A × B) k).range x
    obtain ⟨⟨a2, b2⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (A × B) k).range y
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.coe_prodMap,
      Prod.map_apply', Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at h1 h2 ⊢
    rw [range_mulByNatHom_prod]
    exact ⟨h1, h2⟩
  · intro y
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom A k).range y.1
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom B k).range y.2
    refine ⟨((a, b) : A × B), ?_⟩
    simp only [QuotientAddGroup.lift_mk, AddMonoidHom.coe_prodMap, Prod.map_apply']
    exact Prod.ext ha hb

noncomputable def finsuppQuotientEquiv {r k : ℕ} (hk : 0 < k) :
    ((Fin r →₀ ℤ) ⧸ (mulByNatHom (Fin r →₀ ℤ) k).range) ≃+ (Fin r → ZMod k) := by
  classical
  let φf : (Fin r →₀ ℤ) →+ (Fin r → ZMod k) :=
    { toFun := fun f i => (f i : ZMod k)
      map_add' := by intro f g; funext i; simp
      map_zero' := by funext i; simp }
  have hker : (mulByNatHom (Fin r →₀ ℤ) k).range ≤ φf.ker := by
    intro f hf
    obtain ⟨g, rfl⟩ := hf
    simp only [AddMonoidHom.mem_ker]
    funext i
    have hentry : ((mulByNatHom (Fin r →₀ ℤ) k) g) i = (k : ℤ) * g i := by
      simp [mulByNatHom, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    show ((mulByNatHom (Fin r →₀ ℤ) k) g i : ZMod k) = 0
    rw [hentry]
    simp
  refine AddEquiv.ofBijective (QuotientAddGroup.lift _ φf hker) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (Fin r →₀ ℤ) k).range x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom (Fin r →₀ ℤ) k).range y
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk] at hxy
    have hdvd : ∀ i, (k : ℤ) ∣ f i - g i := by
      intro i
      have hi : ((f i - g i : ℤ) : ZMod k) = 0 := by
        have hci : ((f i : ℤ) : ZMod k) = ((g i : ℤ) : ZMod k) := congrFun hxy i
        rw [Int.cast_sub, hci, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f i - g i) k).mp hi
    let hfin : Fin r →₀ ℤ := Finsupp.ofSupportFinite (fun i => (f i - g i) / (k : ℤ)) (by
      apply Set.Finite.subset (s := ↑(f - g).support)
      · exact Finset.finite_toSet _
      · intro i hi
        simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hi
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        simp only [Finsupp.sub_apply, ne_eq]
        intro hzero
        apply hi
        rw [hzero]
        simp)
    have hfg : f - g = mulByNatHom (Fin r →₀ ℤ) k hfin := by
      ext i
      have h1 : (mulByNatHom (Fin r →₀ ℤ) k hfin) i = (k : ℤ) * (hfin i) := by
        simp [mulByNatHom, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
      rw [h1]
      simp only [Finsupp.sub_apply]
      have h2 : hfin i = (f i - g i) / (k : ℤ) := rfl
      rw [h2, Int.mul_ediv_cancel' (hdvd i)]
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨hfin, hfg.symm⟩
  · intro u
    have hex : ∀ i, ∃ z : ℤ, (z : ZMod k) = u i := fun i => ZMod.intCast_surjective _
    choose v hv using hex
    let f : Fin r →₀ ℤ := Finsupp.ofSupportFinite v (by
      apply Set.Finite.subset (s := Set.univ)
      · exact Set.finite_univ
      · intro i _
        exact Set.mem_univ i)
    refine ⟨QuotientAddGroup.mk' (mulByNatHom (Fin r →₀ ℤ) k).range f, ?_⟩
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
    funext i
    have hfi : f i = v i := rfl
    show ((f i : ZMod k)) = u i
    rw [hfi, hv i]

noncomputable def quotientEquivOfAddEquiv {E F : Type} [AddCommGroup E] [AddCommGroup F]
    (φ : E ≃+ F) (k : ℕ) :
    (E ⧸ (mulByNatHom E k).range) ≃+ (F ⧸ (mulByNatHom F k).range) := by
  classical
  have hker : (mulByNatHom E k).range ≤
      (((QuotientAddGroup.mk' (mulByNatHom F k).range).comp φ.toAddMonoidHom)).ker := by
    intro e he
    obtain ⟨w, hw⟩ := he
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    apply mk_eq_zero_of_mem_range k (x := φ e)
    refine ⟨φ w, ?_⟩
    show k • φ w = φ e
    rw [← map_nsmul]
    congr 1
  refine AddEquiv.ofBijective
    (QuotientAddGroup.lift _
      ((QuotientAddGroup.mk' (mulByNatHom F k).range).comp φ.toAddMonoidHom) hker) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨e1, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom E k).range x
    obtain ⟨e2, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom E k).range y
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hxy
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at hxy ⊢
    obtain ⟨w, hw⟩ := hxy
    have hdiff : e1 - e2 = mulByNatHom E k (φ.symm w) := by
      have hφ : φ (e1 - e2) = mulByNatHom F k w := by
        rw [map_sub]
        exact hw.symm
      have h2 := congrArg φ.symm hφ
      simp only [AddEquiv.symm_apply_apply] at h2
      rw [h2]
      show φ.symm (k • w) = k • φ.symm w
      exact map_nsmul φ.symm k w
    exact ⟨φ.symm w, hdiff.symm⟩
  · intro y
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (mulByNatHom F k).range y
    refine ⟨QuotientAddGroup.mk' (mulByNatHom E k).range (φ.symm f), ?_⟩
    simp [QuotientAddGroup.mk'_apply]


/-! ## Discharged rows -/

theorem freeBasisRow_proved (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (basis : Fin (Millennium.BSD.ellipticRank W) → RationalPoints W),
      (∀ P : RationalPoints W, ∃ c : Fin (Millennium.BSD.ellipticRank W) → ℤ,
        P - ∑ i, c i • basis i ∈ ellipticTorsionSubgroup W) ∧
      (Matrix.of fun i j =>
        unconditionalNTPairing W (basis i) (basis j)).PosDef := by
  classical
  have hFG : AddGroup.FG (RationalPoints W) := Millennium.BSD.mordell_weil_axiom W
  obtain ⟨n, ι, hFin, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (RationalPoints W)
  letI : Fintype ι := Fintype.ofFinite ι
  let freeBasis_n : Fin n → RationalPoints W :=
    fun i => φ.symm (Finsupp.single i (1 : ℤ), 0)
  let M : ℕ := ∏ i : ι, p i ^ e i
  have hM_pos : 0 < M :=
    Finset.prod_pos fun i _ => pow_pos (hp i).pos (e i)
  have hTors_kill : ∀ t : DirectSum ι (fun i => ZMod (p i ^ e i)), M • t = 0 := by
    intro t
    exact DirectSum.induction_on t (nsmul_zero M)
      (fun j x => by
        rw [← map_nsmul]
        have hdvd : p j ^ e j ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hx0 : M • x = 0 := by
          rw [nsmul_eq_mul]
          have hM0 : (M : ZMod (p j ^ e j)) = 0 :=
            (ZMod.natCast_eq_zero_iff M (p j ^ e j)).mpr hdvd
          rw [hM0, zero_mul]
        rw [hx0, map_zero])
      (fun x y ihx ihy => by rw [smul_add, ihx, ihy, add_zero])
  let fstPhi : RationalPoints W →+ (Fin n →₀ ℤ) :=
    (AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  let sndPhi : RationalPoints W →+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    (AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  have hgen_n : ∀ P : RationalPoints W,
      ∃ c : Fin n → ℤ,
        P - ∑ i : Fin n, c i • freeBasis_n i ∈ ellipticTorsionSubgroup W := by
    intro P
    refine ⟨fun i => (φ P).1 i, ?_⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM_pos, ?_⟩
    apply φ.injective
    have hf : (∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ)) = (φ P).1 := by
      ext j
      simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hDiff : φ (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (0, (φ P).2) := by
      refine Prod.ext ?_ ?_
      · change fstPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = 0
        rw [map_sub, map_sum]
        have hsum_fst :
            (∑ i : Fin n, fstPhi ((φ P).1 i • freeBasis_n i)) =
              ∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).1 = _
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_fst, hf]
        exact sub_self (φ P).1
      · change sndPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (φ P).2
        rw [map_sub, map_sum]
        have hsum_snd :
            (∑ i : Fin n, sndPhi ((φ P).1 i • freeBasis_n i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).2 = 0
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_snd, sub_zero]
        rfl
    rw [map_nsmul, hDiff, map_zero]
    refine Prod.ext ?_ ?_
    · change M • (0 : Fin n →₀ ℤ) = 0
      exact smul_zero M
    · change M • (φ P).2 = 0
      exact hTors_kill (φ P).2
  have hlin_n : ∀ c : Fin n → ℤ,
      (∑ i : Fin n, c i • freeBasis_n i) ∈ ellipticTorsionSubgroup W → c = 0 := by
    intro c hc
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
    have h1 := congrArg fstPhi hm_zero
    rw [map_nsmul, map_sum, map_zero] at h1
    have h0' : m • ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) = 0 := by
      have hconv :
          (∑ i : Fin n, fstPhi (c i • freeBasis_n i)) =
            ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul]
        change (c i • (φ (freeBasis_n i))).1 = _
        simp [freeBasis_n, φ.apply_symm_apply]
      rwa [hconv] at h1
    have h0'' : (∑ x : Fin n, c x • Finsupp.single x (1 : ℤ)) = 0 := by
      ext j
      have hj := congrArg (fun f : Fin n →₀ ℤ => f j) h0'
      dsimp only at hj
      rw [Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hj
      simpa using (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
    ext i
    have hi := congrArg (fun f : Fin n →₀ ℤ => f i) h0''
    simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hi
    simpa [Pi.zero_apply] using hi
  have hgram : (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis_n i) (freeBasis_n j)).PosDef :=
    unconditionalNTPairing_gram_posDef W freeBasis_n hlin_n
  have hd_n : NeronTateHeightData W n :=
    unconditionalNeronTateHeightData W freeBasis_n hgen_n hgram
  have hr : Millennium.BSD.ellipticRank W = n :=
    bsd_ellipticRank_eq_of_neronTateHeightData W hd_n
  subst hr
  exact ⟨freeBasis_n, hgen_n, hgram⟩

theorem generalSelmerTowerRow_proved (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (PrimePowerSelmerTower W 2 (Millennium.BSD.ellipticRank W)) := by
  classical
  have hFG : AddGroup.FG (RationalPoints W) := Millennium.BSD.mordell_weil_axiom W
  obtain ⟨n, ι, hFin, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (RationalPoints W)
  letI : Fintype ι := Fintype.ofFinite ι
  let freeBasis_n : Fin n → RationalPoints W :=
    fun i => φ.symm (Finsupp.single i (1 : ℤ), 0)
  let M : ℕ := ∏ i : ι, p i ^ e i
  have hM_pos : 0 < M :=
    Finset.prod_pos fun i _ => pow_pos (hp i).pos (e i)
  have hTors_kill : ∀ t : DirectSum ι (fun i => ZMod (p i ^ e i)), M • t = 0 := by
    intro t
    exact DirectSum.induction_on t (nsmul_zero M)
      (fun j x => by
        rw [← map_nsmul]
        have hdvd : p j ^ e j ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hx0 : M • x = 0 := by
          rw [nsmul_eq_mul]
          have hM0 : (M : ZMod (p j ^ e j)) = 0 :=
            (ZMod.natCast_eq_zero_iff M (p j ^ e j)).mpr hdvd
          rw [hM0, zero_mul]
        rw [hx0, map_zero])
      (fun x y ihx ihy => by rw [smul_add, ihx, ihy, add_zero])
  let fstPhi : RationalPoints W →+ (Fin n →₀ ℤ) :=
    (AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  let sndPhi : RationalPoints W →+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    (AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
      φ.toAddMonoidHom
  have hgen_n : ∀ P : RationalPoints W,
      ∃ c : Fin n → ℤ,
        P - ∑ i : Fin n, c i • freeBasis_n i ∈ ellipticTorsionSubgroup W := by
    intro P
    refine ⟨fun i => (φ P).1 i, ?_⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM_pos, ?_⟩
    apply φ.injective
    have hf : (∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ)) = (φ P).1 := by
      ext j
      simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hDiff : φ (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (0, (φ P).2) := by
      refine Prod.ext ?_ ?_
      · change fstPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = 0
        rw [map_sub, map_sum]
        have hsum_fst :
            (∑ i : Fin n, fstPhi ((φ P).1 i • freeBasis_n i)) =
              ∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).1 = _
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_fst, hf]
        exact sub_self (φ P).1
      · change sndPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (φ P).2
        rw [map_sub, map_sum]
        have hsum_snd :
            (∑ i : Fin n, sndPhi ((φ P).1 i • freeBasis_n i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_zsmul]
          change ((φ P).1 i • (φ (freeBasis_n i))).2 = 0
          simp [freeBasis_n, φ.apply_symm_apply]
        rw [hsum_snd, sub_zero]
        rfl
    rw [map_nsmul, hDiff, map_zero]
    refine Prod.ext ?_ ?_
    · change M • (0 : Fin n →₀ ℤ) = 0
      exact smul_zero M
    · change M • (φ P).2 = 0
      exact hTors_kill (φ P).2
  have hlin_n : ∀ c : Fin n → ℤ,
      (∑ i : Fin n, c i • freeBasis_n i) ∈ ellipticTorsionSubgroup W → c = 0 := by
    intro c hc
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
    have h1 := congrArg fstPhi hm_zero
    rw [map_nsmul, map_sum, map_zero] at h1
    have h0' : m • ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) = 0 := by
      have hconv :
          (∑ i : Fin n, fstPhi (c i • freeBasis_n i)) =
            ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul]
        change (c i • (φ (freeBasis_n i))).1 = _
        simp [freeBasis_n, φ.apply_symm_apply]
      rwa [hconv] at h1
    have h0'' : (∑ x : Fin n, c x • Finsupp.single x (1 : ℤ)) = 0 := by
      ext j
      have hj := congrArg (fun f : Fin n →₀ ℤ => f j) h0'
      dsimp only at hj
      rw [Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hj
      simpa using (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
    ext i
    have hi := congrArg (fun f : Fin n →₀ ℤ => f i) h0''
    simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hi
    simpa [Pi.zero_apply] using hi
  have hgram : (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis_n i) (freeBasis_n j)).PosDef :=
    unconditionalNTPairing_gram_posDef W freeBasis_n hlin_n
  have hd_n : NeronTateHeightData W n :=
    unconditionalNeronTateHeightData W freeBasis_n hgen_n hgram
  have hr : Millennium.BSD.ellipticRank W = n :=
    bsd_ellipticRank_eq_of_neronTateHeightData W hd_n
  subst hr
  haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite (DirectSum ι (fun i => ZMod (p i ^ e i))) :=
    Finite.of_equiv _ (DirectSum.addEquivProd _).symm.toEquiv
  haveI : ∀ n', Nonempty ((DirectSum ι (fun i => ZMod (p i ^ e i))) ⧸ (mulByNatHom _ (2 ^ n')).range) :=
    fun _ => ⟨0⟩
  have hcardB : Nat.card (DirectSum ι (fun i => ZMod (p i ^ e i))) = ∏ i, p i ^ e i := by
    rw [Nat.card_congr (DirectSum.addEquivProd _).toEquiv, Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.card_zmod]
  refine ⟨{ hp := le_rfl
            Sel := fun n' => E_mod_pn W 2 n' × torsionByNatSubgroup PUnit (2 ^ n')
            Sha := PUnit
            exactAtLevel := fun n' =>
              { kummer := AddMonoidHom.inl _ _
                obstruction := AddMonoidHom.snd _ _
                kummer_injective := fun x y hxy => congrArg Prod.fst hxy
                exact_at_selmer := by
                  intro s
                  constructor
                  · intro hs
                    exact ⟨s.1, Prod.ext rfl hs.symm⟩
                  · rintro ⟨a, rfl⟩
                    rfl
                surjective_to_sha := fun x => ⟨(0, x), rfl⟩ }
            T_mod := fun n' => (DirectSum ι (fun i => ZMod (p i ^ e i))) ⧸ (mulByNatHom _ (2 ^ n')).range
            mw_decomp := fun n' =>
              (((quotientEquivOfAddEquiv φ (2 ^ n')).trans (prodQuotientEquiv (2 ^ n'))).trans
                ((finsuppQuotientEquiv (pow_pos (by norm_num) n')).prodCongr
                  (AddEquiv.refl _))).toEquiv
            torsion_bound := ∏ i, p i ^ e i
            torsion_bound_pos := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
            torsion_le := fun n' => by
              calc Nat.card ((DirectSum ι (fun i => ZMod (p i ^ e i))) ⧸ (mulByNatHom _ (2 ^ n')).range)
                  ≤ Nat.card (DirectSum ι (fun i => ZMod (p i ^ e i))) :=
                    Nat.card_le_card_of_surjective _
                      (QuotientAddGroup.mk'_surjective _)
                _ = ∏ i, p i ^ e i := hcardB }⟩

theorem taylor_factor {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hne : ¬ ∀ᶠ z in 𝓝 0, L (1 + z) = 0) :
    ∃ (r : ℕ) (a : ℂ), a ≠ 0 ∧ ∃ R : ℂ → ℂ, Continuous R ∧
      ∀ z, L (1 + z) = z ^ r * (a + z * R z) := by
  set f : ℂ → ℂ := fun z => L (1 + z) with hf_def
  have hf : Differentiable ℂ f := hL.comp (differentiable_id.const_add 1)
  obtain ⟨p, hp⟩ := hf.analyticAt 0
  have hp0 : p ≠ 0 := by
    intro hpz
    apply hne
    filter_upwards [hp.locally_zero_iff.mpr hpz] with z hz
    exact hz
  set r := p.order with hr_def
  set G : ℂ → ℂ := (Function.swap dslope (0 : ℂ))^[r] f with hG_def
  have ha : G 0 ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp0
  have hdiff_iter : ∀ k : ℕ, Differentiable ℂ ((Function.swap dslope (0 : ℂ))^[k] f) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ))
        (by simp)).mpr (differentiableOn_univ.mpr ih)
      exact differentiableOn_univ.mp h
  have hGdiff : Differentiable ℂ G := hdiff_iter r
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ r * G z := by
    have h := hp.eq_pow_order_mul_iterate_dslope
    filter_upwards [h] with z hz
    rw [hz]
    simp only [sub_zero, smul_eq_mul, ← hr_def, hG_def]
  have hglob : ∀ z, f z = z ^ r * G z := by
    have han1 : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
    have han2 : AnalyticOnNhd ℂ (fun z => z ^ r * G z) Set.univ :=
      fun z _ => ((differentiable_id.pow r).mul hGdiff).analyticAt z
    exact fun z => congrFun (AnalyticOnNhd.eq_of_eventuallyEq han1 han2 heq) z
  have hRdiff : Differentiable ℂ (dslope G 0) := by
    have h := (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ))
      (by simp)).mpr (differentiableOn_univ.mpr hGdiff)
    exact differentiableOn_univ.mp h
  refine ⟨r, G 0, ha, dslope G 0, hRdiff.continuous, fun z => ?_⟩
  by_cases hz : z = 0
  · subst hz
    show f 0 = (0 : ℂ) ^ r * (G 0 + 0 * dslope G 0 0)
    by_cases hr0 : r = 0
    · rw [hG_def]
      simp [hr0]
    · have hf0 : f 0 = 0 := by
        have hcoeff : p.coeff 0 = 0 := by
          rw [FormalMultilinearSeries.coeff_eq_zero]
          exact FormalMultilinearSeries.apply_eq_zero_of_lt_order (Nat.pos_of_ne_zero hr0)
        have h0eq := hp.coeff_zero (0 : Fin 0 → ℂ)
        have h0map : p 0 = 0 := FormalMultilinearSeries.coeff_eq_zero.mp hcoeff
        rw [← h0eq, h0map]
        simp
      rw [hf0, zero_pow hr0, zero_mul]
  · have hGz : G z = G 0 + z * dslope G 0 z := by
      rw [dslope_of_ne G hz, slope_def_field]
      simp only [sub_zero]
      field_simp
      rw [add_sub_cancel]
    show f z = z ^ r * (G 0 + z * dslope G 0 z)
    rw [hglob z, hGz]

/-- Continuation existence alone yields a leading-term normal form for the
    continued L-function, at some order `r` (the true vanishing order).
    This extracts the `hcont` construction from `generalLeadingTermRow_proved`
    at arbitrary order, without the rank identification. -/
theorem exists_normalForm_of_continuation (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hcont : Nonempty (ModularContinuationData W)) :
    ∃ (r : ℕ) (a : ℂ), Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) r a) := by
  classical
  set M := Classical.choice hcont with hM_def
  have hLeq : Millennium.BSD.LFunction W = M.L := by
    unfold Millennium.BSD.LFunction BSDResolution.continuedLFunction
    rw [dif_pos hcont]
  have hne : ¬ ∀ᶠ z in 𝓝 0, M.L (1 + z) = 0 := by
    intro h0near
    have hev : ∀ᶠ w in 𝓝 (1 : ℂ), M.L w = 0 := by
      rw [Metric.eventually_nhds_iff] at h0near ⊢
      obtain ⟨ε, hε, h⟩ := h0near
      refine ⟨ε, hε, fun w hw => ?_⟩
      have hw' : dist (w - 1) 0 < ε := by
        rw [dist_eq_norm] at hw ⊢
        simpa using hw
      have hz := h hw'
      simpa using hz
    have hzero : ∀ w : ℂ, M.L w = 0 := by
      have hfun := AnalyticOnNhd.eq_of_eventuallyEq
        (fun z _ => M.entire.analyticAt z)
        (fun z _ => analyticAt_const) hev
      intro w
      exact congrFun hfun w
    have habs : LSeries.abscissaOfAbsConv
        (unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))).coeff < ⊤ := by
      have hsum : LSeriesSummable
          (unconditionalHasseWeilDirichlet W
            (Classical.choice (exists_globalMinimalModel W))).coeff
          ((6 : ℝ) : ℂ) := by
        refine LSeriesSummable_of_le_const_mul_rpow (s := ((6 : ℝ) : ℂ)) (x := 5)
          (by simp only [Complex.ofReal_re]; norm_num) ⟨2, fun n hn0 => ?_⟩
        have hb := unconditionalHasseWeilDirichlet_coeff_norm_le W
          (Classical.choice (exists_globalMinimalModel W)) n
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1le : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
        linarith
      refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le hsum) ?_
      simp
    have htend := LSeries.tendsto_atTop (f :=
      (unconditionalHasseWeilDirichlet W
        (Classical.choice (exists_globalMinimalModel W))).coeff) habs
    have hev0 : ∀ᶠ x in Filter.atTop,
        LSeries (unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))).coeff
          ((x : ℝ) : ℂ) = 0 := by
      filter_upwards [Filter.eventually_gt_atTop (5 : ℝ)] with x hx
      have hm := M.matches_LSeries ((x : ℝ) : ℂ) (by
        simp only [Complex.ofReal_re]; linarith)
      rw [hzero] at hm
      exact hm.symm
    have ht0 : Filter.Tendsto
        (fun x : ℝ => LSeries (unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))).coeff
          ((x : ℝ) : ℂ))
        Filter.atTop (𝓝 0) :=
      (tendsto_congr' hev0).mpr tendsto_const_nhds
    have h1eq := tendsto_nhds_unique htend ht0
    rw [(unconditionalHasseWeilDirichlet W
      (Classical.choice (exists_globalMinimalModel W))).coeff_one] at h1eq
    norm_num at h1eq
  obtain ⟨r0, a, ha0, R, hRcont, hexp⟩ := taylor_factor M.entire hne
  refine ⟨r0, a, ⟨?_⟩⟩
  rw [hLeq]
  exact { dirichlet := unconditionalHasseWeilDirichlet W
            (Classical.choice (exists_globalMinimalModel W))
          remainder := R
          remainder_continuous := hRcont
          leading_ne_zero := ha0
          expansion := hexp
          matches_LSeries := M.matches_LSeries }

theorem differentiable_conj_comp {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) := by
  intro z
  have hf' : HasDerivAt f (deriv f (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    (hf _).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hf'
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ z))) ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) z =
      (starRingEnd ℂ) ∘ (slope f (starRingEnd ℂ z)) ∘ (starRingEnd ℂ) := by
    funext w
    by_cases hw : w = z
    · subst hw
      simp [slope]
    · simp [slope, smul_eq_mul, map_sub, map_inv₀]
  rw [hslope]
  have hc1 : Tendsto (starRingEnd ℂ) (𝓝 z) (𝓝 (starRingEnd ℂ z)) :=
    (Complex.continuous_conj).tendsto z
  have hc2 : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hc1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
    exact fun h => hw (by simpa using congrArg (starRingEnd ℂ) h)
  exact ((Complex.continuous_conj).tendsto _).comp (hf'.comp hc2)

noncomputable def frobAlgHom (p : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure (ZMod p) where
  toRingHom := frobenius (AlgebraicClosure (ZMod p)) p
  commutes' c := by
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    show ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) c) ^ p =
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) c
    rw [← map_pow, ZMod.pow_card]

noncomputable def frobPoint (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    ((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point →+
      ((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (frobAlgHom p)

theorem frobPoint_some (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    {x y : AlgebraicClosure (ZMod p)}
    (h : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Nonsingular x y) :
    frobPoint M p (WeierstrassCurve.Affine.Point.some h) =
      WeierstrassCurve.Affine.Point.some
        ((WeierstrassCurve.Affine.baseChange_nonsingular _ _
          (frobAlgHom p).injective).mpr h) :=
  rfl
open Polynomial in
theorem mem_primeField_of_pow_eq_self (p : ℕ) [Fact p.Prime]
    (x : AlgebraicClosure (ZMod p)) (hx : x ^ p = x) :
    ∃ c : ZMod p, algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c = x := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set S : Finset (AlgebraicClosure (ZMod p)) :=
    ((X ^ p - X) : (AlgebraicClosure (ZMod p))[X]).roots.toFinset with hS_def
  set T : Finset (AlgebraicClosure (ZMod p)) :=
    Finset.image (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) Finset.univ with hT_def
  have hpoly_ne : ((X ^ p - X) : (AlgebraicClosure (ZMod p))[X]) ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun q => q.coeff p) h
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, show ¬(1 = p) by omega] at hcoeff
  have hsub : T ⊆ S := by
    intro y hy
    simp only [hT_def, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [hS_def, Multiset.mem_toFinset, mem_roots hpoly_ne]
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X]
    rw [← map_pow, ZMod.pow_card, sub_self]
  have hcardS : S.card ≤ p := by
    rw [hS_def]
    refine le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _)
      (le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_X_pow_le p)
        (le_trans Polynomial.natDegree_X_le (by have := (Fact.out : p.Prime).two_le; omega)))))
  have hcardT : T.card = p := by
    rw [hT_def, Finset.card_image_of_injective]
    · simp
    · exact FaithfulSMul.algebraMap_injective (ZMod p) (AlgebraicClosure (ZMod p))
  have heq : T = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcardT]
    exact hcardS
  have hxS : x ∈ S := by
    rw [hS_def, Multiset.mem_toFinset, mem_roots hpoly_ne]
    simp [hx]
  rw [← heq] at hxS
  simp only [hT_def, Finset.mem_image, Finset.mem_univ, true_and] at hxS
  exact hxS

theorem frobPoint_fixed_iff {M : WeierstrassCurve ℤ} {p : ℕ} [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point) :
    frobPoint M p P = P ↔
      ∃ (Q : ((M.map (Int.castRingHom (ZMod p))).baseChange (ZMod p)).toAffine.Point),
        WeierstrassCurve.Affine.Point.map (Algebra.ofId (ZMod p)
          (AlgebraicClosure (ZMod p))) Q = P := by
  classical
  constructor
  · intro hP
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some h =>
      rw [frobPoint_some] at hP
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hP
      obtain ⟨hx, hy⟩ := hP
      obtain ⟨c1, hc1⟩ := mem_primeField_of_pow_eq_self p _ hx
      obtain ⟨c2, hc2⟩ := mem_primeField_of_pow_eq_self p _ hy
      subst hc1
      subst hc2
      refine ⟨WeierstrassCurve.Affine.Point.some ?_, rfl⟩
      exact (WeierstrassCurve.Affine.baseChange_nonsingular _ _
        (Algebra.ofId (ZMod p) (AlgebraicClosure (ZMod p))).injective).mp h
  · rintro ⟨Q, rfl⟩
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    cases Q with
    | zero => exact (map_zero (frobPoint M p)).trans (map_zero _).symm
    | some hQ =>
      rw [WeierstrassCurve.Affine.Point.map_some, frobPoint_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> simp [← map_pow, ZMod.pow_card]

theorem frobPoint_ker_card (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    Nat.card (frobPoint M p - AddMonoidHom.id (((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point)).ker =
      Nat.card ((M.map (Int.castRingHom (ZMod p))).toAffine.Point) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set f : ((M.map (Int.castRingHom (ZMod p))).baseChange (ZMod p)).toAffine.Point →+
      ((M.map (Int.castRingHom (ZMod p))).baseChange
        (AlgebraicClosure (ZMod p))).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (Algebra.ofId (ZMod p) (AlgebraicClosure (ZMod p)))
    with hf_def
  have hker : ∀ Q, f Q ∈ (frobPoint M p - AddMonoidHom.id (((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point)).ker := by
    intro Q
    rw [AddMonoidHom.mem_ker]
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
    rw [sub_eq_zero]
    exact (frobPoint_fixed_iff (f Q)).mpr ⟨Q, rfl⟩
  have hinj : Function.Injective (AddMonoidHom.codRestrict f (frobPoint M p - AddMonoidHom.id (((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point)).ker hker) := by
    intro Q1 Q2 hQ
    have hEq : f Q1 = f Q2 := congrArg Subtype.val hQ
    cases Q1 with
    | zero =>
      cases Q2 with
      | zero => rfl
      | some hQ2 =>
        exfalso
        change (0 : ((M.map (Int.castRingHom (ZMod p))).baseChange
          (AlgebraicClosure (ZMod p))).toAffine.Point) = f (WeierstrassCurve.Affine.Point.some hQ2) at hEq
        rw [hf_def, WeierstrassCurve.Affine.Point.map_some] at hEq
        exact absurd hEq.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
    | some hQ1 =>
      cases Q2 with
      | zero =>
        exfalso
        change f (WeierstrassCurve.Affine.Point.some hQ1) =
          (0 : ((M.map (Int.castRingHom (ZMod p))).baseChange
            (AlgebraicClosure (ZMod p))).toAffine.Point) at hEq
        rw [hf_def, WeierstrassCurve.Affine.Point.map_some] at hEq
        exact absurd hEq (WeierstrassCurve.Affine.Point.some_ne_zero _)
      | some hQ2 =>
        simp only [hf_def, WeierstrassCurve.Affine.Point.map_some,
          WeierstrassCurve.Affine.Point.some.injEq] at hEq
        obtain ⟨hx, hy⟩ := hEq
        have hinj' : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
          FaithfulSMul.algebraMap_injective _ _
        obtain rfl := hinj' hx
        obtain rfl := hinj' hy
        rfl
  have hsurj : Function.Surjective (AddMonoidHom.codRestrict f (frobPoint M p - AddMonoidHom.id (((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point)).ker hker) := by
    intro P
    have hfix : frobPoint M p P.1 = P.1 := by
      have hkerP := AddMonoidHom.mem_ker.mp P.2
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply] at hkerP
      exact sub_eq_zero.mp hkerP
    obtain ⟨Q, hQ⟩ := (frobPoint_fixed_iff P.1).mp hfix
    exact ⟨Q, Subtype.ext hQ⟩
  have hcard1 : Nat.card ((M.map (Int.castRingHom (ZMod p))).baseChange (ZMod p)).toAffine.Point =
      Nat.card (frobPoint M p - AddMonoidHom.id (((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point)).ker :=
    Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
  have hcurve : ((M.map (Int.castRingHom (ZMod p))).baseChange (ZMod p)) =
      (M.map (Int.castRingHom (ZMod p))) := by
    simp [WeierstrassCurve.baseChange]
  calc Nat.card (frobPoint M p - AddMonoidHom.id (((M.map (Int.castRingHom (ZMod p))).baseChange (AlgebraicClosure (ZMod p))).toAffine.Point)).ker
      = Nat.card ((M.map (Int.castRingHom (ZMod p))).baseChange (ZMod p)).toAffine.Point :=
        hcard1.symm
    _ = Nat.card ((M.map (Int.castRingHom (ZMod p))).toAffine.Point) := by
        rw [hcurve]

theorem discriminant_le_of_quadratic_nonneg {p t : ℤ} (hp : 0 < p)
    (h : ∀ m n : ℤ, 0 ≤ p * m ^ 2 + t * m * n + n ^ 2) :
    t ^ 2 ≤ 4 * p := by
  by_contra hcon
  push_neg at hcon
  set m : ℤ := p ^ 2 + 1 with hm_def
  have hmpos : 0 < m := by positivity
  have hgap : (1 : ℤ) < (t ^ 2 - 4 * p) * m ^ 2 := by
    have h1 : (1 : ℤ) ≤ t ^ 2 - 4 * p := by omega
    have hm2 : (1 : ℤ) < m ^ 2 := by
      have h2 : (2 : ℤ) ≤ m := by
        rw [hm_def]
        nlinarith [sq_nonneg p]
      calc (1 : ℤ) < 2 ^ 2 := by norm_num
        _ ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    calc (1 : ℤ) < m ^ 2 := hm2
      _ = 1 * m ^ 2 := (one_mul _).symm
      _ ≤ (t ^ 2 - 4 * p) * m ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg m)
  set q : ℤ := -t * m with hq_def
  set n : ℤ := q / 2 with hn_def
  have hmod0 : 0 ≤ q % 2 := Int.emod_nonneg _ (by norm_num)
  have hmod2 : q % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hdiv : 2 * n + q % 2 = q := Int.ediv_add_emod q 2
  have hn : |2 * n + t * m| ≤ 1 := by
    have heq : 2 * n + t * m = -(q % 2) := by
      have htm : t * m = -q := by simp [hq_def]
      linarith [hdiv, htm]
    rw [heq, abs_neg, abs_of_nonneg hmod0]
    omega
  have hQ := h m n
  have hident : 4 * (p * m ^ 2 + t * m * n + n ^ 2) =
      (2 * n + t * m) ^ 2 + (4 * p - t ^ 2) * m ^ 2 := by ring
  have hle : (2 * n + t * m) ^ 2 ≤ 1 := by
    have h := sq_le_sq' (neg_le_of_abs_le hn) (le_of_abs_le hn)
    simpa using h
  nlinarith [hQ, hident, hle, hgap, hp]

open Polynomial in
theorem x_add_self {F : Type*} [Field F] (W : WeierstrassCurve F) {x y : F}
    (h : W.toAffine.Nonsingular x y) (h2 : (2 : F) * y + W.a₁ * x + W.a₃ ≠ 0) :
    W.toAffine.addX x x (W.toAffine.slope x x y y) =
      (W.φ 2).evalEval x y / ((W.ψ 2).evalEval x y) ^ 2 := by
  classical
  have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (W.toAffine.equation_iff x y).mp h.1
  have hne : y ≠ W.toAffine.negY x y := by
    intro hyy
    apply h2
    simp only [WeierstrassCurve.Affine.negY] at hyy
    linear_combination hyy
  have hslope : W.toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / ((2 : F) * y + W.a₁ * x + W.a₃) := by
    rw [W.toAffine.slope_of_Y_ne rfl hne]
    congr 1
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have hψ : (W.ψ 2).evalEval x y = (2 : F) * y + W.a₁ * x + W.a₃ := by
    have h2eq : W.ψ 2 = W.ψ₂ := by simp [WeierstrassCurve.ψ_two]
    rw [h2eq]
    simp [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
  have hφ : (W.φ 2).evalEval x y =
      x * ((2 : F) * y + W.a₁ * x + W.a₃) ^ 2 -
        (3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈) := by
    have hψ2 : (W.ψ₂).evalEval x y = (2 : F) * y + W.a₁ * x + W.a₃ := by
      simp [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
    show (eval x ((W.φ 2).eval (C y))) = _
    rw [show W.φ 2 = C X * W.ψ₂ ^ 2 - C W.Ψ₃ from W.φ_two]
    simp only [eval_sub, eval_mul, eval_pow, eval_C]
    rw [show ((W.ψ₂).eval (C y)).eval x = (2 : F) * y + W.a₁ * x + W.a₃ from hψ2]
    simp [WeierstrassCurve.Ψ₃, Polynomial.eval_X]
  rw [hslope, hψ, hφ]
  have key : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
          ((2 : F) * y + W.a₁ * x + W.a₃) +
        (-(W.a₂ + 3 * x)) * ((2 : F) * y + W.a₁ * x + W.a₃) ^ 2 +
        (3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈) = 0 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    linear_combination (-((W.a₁ ^ 2 + 4 * W.a₂) + 12 * x)) * heq
  have hnum : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
          ((2 : F) * y + W.a₁ * x + W.a₃) +
        (-(W.a₂ + 2 * x)) * ((2 : F) * y + W.a₁ * x + W.a₃) ^ 2 =
      x * ((2 : F) * y + W.a₁ * x + W.a₃) ^ 2 -
        (3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈) := by
    linear_combination key
  simp only [WeierstrassCurve.Affine.addX]
  rw [eq_div_iff (pow_ne_zero 2 h2)]
  have hlam : ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / ((2 : F) * y + W.a₁ * x + W.a₃)) ^ 2 +
        W.a₁ * ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / ((2 : F) * y + W.a₁ * x + W.a₃)) -
        W.a₂ - x - x =
      ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * ((2 : F) * y + W.a₁ * x + W.a₃) +
        (-(W.a₂ + 2 * x)) * ((2 : F) * y + W.a₁ * x + W.a₃) ^ 2) /
        ((2 : F) * y + W.a₁ * x + W.a₃) ^ 2 := by
    set s : F := (2 : F) * y + W.a₁ * x + W.a₃ with hs_def
    have hs : s ≠ 0 := h2
    field_simp [hs]
    ring
  rw [hlam, div_mul_cancel₀ _ (pow_ne_zero 2 h2)]
  exact hnum


/-! ## Singular point on a singular fiber (bad reduction) -/

section SingularPoint
variable {F : Type*} [Field F] (W : WeierstrassCurve F) {x0 y0 : F} (m : F)

open Polynomial in
theorem singularLine_factor (heq : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆)
    (hsy : 2 * y0 + W.a₁ * x0 + W.a₃ = 0)
    (hsx : W.a₁ * y0 = 3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄) :
    (C y0 + C m * (X - C x0)) ^ 2 + (C W.a₁ * X + C W.a₃) * (C y0 + C m * (X - C x0)) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
      = -(X - C x0) ^ 2 * (X - C (m ^ 2 + W.a₁ * m - W.a₂ - 2 * x0)) := by
  have hsyC : (2 * C y0 + C W.a₁ * C x0 + C W.a₃ : F[X]) = 0 := by
    have h := congrArg (C : F → F[X]) hsy
    simp only [map_add, map_mul, map_ofNat, map_zero] at h
    exact h
  have hsxC : (C W.a₁ * C y0 - (3 * C x0 ^ 2 + 2 * C W.a₂ * C x0 + C W.a₄) : F[X]) = 0 := by
    have h := congrArg (C : F → F[X]) (sub_eq_zero.mpr hsx)
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    exact h
  have heqC : (C y0 ^ 2 + C W.a₁ * C x0 * C y0 + C W.a₃ * C y0 -
      (C x0 ^ 3 + C W.a₂ * C x0 ^ 2 + C W.a₄ * C x0 + C W.a₆) : F[X]) = 0 := by
    have h := congrArg (C : F → F[X]) (sub_eq_zero.mpr heq)
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    exact h
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  linear_combination heqC + (C m * X - C x0 * C m) * hsyC + (X - C x0) * hsxC

open Polynomial in
theorem singularVertical_factor (heq : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆)
    (hsy : 2 * y0 + W.a₁ * x0 + W.a₃ = 0) :
    (X ^ 2 + C (W.a₁ * x0 + W.a₃) * X -
        C (x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆) : F[X]) = (X - C y0) ^ 2 := by
  have hsyC : (2 * C y0 + C W.a₁ * C x0 + C W.a₃ : F[X]) = 0 := by
    have h := congrArg (C : F → F[X]) hsy
    simp only [map_add, map_mul, map_ofNat, map_zero] at h
    exact h
  have heqC : (C y0 ^ 2 + C W.a₁ * C x0 * C y0 + C W.a₃ * C y0 -
      (C x0 ^ 3 + C W.a₂ * C x0 ^ 2 + C W.a₄ * C x0 + C W.a₆) : F[X]) = 0 := by
    have h := congrArg (C : F → F[X]) (sub_eq_zero.mpr heq)
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    exact h
  simp only [map_add, map_mul, map_pow, map_sub]
  linear_combination X * hsyC + heqC - C y0 * hsyC

open Polynomial in
theorem singularLine_derivative :
    derivative ((C y0 + C m * (X - C x0)) ^ 2 + (C W.a₁ * X + C W.a₃) * (C y0 + C m * (X - C x0)) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) : F[X])
      = C 2 * C m * (C y0 + C m * (X - C x0)) + C W.a₁ * (C y0 + C m * (X - C x0)) +
        (C W.a₁ * X + C W.a₃) * C m - (C 3 * X ^ 2 + C 2 * C W.a₂ * X + C W.a₄) := by
  simp [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_C,
    derivative_X]
  ring

open Polynomial in
theorem singular_unique {x' y' : F}
    (heq0 : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆)
    (hsy0 : 2 * y0 + W.a₁ * x0 + W.a₃ = 0)
    (hsx0 : W.a₁ * y0 = 3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄)
    (heq' : y' ^ 2 + W.a₁ * x' * y' + W.a₃ * y' = x' ^ 3 + W.a₂ * x' ^ 2 + W.a₄ * x' + W.a₆)
    (hsy' : 2 * y' + W.a₁ * x' + W.a₃ = 0)
    (hsx' : W.a₁ * y' = 3 * x' ^ 2 + 2 * W.a₂ * x' + W.a₄) :
    x' = x0 ∧ y' = y0 := by
  by_cases hx' : x' = x0
  · rw [hx'] at heq'
    have hfact := singularVertical_factor W heq0 hsy0
    have heval : (X ^ 2 + C (W.a₁ * x0 + W.a₃) * X -
        C (x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆) : F[X]).eval y' = 0 := by
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination heq'
    rw [hfact] at heval
    simp only [eval_pow, eval_sub, eval_X, eval_C] at heval
    have hy' : y' = y0 := by
      have h := eq_zero_of_pow_eq_zero heval
      exact sub_eq_zero.mp h
    exact ⟨hx', hy'⟩
  · exfalso
    set m' : F := (y' - y0) / (x' - x0) with hm'_def
    have hne : x' - x0 ≠ 0 := sub_ne_zero.mpr hx'
    have hy'eq : y0 + m' * (x' - x0) = y' := by
      rw [hm'_def, div_mul_cancel₀ _ hne, add_sub_cancel]
    have hfact := singularLine_factor W m' heq0 hsy0 hsx0
    have heval : ((C y0 + C m' * (X - C x0)) ^ 2 + (C W.a₁ * X + C W.a₃) * (C y0 + C m' * (X - C x0)) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) : F[X]).eval x' = 0 := by
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      rw [hy'eq]
      linear_combination heq'
    rw [hfact] at heval
    simp only [eval_neg, eval_mul, eval_pow, eval_sub, eval_X, eval_C, neg_eq_zero] at heval
    have hx1' : x' = m' ^ 2 + W.a₁ * m' - W.a₂ - 2 * x0 := by
      rcases mul_eq_zero.mp heval with h | h
      · exact absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (neg_eq_zero.mp h))) hx'
      · exact sub_eq_zero.mp h
    have hd1 : (derivative ((C y0 + C m' * (X - C x0)) ^ 2 +
        (C W.a₁ * X + C W.a₃) * (C y0 + C m' * (X - C x0)) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) : F[X])).eval x' = 0 := by
      rw [singularLine_derivative]
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_ofNat]
      rw [hy'eq]
      linear_combination hsx' + m' * hsy'
    have hd2 : (derivative ((C y0 + C m' * (X - C x0)) ^ 2 +
        (C W.a₁ * X + C W.a₃) * (C y0 + C m' * (X - C x0)) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) : F[X])).eval x' = -(x' - x0) ^ 2 := by
      rw [hfact]
      simp [derivative_neg, derivative_mul, derivative_pow, derivative_sub, derivative_C,
        derivative_X, hx1']
    rw [hd2] at hd1
    have h := eq_zero_of_pow_eq_zero (neg_eq_zero.mp hd1)
    exact hx' (sub_eq_zero.mp h)

end SingularPoint


open Polynomial in
/-- Existence of a singular point over an algebraically closed field of
characteristic ≠ 2 when `Δ = 0`, via the double root of the 2-torsion cubic. -/
theorem exists_singular_point_of_Δ_eq_zero_of_two_ne_zero {K : Type*} [Field K]
    [IsAlgClosed K] (W : WeierstrassCurve K) (hΔ : W.Δ = 0) (h2 : (2 : K) ≠ 0) :
    ∃ x0 y0 : K, y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 =
        x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ ∧
      2 * y0 + W.a₁ * x0 + W.a₃ = 0 ∧
      W.a₁ * y0 = 3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄ := by
  classical
  have h4ne : (4 : K) ≠ 0 := by
    have h22 : (4 : K) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  set P := W.twoTorsionPolynomial with hPdef
  have ha4 : P.a ≠ 0 := h4ne
  have hdiscr : P.discr = 0 := by
    rw [hPdef, W.twoTorsionPolynomial_discr, hΔ, mul_zero]
  have hsplits : (P.toPoly.map (RingHom.id K)).Splits := by
    simpa using IsAlgClosed.splits P.toPoly
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three ha4).mp hsplits
  have hprod := Cubic.eq_prod_three_roots ha4 h3
  have hne : ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z) :=
    fun h => (Cubic.discr_ne_zero_iff_roots_ne ha4 h3).mpr h hdiscr
  obtain ⟨x0, hx0eq, hderiv⟩ : ∃ x0 : K,
      (P.map (RingHom.id K)).toPoly.eval x0 = 0 ∧
      (derivative (P.map (RingHom.id K)).toPoly).eval x0 = 0 := by
    by_cases hxy : x = y
    · refine ⟨x, ?_, ?_⟩ <;> rw [hprod] <;>
        simp [derivative_mul, derivative_C, derivative_sub, derivative_X, hxy]
    · by_cases hxz : x = z
      · refine ⟨x, ?_, ?_⟩ <;> rw [hprod] <;>
          simp [derivative_mul, derivative_C, derivative_sub, derivative_X, hxz]
      · have hyz : y = z := by
          by_contra hyz
          exact hne ⟨hxy, hxz, hyz⟩
        refine ⟨y, ?_, ?_⟩ <;> rw [hprod] <;>
          simp [derivative_mul, derivative_C, derivative_sub, derivative_X, hyz]
  have hΨ : 4 * x0 ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x0 ^ 2 +
      2 * (2 * W.a₄ + W.a₁ * W.a₃) * x0 + (W.a₃ ^ 2 + 4 * W.a₆) = 0 := by
    have h := hx0eq
    simp only [Cubic.toPoly, Cubic.map,
      RingHom.id_apply, hPdef, WeierstrassCurve.twoTorsionPolynomial,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
    convert h using 1 <;> ring
  have hdΨ : 12 * x0 ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x0 +
      2 * (2 * W.a₄ + W.a₁ * W.a₃) = 0 := by
    have h := hderiv
    simp only [Cubic.toPoly, Cubic.map,
      RingHom.id_apply, hPdef, WeierstrassCurve.twoTorsionPolynomial,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_X,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero] at h
    convert h using 1 <;> ring
  set y0 : K := -(W.a₁ * x0 + W.a₃) / 2 with hy0def
  have hy0 : 2 * y0 + W.a₁ * x0 + W.a₃ = 0 := by
    rw [hy0def]
    field_simp [h2]
    ring
  refine ⟨x0, y0, ?_, hy0, ?_⟩
  · have hG4 : 4 * (y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 -
        (x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆)) = 0 := by
      linear_combination -hΨ + (2 * y0 + W.a₁ * x0 + W.a₃) * hy0
    have hG := (mul_eq_zero.mp hG4).resolve_left h4ne
    linear_combination hG
  · have h4 : 4 * (W.a₁ * y0 - (3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄)) = 0 := by
      linear_combination -hdΨ + (2 * W.a₁) * hy0
    have h := (mul_eq_zero.mp h4).resolve_left h4ne
    linear_combination h


open Polynomial in
/-- Existence of a singular point over an algebraically closed field of
characteristic 2 when `Δ = 0`. -/
theorem exists_singular_point_of_Δ_eq_zero_char_two {K : Type*} [Field K]
    [IsAlgClosed K] [CharP K 2] (W : WeierstrassCurve K) (hΔ : W.Δ = 0) :
    ∃ x0 y0 : K, y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 =
        x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ ∧
      2 * y0 + W.a₁ * x0 + W.a₃ = 0 ∧
      W.a₁ * y0 = 3 * x0 ^ 2 + 2 * W.a₂ * x0 + W.a₄ := by
  classical
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hΔ' : (-(W.b₂ ^ 2 * W.b₈) - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
      9 * W.b₂ * W.b₄ * W.b₆) = 0 := by
    have h := hΔ
    simp only [WeierstrassCurve.Δ] at h
    linear_combination h
  by_cases ha1 : W.a₁ = 0
  · by_cases ha3 : W.a₃ = 0
    · obtain ⟨x0, hx0⟩ := (IsAlgClosed.splits (X ^ 2 - C W.a₄ : K[X])).exists_eval_eq_zero
        (by rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; norm_num)
      obtain ⟨y0, hy0⟩ := (IsAlgClosed.splits
        (X ^ 2 - C (x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆) : K[X])).exists_eval_eq_zero
        (by rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; norm_num)
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hx0 hy0
      refine ⟨x0, y0, ?_, ?_, ?_⟩
      · rw [ha1, ha3]
        simp only [zero_mul, mul_zero, add_zero, zero_add]
        linear_combination hy0
      · rw [ha1, ha3]
        simp only [zero_mul, mul_zero, add_zero]
        linear_combination y0 * h2
      · rw [ha1]
        linear_combination -hx0 - (x0 ^ 2 + W.a₂ * x0 + W.a₄) * h2
    · exfalso
      have hΔeq : W.Δ = W.a₃ ^ 4 := by
        simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1]
        linear_combination (-8*W.a₂^3*W.a₃^2 - 14*W.a₃^4 + 36*W.a₂*W.a₃^2*W.a₄ + 8*W.a₂^2*W.a₄^2 - 32*W.a₂^3*W.a₆ - 32*W.a₄^3 - 108*W.a₃^2*W.a₆ + 144*W.a₂*W.a₄*W.a₆ - 216*W.a₆^2) * h2
      rw [hΔeq] at hΔ
      exact ha3 (eq_zero_of_pow_eq_zero hΔ)
  · set x0 : K := W.a₃ / W.a₁ with hx0def
    set y0 : K := (x0 ^ 2 + W.a₄) / W.a₁ with hy0def
    have ha1x0 : W.a₁ * x0 = W.a₃ := by
      rw [hx0def]
      field_simp [ha1]
    have ha1y0 : W.a₁ * y0 = x0 ^ 2 + W.a₄ := by
      rw [hy0def]
      field_simp [ha1]
    refine ⟨x0, y0, ?_, ?_, ?_⟩
    · rw [hy0def, hx0def]
      field_simp [ha1]
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈] at hΔ'
      linear_combination hΔ' - (-4*W.a₁^2*W.a₂^2*W.a₃^2 + 4*W.a₁^3*W.a₂*W.a₃*W.a₄ - 6*W.a₁^4*W.a₂*W.a₆ - 8*W.a₂^3*W.a₃^2 + 18*W.a₁*W.a₂*W.a₃^3 + 8*W.a₁*W.a₂^2*W.a₃*W.a₄ - 16*W.a₁^2*W.a₃^2*W.a₄ + 4*W.a₁^2*W.a₂*W.a₄^2 - 24*W.a₁^2*W.a₂^2*W.a₆ + 18*W.a₁^3*W.a₃*W.a₆ - 14*W.a₃^4 + 36*W.a₂*W.a₃^2*W.a₄ + 8*W.a₂^2*W.a₄^2 - 48*W.a₁*W.a₃*W.a₄^2 - 32*W.a₂^3*W.a₆ + 72*W.a₁*W.a₂*W.a₃*W.a₆ + 36*W.a₁^2*W.a₄*W.a₆ - 32*W.a₄^3 - 108*W.a₃^2*W.a₆ + 144*W.a₂*W.a₄*W.a₆ - 216*W.a₆^2) * h2
    · linear_combination ha1x0 + (y0 + W.a₃) * h2
    · linear_combination ha1y0 + (-(x0 ^ 2 + W.a₂ * x0)) * h2


set_option maxHeartbeats 1600000 in
open Polynomial in
/-- Bad-prime trace bound: if `p ∣ Δ` for an integral model `M`, then
`|t_p - 1| ≤ 1`, via the parametrization of the singular fiber by slopes
through its unique singular point. -/
theorem frobeniusTraceAtPrime_sub_one_abs_le_of_dvd {M : WeierstrassCurve ℤ} {p : ℕ}
    [Fact p.Prime] (hΔdvd : (p : ℤ) ∣ M.Δ) :
    |(frobeniusTraceAtPrime M p : ℝ) - 1| ≤ 1 := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  set W' := M.map (Int.castRingHom (ZMod p)) with hW'_def
  set K := AlgebraicClosure (ZMod p) with hK_def
  set WK := W'.baseChange K with hWK_def
  have hΔ0 : ((M.Δ : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd M.Δ p).mpr hΔdvd
  have hWKΔ : WK.Δ = 0 := by
    have h1 : W'.Δ = 0 := by
      rw [hW'_def, WeierstrassCurve.map_Δ]
      exact hΔ0
    have h2 : WK.Δ = algebraMap (ZMod p) K (W'.Δ) := by
      rw [hWK_def, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [h2, h1, map_zero]
  obtain ⟨X0, Y0, hEqK, hSyK, hSxK⟩ : ∃ x0 y0 : K,
      y0 ^ 2 + WK.a₁ * x0 * y0 + WK.a₃ * y0 =
        x0 ^ 3 + WK.a₂ * x0 ^ 2 + WK.a₄ * x0 + WK.a₆ ∧
      2 * y0 + WK.a₁ * x0 + WK.a₃ = 0 ∧
      WK.a₁ * y0 = 3 * x0 ^ 2 + 2 * WK.a₂ * x0 + WK.a₄ := by
    by_cases hp2 : p = 2
    · subst hp2
      exact exists_singular_point_of_Δ_eq_zero_char_two WK hWKΔ
    · have h2ne : (2 : K) ≠ 0 := by
        intro h20
        have hdvd : p ∣ 2 := by
          have h := (CharP.cast_eq_zero_iff K p 2).mp h20
          exact h
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hge : 2 ≤ p := hpprime.two_le
        omega
      exact exists_singular_point_of_Δ_eq_zero_of_two_ne_zero WK hWKΔ h2ne
  have ha₁K : WK.a₁ = algebraMap (ZMod p) K (W'.a₁) := rfl
  have ha₂K : WK.a₂ = algebraMap (ZMod p) K (W'.a₂) := rfl
  have ha₃K : WK.a₃ = algebraMap (ZMod p) K (W'.a₃) := rfl
  have ha₄K : WK.a₄ = algebraMap (ZMod p) K (W'.a₄) := rfl
  have ha₆K : WK.a₆ = algebraMap (ZMod p) K (W'.a₆) := rfl
  have hfix : ∀ c : ZMod p, (algebraMap (ZMod p) K c) ^ p = algebraMap (ZMod p) K c := by
    intro c
    rw [← map_pow, ZMod.pow_card]
  have hfr : ∀ z : K, frobenius K p z = z ^ p := fun z => rfl
  have hEqF : (Y0 ^ p) ^ 2 + WK.a₁ * (X0 ^ p) * (Y0 ^ p) + WK.a₃ * (Y0 ^ p) =
      (X0 ^ p) ^ 3 + WK.a₂ * (X0 ^ p) ^ 2 + WK.a₄ * (X0 ^ p) + WK.a₆ := by
    have h := congrArg (frobenius K p) hEqK
    rw [ha₁K, ha₂K, ha₃K, ha₄K, ha₆K] at h
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    simp only [hfr, ← map_pow, ZMod.pow_card] at h
    rw [ha₁K, ha₂K, ha₃K, ha₄K, ha₆K]
    linear_combination h
  have hSyF : 2 * (Y0 ^ p) + WK.a₁ * (X0 ^ p) + WK.a₃ = 0 := by
    have h := congrArg (frobenius K p) hSyK
    rw [ha₁K, ha₃K] at h
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    simp only [hfr, ← map_pow, ZMod.pow_card] at h
    rw [ha₁K, ha₃K]
    linear_combination h
  have hSxF : WK.a₁ * (Y0 ^ p) = 3 * (X0 ^ p) ^ 2 + 2 * WK.a₂ * (X0 ^ p) + WK.a₄ := by
    have h := congrArg (frobenius K p) hSxK
    rw [ha₁K, ha₂K, ha₄K] at h
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    simp only [hfr, ← map_pow, ZMod.pow_card] at h
    rw [ha₁K, ha₂K, ha₄K]
    linear_combination h
  obtain ⟨hx0p, hy0p⟩ := singular_unique WK hEqK hSyK hSxK hEqF hSyF hSxF
  obtain ⟨x0, hx0⟩ := mem_primeField_of_pow_eq_self p X0 hx0p
  obtain ⟨y0, hy0⟩ := mem_primeField_of_pow_eq_self p Y0 hy0p
  have heq0 : y0 ^ 2 + W'.a₁ * x0 * y0 + W'.a₃ * y0 =
      x0 ^ 3 + W'.a₂ * x0 ^ 2 + W'.a₄ * x0 + W'.a₆ := by
    apply FaithfulSMul.algebraMap_injective (ZMod p) K
    simp only [map_add, map_mul, map_pow]
    rw [hx0, hy0, ← ha₁K, ← ha₂K, ← ha₃K, ← ha₄K, ← ha₆K]
    exact hEqK
  have hsy0 : 2 * y0 + W'.a₁ * x0 + W'.a₃ = 0 := by
    apply FaithfulSMul.algebraMap_injective (ZMod p) K
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]
    rw [hx0, hy0, ← ha₁K, ← ha₃K]
    exact hSyK
  have hsx0 : W'.a₁ * y0 = 3 * x0 ^ 2 + 2 * W'.a₂ * x0 + W'.a₄ := by
    apply FaithfulSMul.algebraMap_injective (ZMod p) K
    simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [hx0, hy0, ← ha₁K, ← ha₂K, ← ha₄K]
    exact hSxK
  -- Slope parametrization counting over `ZMod p`.
  set T : Type := {xy : ZMod p × ZMod p // W'.toAffine.Equation xy.1 xy.2 ∧
    W'.toAffine.Nonsingular xy.1 xy.2} with hT_def
  haveI : Finite T := Finite.of_injective (fun t : T => t.1) Subtype.val_injective
  letI : Fintype T := Fintype.ofFinite T
  have hvertical : ∀ {x y : ZMod p},
      y ^ 2 + W'.a₁ * x * y + W'.a₃ * y = x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆ →
      x = x0 → y = y0 := by
    intro x y heq hx
    rw [hx] at heq
    have hfact := singularVertical_factor W' heq0 hsy0
    have heval : (X ^ 2 + C (W'.a₁ * x0 + W'.a₃) * X -
        C (x0 ^ 3 + W'.a₂ * x0 ^ 2 + W'.a₄ * x0 + W'.a₆) : (ZMod p)[X]).eval y = 0 := by
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination heq
    rw [hfact] at heval
    simp only [eval_pow, eval_sub, eval_X, eval_C] at heval
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero heval)
  set x1 : ZMod p → ZMod p := fun m => m ^ 2 + W'.a₁ * m - W'.a₂ - 2 * x0 with hx1_def
  have hQm_eq : ∀ m : ZMod p,
      (y0 + m * (x1 m - x0)) ^ 2 + W'.a₁ * (x1 m) * (y0 + m * (x1 m - x0)) +
        W'.a₃ * (y0 + m * (x1 m - x0)) =
      (x1 m) ^ 3 + W'.a₂ * (x1 m) ^ 2 + W'.a₄ * (x1 m) + W'.a₆ := by
    intro m
    have hfact := singularLine_factor W' m heq0 hsy0 hsx0
    have heval : ((C y0 + C m * (X - C x0)) ^ 2 +
        (C W'.a₁ * X + C W'.a₃) * (C y0 + C m * (X - C x0)) -
        (X ^ 3 + C W'.a₂ * X ^ 2 + C W'.a₄ * X + C W'.a₆) : (ZMod p)[X]).eval (x1 m) = 0 := by
      rw [hfact]
      simp [hx1_def]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at heval
    linear_combination heval
  have heq_to_T : ∀ {x y : ZMod p},
      y ^ 2 + W'.a₁ * x * y + W'.a₃ * y = x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆ →
      W'.toAffine.Equation x y := by
    intro x y h
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [WeierstrassCurve.toAffine]
    linear_combination h
  have hT_of_ne : ∀ m : ZMod p, x1 m ≠ x0 →
      W'.toAffine.Equation (x1 m) (y0 + m * (x1 m - x0)) ∧
      W'.toAffine.Nonsingular (x1 m) (y0 + m * (x1 m - x0)) := by
    intro m hm
    have heq := heq_to_T (hQm_eq m)
    refine ⟨heq, ?_⟩
    by_contra hns
    have hpart : (W'.a₁ * (y0 + m * (x1 m - x0)) -
        (3 * (x1 m) ^ 2 + 2 * W'.a₂ * (x1 m) + W'.a₄) = 0) ∧
        (2 * (y0 + m * (x1 m - x0)) + W'.a₁ * (x1 m) + W'.a₃ = 0) := by
      have h1 := (WeierstrassCurve.Affine.nonsingular_iff' (x1 m) (y0 + m * (x1 m - x0))).not.mp hns
      rw [not_and_or] at h1
      rcases h1 with h1 | h1
      · exact absurd heq h1
      · rw [not_or] at h1
        constructor
        · dsimp only [WeierstrassCurve.toAffine] at h1
          exact not_not.mp h1.1
        · dsimp only [WeierstrassCurve.toAffine] at h1
          exact not_not.mp h1.2
    obtain ⟨hxx, hyy⟩ := singular_unique W' heq0 hsy0 hsx0 (hQm_eq m)
      (by linear_combination hpart.2) (by linear_combination hpart.1)
    exact hm hxx
  have hcardT_le : Nat.card T ≤ p := by
    rw [Nat.card_eq_fintype_card]
    refine le_trans (Fintype.card_le_of_injective
      (fun t : T => (t.1.2 - y0) / (t.1.1 - x0)) ?_) (le_of_eq (ZMod.card p))
    intro a b hab
    have hane : a.1.1 ≠ x0 := by
      intro ha
      have heqform : a.1.2 ^ 2 + W'.a₁ * a.1.1 * a.1.2 + W'.a₃ * a.1.2 =
          a.1.1 ^ 3 + W'.a₂ * a.1.1 ^ 2 + W'.a₄ * a.1.1 + W'.a₆ := by
        have h := a.2.1
        rw [WeierstrassCurve.Affine.equation_iff] at h
        dsimp only [WeierstrassCurve.toAffine] at h
        linear_combination h
      have hay : a.1.2 = y0 := hvertical heqform ha
      have hns := a.2.2
      rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns
      obtain ⟨_, hdisj⟩ := hns
      rw [ha, hay] at hdisj
      dsimp only [WeierstrassCurve.toAffine] at hdisj
      rcases hdisj with h | h
      · exact h (sub_eq_zero.mpr hsx0)
      · exact h hsy0
    have hbne : b.1.1 ≠ x0 := by
      intro hb
      have heqform : b.1.2 ^ 2 + W'.a₁ * b.1.1 * b.1.2 + W'.a₃ * b.1.2 =
          b.1.1 ^ 3 + W'.a₂ * b.1.1 ^ 2 + W'.a₄ * b.1.1 + W'.a₆ := by
        have h := b.2.1
        rw [WeierstrassCurve.Affine.equation_iff] at h
        dsimp only [WeierstrassCurve.toAffine] at h
        linear_combination h
      have hay : b.1.2 = y0 := hvertical heqform hb
      have hns := b.2.2
      rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns
      obtain ⟨_, hdisj⟩ := hns
      rw [hb, hay] at hdisj
      dsimp only [WeierstrassCurve.toAffine] at hdisj
      rcases hdisj with h | h
      · exact h (sub_eq_zero.mpr hsx0)
      · exact h hsy0
    have key : ∀ t : T, t.1.1 ≠ x0 →
        t.1 = (x1 ((t.1.2 - y0) / (t.1.1 - x0)),
          y0 + ((t.1.2 - y0) / (t.1.1 - x0)) * (x1 ((t.1.2 - y0) / (t.1.1 - x0)) - x0)) := by
      intro t ht
      have heqform : t.1.2 ^ 2 + W'.a₁ * t.1.1 * t.1.2 + W'.a₃ * t.1.2 =
          t.1.1 ^ 3 + W'.a₂ * t.1.1 ^ 2 + W'.a₄ * t.1.1 + W'.a₆ := by
        have h := t.2.1
        rw [WeierstrassCurve.Affine.equation_iff] at h
        dsimp only [WeierstrassCurve.toAffine] at h
        linear_combination h
      set m := (t.1.2 - y0) / (t.1.1 - x0) with hm_def
      have hne : t.1.1 - x0 ≠ 0 := sub_ne_zero.mpr ht
      have hym : y0 + m * (t.1.1 - x0) = t.1.2 := by
        rw [hm_def, div_mul_cancel₀ _ hne, add_sub_cancel]
      have hfact := singularLine_factor W' m heq0 hsy0 hsx0
      have heval : ((C y0 + C m * (X - C x0)) ^ 2 +
          (C W'.a₁ * X + C W'.a₃) * (C y0 + C m * (X - C x0)) -
          (X ^ 3 + C W'.a₂ * X ^ 2 + C W'.a₄ * X + C W'.a₆) : (ZMod p)[X]).eval t.1.1 = 0 := by
        simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
        rw [hym]
        linear_combination heqform
      rw [hfact] at heval
      simp only [eval_neg, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at heval
      have hx1eq : t.1.1 = x1 m := by
        rcases mul_eq_zero.mp heval with h | h
        · exact absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (neg_eq_zero.mp h))) ht
        · exact sub_eq_zero.mp h
      apply Prod.ext hx1eq
      show t.1.2 = y0 + m * (x1 m - x0)
      rw [← hx1eq]
      exact hym.symm
    have hab' : (a.1.2 - y0) / (a.1.1 - x0) = (b.1.2 - y0) / (b.1.1 - x0) := hab
    apply Subtype.ext
    rw [key a hane, key b hbne, hab']
  have hcardT_ge : p - 2 ≤ Nat.card T := by
    haveI : Fintype {m : ZMod p // x1 m ≠ x0} := Fintype.ofFinite _
    have hle : Fintype.card {m : ZMod p // x1 m ≠ x0} ≤ Fintype.card T := by
      refine Fintype.card_le_of_injective
        (fun m : {m : ZMod p // x1 m ≠ x0} =>
          (⟨(x1 m.1, y0 + m.1 * (x1 m.1 - x0)), hT_of_ne m.1 m.2⟩ : T))
        (fun a b hab => ?_)
      have hslope : ∀ m : {m : ZMod p // x1 m ≠ x0},
          ((⟨(x1 m.1, y0 + m.1 * (x1 m.1 - x0)), hT_of_ne m.1 m.2⟩ : T).1.2 - y0) /
            ((⟨(x1 m.1, y0 + m.1 * (x1 m.1 - x0)), hT_of_ne m.1 m.2⟩ : T).1.1 - x0) = m.1 := by
        intro m
        show ((y0 + m.1 * (x1 m.1 - x0)) - y0) / (x1 m.1 - x0) = m.1
        rw [add_sub_cancel_left]
        exact mul_div_cancel_right₀ m.1 (sub_ne_zero.mpr m.2)
      have h : (((⟨(x1 a.1, y0 + a.1 * (x1 a.1 - x0)), hT_of_ne a.1 a.2⟩ : T).1.2 - y0) /
            ((⟨(x1 a.1, y0 + a.1 * (x1 a.1 - x0)), hT_of_ne a.1 a.2⟩ : T).1.1 - x0)) =
          (((⟨(x1 b.1, y0 + b.1 * (x1 b.1 - x0)), hT_of_ne b.1 b.2⟩ : T).1.2 - y0) /
            ((⟨(x1 b.1, y0 + b.1 * (x1 b.1 - x0)), hT_of_ne b.1 b.2⟩ : T).1.1 - x0)) :=
        congrArg (fun t : T => (t.1.2 - y0) / (t.1.1 - x0)) hab
      rw [hslope a, hslope b] at h
      exact Subtype.ext h
    have hroots : Fintype.card {m : ZMod p // x1 m = x0} ≤ 2 := by
      set qpoly : (ZMod p)[X] := X ^ 2 + C W'.a₁ * X + C (-W'.a₂ - 3 * x0) with hq_def
      have hcoeff2 : qpoly.coeff 2 = 1 := by
        show (X ^ 2 + C W'.a₁ * X + C (-W'.a₂ - 3 * x0) : (ZMod p)[X]).coeff 2 = 1
        rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      have hqne : qpoly ≠ 0 := by
        intro h0
        rw [h0] at hcoeff2
        simp at hcoeff2
      have hdeg : qpoly.natDegree ≤ 2 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        have hn2 : n ≠ 2 := by omega
        have hn1 : n ≠ 1 := by omega
        have hn0 : n ≠ 0 := by omega
        show (X ^ 2 + C W'.a₁ * X + C (-W'.a₂ - 3 * x0) : (ZMod p)[X]).coeff n = 0
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, if_neg hn2,
          if_neg hn0, if_neg (show ¬((1 : ℕ) = n) by omega), mul_zero, add_zero]
      have hfilter : (Finset.univ.filter (fun m => x1 m = x0)) = qpoly.roots.toFinset := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
          mem_roots hqne, IsRoot.def]
        simp only [hq_def, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_neg]
        constructor
        · intro h
          have hx1m : x1 m = m ^ 2 + W'.a₁ * m - W'.a₂ - 2 * x0 := rfl
          linear_combination h
        · intro h
          linear_combination h
      calc Fintype.card {m : ZMod p // x1 m = x0}
          = (Finset.univ.filter (fun m => x1 m = x0)).card := Fintype.card_subtype _
        _ = qpoly.roots.toFinset.card := by rw [hfilter]
        _ ≤ qpoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ 2 := (card_roots' qpoly).trans hdeg
    have hsum : Fintype.card {m : ZMod p // x1 m = x0} +
        Fintype.card {m : ZMod p // x1 m ≠ x0} = p := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun m => x1 m = x0)
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simp only [Finset.card_univ, ZMod.card p] at h
      exact h
    rw [Nat.card_eq_fintype_card]
    have hp2le : 2 ≤ p := hpprime.two_le
    omega
  have hNcard : Nat.card W'.toAffine.Point = Nat.card T + 1 := by
    have e : W'.toAffine.Point ≃ Option T :=
      { toFun := fun P => match P with
          | WeierstrassCurve.Affine.Point.zero => none
          | WeierstrassCurve.Affine.Point.some (x := x) (y := y) h => some ⟨(x, y), h.1, h⟩
        invFun := fun o => match o with
          | none => WeierstrassCurve.Affine.Point.zero
          | some t => WeierstrassCurve.Affine.Point.some t.2.2
        left_inv := fun P => by cases P <;> rfl
        right_inv := fun o => by cases o <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have hNge : p - 1 ≤ Nat.card W'.toAffine.Point := by
    rw [hNcard]
    have hp2le : 2 ≤ p := hpprime.two_le
    omega
  have hNle : Nat.card W'.toAffine.Point ≤ p + 1 := by
    rw [hNcard]
    omega
  have ht_eq : (frobeniusTraceAtPrime M p : ℝ) - 1 =
      (p : ℝ) - (Nat.card W'.toAffine.Point : ℝ) := by
    unfold frobeniusTraceAtPrime
    rw [hW'_def]
    push_cast
    ring
  rw [ht_eq, abs_le]
  have h1 : ((p - 1 : ℕ) : ℝ) ≤ (Nat.card W'.toAffine.Point : ℝ) := by
    exact_mod_cast hNge
  have h2' : (Nat.card W'.toAffine.Point : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
    exact_mod_cast hNle
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.one_le
  rw [Nat.cast_sub (by exact_mod_cast hpprime.one_le)] at h1
  simp only [Nat.cast_one] at h1
  push_cast at h2'
  constructor <;> linarith


/-- Elementary divisor bound: `∏ (k_p + 1) ≤ 2√n`. -/
theorem factorization_prod_add_one_le_two_sqrt (n : ℕ) (hn : n ≠ 0) :
    ((∏ p ∈ n.factorization.support, (n.factorization p + 1) : ℕ) : ℝ) ≤
      2 * Real.sqrt (n : ℝ) := by
  classical
  have hcard : (∏ p ∈ n.factorization.support, (n.factorization p + 1)) =
      n.divisors.card := by
    rw [Nat.card_divisors hn, ← Nat.support_factorization]
  have hsub : n.divisors ⊆ Finset.Icc 1 (Nat.sqrt n) ∪
      (Finset.Icc 1 (Nat.sqrt n)).image (fun d => n / d) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
    by_cases hle : d ≤ Nat.sqrt n
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hle⟩)
    · have hd2 : n < d * d := Nat.sqrt_lt.mp (Nat.lt_of_not_ge hle)
      have hnd_le : n / d ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        have h1 : n / d ≤ d := by
          by_contra hgt
          push_neg at hgt
          have h2 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
          have h3 : (d + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hgt
          have h4 : d * d < (d + 1) * d := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.lt_add_of_pos_right hdpos
          have : n < n := lt_of_lt_of_le hd2 (le_trans (le_of_lt h4) (le_trans h3 h2))
          exact lt_irrefl n this
        calc (n / d) * (n / d) ≤ (n / d) * d := Nat.mul_le_mul_left _ h1
          _ ≤ n := Nat.div_mul_le_self n d
      obtain ⟨e, rfl⟩ := hdvd
      have hepos : 0 < e := Nat.pos_of_ne_zero (fun he => hn (by rw [he, mul_zero]))
      refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(d * e) / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · rw [Nat.mul_div_cancel_left e hdpos]
        exact hepos
      · exact hnd_le
      · rw [Nat.mul_div_cancel_left e hdpos, mul_comm d e,
          Nat.mul_div_cancel_left d hepos]
  rw [hcard]
  calc ((n.divisors.card : ℕ) : ℝ) ≤ ((2 * Nat.sqrt n : ℕ) : ℝ) := by
        exact_mod_cast (le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (by
            have h1 : (Finset.Icc 1 (Nat.sqrt n)).card ≤ Nat.sqrt n := by
              rw [Nat.card_Icc]
              omega
            have h2 : ((Finset.Icc 1 (Nat.sqrt n)).image (fun d => n / d)).card ≤
                Nat.sqrt n := le_trans Finset.card_image_le h1
            omega)))
    _ ≤ 2 * Real.sqrt (n : ℝ) := by
        push_cast
        have hs : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), pow_two]
          exact_mod_cast Nat.sqrt_le n
        linarith [hs]

/-- Improved coefficient bound from the closed-form prime-power bound and
`|t_p - 1| ≤ 1` at bad primes: `‖a_n‖ ≤ 2n√n`. -/
theorem unconditionalHasseWeilDirichlet_coeff_norm_le_sqrt
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W) (n : ℕ) :
    ‖(unconditionalHasseWeilDirichlet W m).coeff n‖ ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [(unconditionalHasseWeilDirichlet W m).coeff_zero]
  · have hprod_n : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = n := by
      have hh := Nat.factorization_prod_pow_eq_self hn0
      rw [Finsupp.prod] at hh
      exact hh
    have hprod_eq : (unconditionalHasseWeilDirichlet W m).coeff n =
        ∏ p ∈ n.factorization.support,
          (unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p)) := by
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          (unconditionalHasseWeilDirichlet W m).coeff
              (∏ p ∈ s, p ^ (n.factorization p)) =
            ∏ p ∈ s, (unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p)) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro _
          simp [(unconditionalHasseWeilDirichlet W m).coeff_one]
        | insert a s has ih =>
          intro hs
          have ha : a.Prime := hs a (Finset.mem_insert_self a s)
          have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime (a ^ (n.factorization a))
              (∏ p ∈ s, p ^ (n.factorization p)) := by
            apply Nat.Coprime.pow_left
            rw [ha.coprime_iff_not_dvd]
            intro hdvd
            have hprime : Prime a := Nat.prime_iff.mp ha
            rw [hprime.dvd_finset_prod_iff] at hdvd
            obtain ⟨p, hp, hpdvd⟩ := hdvd
            have hpprime : p.Prime := hs' p hp
            have hdiv : a ∣ p := ha.dvd_of_dvd_pow hpdvd
            have hapeq : a = p := (Nat.prime_dvd_prime_iff_eq ha hpprime).mp hdiv
            exact has (hapeq ▸ hp)
          rw [Finset.prod_insert has, Finset.prod_insert has,
            (unconditionalHasseWeilDirichlet W m).coeff_mul_coprime _ _ hcop, ih hs']
      have h := hgen n.factorization.support (fun p hp => by
        rw [Nat.support_factorization] at hp
        exact Nat.prime_of_mem_primeFactors hp)
      rwa [hprod_n] at h
    rw [hprod_eq]
    calc ‖∏ p ∈ n.factorization.support,
          (unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p))‖
        = ∏ p ∈ n.factorization.support,
            ‖(unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p))‖ :=
          norm_prod _ _
      _ ≤ ∏ p ∈ n.factorization.support,
            ((n.factorization p + 1 : ℕ) : ℝ) * (p : ℝ) ^ (n.factorization p) := by
          refine Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p hp => ?_)
          have hpprime : p.Prime := by
            rw [Nat.support_factorization] at hp
            exact Nat.prime_of_mem_primeFactors hp
          haveI : Fact p.Prime := ⟨hpprime⟩
          by_cases hbad : p ∈ m.badPrimes
          · have hdvd : (p : ℤ) ∣ m.minimalCurve.Δ := by
              have h1 : p ∣ m.minimalCurve.Δ.natAbs := Nat.dvd_of_mem_primeFactors hbad
              exact Int.ofNat_dvd_left.mpr h1
            have ht1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| ≤ 1 :=
              frobeniusTraceAtPrime_sub_one_abs_le_of_dvd hdvd
            have hn1 : ‖(frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1‖ ≤ 1 := by
              have heq : ‖(frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1‖ =
                  |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| := by
                have e1 : (frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1 =
                    ((frobeniusTraceAtPrime m.minimalCurve p - 1 : ℤ) : ℂ) := by
                  push_cast
                  ring
                rw [e1, Complex.norm_intCast]
                congr 1
                push_cast
                ring
              rw [heq]
              exact ht1
            have hnorm1 : ‖(unconditionalHasseWeilDirichlet W m).coeff
                (p ^ (n.factorization p))‖ ≤ 1 := by
              rw [unconditionalHasseWeilDirichlet_coeff_bad_prime_pow W m p hbad]
              calc ‖((frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1) ^
                    (n.factorization p)‖
                  = ‖(frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1‖ ^
                      (n.factorization p) := norm_pow _ _
                _ ≤ 1 ^ (n.factorization p) :=
                    pow_le_pow_left₀ (norm_nonneg _) hn1 _
                _ = 1 := one_pow _
            have hk1 : (1 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) *
                (p : ℝ) ^ (n.factorization p) := by
              have h1 : (1 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_pos _
              have h2 : (1 : ℝ) ≤ (p : ℝ) ^ (n.factorization p) :=
                one_le_pow₀ (by exact_mod_cast hpprime.one_le)
              calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
                _ ≤ ((n.factorization p + 1 : ℕ) : ℝ) * (p : ℝ) ^ (n.factorization p) :=
                    mul_le_mul h1 h2 zero_le_one (by positivity)
            exact hnorm1.trans hk1
          · exact unconditionalHasseWeilDirichlet_coeff_prime_pow_norm_le_good W m p hbad _
      _ = (∏ p ∈ n.factorization.support, ((n.factorization p + 1 : ℕ) : ℝ)) * (n : ℝ) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          have hcast : ((∏ p ∈ n.factorization.support,
              p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hprod_n
          push_cast at hcast
          rw [hcast]
      _ ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
          have hd := factorization_prod_add_one_le_two_sqrt n hn0
          have hcastprod : (∏ p ∈ n.factorization.support,
              ((n.factorization p + 1 : ℕ) : ℝ)) =
              ((∏ p ∈ n.factorization.support, (n.factorization p + 1) : ℕ) : ℝ) := by
            simp only [Nat.cast_prod]
          rw [hcastprod]
          calc ((∏ p ∈ n.factorization.support, (n.factorization p + 1) : ℕ) : ℝ) * (n : ℝ)
              ≤ (2 * Real.sqrt (n : ℝ)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hd (by positivity)
            _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring

theorem coeff_LSeriesSummable_at_real (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    LSeriesSummable (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) := by
  refine LSeriesSummable_of_le_const_mul_rpow (s := ((x : ℝ) : ℂ)) (x := (5 : ℝ) / 2)
    (by simp only [Complex.ofReal_re]; linarith) ⟨2, fun n hn0 => ?_⟩
  have hb := unconditionalHasseWeilDirichlet_coeff_norm_le_sqrt W m n
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [show (5 : ℝ) / 2 - 1 = (3 : ℝ) / 2 by norm_num,
    show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  linarith [hb]

theorem coeff_LSeries_im_zero (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    (LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ)).im = 0 := by
  have hsum := coeff_LSeriesSummable_at_real W m x hx
  have hconj : starRingEnd ℂ
      (LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ)) =
      LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) := by
    rw [LSeries, Function.LeftInverse.map_tsum (g := starRingEnd ℂ) _
      Complex.continuous_conj Complex.continuous_conj (fun z => by simp)]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0]
      have hcoeff : starRingEnd ℂ ((unconditionalHasseWeilDirichlet W m).coeff n) =
          (unconditionalHasseWeilDirichlet W m).coeff n :=
        Complex.conj_eq_iff_im.mpr (unconditionalHasseWeilDirichlet_coeff_im_zero W m n)
      have hpow : starRingEnd ℂ ((n : ℂ) ^ ((x : ℝ) : ℂ)) = (n : ℂ) ^ ((x : ℝ) : ℂ) := by
        have e1 : ((n : ℂ)) = ((n : ℝ) : ℂ) := by push_cast; ring
        rw [e1, ← Complex.ofReal_cpow (Nat.cast_nonneg n) x]
        simp
      rw [map_div₀, hcoeff, hpow]
  exact Complex.conj_eq_iff_im.mp hconj

theorem modularL_real (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : ModularContinuationData W) (x : ℝ) :
    (M.L ((x : ℝ) : ℂ)).im = 0 := by
  have hdiff : Differentiable ℂ (fun z => starRingEnd ℂ (M.L (starRingEnd ℂ z))) :=
    differentiable_conj_comp M.entire
  have hfreq : ∃ᶠ z in 𝓝[≠] (6 : ℂ),
      starRingEnd ℂ (M.L (starRingEnd ℂ z)) = M.L z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hpt : ((6 + ε / 2 : ℝ) : ℂ) ∈ U := by
      apply hεU
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hε2 : (0 : ℝ) < ε / 2 := by linarith
        have heq : ((6 + ε / 2 : ℝ) : ℂ) - 6 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [heq]
        have hnorm : ‖(((ε / 2 : ℝ)) : ℂ)‖ = ε / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε2]
        rw [hnorm]
        linarith
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, Complex.ofReal_inj]
        intro h
        have h' : (6 + ε / 2 : ℝ) = 6 := by exact_mod_cast h
        linarith
    refine ⟨((6 + ε / 2 : ℝ) : ℂ), hpt, ?_⟩
    have hx5 : (5 : ℝ) < 6 + ε / 2 := by linarith
    have hconj6 : starRingEnd ℂ (((6 + ε / 2 : ℝ) : ℂ)) = ((6 + ε / 2 : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [hconj6]
    have hm := M.matches_LSeries (((6 + ε / 2 : ℝ)) : ℂ) (by
      simp only [Complex.ofReal_re]; linarith)
    rw [hm]
    exact Complex.conj_eq_iff_im.mpr (coeff_LSeries_im_zero W _ _ (by linarith))
  have hevEq : (fun z => starRingEnd ℂ (M.L (starRingEnd ℂ z))) =ᶠ[𝓝 (6 : ℂ)] M.L :=
    (AnalyticAt.frequently_eq_iff_eventually_eq
      (hdiff.analyticAt 6) (M.entire.analyticAt 6)).mp hfreq
  have heq : (fun z => starRingEnd ℂ (M.L (starRingEnd ℂ z))) = M.L :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
      (fun z _ => hdiff.analyticAt z) (fun z _ => M.entire.analyticAt z) hevEq
  have hx : starRingEnd ℂ (M.L ((x : ℝ) : ℂ)) = M.L ((x : ℝ) : ℂ) := by
    have h := congrFun heq ((x : ℝ) : ℂ)
    simpa using h
  exact Complex.conj_eq_iff_im.mp hx

/-- Good reduction fiber of an integral model at a prime not dividing `Δ`. -/
theorem integralModel_isElliptic_mod_of_not_dvd {M : WeierstrassCurve ℤ}
    (p : ℕ) [Fact p.Prime] (hΔne : M.Δ ≠ 0)
    (hgood : p ∉ M.Δ.natAbs.primeFactors) :
    (M.map (Int.castRingHom (ZMod p))).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  rw [WeierstrassCurve.map_Δ]
  intro h0
  apply hgood
  change (M.Δ : ZMod p) = 0 at h0
  have hdvdZ : (p : ℤ) ∣ M.Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd M.Δ p).mp h0
  have hdvd : p ∣ M.Δ.natAbs := Int.ofNat_dvd_left.mp hdvdZ
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, hdvd, Int.natAbs_ne_zero.mpr hΔne⟩


/-! ## Dual Frobenius on a good reduction fiber -/

section DualFrobenius
variable (p : ℕ) [Fact p.Prime]

noncomputable def frobAlgHomInv :
    AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure (ZMod p) where
  toRingHom := (frobeniusEquiv (AlgebraicClosure (ZMod p)) p).symm.toRingHom
  commutes' c := by
    apply (frobeniusEquiv (AlgebraicClosure (ZMod p)) p).injective
    change (frobeniusEquiv (AlgebraicClosure (ZMod p)) p)
        ((frobeniusEquiv (AlgebraicClosure (ZMod p)) p).symm
          ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) c)) =
      (frobeniusEquiv (AlgebraicClosure (ZMod p)) p)
        ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) c)
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def, ← map_pow, ZMod.pow_card]


noncomputable def verschiebungPoint (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point →+
      ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point :=
  p • (WeierstrassCurve.Affine.Point.map (frobAlgHomInv p))

theorem frob_algHom_comp_inv (p : ℕ) [Fact p.Prime] :
    (frobAlgHom p).comp (frobAlgHomInv p) = AlgHom.id (ZMod p) (AlgebraicClosure (ZMod p)) := by
  ext z
  simp [frobAlgHom, frobAlgHomInv, frobeniusEquiv_def]

theorem frob_comp_inv (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point) :
    frobPoint M p ((WeierstrassCurve.Affine.Point.map (frobAlgHomInv p)) P) = P := by
  cases P with
  | zero =>
    rfl
  | some h =>
    rw [frobPoint, WeierstrassCurve.Affine.Point.map_map, frob_algHom_comp_inv]
    exact WeierstrassCurve.Affine.Point.map_id _

theorem inv_comp_frob_algHom (p : ℕ) [Fact p.Prime] :
    (frobAlgHomInv p).comp (frobAlgHom p) = AlgHom.id (ZMod p) (AlgebraicClosure (ZMod p)) := by
  ext z
  simp [frobAlgHom, frobAlgHomInv]

theorem inv_comp_frob (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (frobAlgHomInv p)) (frobPoint M p P) = P := by
  cases P with
  | zero => rfl
  | some h =>
    rw [frobPoint, WeierstrassCurve.Affine.Point.map_map, inv_comp_frob_algHom]
    exact WeierstrassCurve.Affine.Point.map_id _

theorem frob_verschiebung (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point) :
    frobPoint M p (verschiebungPoint M p P) = p • P := by
  change frobPoint M p (p • (WeierstrassCurve.Affine.Point.map (frobAlgHomInv p)) P) = p • P
  rw [map_nsmul, frob_comp_inv]

theorem verschiebung_frob (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point) :
    verschiebungPoint M p (frobPoint M p P) = p • P := by
  change p • (WeierstrassCurve.Affine.Point.map (frobAlgHomInv p)) (frobPoint M p P) = p • P
  rw [inv_comp_frob]

end DualFrobenius


/-- The endomorphism `mΦ + n` of the points of the good reduction fiber. -/
noncomputable def frobLinearCombo (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (m n : ℤ) :
    ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point →+
      ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point :=
  m • frobPoint M p + n • AddMonoidHom.id _

/-- Hasse bound from the kernel-cardinality identity
`Nat.card ker(mΦ+n) = p m² + t m n + n²` for all integers `m,n`. -/
theorem hasse_of_frob_kernel_card (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (hcard : ∀ m n : ℤ, ¬ (p : ℤ) ∣ n →
      ((Nat.card (frobLinearCombo M p m n).ker : ℕ) : ℤ) =
        (p : ℤ) * m ^ 2 + (frobeniusTraceAtPrime M p) * m * n + n ^ 2) :
    (frobeniusTraceAtPrime M p : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
  let t : ℤ := frobeniusTraceAtPrime M p
  have hnonneg : ∀ m n : ℤ,
      0 ≤ (p : ℤ) * m ^ 2 + t * m * n + n ^ 2 := by
    intro m n
    by_cases hpn : (p : ℤ) ∣ n
    · obtain ⟨n0, hn0⟩ := hpn
      subst hn0
      have hseq : ∀ k : ℕ, k ≠ 0 →
          0 ≤ ((p : ℝ) * ((k : ℝ) * (m : ℝ)) ^ 2 + (t : ℝ) * ((k : ℝ) * (m : ℝ)) *
              (((k : ℝ) * (p : ℝ) * (n0 : ℝ)) + 1) +
              (((k : ℝ) * (p : ℝ) * (n0 : ℝ)) + 1) ^ 2) / ((k : ℝ) ^ 2) := by
        intro k hk
        have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk
        have hndiv : ¬ (p : ℤ) ∣ (k : ℤ) * (p : ℤ) * n0 + 1 := by
          intro hd
          have hpdvd1 : (p : ℤ) ∣ 1 := by
            have hpdvdprod : (p : ℤ) ∣ (k : ℤ) * (p : ℤ) * n0 := by
              refine ⟨(k : ℤ) * n0, ?_⟩
              ring
            have hneg : (p : ℤ) ∣ -((k : ℤ) * (p : ℤ) * n0) := Int.dvd_neg.mpr hpdvdprod
            have hsum : (p : ℤ) ∣ ((k : ℤ) * (p : ℤ) * n0 + 1) +
                (-((k : ℤ) * (p : ℤ) * n0)) := dvd_add hd hneg
            simpa using hsum
          have hpdvd1' : p ∣ 1 := by exact_mod_cast hpdvd1
          exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hpdvd1')
        have hc := hcard ((k : ℤ) * m) ((k : ℤ) * (p : ℤ) * n0 + 1) hndiv
        have hnat : (0 : ℤ) ≤ ((Nat.card (frobLinearCombo M p ((k : ℤ) * m)
            ((k : ℤ) * (p : ℤ) * n0 + 1)).ker : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
        have hq : (0 : ℤ) ≤ (p : ℤ) * ((k : ℤ) * m) ^ 2 +
            t * ((k : ℤ) * m) * ((k : ℤ) * (p : ℤ) * n0 + 1) +
            ((k : ℤ) * (p : ℤ) * n0 + 1) ^ 2 := by
          rwa [← hc]
        exact div_nonneg (by exact_mod_cast hq) (sq_nonneg (k : ℝ))
      have hlim : Tendsto (fun k : ℕ =>
          ((p : ℝ) * ((k : ℝ) * (m : ℝ)) ^ 2 + (t : ℝ) * ((k : ℝ) * (m : ℝ)) *
              (((k : ℝ) * (p : ℝ) * (n0 : ℝ)) + 1) +
              (((k : ℝ) * (p : ℝ) * (n0 : ℝ)) + 1) ^ 2) / ((k : ℝ) ^ 2))
          atTop (𝓝 ((p : ℝ) * (m : ℝ) ^ 2 + (t : ℝ) * (m : ℝ) * ((p : ℝ) * (n0 : ℝ)) +
            ((p : ℝ) * (n0 : ℝ)) ^ 2)) := by
        have hinv : Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hform : (fun k : ℕ =>
          ((p : ℝ) * ((k : ℝ) * (m : ℝ)) ^ 2 + (t : ℝ) * ((k : ℝ) * (m : ℝ)) *
              (((k : ℝ) * (p : ℝ) * (n0 : ℝ)) + 1) +
              (((k : ℝ) * (p : ℝ) * (n0 : ℝ)) + 1) ^ 2) / ((k : ℝ) ^ 2))
           =ᶠ[atTop] (fun k : ℕ => (p : ℝ) * (m : ℝ) ^ 2 +
              (t : ℝ) * (m : ℝ) * ((p : ℝ) * (n0 : ℝ) + (k : ℝ)⁻¹) +
              ((p : ℝ) * (n0 : ℝ) + (k : ℝ)⁻¹) ^ 2) := by
          filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
          field_simp [hk0]
        refine (tendsto_congr' hform).mpr ?_
        have hbase : Tendsto (fun k : ℕ => (p : ℝ) * (n0 : ℝ) + (k : ℝ)⁻¹)
            atTop (𝓝 ((p : ℝ) * (n0 : ℝ))) := by simpa using (tendsto_const_nhds.add hinv)
        have hterm : Tendsto (fun k : ℕ => (t : ℝ) * (m : ℝ) *
            ((p : ℝ) * (n0 : ℝ) + (k : ℝ)⁻¹)) atTop
            (𝓝 ((t : ℝ) * (m : ℝ) * ((p : ℝ) * (n0 : ℝ)))) :=
          Tendsto.const_mul _ hbase
        exact (tendsto_const_nhds.add hterm).add (hbase.pow 2)
      have hge : (0 : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ 2 +
          (t : ℝ) * (m : ℝ) * ((p : ℝ) * (n0 : ℝ)) +
          ((p : ℝ) * (n0 : ℝ)) ^ 2 :=
        ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun k hk => hseq k (by omega)⟩)
      exact_mod_cast hge
    · have hc := hcard m n hpn
      have hnat : (0 : ℤ) ≤ ((Nat.card (frobLinearCombo M p m n).ker : ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hq : (0 : ℤ) ≤ (p : ℤ) * m ^ 2 + t * m * n + n ^ 2 := by
        rwa [← hc]
      exact_mod_cast hq
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : t ^ 2 ≤ 4 * (p : ℤ) :=
    discriminant_le_of_quadratic_nonneg hpz hnonneg
  exact_mod_cast ht


/-- Hasse bound at `p = 2` from the crude bound `|t_p| ≤ p`. -/
theorem frobeniusTraceAtPrime_sq_le_of_p_eq_two (M : WeierstrassCurve ℤ)
    [Fact (Nat.Prime 2)] :
    (frobeniusTraceAtPrime M 2 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) := by
  have h := hw_frobeniusTrace_norm_le_two M 2
  rw [Complex.norm_intCast] at h
  have hsq : (frobeniusTraceAtPrime M 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  norm_num at hsq ⊢
  linarith

/-- Odd good prime: completing the square on the reduction of `M` writes the
trace as a quadratic character sum, `t_p = -∑ χ(Ψ₂Sq(x))`. -/
theorem frobeniusTraceAtPrime_eq_neg_sum_quadChar_of_odd_good
    (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (hp2 : Odd p)
    (hΔ : ((M.Δ : ℤ) : ZMod p) ≠ 0) :
    frobeniusTraceAtPrime M p =
      -∑ x : ZMod p, quadChar p ((M.map (Int.castRingHom (ZMod p))).Ψ₂Sq.eval x) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Wp := M.map (Int.castRingHom (ZMod p)) with hWp_def
  have hΔ' : Wp.Δ ≠ 0 := by
    have h1 : Wp.Δ = ((M.Δ : ℤ) : ZMod p) := by
      rw [hWp_def, WeierstrassCurve.map_Δ]
      rfl
    rw [h1]; exact hΔ
  haveI : Wp.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ'⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp2
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero hp2
  have key : ∀ x y : ZMod p,
      (2 * y + Wp.a₁ * x + Wp.a₃) ^ 2 - Wp.Ψ₂Sq.eval x =
        4 * (y ^ 2 + Wp.a₁ * x * y + Wp.a₃ * y -
          (x ^ 3 + Wp.a₂ * x ^ 2 + Wp.a₄ * x + Wp.a₆)) := by
    intro x y
    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hmem : ∀ (x v : ZMod p), v ^ 2 = Wp.Ψ₂Sq.eval x →
      Wp.toAffine.Nonsingular x ((v - Wp.a₁ * x - Wp.a₃) / 2) := by
    intro x v hv
    have h2mul : (2 : ZMod p) * ((v - Wp.a₁ * x - Wp.a₃) / 2) =
        v - Wp.a₁ * x - Wp.a₃ := by
      rw [mul_comm (2 : ZMod p) ((v - Wp.a₁ * x - Wp.a₃) / 2), div_mul_cancel₀ _ h2]
    have hvy : (2 : ZMod p) * ((v - Wp.a₁ * x - Wp.a₃) / 2) + Wp.a₁ * x + Wp.a₃ = v := by
      rw [h2mul]; ring
    have hEq : ((v - Wp.a₁ * x - Wp.a₃) / 2) ^ 2 + Wp.a₁ * x * ((v - Wp.a₁ * x - Wp.a₃) / 2) +
        Wp.a₃ * ((v - Wp.a₁ * x - Wp.a₃) / 2) =
        x ^ 3 + Wp.a₂ * x ^ 2 + Wp.a₄ * x + Wp.a₆ := by
      have hk := key x ((v - Wp.a₁ * x - Wp.a₃) / 2)
      rw [hvy, hv, sub_self] at hk
      have := mul_eq_zero.mp hk.symm
      rcases this with h | h
      · exact absurd h h4
      · exact sub_eq_zero.mp h
    exact (Wp.toAffine.equation_iff_nonsingular).mp
      ((Wp.toAffine.equation_iff x _).mpr hEq)
  have e : Wp.toAffine.Point ≃
      Option (Σ x : ZMod p, {v : ZMod p // v ^ 2 = Wp.Ψ₂Sq.eval x}) :=
    { toFun := fun P => match P with
        | WeierstrassCurve.Affine.Point.zero => none
        | WeierstrassCurve.Affine.Point.some (x := x) (y := y) h =>
            some ⟨x, ⟨2 * y + Wp.a₁ * x + Wp.a₃, by
              have heq := (Wp.toAffine.equation_iff x y).mp h.1
              have hk := key x y
              rw [heq, sub_self, mul_zero] at hk
              exact sub_eq_zero.mp hk⟩⟩
      invFun := fun Q => match Q with
        | none => WeierstrassCurve.Affine.Point.zero
        | some ⟨x, ⟨v, hv⟩⟩ => WeierstrassCurve.Affine.Point.some (hmem x v hv)
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some h =>
          rename_i x y
          simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
          have hnum : (2 * y + Wp.a₁ * x + Wp.a₃) - Wp.a₁ * x - Wp.a₃ = 2 * y := by ring
          rw [hnum]
          exact mul_div_cancel_left₀ y h2
      right_inv := fun Q => by
        cases Q with
        | none => rfl
        | some q =>
          obtain ⟨x, v, hv⟩ := q
          have h2mul : (2 : ZMod p) * ((v - Wp.a₁ * x - Wp.a₃) / 2) =
              v - Wp.a₁ * x - Wp.a₃ := by
            rw [mul_comm (2 : ZMod p) ((v - Wp.a₁ * x - Wp.a₃) / 2), div_mul_cancel₀ _ h2]
          have hvy : (2 : ZMod p) * ((v - Wp.a₁ * x - Wp.a₃) / 2) + Wp.a₁ * x + Wp.a₃ = v := by
            rw [h2mul]; ring
          dsimp only
          simp only [Option.some.injEq]
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hvy)) }
  have hsub : ∀ x : ZMod p,
      (Fintype.card {v : ZMod p // v ^ 2 = Wp.Ψ₂Sq.eval x} : ℤ) =
        1 + quadChar p (Wp.Ψ₂Sq.eval x) := by
    intro x
    rw [Fintype.card_subtype]
    exact card_sq_roots p hp2 _
  have hcard : (Nat.card Wp.toAffine.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, quadChar p (Wp.Ψ₂Sq.eval x) := by
    calc (Nat.card Wp.toAffine.Point : ℤ)
        = (Fintype.card (Option (Σ x : ZMod p,
            {v : ZMod p // v ^ 2 = Wp.Ψ₂Sq.eval x})) : ℤ) := by
          rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      _ = 1 + ∑ x : ZMod p, (Fintype.card {v : ZMod p //
            v ^ 2 = Wp.Ψ₂Sq.eval x} : ℤ) := by
          rw [Fintype.card_option, Fintype.card_sigma]
          push_cast
          ring
      _ = 1 + ∑ x : ZMod p, (1 + quadChar p (Wp.Ψ₂Sq.eval x)) :=
          congrArg (1 + ·) (Finset.sum_congr rfl fun x _ => hsub x)
      _ = (p : ℤ) + 1 + ∑ x : ZMod p, quadChar p (Wp.Ψ₂Sq.eval x) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
            Nat.smul_one_eq_cast]
          ring
  have ht : frobeniusTraceAtPrime M p =
      (p : ℤ) + 1 - (Nat.card Wp.toAffine.Point : ℤ) := rfl
  rw [ht, hcard]
  ring

theorem frobPoint_ker_card_one (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    Nat.card (frobPoint M p).ker = 1 := by
  classical
  have hinj : Function.Injective (frobPoint M p) := by
    intro P Q h
    have h' := congrArg (WeierstrassCurve.Affine.Point.map (frobAlgHomInv p)) h
    simpa [inv_comp_frob] using h'
  let e : (frobPoint M p).ker ≃ Unit :=
    { toFun := fun _ => Unit.unit
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have hx : frobPoint M p x.1 = 0 := (AddMonoidHom.mem_ker.mp x.2)
        exact (hinj (hx.trans (map_zero _).symm)).symm
      right_inv := by
        intro x
        cases x
        rfl }
  rw [Nat.card_congr e]
  simp

theorem frobLinearCombo_one_neg_one_ker_card (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    ((Nat.card (frobLinearCombo M p (1 : ℤ) (-1 : ℤ)).ker : ℕ) : ℤ) =
      (p : ℤ) * (1 : ℤ) ^ 2 + (frobeniusTraceAtPrime M p) * (1 : ℤ) * (-1 : ℤ) + (-1 : ℤ) ^ 2 := by
  have hlin : frobLinearCombo M p (1 : ℤ) (-1 : ℤ) =
      frobPoint M p - AddMonoidHom.id _ := by
    ext P
    simp [frobLinearCombo, sub_eq_add_neg]
  rw [hlin, frobPoint_ker_card]
  unfold frobeniusTraceAtPrime
  push_cast
  ring

/-- Fiber of `ker(Φ+1)` above `x₀ ∈ 𝔽_p`. -/
def twistFiber (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (x0 : ZMod p) : Type :=
  { y : AlgebraicClosure (ZMod p) //
    y ^ 2 + algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
        ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y
      = algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
        (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2
          + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)
    ∧ y ^ p = -y - algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
        ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) }

/-- Fiber of `E(𝔽_p)` above `x₀ ∈ 𝔽_p`. -/
def fpFiber (M : WeierstrassCurve ℤ) (p : ℕ) (x0 : ZMod p) : Type :=
  { y : ZMod p //
    y ^ 2 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0
        + (M.map (Int.castRingHom (ZMod p))).a₃) * y
      = x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2
        + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆ }

open Polynomial in
theorem twistFiber_finite (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (x0 : ZMod p) : Finite (twistFiber M p x0) := by
  classical
  set Q : (AlgebraicClosure (ZMod p))[X] :=
    X ^ 2 + C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
        ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) * X
      - C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
        (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2
          + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) with hQ_def
  have hne : Q ≠ 0 := by
    rw [hQ_def]
    intro h
    have hc := congrArg (fun q => q.coeff 2) h
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc
  refine Finite.of_injective (fun y => (⟨y.1, ?_⟩ : {z // z ∈ Q.roots.toFinset})) ?_
  · rw [Multiset.mem_toFinset, mem_roots hne, hQ_def]
    simp only [Polynomial.IsRoot, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X]
    exact sub_eq_zero.mpr y.2.1
  · intro a b h
    have h1 : a.1 = b.1 := congrArg (fun z : {z // z ∈ Q.roots.toFinset} => z.1) h
    exact Subtype.ext h1

theorem fpFiber_finite (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [NeZero p] (x0 : ZMod p) : Finite (fpFiber M p x0) :=
  Finite.of_injective Subtype.val Subtype.val_injective

set_option maxHeartbeats 4000000 in
open Polynomial in
theorem fiber_add (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x0 : ZMod p) :
    Nat.card (twistFiber M p x0) + Nat.card (fpFiber M p x0) = 2 := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpprime : p.Prime := Fact.out
  have hpodd : Odd p := hpprime.odd_of_ne_two hp2
  have halg_inj : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
    FaithfulSMul.algebraMap_injective _ _
  have h2p : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpprime (by norm_num)).mp hdvd)
  have h2Z : (2 : ZMod p) ≠ 0 := by simpa using h2p
  have h2K : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have e : (2 : AlgebraicClosure (ZMod p))
        = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((2 : ℕ) : ZMod p) := by
      rw [Nat.cast_ofNat, map_ofNat]
    rw [e]
    exact fun h => h2p (halg_inj (by simpa using h))
  have hpow_fix : ∀ z : ZMod p,
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) z) ^ p
        = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) z := by
    intro z
    rw [← map_pow, ZMod.pow_card]
  have hBp : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) ^ p = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) := hpow_fix _
  have h2pK : (2 : AlgebraicClosure (ZMod p)) ^ p = 2 := by
    have e : (2 : AlgebraicClosure (ZMod p))
        = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((2 : ℕ) : ZMod p) := by
      rw [Nat.cast_ofNat, map_ofNat]
    rw [e, ← map_pow, ZMod.pow_card]
  have hDfix : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) ^ p = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) := by
    have e1 : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
        (((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [e1, ← map_pow, ZMod.pow_card]
  obtain ⟨s, hs⟩ : ∃ s : AlgebraicClosure (ZMod p), s ^ 2 = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) := by
    have hdeg : (X ^ 2 - C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) :
        (AlgebraicClosure (ZMod p))[X]).degree = 2 := by compute_degree!
    obtain ⟨s, hs0⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; norm_num)
    refine ⟨s, ?_⟩
    have h0 : s ^ 2 - (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) = 0 := by
      have h1 := hs0
      simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h1
      exact h1
    linear_combination h0
  have hfact_gen : ∀ (bb ff ss yy : AlgebraicClosure (ZMod p)), ss ^ 2 = bb ^ 2 + 4 * ff →
      yy ^ 2 + bb * yy - ff = (yy - (-bb + ss) / 2) * (yy - (-bb - ss) / 2) := by
    intro bb ff ss yy hss
    field_simp
    linear_combination hss
  have hfact : ∀ y : AlgebraicClosure (ZMod p),
      y ^ 2 + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y - algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) = (y - (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2) * (y - (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2) := by
    intro y
    exact hfact_gen _ _ _ _ hs
  have hrootK : ∀ y : AlgebraicClosure (ZMod p),
      y ^ 2 + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) ↔ y = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 ∨ y = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 := by
    intro y
    constructor
    · intro h
      have h0 : (y - (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2) * (y - (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2) = 0 := by
        rw [← hfact]
        linear_combination h
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h1)
    · rintro (rfl | rfl)
      · have h0 := hfact ((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2)
        simp only [sub_self, mul_zero] at h0
        linear_combination h0
      · have h0 := hfact ((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2)
        simp only [sub_self, mul_zero] at h0
        linear_combination h0
  have hdiff : (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 - (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 = s := by
    field_simp
    ring
  have hneg_yp : -(((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2)) - algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 := by
    field_simp
    ring
  have hneg_ym : -(((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2)) - algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 := by
    field_simp
    ring
  have hyp_pow_eq : s ^ p = s →
      ((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2) ^ p = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 := by
    intro ht
    rw [div_pow, add_pow_char, hpodd.neg_pow, hBp, ht, h2pK]
  have hym_pow_eq : s ^ p = s →
      ((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2) ^ p = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 := by
    intro ht
    rw [div_pow, sub_pow_char, hpodd.neg_pow, hBp, ht, h2pK]
  have hsp_sq : (s ^ p) ^ 2 = s ^ 2 := by
    calc (s ^ p) ^ 2 = (s ^ 2) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
    _ = s ^ 2 := by rw [hs, hDfix]
  rcases eq_or_ne s 0 with hs0 | hs0
  · -- `s = 0`: double root, one point in each fiber.
    have hym_eq : (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 := by
      rw [show (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2 by rw [hs0]; ring,
        show (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2 by rw [hs0]; ring]
    have hsp : s ^ p = s := by rw [hs0, zero_pow hpprime.ne_zero]
    have hKcard : Nat.card (twistFiber M p x0) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨(-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2, (hrootK _).mpr (Or.inl rfl), ?_⟩, ?_⟩
      · rw [hyp_pow_eq hsp, hneg_yp, hym_eq]
      · intro y
        apply Subtype.ext
        rcases (hrootK y.1).mp y.2.1 with h | h
        · exact h
        · exact h.trans hym_eq
    have hD0 : ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) = 0 := by
      have h1 : algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
          (((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) = 0 := by
        have e : algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
            (((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
        rw [e, ← hs, hs0]
        simp
      exact halg_inj (by simpa using h1)
    have hrootF : ∀ y : ZMod p, y ^ 2 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y = (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) ↔ y = (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2 := by
      intro y
      have hfact0 : y ^ 2 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y - (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) = (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2) * (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2) := by
        have hgen : ∀ (bb ff yy : ZMod p), bb ^ 2 + 4 * ff = 0 →
            yy ^ 2 + bb * yy - ff = (yy - (-bb) / 2) * (yy - (-bb) / 2) := by
          intro bb ff yy hss
          field_simp
          linear_combination -hss
        exact hgen _ _ _ hD0
      constructor
      · intro h
        have h0 : (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2) * (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2) = 0 := by
          rw [← hfact0]
          linear_combination h
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact sub_eq_zero.mp h1
        · exact sub_eq_zero.mp h1
      · intro h
        rw [h] at hfact0 ⊢
        have h0 := hfact0
        simp only [sub_self, mul_zero] at h0
        linear_combination h0
    have hFcard : Nat.card (fpFiber M p x0) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨(-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) / 2, (hrootF _).mpr rfl⟩,
        fun y => Subtype.ext ((hrootF y.1).mp y.2)⟩
    rw [hKcard, hFcard]
  · rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsp_sq) with hsp | hsp
    · -- `s ≠ 0`, `s^p = s`: roots rational, twist fiber empty, `𝔽_p` fiber two points.
      obtain ⟨s0, hs0alg⟩ := mem_primeField_of_pow_eq_self p s hsp
      have hs0ne : s0 ≠ 0 := by
        intro h
        rw [h, map_zero] at hs0alg
        exact hs0 hs0alg.symm
      have hs0sq : s0 ^ 2 = ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) ^ 2 + 4 * (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) := by
        apply halg_inj
        rw [map_pow, hs0alg, hs]
        simp only [map_add, map_mul, map_pow, map_ofNat]
      have hrootF : ∀ y : ZMod p, y ^ 2 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y = (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆)
          ↔ y = (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s0) / 2 ∨ y = (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s0) / 2 := by
        intro y
        have hfact0 : y ^ 2 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * y - (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) = (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s0) / 2) * (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s0) / 2) := by
          field_simp
          linear_combination hs0sq
        constructor
        · intro h
          have h0 : (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s0) / 2) * (y - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s0) / 2) = 0 := by
            rw [← hfact0]
            linear_combination h
          rcases mul_eq_zero.mp h0 with h1 | h1
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (sub_eq_zero.mp h1)
        · rintro (rfl | rfl)
          · have h0 := hfact0
            simp only [sub_self, mul_zero] at h0
            linear_combination h0
          · have h0 := hfact0
            simp only [sub_self, mul_zero] at h0
            linear_combination h0
      have hyp0_ne : (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s0) / 2 ≠ (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s0) / 2 := by
        intro h
        have hdiff0 : (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s0) / 2 - (-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s0) / 2 = s0 := by
          field_simp
          ring
        rw [h, sub_self] at hdiff0
        exact hs0ne hdiff0.symm
      have hKcard : Nat.card (twistFiber M p x0) = 0 := by
        haveI : IsEmpty (twistFiber M p x0) := ⟨fun y => by
          have hc := y.2.2
          rcases (hrootK y.1).mp y.2.1 with h | h
          · rw [h] at hc
            rw [hyp_pow_eq hsp, hneg_yp] at hc
            have : s = 0 := by
              rw [← hdiff, hc, sub_self]
            exact hs0 this
          · rw [h] at hc
            rw [hym_pow_eq hsp, hneg_ym] at hc
            have : s = 0 := by
              rw [← hdiff, hc, sub_self]
            exact hs0 this⟩
        exact Nat.card_of_isEmpty
      have hFcard : Nat.card (fpFiber M p x0) = 2 := by
        rw [Nat.card_eq_two_iff]
        refine ⟨⟨(-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s0) / 2, (hrootF _).mpr (Or.inl rfl)⟩,
          ⟨(-((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s0) / 2, (hrootF _).mpr (Or.inr rfl)⟩, ?_, ?_⟩
        · intro h
          exact hyp0_ne (Subtype.ext_iff.mp h)
        · apply Set.eq_univ_of_forall
          intro Q
          rcases (hrootF Q.1).mp Q.2 with h | h
          · left
            exact Subtype.ext h
          · right
            exact Subtype.ext h
      rw [hKcard, hFcard]
    · -- `s^p = -s`: twist fiber two points, `𝔽_p` fiber empty.
      have hyp_pow_neg : ((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2) ^ p = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 := by
        rw [div_pow, add_pow_char, hpodd.neg_pow, hBp, hsp, h2pK]
        ring_nf
      have hym_pow_neg : ((-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2) ^ p = (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 := by
        rw [div_pow, sub_pow_char, hpodd.neg_pow, hBp, hsp, h2pK]
        ring_nf
      have hyp_ne : (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2 ≠ (-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2 := by
        intro h
        rw [h, sub_self] at hdiff
        exact hs0 hdiff.symm
      have hKcard : Nat.card (twistFiber M p x0) = 2 := by
        rw [Nat.card_eq_two_iff]
        refine ⟨⟨(-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) + s) / 2, (hrootK _).mpr (Or.inl rfl), ?_⟩,
          ⟨(-algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) - s) / 2, (hrootK _).mpr (Or.inr rfl), ?_⟩, ?_, ?_⟩
        · rw [hyp_pow_neg, hneg_yp]
        · rw [hym_pow_neg, hneg_ym]
        · intro h
          exact hyp_ne (Subtype.ext_iff.mp h)
        · apply Set.eq_univ_of_forall
          intro Q
          rcases (hrootK Q.1).mp Q.2.1 with h | h
          · left
            exact Subtype.ext h
          · right
            exact Subtype.ext h
      have hFcard : Nat.card (fpFiber M p x0) = 0 := by
        haveI : IsEmpty (fpFiber M p x0) := ⟨fun y => by
          have hyrootK : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) y.1) ^ 2
              + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) * (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) y.1) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x0 ^ 3 + (M.map (Int.castRingHom (ZMod p))).a₂ * x0 ^ 2 + (M.map (Int.castRingHom (ZMod p))).a₄ * x0 + (M.map (Int.castRingHom (ZMod p))).a₆) := by
            have h2 := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) y.2
            simp only [map_add, map_mul, map_pow] at h2 ⊢
            exact h2
          have hs_eq : s = algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
              (2 * y.1 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) ∨ s = algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
              (-(2 * y.1 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃))) := by
            rcases (hrootK _).mp hyrootK with h | h
            · left
              have e : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (2 * y.1 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃))
                  = 2 * (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) y.1) + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃) := by
                simp only [map_add, map_mul, map_ofNat]
              rw [e, h]
              field_simp
              ring
            · right
              have e : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (-(2 * y.1 + ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)))
                  = -(2 * (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) y.1) + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ((M.map (Int.castRingHom (ZMod p))).a₁ * x0 + (M.map (Int.castRingHom (ZMod p))).a₃)) := by
                simp only [map_neg, map_add, map_mul, map_ofNat]
              rw [e, h]
              field_simp
              ring
          have hsp_eq : s ^ p = s := by
            rcases hs_eq with h | h
            · rw [h, ← map_pow, ZMod.pow_card]
            · rw [h, ← map_pow, ZMod.pow_card]
          have h2s : (2 : AlgebraicClosure (ZMod p)) * s = 0 := by
            linear_combination hsp - hsp_eq
          have hseq : s = 0 := (mul_eq_zero.mp h2s).resolve_left h2K
          exact hs0 hseq⟩
        exact Nat.card_of_isEmpty
      rw [hKcard, hFcard]

/-- Constructive inverse direction for `ker(Φ+1)`: a point of the twist
    fiber assembles to a kernel point. -/
noncomputable def twistRev (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (hΔp : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).Δ ≠ 0) :
    Option (Σ x0 : ZMod p, twistFiber M p x0) → ↥(frobLinearCombo M p 1 1).ker :=
  fun Q => match Q with
  | none => ⟨0, by simp [frobLinearCombo]⟩
  | some ⟨x0, y, hy1, hy2⟩ =>
    ⟨WeierstrassCurve.Affine.Point.some
      (x := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x0) (y := y) (by
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔp).mp
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆]
      simp only [map_add, map_mul, map_pow, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at hy1 ⊢
      linear_combination hy1), by
      simp only [AddMonoidHom.mem_ker, frobLinearCombo, AddMonoidHom.add_apply]
      show frobPoint M p _ + _ = 0
      have hΦ : frobPoint M p (WeierstrassCurve.Affine.Point.some
          (show ((M.map (Int.castRingHom (ZMod p))).baseChange
            (AlgebraicClosure (ZMod p))).toAffine.Nonsingular
            (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x0) y from by
          apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔp).mp
          rw [WeierstrassCurve.Affine.equation_iff]
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
            WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
            WeierstrassCurve.map_a₆]
          simp only [map_add, map_mul, map_pow, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at hy1 ⊢
          linear_combination hy1)) =
          -WeierstrassCurve.Affine.Point.some
          (show ((M.map (Int.castRingHom (ZMod p))).baseChange
            (AlgebraicClosure (ZMod p))).toAffine.Nonsingular
            (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x0) y from by
          apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔp).mp
          rw [WeierstrassCurve.Affine.equation_iff]
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
            WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
            WeierstrassCurve.map_a₆]
          simp only [map_add, map_mul, map_pow, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at hy1 ⊢
          linear_combination hy1) := by
        rw [frobPoint_some, WeierstrassCurve.Affine.Point.neg_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        constructor
        · show (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x0) ^ p =
            algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x0
          rw [← map_pow, ZMod.pow_card]
        · rw [show (frobAlgHom p) y = y ^ p from rfl]
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
          simp only [map_add, map_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃] at hy2 ⊢
          linear_combination hy2
      rw [hΦ]
      simp⟩

/-- Constructive inverse direction for `E(𝔽_p)` points. -/
noncomputable def fpRev (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hΔ0 : (M.map (Int.castRingHom (ZMod p))).Δ ≠ 0) :
    Option (Σ x0 : ZMod p, fpFiber M p x0) →
      (M.map (Int.castRingHom (ZMod p))).toAffine.Point :=
  fun Q => match Q with
  | none => 0
  | some ⟨x0, y, hy⟩ =>
    WeierstrassCurve.Affine.Point.some (x := x0) (y := y) (by
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ0).mp
      rw [WeierstrassCurve.Affine.equation_iff]
      linear_combination hy)

set_option maxHeartbeats 4000000 in
theorem frobLinearCombo_one_one_ker_card (M : WeierstrassCurve ℤ) (p : ℕ)
    [Fact p.Prime] (hp2 : p ≠ 2) (hpΔ : ((M.Δ : ℤ) : ZMod p) ≠ 0)
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    ((Nat.card (frobLinearCombo M p 1 1).ker : ℕ) : ℤ) =
      (p : ℤ) * (1 : ℤ) ^ 2 + (frobeniusTraceAtPrime M p) * (1 : ℤ) * 1 + (1 : ℤ) ^ 2 := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have halg_inj : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
    FaithfulSMul.algebraMap_injective _ _
  have hΔ0 : (M.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact hpΔ
  have hΔp : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).Δ ≠ 0 := by
    have e : ((M.map (Int.castRingHom (ZMod p))).baseChange
        (AlgebraicClosure (ZMod p))).Δ =
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
          ((M.map (Int.castRingHom (ZMod p))).Δ) := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [e]
    exact fun h => hΔ0 (halg_inj (by simpa using h))
  haveI : ∀ x0 : ZMod p, Finite (twistFiber M p x0) := fun x0 => twistFiber_finite M p x0
  haveI : ∀ x0 : ZMod p, Finite (fpFiber M p x0) := fun x0 => fpFiber_finite M p x0
  have hbij1 : Function.Bijective (twistRev M p hΔp) := by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some Q =>
          obtain ⟨x1, y1, _, _⟩ := Q
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv.symm
      | some Q1 =>
        cases b with
        | none =>
          obtain ⟨x1, y1, _, _⟩ := Q1
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv
        | some Q2 =>
          obtain ⟨x1, y1, hy1a, hy1b⟩ := Q1
          obtain ⟨x2, y2, hy2a, hy2b⟩ := Q2
          have hv := congrArg Subtype.val hab
          simp only [twistRev, WeierstrassCurve.Affine.Point.some.injEq] at hv
          obtain ⟨hx, hy⟩ := hv
          have hxx : x1 = x2 := halg_inj hx
          subst hxx
          have hyy : (⟨y1, hy1a, hy1b⟩ : twistFiber M p x1) = ⟨y2, hy2a, hy2b⟩ :=
            Subtype.ext hy
          rw [hyy]
    · intro P
      obtain ⟨P, hP⟩ := P
      cases P with
      | zero => exact ⟨none, Subtype.ext rfl⟩
      | some h =>
        rename_i x y
        have h0 : frobPoint M p (WeierstrassCurve.Affine.Point.some h)
            + WeierstrassCurve.Affine.Point.some h = 0 := by
          have h1 := hP
          simp only [AddMonoidHom.mem_ker, frobLinearCombo, AddMonoidHom.add_apply] at h1
          exact h1
        have hker : frobPoint M p (WeierstrassCurve.Affine.Point.some h)
            = -WeierstrassCurve.Affine.Point.some h := eq_neg_of_add_eq_zero_left h0
        rw [frobPoint_some, WeierstrassCurve.Affine.Point.neg_some] at hker
        simp only [WeierstrassCurve.Affine.Point.some.injEq] at hker
        obtain ⟨hx, hy⟩ := hker
        have hx' : x ^ p = x := hx
        obtain ⟨x0, hx0⟩ := mem_primeField_of_pow_eq_self p _ hx'
        have heq := ((WeierstrassCurve.Affine.nonsingular_iff _ _).mp h).1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        rw [← hx0] at heq hy
        refine ⟨some ⟨x0, y, ?_, ?_⟩, ?_⟩
        · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
            WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
            WeierstrassCurve.map_a₆] at heq
          simp only [map_add, map_mul, map_pow, WeierstrassCurve.map_a₁,
            WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
            WeierstrassCurve.map_a₆] at heq ⊢
          linear_combination heq
        · simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃] at hy
          rw [show (frobAlgHom p) y = y ^ p from rfl] at hy
          simp only [map_add, map_mul, WeierstrassCurve.map_a₁,
            WeierstrassCurve.map_a₃] at hy ⊢
          linear_combination hy
        · apply Subtype.ext
          simp only [twistRev, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx0, trivial⟩
  have hbij2 : Function.Bijective (fpRev M p hΔ0) := by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some Q =>
          obtain ⟨x1, y1, _⟩ := Q
          exfalso
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hab.symm
      | some Q1 =>
        cases b with
        | none =>
          exfalso
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hab
        | some Q2 =>
          obtain ⟨x1, y1, hy1⟩ := Q1
          obtain ⟨x2, y2, hy2⟩ := Q2
          simp only [fpRev, WeierstrassCurve.Affine.Point.some.injEq] at hab
          obtain ⟨hx, hy⟩ := hab
          subst hx
          have hyy : (⟨y1, hy1⟩ : fpFiber M p x1) = ⟨y2, hy2⟩ := Subtype.ext hy
          rw [hyy]
    · intro P
      cases P with
      | zero => exact ⟨none, rfl⟩
      | some h =>
        rename_i x y
        have heq := ((WeierstrassCurve.Affine.nonsingular_iff _ _).mp h).1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        refine ⟨some ⟨x, y, ?_⟩, ?_⟩
        · linear_combination heq
        · simp only [fpRev, WeierstrassCurve.Affine.Point.some.injEq]
  have hker_card : Nat.card (frobLinearCombo M p 1 1).ker
      = (∑ x0 : ZMod p, Nat.card (twistFiber M p x0)) + 1 := by
    rw [Nat.card_congr (Equiv.ofBijective (twistRev M p hΔp) hbij1).symm]
    simp [Nat.card_sigma]
  have hfp_card : Nat.card ((M.map (Int.castRingHom (ZMod p))).toAffine.Point)
      = (∑ x0 : ZMod p, Nat.card (fpFiber M p x0)) + 1 := by
    rw [Nat.card_congr (Equiv.ofBijective (fpRev M p hΔ0) hbij2).symm]
    simp [Nat.card_sigma]
  have hsum : (∑ x0 : ZMod p, Nat.card (twistFiber M p x0))
      + (∑ x0 : ZMod p, Nat.card (fpFiber M p x0)) = 2 * p := by
    rw [← Finset.sum_add_distrib]
    simp only [fiber_add M p hp2]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_comm]
    simp
  have hkerZ : ((Nat.card (frobLinearCombo M p 1 1).ker : ℕ) : ℤ)
      = ((∑ x0 : ZMod p, Nat.card (twistFiber M p x0) : ℕ) : ℤ) + 1 := by
    exact_mod_cast hker_card
  have hfpZ : ((Nat.card ((M.map (Int.castRingHom (ZMod p))).toAffine.Point) : ℕ) : ℤ)
      = ((∑ x0 : ZMod p, Nat.card (fpFiber M p x0) : ℕ) : ℤ) + 1 := by
    exact_mod_cast hfp_card
  have hsumZ : ((∑ x0 : ZMod p, Nat.card (twistFiber M p x0) : ℕ) : ℤ)
      + ((∑ x0 : ZMod p, Nat.card (fpFiber M p x0) : ℕ) : ℤ) = 2 * (p : ℤ) := by
    exact_mod_cast hsum
  unfold frobeniusTraceAtPrime
  rw [hkerZ, hfpZ]
  linear_combination hsumZ

open Polynomial in
noncomputable def twoTorsionRev (K : Type*) [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (W : WeierstrassCurve K) [W.IsElliptic] :
    Option ↥(W.twoTorsionPolynomial.toPoly.roots.toFinset) →
      {P : W.toAffine.Point // (2 : ℕ) • P = 0} :=
  fun Q => match Q with
  | none => ⟨0, by simp⟩
  | some ⟨x, hx⟩ =>
    ⟨WeierstrassCurve.Affine.Point.some (x := x) (y := -(W.a₁ * x + W.a₃) / 2) (by
      have hne : W.twoTorsionPolynomial.toPoly ≠ 0 := by
        intro h
        have hc := congrArg (fun q => q.coeff 3) h
        simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly] at hc
        have h4 : (4 : K) ≠ 0 := by
          have e : (4 : K) = 2 * 2 := by norm_num
          rw [e]
          exact mul_ne_zero h2 h2
        exact h4 hc
      have hx0 : W.twoTorsionPolynomial.toPoly.eval x = 0 := by
        have h1 := hx
        rw [Multiset.mem_toFinset, mem_roots hne] at h1
        exact h1
      rw [← WeierstrassCurve.Ψ₂Sq_eq, WeierstrassCurve.Ψ₂Sq] at hx0
      simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx0
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        W.isUnit_Δ.ne_zero).mp
      rw [WeierstrassCurve.Affine.equation_iff]
      have hy0 : (-(W.a₁ * x + W.a₃) / 2) ^ 2 + W.a₁ * x * (-(W.a₁ * x + W.a₃) / 2)
          + W.a₃ * (-(W.a₁ * x + W.a₃) / 2) = -((W.a₁ * x + W.a₃) ^ 2) / 4 := by
        have h4 : (4 : K) ≠ 0 := by
          have e : (4 : K) = 2 * 2 := by norm_num
          rw [e]
          exact mul_ne_zero h2 h2
        rw [eq_div_iff h4]
        field_simp [h2]
        ring
      rw [hy0]
      have h4 : (4 : K) ≠ 0 := by
        have e : (4 : K) = 2 * 2 := by norm_num
        rw [e]
        exact mul_ne_zero h2 h2
      field_simp [h4]
      linear_combination -hx0), by
      rw [two_nsmul]
      have hneg : ∀ h : W.toAffine.Nonsingular x (-(W.a₁ * x + W.a₃) / 2),
          WeierstrassCurve.Affine.Point.some h
            = -WeierstrassCurve.Affine.Point.some h := by
        intro h
        rw [WeierstrassCurve.Affine.Point.neg_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq,
          WeierstrassCurve.Affine.negY]
        refine ⟨trivial, ?_⟩
        field_simp [h2]
        ring
      nth_rewrite 1 [hneg]
      simp⟩


open Polynomial in
theorem card_two_torsion (K : Type*) [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {P : W.toAffine.Point // (2 : ℕ) • P = 0} = 4 := by
  classical
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hdiscr : W.twoTorsionPolynomial.discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]
    have h16 : (16 : K) ≠ 0 := by
      have e : (16 : K) = (2 : K) ^ 4 := by norm_num
      rw [e]
      exact pow_ne_zero 4 h2
    exact mul_ne_zero h16 hΔ
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    show (4 : K) ≠ 0
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  have hsplits : (W.twoTorsionPolynomial.toPoly.map (RingHom.id K)).Splits :=
    IsAlgClosed.splits_codomain _
  have hroots : (W.twoTorsionPolynomial.toPoly.roots.toFinset).card = 3 := by
    have h := Cubic.card_roots_of_discr_ne_zero ha hsplits hdiscr
    simpa using h
  have hne : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro h
    have hc := congrArg (fun q => q.coeff 3) h
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly] at hc
    have h4 : (4 : K) ≠ 0 := by
      have e : (4 : K) = 2 * 2 := by norm_num
      rw [e]
      exact mul_ne_zero h2 h2
    exact h4 hc
  have hbij : Function.Bijective (twoTorsionRev K h2 W) := by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some Q =>
          obtain ⟨x1, hx1⟩ := Q
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv.symm
      | some Q1 =>
        cases b with
        | none =>
          obtain ⟨x1, hx1⟩ := Q1
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv
        | some Q2 =>
          obtain ⟨x1, hx1⟩ := Q1
          obtain ⟨x2, hx2⟩ := Q2
          have hv := congrArg Subtype.val hab
          simp only [twoTorsionRev, WeierstrassCurve.Affine.Point.some.injEq] at hv
          obtain ⟨hx, hy⟩ := hv
          subst hx
          rfl
    · intro P
      obtain ⟨P, hP⟩ := P
      cases P with
      | zero => exact ⟨none, Subtype.ext rfl⟩
      | some h =>
        rename_i x y
        have hneg : WeierstrassCurve.Affine.Point.some h
            = -WeierstrassCurve.Affine.Point.some h := by
          have h0 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := hP
          rw [two_nsmul] at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
        simp only [WeierstrassCurve.Affine.Point.some.injEq] at hneg
        obtain ⟨_, hy⟩ := hneg
        simp only [WeierstrassCurve.Affine.negY] at hy
        have hψ2 : 2 * y + W.a₁ * x + W.a₃ = 0 := by linear_combination hy
        have hyeq : y = -(W.a₁ * x + W.a₃) / 2 := by
          rw [eq_div_iff h2]
          linear_combination hψ2
        have heq := ((WeierstrassCurve.Affine.nonsingular_iff x y).mp h).1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        have hx0 : W.twoTorsionPolynomial.toPoly.eval x = 0 := by
          rw [← WeierstrassCurve.Ψ₂Sq_eq, WeierstrassCurve.Ψ₂Sq]
          simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          have hψ2' : (W.a₁ * x + W.a₃) + 2 * y = 0 := by linear_combination hψ2
          have heq0 : y ^ 2 + W.a₁ * x * y + W.a₃ * y
              - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := sub_eq_zero.mpr heq
          have hΨid : (4 : K) * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2
                + 2 * (2 * W.a₄ + W.a₁ * W.a₃) * x + (W.a₃ ^ 2 + 4 * W.a₆)
              = ((W.a₁ * x + W.a₃) + 2 * y) ^ 2
                - 4 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y
                    - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
          rw [hΨid, hψ2', heq0]
          simp
        have hmem : x ∈ W.twoTorsionPolynomial.toPoly.roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots hne]
          exact hx0
        refine ⟨some ⟨x, hmem⟩, ?_⟩
        apply Subtype.ext
        simp only [twoTorsionRev]
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, hyeq.symm⟩
  rw [Nat.card_congr (Equiv.ofBijective (twoTorsionRev K h2 W) hbij).symm,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, hroots]


open Polynomial in
theorem psiThree_separable (K : Type*) [Field K] (h3 : (3 : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] : W.Ψ₃.Separable := by
  classical
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hder : derivative W.Ψ₃
      = 12 * X ^ 3 + C (3 * W.b₂) * X ^ 2 + C (6 * W.b₄) * X + C (3 * W.b₆) := by
    simp [WeierstrassCurve.Ψ₃, derivative_add, derivative_sub, derivative_mul,
      derivative_pow, derivative_C, derivative_X]
    simp only [map_ofNat]
    ring
  have hbez : (C ((-144 : K)) * X^2 + C ((-24 : K) * W.a₁^2 + (-96 : K) * W.a₂) * X + C ((3 : K) * W.a₁^4 + (24 : K) * W.a₁^2 * W.a₂ + (-96 : K) * W.a₁ * W.a₃ + (48 : K) * W.a₂^2 + (-192 : K) * W.a₄)) * W.Ψ₃ + (C ((36 : K)) * X^3 + C ((9 : K) * W.a₁^2 + (36 : K) * W.a₂) * X^2 + C ((-1 : K) * W.a₁^4 + (-8 : K) * W.a₁^2 * W.a₂ + (42 : K) * W.a₁ * W.a₃ + (-16 : K) * W.a₂^2 + (84 : K) * W.a₄) * X + C ((-1 : K) * W.a₁^3 * W.a₃ + (-2 : K) * W.a₁^2 * W.a₄ + (-4 : K) * W.a₁ * W.a₂ * W.a₃ + (-8 : K) * W.a₂ * W.a₄ + (27 : K) * W.a₃^2 + (108 : K) * W.a₆)) * derivative W.Ψ₃ = C (-3 * W.Δ) := by
    rw [hder]
    simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_ofNat, Polynomial.C_1]
    ring
  refine ⟨C ((-3 * W.Δ)⁻¹) * (C ((-144 : K)) * X^2 + C ((-24 : K) * W.a₁^2 + (-96 : K) * W.a₂) * X + C ((3 : K) * W.a₁^4 + (24 : K) * W.a₁^2 * W.a₂ + (-96 : K) * W.a₁ * W.a₃ + (48 : K) * W.a₂^2 + (-192 : K) * W.a₄)), C ((-3 * W.Δ)⁻¹) * (C ((36 : K)) * X^3 + C ((9 : K) * W.a₁^2 + (36 : K) * W.a₂) * X^2 + C ((-1 : K) * W.a₁^4 + (-8 : K) * W.a₁^2 * W.a₂ + (42 : K) * W.a₁ * W.a₃ + (-16 : K) * W.a₂^2 + (84 : K) * W.a₄) * X + C ((-1 : K) * W.a₁^3 * W.a₃ + (-2 : K) * W.a₁^2 * W.a₄ + (-4 : K) * W.a₁ * W.a₂ * W.a₃ + (-8 : K) * W.a₂ * W.a₄ + (27 : K) * W.a₃^2 + (108 : K) * W.a₆)), ?_⟩
  calc C ((-3 * W.Δ)⁻¹) * (C ((-144 : K)) * X^2 + C ((-24 : K) * W.a₁^2 + (-96 : K) * W.a₂) * X + C ((3 : K) * W.a₁^4 + (24 : K) * W.a₁^2 * W.a₂ + (-96 : K) * W.a₁ * W.a₃ + (48 : K) * W.a₂^2 + (-192 : K) * W.a₄)) * W.Ψ₃
        + C ((-3 * W.Δ)⁻¹) * (C ((36 : K)) * X^3 + C ((9 : K) * W.a₁^2 + (36 : K) * W.a₂) * X^2 + C ((-1 : K) * W.a₁^4 + (-8 : K) * W.a₁^2 * W.a₂ + (42 : K) * W.a₁ * W.a₃ + (-16 : K) * W.a₂^2 + (84 : K) * W.a₄) * X + C ((-1 : K) * W.a₁^3 * W.a₃ + (-2 : K) * W.a₁^2 * W.a₄ + (-4 : K) * W.a₁ * W.a₂ * W.a₃ + (-8 : K) * W.a₂ * W.a₄ + (27 : K) * W.a₃^2 + (108 : K) * W.a₆)) * derivative W.Ψ₃
      = C ((-3 * W.Δ)⁻¹) * ((C ((-144 : K)) * X^2 + C ((-24 : K) * W.a₁^2 + (-96 : K) * W.a₂) * X + C ((3 : K) * W.a₁^4 + (24 : K) * W.a₁^2 * W.a₂ + (-96 : K) * W.a₁ * W.a₃ + (48 : K) * W.a₂^2 + (-192 : K) * W.a₄)) * W.Ψ₃ + (C ((36 : K)) * X^3 + C ((9 : K) * W.a₁^2 + (36 : K) * W.a₂) * X^2 + C ((-1 : K) * W.a₁^4 + (-8 : K) * W.a₁^2 * W.a₂ + (42 : K) * W.a₁ * W.a₃ + (-16 : K) * W.a₂^2 + (84 : K) * W.a₄) * X + C ((-1 : K) * W.a₁^3 * W.a₃ + (-2 : K) * W.a₁^2 * W.a₄ + (-4 : K) * W.a₁ * W.a₂ * W.a₃ + (-8 : K) * W.a₂ * W.a₄ + (27 : K) * W.a₃^2 + (108 : K) * W.a₆)) * derivative W.Ψ₃) := by ring
    _ = C ((-3 * W.Δ)⁻¹) * C (-3 * W.Δ) := by rw [hbez]
    _ = 1 := by
        rw [← C_mul, inv_mul_cancel₀ (show (-3 * W.Δ) ≠ 0 from
          mul_ne_zero (neg_ne_zero.mpr h3) hΔ), C_1]


lemma log_abs_le_quarter (d : ℝ) (hlo : (1 : ℝ) / 4 ≤ d) (hhi : d ≤ 5 / 2) :
    |Real.log d| ≤ 4 * |d - 1| := by
  have hdpos : 0 < d := by linarith
  by_cases hd : 1 ≤ d
  · have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hd
    have hlogle : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdpos
    rw [abs_of_nonneg hlog0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ d - 1)]
    linarith
  · have hdlt : d < 1 := lt_of_not_ge hd
    have hlog0 : Real.log d ≤ 0 := Real.log_nonpos hdpos.le (le_of_lt hdlt)
    rw [abs_of_nonpos hlog0]
    have hle : Real.log d⁻¹ ≤ d⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hdpos)
    have hdecomp : d⁻¹ - 1 = (1 - d) / d := by field_simp
    rw [hdecomp] at hle
    have hfrac : (1 - d) / d ≤ 4 * (1 - d) := by
      rw [div_le_iff₀ hdpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - d by linarith)
        (show (0 : ℝ) ≤ 4 * d - 1 by linarith)]
    have hlogd : -Real.log d = Real.log d⁻¹ := (Real.log_inv d).symm
    have hda : |d - 1| = 1 - d := by
      rw [abs_of_neg (by linarith : d - 1 < 0)]
      ring
    rw [hlogd, hda]
    linarith [hle, hfrac]

lemma abs_frob_le_sqrt (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hhasse : (frobeniusTraceAtPrime M p : ℝ) ^ 2 ≤ 4 * (p : ℝ)) :
    |(frobeniusTraceAtPrime M p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  have hp : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hp]
    ring
  have hsq' : |(frobeniusTraceAtPrime M p : ℝ)| ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [sq_abs, hsq]
    exact hhasse
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq' 

lemma localR_pos_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : (3 : ℝ) / 2 < x)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime], q ∉ m.badPrimes →
      (frobeniusTraceAtPrime m.minimalCurve q : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    0 < (if p ∈ m.badPrimes then
      (1 - ((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x))⁻¹
    else
      (1 - (frobeniusTraceAtPrime m.minimalCurve p : ℝ) * (p : ℝ) ^ (-x) +
        (p : ℝ) * ((p : ℝ) ^ (-x)) ^ 2)⁻¹) := by
  have hpprime : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hzpos : (0 : ℝ) < (p : ℝ) ^ (-x) := Real.rpow_pos_of_pos hppos _
  have hzle : (p : ℝ) ^ (-x) ≤ 1 / 2 := by
    calc (p : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-x) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  by_cases hbad : p ∈ m.badPrimes
  · simp only [if_pos hbad]
    apply inv_pos.mpr
    have ht1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| ≤ 1 := by
      have hdvd : (p : ℤ) ∣ m.minimalCurve.Δ := by
        have h1 : p ∣ m.minimalCurve.Δ.natAbs := Nat.dvd_of_mem_primeFactors hbad
        exact Int.ofNat_dvd_left.mpr h1
      exact frobeniusTraceAtPrime_sub_one_abs_le_of_dvd hdvd
    have h1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| * (p : ℝ) ^ (-x) ≤ 1 / 2 := by
      calc |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| * (p : ℝ) ^ (-x)
          ≤ 1 * (p : ℝ) ^ (-x) := mul_le_mul_of_nonneg_right ht1 hzpos.le
        _ = (p : ℝ) ^ (-x) := one_mul _
        _ ≤ 1 / 2 := hzle
    have habs1 : |((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hzpos.le]
      exact h1
    linarith [le_abs_self (((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x)), habs1]
  · rw [if_neg hbad]
    let t : ℝ := frobeniusTraceAtPrime m.minimalCurve p
    let z : ℝ := (p : ℝ) ^ (-x)
    have ht : |t| ≤ 2 * Real.sqrt (p : ℝ) := abs_frob_le_sqrt _ p (hhasse p hbad)
    have hsqrtz : Real.sqrt (p : ℝ) * z ≤ 1 / 2 := by
      have heq : Real.sqrt (p : ℝ) * z = (p : ℝ) ^ ((1 : ℝ) / 2 - x) := by
        dsimp [z]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hppos]
        congr 1
      rw [heq]
      have hbase : (p : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        have h1 : (p : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - x) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h1.trans h2
      have htwo : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
        rw [Real.rpow_neg_one]
        norm_num
      exact hbase.trans_eq htwo
    have hlow : (1 : ℝ) / 4 ≤ 1 - t * z + (p : ℝ) * z ^ 2 := by
      have hsq : (p : ℝ) * z ^ 2 = ((Real.sqrt (p : ℝ) * z) ^ 2) := by
        dsimp [z]
        rw [mul_pow, Real.sq_sqrt hppos.le]
      have hident : 1 - t * z + (p : ℝ) * z ^ 2 =
          (1 - t * z / 2) ^ 2 + (1 - (t : ℝ) ^ 2 / (4 * (p : ℝ))) * (p : ℝ) * z ^ 2 := by
        field_simp [ne_of_gt hppos]
        ring
      have hnonneg2 : (0 : ℝ) ≤ 1 - (t : ℝ) ^ 2 / (4 * (p : ℝ)) := by
        have ht2 := hhasse p hbad
        dsimp [t] at ht2 ⊢
        rw [sub_nonneg]
        rw [div_le_one (by positivity : (0 : ℝ) < 4 * (p : ℝ))]
        nlinarith
      have htz : |t * z / 2| ≤ 1 / 2 := by
        have hznonneg' : 0 ≤ z := by dsimp [z]; positivity
        have h1 : |t * z / 2| = |t| * z / 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg hznonneg']
          norm_num
        rw [h1]
        have hznonneg : 0 ≤ z := by dsimp [z]; positivity
        have h2 : |t| * z / 2 ≤ (2 * Real.sqrt (p : ℝ)) * z / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hznonneg) (by norm_num)
        have h3 : (2 * Real.sqrt (p : ℝ)) * z / 2 = Real.sqrt (p : ℝ) * z := by ring
        exact (h2.trans_eq h3).trans hsqrtz
      have hsqge : (1 : ℝ) / 4 ≤ (1 - t * z / 2) ^ 2 := by
        have habs := abs_le.mp htz
        nlinarith [sq_nonneg (1 - t * z / 2 - 1 / 2), sq_nonneg (1 - t * z / 2 + 1 / 2)]
      rw [hident]
      have hterm2 : (0 : ℝ) ≤ (1 - (t : ℝ) ^ 2 / (4 * (p : ℝ))) * (p : ℝ) * z ^ 2 := by positivity
      linarith
    apply inv_pos.mpr
    linarith

theorem summable_divisor_zeta (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by
  classical
  let f : ℕ → ℝ := fun n => ((n : ℝ) ^ σ)⁻¹
  have hf : Summable f := by
    simpa [f] using (Real.summable_nat_rpow_inv.mpr hσ)
  have hpair : Summable (fun x : ℕ × ℕ => f x.1 * f x.2) :=
    hf.mul_of_nonneg hf (fun _ => by positivity) (fun _ => by positivity)
  let g : (Σ n : ℕ, n.divisorsAntidiagonal) → ℕ × ℕ :=
    fun x => ((x.2 : ℕ × ℕ).1, (x.2 : ℕ × ℕ).2)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    obtain ⟨n, pnp⟩ := x
    obtain ⟨m, qmp⟩ := y
    dsimp [g] at hxy
    obtain ⟨ha, hb⟩ := Prod.ext_iff.mp hxy
    have hp := Nat.mem_divisorsAntidiagonal.mp pnp.2
    have hq := Nat.mem_divisorsAntidiagonal.mp qmp.2
    have hnm : n = m := by
      calc n = (pnp : ℕ × ℕ).1 * (pnp : ℕ × ℕ).2 := hp.1.symm
        _ = (qmp : ℕ × ℕ).1 * (qmp : ℕ × ℕ).2 := by rw [ha, hb]
        _ = m := hq.1
    subst hnm
    congr
    apply Subtype.ext
    exact Prod.ext ha hb
  have hsigma : Summable (fun x : Σ n : ℕ, n.divisorsAntidiagonal =>
      f (g x).1 * f (g x).2) := hpair.comp_injective hg_inj
  have houter : Summable (fun n : ℕ => ∑' x : n.divisorsAntidiagonal, f (g ⟨n, x⟩).1 * f (g ⟨n, x⟩).2) := by
    rw [summable_sigma_of_nonneg (fun x => by positivity)] at hsigma
    exact hsigma.2
  refine Summable.of_nonneg_of_le (fun n =>
    div_nonneg (by positivity) (by positivity)) ?_ houter
  intro n
  by_cases hn : n = 0
  · subst hn
    have hle : (0 : ℝ) ≤ ∑' x : (0).divisorsAntidiagonal,
        f (g ⟨0, x⟩).1 * f (g ⟨0, x⟩).2 := by positivity
    simpa [f] using hle
  · have heq : (n.divisors.card : ℝ) / (n : ℝ) ^ σ =
        ∑ d ∈ n.divisors, f d * f (n / d) := by
      calc (n.divisors.card : ℝ) / (n : ℝ) ^ σ
          = ∑ d ∈ n.divisors, ((n : ℝ) ^ σ)⁻¹ := by
              simp [div_eq_mul_inv, nsmul_eq_mul]
        _ = ∑ d ∈ n.divisors, f d * f (n / d) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hddvd : d ∣ n := (Nat.mem_divisors.mp hd).1
              have hmul : d * (n / d) = n := Nat.mul_div_cancel' hddvd
              have hdpos : (0 : ℝ) ≤ (d : ℝ) := by positivity
              have hepos : (0 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by positivity
              simp only [f]
              have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
                exact_mod_cast hmul.symm
              have hp : ((n : ℝ) ^ σ) = (d : ℝ) ^ σ * ((n / d : ℕ) : ℝ) ^ σ := by
                rw [hcast, Real.mul_rpow hdpos hepos]
              rw [hp, mul_inv]
    rw [heq]
    -- translate divisor sum to antidiagonal tsum
    have hbij : ∑ d ∈ n.divisors, f d * f (n / d) =
        ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 := by
      refine Finset.sum_bij (fun d _ => (d, n / d)) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Nat.mem_divisorsAntidiagonal]
        have hddvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        exact ⟨Nat.mul_div_cancel' hddvd, hn⟩
      · intro d1 hd1 d2 hd2 heq'
        have h1 : d1 = d2 := congrArg Prod.fst heq'
        exact h1
      · intro p hp
        obtain ⟨a, b⟩ := p
        refine ⟨a, ?_, ?_⟩
        · rw [Nat.mem_divisors]
          have hpmem := Nat.mem_divisorsAntidiagonal.mp hp
          constructor
          · exact ⟨b, hpmem.1.symm⟩
          · exact hpmem.2
        · have hpmem := Nat.mem_divisorsAntidiagonal.mp hp
          have ha : a ≠ 0 := by
            intro ha0
            apply hpmem.2
            rw [← hpmem.1, ha0, zero_mul]
          have hb : b = n / a := by
            simpa [mul_comm] using (Nat.eq_div_of_mul_eq_left ha
              (by simpa [mul_comm] using hpmem.1))
          exact Prod.ext rfl hb.symm
      · intro d hd
        rfl
    rw [hbij]
    rw [tsum_fintype]
    simp only [g]
    rw [← Finset.sum_attach]
    have hfin : n.divisorsAntidiagonal.attach =
        (Finset.univ : Finset n.divisorsAntidiagonal) := by
      ext x
      simp
    rw [hfin]

theorem unconditionalHasseWeilDirichlet_coeff_norm_le_divisors_sqrt
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (hhasse : ∀ (p : ℕ) [Fact p.Prime], p ∉ m.badPrimes →
      (frobeniusTraceAtPrime m.minimalCurve p : ℝ) ^ 2 ≤ 4 * (p : ℝ))
    (n : ℕ) :
    ‖(unconditionalHasseWeilDirichlet W m).coeff n‖ ≤
      (n.divisors.card : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [(unconditionalHasseWeilDirichlet W m).coeff_zero]
  · have hprod_n : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = n := by
      have hh := Nat.factorization_prod_pow_eq_self hn0
      rw [Finsupp.prod] at hh
      exact hh
    have hprod_eq : (unconditionalHasseWeilDirichlet W m).coeff n =
        ∏ p ∈ n.factorization.support,
          (unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p)) := by
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          (unconditionalHasseWeilDirichlet W m).coeff
              (∏ p ∈ s, p ^ (n.factorization p)) =
            ∏ p ∈ s, (unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p)) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro _
          simp [(unconditionalHasseWeilDirichlet W m).coeff_one]
        | insert a s has ih =>
          intro hs
          have ha : a.Prime := hs a (Finset.mem_insert_self a s)
          have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime (a ^ (n.factorization a))
              (∏ p ∈ s, p ^ (n.factorization p)) := by
            apply Nat.Coprime.pow_left
            rw [ha.coprime_iff_not_dvd]
            intro hdvd
            have hprime : Prime a := Nat.prime_iff.mp ha
            rw [hprime.dvd_finset_prod_iff] at hdvd
            obtain ⟨q, hq, hqdvd⟩ := hdvd
            have hqprime : q.Prime := hs' q hq
            have hadvdq : a ∣ q := ha.dvd_of_dvd_pow hqdvd
            have haeq : a = q := (Nat.prime_dvd_prime_iff_eq ha hqprime).mp hadvdq
            exact has (haeq ▸ hq)
          rw [Finset.prod_insert has, Finset.prod_insert has,
            (unconditionalHasseWeilDirichlet W m).coeff_mul_coprime _ _ hcop, ih hs']
      have h := hgen n.factorization.support (fun p hp => by
        rw [Nat.support_factorization] at hp
        exact Nat.prime_of_mem_primeFactors hp)
      rwa [hprod_n] at h
    rw [hprod_eq]
    calc ‖∏ p ∈ n.factorization.support,
          (unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p))‖
        = ∏ p ∈ n.factorization.support,
            ‖(unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p))‖ :=
          norm_prod _ _
      _ ≤ ∏ p ∈ n.factorization.support,
            ((n.factorization p + 1 : ℕ) : ℝ) * Real.sqrt ((p : ℝ) ^ (n.factorization p)) := by
          refine Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p hp => ?_)
          have hpprime : p.Prime := by
            rw [Nat.support_factorization] at hp
            exact Nat.prime_of_mem_primeFactors hp
          haveI : Fact p.Prime := ⟨hpprime⟩
          by_cases hbad : p ∈ m.badPrimes
          · have hdvd : (p : ℤ) ∣ m.minimalCurve.Δ := by
              have h1 : p ∣ m.minimalCurve.Δ.natAbs := Nat.dvd_of_mem_primeFactors hbad
              exact Int.ofNat_dvd_left.mpr h1
            have ht1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| ≤ 1 :=
              frobeniusTraceAtPrime_sub_one_abs_le_of_dvd hdvd
            have hnorm1 : ‖(unconditionalHasseWeilDirichlet W m).coeff
                (p ^ (n.factorization p))‖ ≤ 1 := by
              rw [unconditionalHasseWeilDirichlet_coeff_bad_prime_pow W m p hbad]
              have heq : ‖(frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1‖ =
                  |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| := by
                have e1 : (frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1 =
                    ((frobeniusTraceAtPrime m.minimalCurve p - 1 : ℤ) : ℂ) := by
                  push_cast
                  ring
                rw [e1, Complex.norm_intCast]
                congr 1
                push_cast
                ring
              calc ‖((frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1) ^
                    (n.factorization p)‖
                  = ‖(frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1‖ ^
                      (n.factorization p) := norm_pow _ _
                _ = |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| ^
                      (n.factorization p) := by rw [heq]
                _ ≤ 1 ^ (n.factorization p) :=
                    pow_le_pow_left₀ (abs_nonneg _) ht1 _
                _ = 1 := one_pow _
            have hk1 : (1 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) *
                Real.sqrt ((p : ℝ) ^ (n.factorization p)) := by
              have h1 : (1 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_pos _
              have h2 : (1 : ℝ) ≤ Real.sqrt ((p : ℝ) ^ (n.factorization p)) := by
                rw [← Real.sqrt_one]
                exact Real.sqrt_le_sqrt (one_le_pow₀ (by exact_mod_cast hpprime.one_le))
              calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
                _ ≤ ((n.factorization p + 1 : ℕ) : ℝ) *
                    Real.sqrt ((p : ℝ) ^ (n.factorization p)) :=
                    mul_le_mul h1 h2 zero_le_one (by positivity)
            exact hnorm1.trans hk1
          · have hgb := unconditionalHasseWeilDirichlet_coeff_prime_pow_norm_le_good_of_hasse
                W m p hbad (hhasse p hbad) (n.factorization p)
            calc ‖(unconditionalHasseWeilDirichlet W m).coeff (p ^ (n.factorization p))‖
                ≤ ((n.factorization p + 1 : ℕ) : ℝ) *
                    (Real.sqrt (p : ℝ)) ^ (n.factorization p) := hgb
            _ = ((n.factorization p + 1 : ℕ) : ℝ) *
                  Real.sqrt ((p : ℝ) ^ (n.factorization p)) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast (x := (p : ℝ)), ← Real.rpow_mul (by positivity)]
              congr 1
              ring
      _ = (∏ p ∈ n.factorization.support, ((n.factorization p + 1 : ℕ) : ℝ)) *
            Real.sqrt (n : ℝ) := by
          have hcast : ((∏ p ∈ n.factorization.support,
              p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hprod_n
          push_cast at hcast
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [← Real.sqrt_prod]
          · rw [hcast]
          · intro p hp
            positivity
      _ = (n.divisors.card : ℝ) * Real.sqrt (n : ℝ) := by
          congr 1
          have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
          have hdiv := Nat.card_divisors hn0
          rw [hdiv, hsupp]
          simp only [Nat.cast_prod]

theorem coeff_LSeriesSummable_at_real_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (x : ℝ) (hx : (3 : ℝ) / 2 < x)
    (hhasse : ∀ (p : ℕ) [Fact p.Prime], p ∉ m.badPrimes →
      (frobeniusTraceAtPrime m.minimalCurve p : ℝ) ^ 2 ≤ 4 * (p : ℝ)) :
    LSeriesSummable (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) := by
  classical
  let σ : ℝ := x - 1 / 2
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hdiv := summable_divisor_zeta σ hσ
  have hnormsum : Summable (fun n : ℕ => ‖LSeries.term
      (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) n‖) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hdiv
    · intro n
      exact norm_nonneg _
    · intro n
      by_cases hn : n = 0
      · subst hn
        simp [LSeries.term_zero, σ]
      · rw [LSeries.term_of_ne_zero hn]
        have hb := unconditionalHasseWeilDirichlet_coeff_norm_le_divisors_sqrt W m hhasse n
        have hnorm : ‖((n : ℂ) ^ ((x : ℝ) : ℂ))‖ = (n : ℝ) ^ x := by
          have e1 : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_num
          rw [e1, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
          simp [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) x)]
        rw [norm_div, hnorm]
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hsx : (n : ℝ) ^ x = (n : ℝ) ^ σ * Real.sqrt (n : ℝ) := by
          dsimp [σ]
          rw [show x - 1 / 2 = x + (-(1 / 2 : ℝ)) by ring, Real.rpow_add hnpos,
            Real.rpow_neg (le_of_lt hnpos), Real.sqrt_eq_rpow]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hnpos (1 / 2 : ℝ))]
        rw [hsx]
        have hsqrt0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
        have hpow0 : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hnpos _
        calc ‖(unconditionalHasseWeilDirichlet W m).coeff n‖ /
              ((n : ℝ) ^ σ * Real.sqrt (n : ℝ))
            ≤ ((n.divisors.card : ℝ) * Real.sqrt (n : ℝ)) /
              ((n : ℝ) ^ σ * Real.sqrt (n : ℝ)) :=
              div_le_div_of_nonneg_right hb (mul_nonneg hpow0.le hsqrt0.le)
          _ = (n.divisors.card : ℝ) / (n : ℝ) ^ σ := by
              field_simp [ne_of_gt hsqrt0, ne_of_gt hpow0]
  exact summable_norm_iff.mp hnormsum

/-! ## Remaining analytic rows -/

/- Modularity input: `Nonempty (ModularContinuationData W)` is carried as an
   explicit hypothesis (`hcont`) below; no axiom is asserted for it. -/

/-- Positive-rank case of the leading term row, discharged from the
    analytic-rank case-split proof: if `ellipticRank W > 0`, the `dif` condition
    in `analyticRank` must hold, and its chosen order equals `ellipticRank W`. -/
theorem generalLeadingTermRow_of_pos_rank (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hpos : 0 < Millennium.BSD.ellipticRank W) :
    ∃ a : ℂ, Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) (Millennium.BSD.ellipticRank W) a) := by
  classical
  have hba := Millennium.BSD_Witness.bsd_rank_proved W
  unfold Millennium.BSD.analyticRank at hba
  by_cases h : ∃ (r : ℕ) (a : ℂ), Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) r a)
  · rw [dif_pos h] at hba
    obtain ⟨a, ha⟩ := Classical.choose_spec h
    refine ⟨a, ?_⟩
    rw [hba]
    exact ha
  · rw [dif_neg h] at hba
    omega


theorem generalLeadingTermRow_proved (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hcont : Nonempty (ModularContinuationData W)) :
    ∃ a : ℂ, Nonempty (EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (Millennium.BSD.LFunction W) (Millennium.BSD.ellipticRank W) a) := by
  classical
  by_cases hpos : 0 < Millennium.BSD.ellipticRank W
  · exact generalLeadingTermRow_of_pos_rank W hpos
  · have hr0 : Millennium.BSD.ellipticRank W = 0 := Nat.eq_zero_of_not_pos hpos
    set M := Classical.choice hcont with hM_def
    have hLeq : Millennium.BSD.LFunction W = M.L := by
      unfold Millennium.BSD.LFunction BSDResolution.continuedLFunction
      rw [dif_pos hcont]
    have hne : ¬ ∀ᶠ z in 𝓝 0, M.L (1 + z) = 0 := by
      intro h0near
      have hev : ∀ᶠ w in 𝓝 (1 : ℂ), M.L w = 0 := by
        rw [Metric.eventually_nhds_iff] at h0near ⊢
        obtain ⟨ε, hε, h⟩ := h0near
        refine ⟨ε, hε, fun w hw => ?_⟩
        have hw' : dist (w - 1) 0 < ε := by
          rw [dist_eq_norm] at hw ⊢
          simpa using hw
        have hz := h hw'
        simpa using hz
      have hzero : ∀ w : ℂ, M.L w = 0 := by
        have hfun := AnalyticOnNhd.eq_of_eventuallyEq
          (fun z _ => M.entire.analyticAt z)
          (fun z _ => analyticAt_const) hev
        intro w
        exact congrFun hfun w
      have habs : LSeries.abscissaOfAbsConv
          (unconditionalHasseWeilDirichlet W
            (Classical.choice (exists_globalMinimalModel W))).coeff < ⊤ := by
        have hsum : LSeriesSummable
            (unconditionalHasseWeilDirichlet W
              (Classical.choice (exists_globalMinimalModel W))).coeff
            ((6 : ℝ) : ℂ) := by
          refine LSeriesSummable_of_le_const_mul_rpow (s := ((6 : ℝ) : ℂ)) (x := 5)
            (by simp only [Complex.ofReal_re]; norm_num) ⟨2, fun n hn0 => ?_⟩
          have hb := unconditionalHasseWeilDirichlet_coeff_norm_le W
            (Classical.choice (exists_globalMinimalModel W)) n
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h1le : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
          linarith
        refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le hsum) ?_
        simp
      have htend := LSeries.tendsto_atTop (f :=
        (unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))).coeff) habs
      have hev0 : ∀ᶠ x in Filter.atTop,
          LSeries (unconditionalHasseWeilDirichlet W
              (Classical.choice (exists_globalMinimalModel W))).coeff
            ((x : ℝ) : ℂ) = 0 := by
        filter_upwards [Filter.eventually_gt_atTop (5 : ℝ)] with x hx
        have hm := M.matches_LSeries ((x : ℝ) : ℂ) (by
          simp only [Complex.ofReal_re]; linarith)
        rw [hzero] at hm
        exact hm.symm
      have ht0 : Filter.Tendsto
          (fun x : ℝ => LSeries (unconditionalHasseWeilDirichlet W
              (Classical.choice (exists_globalMinimalModel W))).coeff ((x : ℝ) : ℂ))
          Filter.atTop (𝓝 0) :=
        (tendsto_congr' hev0).mpr tendsto_const_nhds
      have h1eq := tendsto_nhds_unique htend ht0
      rw [(unconditionalHasseWeilDirichlet W
        (Classical.choice (exists_globalMinimalModel W))).coeff_one] at h1eq
      norm_num at h1eq
    obtain ⟨r0, a, ha0, R, hRcont, hexp⟩ := taylor_factor M.entire hne
    have hnf0 : EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W)) M.L r0 a :=
      { dirichlet := unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))
        remainder := R
        remainder_continuous := hRcont
        leading_ne_zero := ha0
        expansion := hexp
        matches_LSeries := M.matches_LSeries }
    have hnf0' : EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W))
        (Millennium.BSD.LFunction W) r0 a := by
      rw [hLeq]; exact hnf0
    have hcond : ∃ (r : ℕ) (a' : ℂ), Nonempty (EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W))
        (Millennium.BSD.LFunction W) r a') := ⟨r0, a, ⟨hnf0'⟩⟩
    have hana : Millennium.BSD.analyticRank W = r0 := by
      unfold Millennium.BSD.analyticRank
      rw [dif_pos hcond]
      obtain ⟨aC, ⟨nfC⟩⟩ := Classical.choose_spec hcond
      exact EllipticLeadingTermNormalForm.order_unique nfC hnf0'
    have hrank := Millennium.BSD_Witness.bsd_rank_proved W
    rw [hr0, hana] at hrank
    have hr00 : r0 = 0 := hrank.symm
    subst hr00
    refine ⟨a, ?_⟩
    rw [hr0, hLeq]
    exact ⟨hnf0⟩

theorem nf_im_zero (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : ModularContinuationData W) {r : ℕ} {a : ℂ}
    (nf : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L r a) :
    a.im = 0 := by
  classical
  set G : ℂ → ℂ := fun z => a + z * nf.remainder z with hG_def
  have hGcont : Continuous G :=
    continuous_const.add (continuous_id.mul nf.remainder_continuous)
  have him_pos : ∀ x : ℝ, 0 < x → (G ((x : ℝ) : ℂ)).im = 0 := by
    intro x hx
    have hexp := nf.expansion ((x : ℝ) : ℂ)
    have hLHS : (M.L (1 + ((x : ℝ) : ℂ))).im = 0 := by
      have e : (1 : ℂ) + ((x : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      exact modularL_real W M (1 + x)
    have him_eq := congrArg Complex.im hexp
    rw [hLHS] at him_eq
    have hpow : ((x : ℝ) : ℂ) ^ r = ((x ^ r : ℝ) : ℂ) := by simp
    rw [hpow] at him_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_eq
    have hxr : (x : ℝ) ^ r ≠ 0 := pow_ne_zero r (ne_of_gt hx)
    have hgoal : (G ((x : ℝ) : ℂ)).im = 0 := by
      have h := mul_eq_zero.mp him_eq.symm
      rcases h with h | h
      · exact absurd h hxr
      · simpa [hG_def] using h
    exact hgoal
  have hlim : Tendsto (fun x : ℝ => G ((x : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := by
    have hofReal : Tendsto (fun x : ℝ => ((x : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => ((x : ℝ) : ℂ)) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (hGcont.tendsto 0).comp hofReal
  have him_lim : Tendsto (fun x : ℝ => (G ((x : ℝ) : ℂ)).im) (𝓝[>] (0 : ℝ))
      (𝓝 (G 0).im) :=
    (Complex.continuous_im.tendsto _).comp hlim
  have hev0 : (fun x : ℝ => (G ((x : ℝ) : ℂ)).im) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact him_pos x hx
  have h0eq : (G 0).im = 0 :=
    tendsto_nhds_unique him_lim ((tendsto_congr' hev0).mpr tendsto_const_nhds)
  simpa [hG_def] using h0eq

theorem leadingCoeffIdentity_of_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (basis : Fin (Millennium.BSD.ellipticRank W) → RationalPoints W)
    (hgen : ∀ P : RationalPoints W, ∃ c : Fin (Millennium.BSD.ellipticRank W) → ℤ,
      P - ∑ i, c i • basis i ∈ ellipticTorsionSubgroup W)
    (hgram : (Matrix.of fun i j =>
      unconditionalNTPairing W (basis i) (basis j)).PosDef)
    (tower : PrimePowerSelmerTower W 2 (Millennium.BSD.ellipticRank W))
    (a : ℂ) (hpos : 0 < a.re) (him : a.im = 0) :
    ∃ (periodData : RealPeriodData W) (shaData : ShaObstructionData W)
      (tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q),
      a = Complex.ofReal
        (({ minimal := Classical.choice (exists_globalMinimalModel W)
            heightData := unconditionalNeronTateHeightData W basis hgen hgram
            periodData := periodData
            shaData := shaData
            tamagawaData := tamagawaData
            torsionFinite := ellipticTorsionSubgroup_finite W
            selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower
            sha_corank_zero := rfl } :
            EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.arithmeticVolume) := by
  classical
  set heightData := unconditionalNeronTateHeightData W basis hgen hgram with hh_def
  set d0 : BSDArithmeticFactors (Millennium.BSD.ellipticRank W) :=
    ({ minimal := Classical.choice (exists_globalMinimalModel W)
       heightData := heightData
       periodData := universalRealPeriodData W
       shaData := universalShaData W
       tamagawaData := universalLocalTamagawa W
       torsionFinite := ellipticTorsionSubgroup_finite W
       selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower
       sha_corank_zero := rfl } :
      EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors with hd0_def
  have hreg : 0 < d0.regulator := d0.regulator_pos
  have htors : (0 : ℝ) < (d0.torsionOrder : ℝ) := by exact_mod_cast d0.torsionOrder_pos
  set per : ℝ := a.re * (d0.torsionOrder : ℝ) ^ 2 / d0.regulator with hper_def
  have hperpos : 0 < per := div_pos (mul_pos hpos (pow_pos htors 2)) hreg
  have hvol : ∀ pd : RealPeriodData W, pd.realPeriod = per →
      ({ minimal := Classical.choice (exists_globalMinimalModel W)
         heightData := heightData
         periodData := pd
         shaData := universalShaData W
         tamagawaData := universalLocalTamagawa W
         torsionFinite := ellipticTorsionSubgroup_finite W
         selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower
         sha_corank_zero := rfl } :
        EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.arithmeticVolume
        = a.re := by
    intro pd hpd
    have hreg_eq : ({ minimal := Classical.choice (exists_globalMinimalModel W),
                        heightData := heightData,
                        periodData := pd,
                        shaData := universalShaData W,
                        tamagawaData := universalLocalTamagawa W,
                        torsionFinite := ellipticTorsionSubgroup_finite W,
                        selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower,
                        sha_corank_zero := rfl } :
        EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.regulator
        = d0.regulator := rfl
    have htors_eq : ({ minimal := Classical.choice (exists_globalMinimalModel W),
                        heightData := heightData,
                        periodData := pd,
                        shaData := universalShaData W,
                        tamagawaData := universalLocalTamagawa W,
                        torsionFinite := ellipticTorsionSubgroup_finite W,
                        selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower,
                        sha_corank_zero := rfl } :
        EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.torsionOrder
        = d0.torsionOrder := rfl
    have hsha_eq : ({ minimal := Classical.choice (exists_globalMinimalModel W),
                        heightData := heightData,
                        periodData := pd,
                        shaData := universalShaData W,
                        tamagawaData := universalLocalTamagawa W,
                        torsionFinite := ellipticTorsionSubgroup_finite W,
                        selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower,
                        sha_corank_zero := rfl } :
        EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.shaOrder
        = 1 := by simp [EllipticCurveBSDInvariants.toBSDArithmeticFactors, universalShaData]
    have htam_eq : ({ minimal := Classical.choice (exists_globalMinimalModel W),
                        heightData := heightData,
                        periodData := pd,
                        shaData := universalShaData W,
                        tamagawaData := universalLocalTamagawa W,
                        torsionFinite := ellipticTorsionSubgroup_finite W,
                        selmerData := PrimePowerSelmerTower.toSelmerCorankBalance tower,
                        sha_corank_zero := rfl } :
        EllipticCurveBSDInvariants W (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.tamagawaProduct
        = 1 := by
      unfold BSDArithmeticFactors.tamagawaProduct
      apply Finset.prod_eq_one
      intro p hp
      have hpprime : p.Prime :=
        (Classical.choice (exists_globalMinimalModel W)).badPrime_prime hp
      haveI : Fact p.Prime := ⟨hpprime⟩
      simp [EllipticCurveBSDInvariants.toBSDArithmeticFactors, tamagawaValue,
        universalLocalTamagawa, dif_pos hpprime]
    unfold BSDArithmeticFactors.arithmeticVolume
    rw [EllipticCurveBSDInvariants.factor_realPeriod_eq, hpd, hreg_eq, htors_eq, hsha_eq, htam_eq]
    simp only [Nat.cast_one, mul_one]
    rw [hper_def]
    field_simp [hreg.ne', htors.ne']
  refine ⟨{ realCurve := W.map (Rat.castHom ℝ),
                        realCurve_eq := rfl,
                        realPeriod := per,
            realPeriod_pos := hperpos,
            realConnectedComponents := 1,
            realComponents_one_or_two := Or.inl rfl },
    universalShaData W, universalLocalTamagawa W, ?_⟩
  rw [hvol _ rfl]
  apply Complex.ext <;> simp [him]

theorem term_mul_coprime (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (x : ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) (a * b) =
      LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) a *
        LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by
      have h := hcop
      simp only [Nat.Coprime, Nat.gcd_zero_left] at h
      exact h
    subst hb
    simp [LSeries.term_zero]
  · rcases eq_or_ne b 0 with rfl | hb
    · have ha1 : a = 1 := by
        have h := hcop
        simp only [Nat.Coprime, Nat.gcd_zero_right] at h
        exact h
      subst ha1
      simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero (mul_ne_zero ha hb), LSeries.term_of_ne_zero ha,
        LSeries.term_of_ne_zero hb,
        (unconditionalHasseWeilDirichlet W m).coeff_mul_coprime a b hcop]
      have hbase : (((a * b : ℕ) : ℂ)) ^ (((x : ℝ) : ℂ)) =
          ((a : ℂ)) ^ ((x : ℝ) : ℂ) * ((b : ℂ)) ^ ((x : ℝ) : ℂ) := by
        have e1 : (((a * b : ℕ) : ℂ)) = ((a : ℝ) : ℂ) * ((b : ℝ) : ℂ) := by norm_cast
        have e2 : ((a : ℂ)) = ((a : ℝ) : ℂ) := by simp
        have e3 : ((b : ℂ)) = ((b : ℝ) : ℂ) := by simp
        rw [e1, e2, e3, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      rw [hbase, div_mul_div_comm]

theorem local_real_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    0 < (if p ∈ m.badPrimes then
      (1 - ((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x))⁻¹
    else
      (1 - (frobeniusTraceAtPrime m.minimalCurve p : ℝ) * (p : ℝ) ^ (-x) +
        (p : ℝ) * ((p : ℝ) ^ (-x)) ^ 2)⁻¹) := by
  have hpprime : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have ht : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ)| ≤ (p : ℝ) := by
    have h := hw_frobeniusTrace_norm_le_two m.minimalCurve p
    rwa [Complex.norm_intCast] at h
  have hzpos : (0 : ℝ) < (p : ℝ) ^ (-x) := Real.rpow_pos_of_pos hppos _
  have hple : (p : ℝ) ^ (-x) ≤ 1 / 2 := by
    calc (p : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-x) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(5 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  by_cases hbad : p ∈ m.badPrimes
  · simp only [if_pos hbad]
    apply inv_pos.mpr
    have ht1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| ≤ 1 := by
      have hdvd : (p : ℤ) ∣ m.minimalCurve.Δ := by
        have h1 : p ∣ m.minimalCurve.Δ.natAbs := Nat.dvd_of_mem_primeFactors hbad
        exact Int.ofNat_dvd_left.mpr h1
      exact frobeniusTraceAtPrime_sub_one_abs_le_of_dvd hdvd
    have h1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| * (p : ℝ) ^ (-x) ≤ 1 / 2 := by
      calc |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| * (p : ℝ) ^ (-x)
          ≤ 1 * (p : ℝ) ^ (-x) := mul_le_mul_of_nonneg_right ht1 hzpos.le
        _ = (p : ℝ) ^ (-x) := one_mul _
        _ ≤ 1 / 2 := hple
    have habs1 : |((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hzpos.le]
      exact h1
    linarith [le_abs_self (((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x)), habs1]
  · rw [if_neg hbad]
    apply inv_pos.mpr
    have h1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ)| * (p : ℝ) ^ (-x) ≤ 1 / 2 := by
      calc |(frobeniusTraceAtPrime m.minimalCurve p : ℝ)| * (p : ℝ) ^ (-x)
          ≤ (p : ℝ) * (p : ℝ) ^ (-x) := mul_le_mul_of_nonneg_right ht hzpos.le
        _ = (p : ℝ) ^ (1 - x) := by
            have h1 : (p : ℝ) * (p : ℝ) ^ (-x) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-x) := by
              rw [Real.rpow_one]
            rw [h1, ← Real.rpow_add hppos]
            congr 1
        _ ≤ (2 : ℝ) ^ (1 - x) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-((3 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 1 / 2 := by
            calc (2 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    have h2 : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) ^ (-x)) ^ 2 := by positivity
    have habs1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) * (p : ℝ) ^ (-x)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hzpos.le]
      exact h1
    linarith [le_abs_self ((frobeniusTraceAtPrime m.minimalCurve p : ℝ) * (p : ℝ) ^ (-x)), habs1, h2]

theorem coeff_local_factor (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    (∑' e, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) (p ^ e)) =
      ((if p ∈ m.badPrimes then
        (1 - ((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x))⁻¹
      else
        (1 - (frobeniusTraceAtPrime m.minimalCurve p : ℝ) * (p : ℝ) ^ (-x) +
          (p : ℝ) * ((p : ℝ) ^ (-x)) ^ 2)⁻¹ : ℝ) : ℂ) := by
  classical
  have hpprime : p.Prime := Fact.out
  have hreal_pow : ∀ (a : ℝ), 0 ≤ a → ∀ (e : ℕ) (y : ℝ),
      ((a ^ e) ^ y)⁻¹ = (a ^ (-y)) ^ e := by
    intro a ha e y
    rw [← Real.rpow_natCast a e, ← Real.rpow_mul ha, ← Real.rpow_natCast (a ^ (-y)) e,
      ← Real.rpow_mul ha, ← Real.rpow_neg ha]
    congr 2
    ring
  have hz : (p : ℂ) ^ (-((x : ℝ) : ℂ)) = (((p : ℝ) ^ (-x) : ℝ) : ℂ) := by
    have e1 : ((p : ℂ)) = ((p : ℝ) : ℂ) := by simp
    have e2 : (-((x : ℝ) : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
  have hterm : ∀ e : ℕ, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff
        ((x : ℝ) : ℂ) (p ^ e) =
      (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) * ((p : ℂ) ^ (-(x : ℂ))) ^ e := by
    intro e
    rw [LSeries.term_of_ne_zero (pow_ne_zero e hpprime.ne_zero)]
    have hbase : (((p ^ e : ℕ) : ℂ)) ^ ((x : ℝ) : ℂ) =
        (((p : ℂ) ^ (-(x : ℝ) : ℂ)) ^ e)⁻¹ := by
      have e1 : (((p ^ e : ℕ) : ℂ)) = (((p : ℝ) ^ e : ℝ) : ℂ) := by push_cast; ring
      rw [e1, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ e), hz,
        ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      congr 1
      exact inv_eq_iff_eq_inv.mp (hreal_pow (p : ℝ) (Nat.cast_nonneg p) e x)
    rw [hbase, div_eq_mul_inv, inv_inv]
  rw [tsum_congr hterm, unconditionalHasseWeilDirichlet_local_factor W m p x hx]
  by_cases hbad : p ∈ m.badPrimes
  · simp only [if_pos hbad]
    congr 1
    rw [hz]
    push_cast
    ring
  · simp only [if_neg hbad]
    congr 1
    rw [hz]
    push_cast
    ring

theorem unconditionalHasseWeilDirichlet_local_factor_of_hasse
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : (3 : ℝ) / 2 < x)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime], q ∉ m.badPrimes →
      (frobeniusTraceAtPrime m.minimalCurve q : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    ∑' e, (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) *
        ((p : ℂ) ^ (-(x : ℂ))) ^ e =
      if p ∈ m.badPrimes then
        (1 - ((frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1) *
          (p : ℂ) ^ (-(x : ℂ)))⁻¹
      else
        (1 - (frobeniusTraceAtPrime m.minimalCurve p : ℂ) * (p : ℂ) ^ (-(x : ℂ)) +
          (p : ℂ) * ((p : ℂ) ^ (-(x : ℂ))) ^ 2)⁻¹ := by
  classical
  have hpprime : p.Prime := Fact.out
  set z : ℂ := (p : ℂ) ^ (-(x : ℂ)) with hz_def
  set t : ℂ := (frobeniusTraceAtPrime m.minimalCurve p : ℂ) with ht_def
  have hz_norm : ‖z‖ = (p : ℝ) ^ (-x) := by
    have e1 : ((p : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; ring
    have e2 : (-((x : ℝ) : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [hz_def, e1, e2, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr hpprime.pos) _)]
  by_cases hbad : p ∈ m.badPrimes
  · simp only [if_pos hbad]
    have hdvd : (p : ℤ) ∣ m.minimalCurve.Δ := by
      have h1 : p ∣ m.minimalCurve.Δ.natAbs := Nat.dvd_of_mem_primeFactors hbad
      exact Int.ofNat_dvd_left.mpr h1
    have ht1 : |(frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1| ≤ 1 :=
      frobeniusTraceAtPrime_sub_one_abs_le_of_dvd hdvd
    have ht1norm : ‖(t - 1 : ℂ)‖ ≤ 1 := by
      have heq : ((t - 1 : ℂ)) = (((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1 : ℝ) : ℂ) := by
        simp only [ht_def, Complex.ofReal_sub, Complex.ofReal_intCast, Complex.ofReal_one]
      rw [heq]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact ht1
    have hzlt : (p : ℝ) ^ (-x) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpprime.one_lt) (by linarith)
    have hlt : ‖(t - 1) * z‖ < 1 := by
      calc ‖(t - 1) * z‖ = ‖(t - 1 : ℂ)‖ * ‖z‖ := norm_mul _ _
        _ ≤ 1 * (p : ℝ) ^ (-x) := by
            rw [hz_norm]
            exact mul_le_mul ht1norm le_rfl (Real.rpow_nonneg (Nat.cast_nonneg p) _) zero_le_one
        _ = (p : ℝ) ^ (-x) := one_mul _
        _ < 1 := hzlt
    have hterm : ∀ e : ℕ, (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) * z ^ e =
        (((t - 1) * z) ^ e) := by
      intro e
      rw [unconditionalHasseWeilDirichlet_coeff_bad_prime_pow W m p hbad e]
      simp [ht_def, mul_pow]
    rw [tsum_congr hterm]
    exact (hasSum_geometric_of_norm_lt_one hlt).tsum_eq
  · simp only [if_neg hbad]
    have hterm : ∀ e : ℕ, (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) * z ^ e =
        (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) * z ^ e := fun e => rfl
    rw [tsum_congr (fun e => by
      rw [unconditionalHasseWeilDirichlet_coeff_prime_pow_eq W m p e])]
    exact hwLocalFactor_good_of_hasse m.minimalCurve m.badPrimes p hbad
      (hhasse p hbad) x hx

theorem coeff_local_factor_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : (3 : ℝ) / 2 < x)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime], q ∉ m.badPrimes →
      (frobeniusTraceAtPrime m.minimalCurve q : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    (∑' e, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) (p ^ e)) =
      ((if p ∈ m.badPrimes then
        (1 - ((frobeniusTraceAtPrime m.minimalCurve p : ℝ) - 1) * (p : ℝ) ^ (-x))⁻¹
      else
        (1 - (frobeniusTraceAtPrime m.minimalCurve p : ℝ) * (p : ℝ) ^ (-x) +
          (p : ℝ) * ((p : ℝ) ^ (-x)) ^ 2)⁻¹ : ℝ) : ℂ) := by
  classical
  have hpprime : p.Prime := Fact.out
  have hreal_pow : ∀ (a : ℝ), 0 ≤ a → ∀ (e : ℕ) (y : ℝ),
      ((a ^ e) ^ y)⁻¹ = (a ^ (-y)) ^ e := by
    intro a ha e y
    rw [← Real.rpow_natCast a e, ← Real.rpow_mul ha, ← Real.rpow_natCast (a ^ (-y)) e,
      ← Real.rpow_mul ha, ← Real.rpow_neg ha]
    congr 2
    ring
  have hz : (p : ℂ) ^ (-((x : ℝ) : ℂ)) = (((p : ℝ) ^ (-x) : ℝ) : ℂ) := by
    have e1 : ((p : ℂ)) = ((p : ℝ) : ℂ) := by simp
    have e2 : (-((x : ℝ) : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
  have hterm : ∀ e : ℕ, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff
        ((x : ℝ) : ℂ) (p ^ e) =
      (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) * ((p : ℂ) ^ (-(x : ℂ))) ^ e := by
    intro e
    rw [LSeries.term_of_ne_zero (pow_ne_zero e hpprime.ne_zero)]
    have hbase : (((p ^ e : ℕ) : ℂ)) ^ ((x : ℝ) : ℂ) =
        (((p : ℂ) ^ (-(x : ℝ) : ℂ)) ^ e)⁻¹ := by
      have e1 : (((p ^ e : ℕ) : ℂ)) = (((p : ℝ) ^ e : ℝ) : ℂ) := by push_cast; ring
      rw [e1, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ e), hz,
        ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      congr 1
      exact inv_eq_iff_eq_inv.mp (hreal_pow (p : ℝ) (Nat.cast_nonneg p) e x)
    rw [hbase, div_eq_mul_inv, inv_inv]
  rw [tsum_congr hterm, unconditionalHasseWeilDirichlet_local_factor_of_hasse W m p x hx hhasse]
  by_cases hbad : p ∈ m.badPrimes
  · simp only [if_pos hbad]
    congr 1
    rw [hz]
    push_cast
    ring
  · simp only [if_neg hbad]
    congr 1
    rw [hz]
    push_cast
    ring

theorem log_abs_le (d : ℝ) (h1 : (1 : ℝ) / 2 ≤ d) (h2 : d ≤ 3 / 2) :
    |Real.log d| ≤ 2 * |d - 1| := by
  have hd0 : (0 : ℝ) < d := by linarith
  by_cases hd : (1 : ℝ) ≤ d
  · have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hd
    have hlogle : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hd0
    rw [abs_of_nonneg hlog0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ d - 1)]
    linarith
  · have hd2 : d < 1 := lt_of_not_ge hd
    have hlog0 : Real.log d ≤ 0 := Real.log_nonpos hd0.le (le_of_lt hd2)
    rw [abs_of_nonpos hlog0]
    have hinv : d⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hd0]
      linarith
    have hle : Real.log d⁻¹ ≤ d⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hd0)
    have hdecomp : d⁻¹ - 1 = (1 - d) / d := by field_simp
    rw [hdecomp] at hle
    have hfrac : (1 - d) / d ≤ 2 * (1 - d) := by
      rw [div_le_iff₀ hd0]
      nlinarith [hinv, hd0]
    have hlogd : -Real.log d = Real.log d⁻¹ := (Real.log_inv d).symm
    have hda : |d - 1| = 1 - d := by
      rw [abs_of_neg (by linarith : d - 1 < 0)]
      ring
    rw [hlogd, hda]
    linarith [hle, hfrac]

theorem coeff_LSeries_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    0 < (LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ)).re := by
  classical
  have hf1 : LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp [(unconditionalHasseWeilDirichlet W m).coeff_one]
  have hsumNorm : Summable (‖LSeries.term (unconditionalHasseWeilDirichlet W m).coeff
        ((x : ℝ) : ℂ) ·‖) :=
    summable_norm_iff.mpr (coeff_LSeriesSummable_at_real W m x hx)
  have hHasProd : HasProd
      (fun p : Nat.Primes => ∑' e, LSeries.term
        (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) ((p : ℕ) ^ e))
      (∑' n, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) n) :=
    EulerProduct.eulerProduct_hasProd hf1 (term_mul_coprime W m x) hsumNorm
      (by simp [LSeries.term_zero])
  set localR : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) ∈ m.badPrimes then
      (1 - ((@frobeniusTraceAtPrime m.minimalCurve (p : ℕ) ⟨p.2⟩ : ℝ) - 1) * ((p : ℕ) : ℝ) ^ (-x))⁻¹
    else
      (1 - (@frobeniusTraceAtPrime m.minimalCurve (p : ℕ) ⟨p.2⟩ : ℝ) * ((p : ℕ) : ℝ) ^ (-x) +
        ((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) ^ (-x)) ^ 2)⁻¹ with hl_def
  have hlocal : ∀ p : Nat.Primes,
      (∑' e, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff
          ((x : ℝ) : ℂ) ((p : ℕ) ^ e)) = ((localR p : ℝ) : ℂ) := by
    intro p
    haveI : Fact ((p : ℕ)).Prime := ⟨p.2⟩
    exact coeff_local_factor W m (p : ℕ) x hx
  have hHasProdℂ : HasProd (fun p : Nat.Primes => ((localR p : ℝ) : ℂ))
      (LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ)) :=
    hHasProd.congr_fun (fun p => (hlocal p).symm)
  have hpos : ∀ p : Nat.Primes, 0 < localR p := by
    intro p
    haveI : Fact ((p : ℕ)).Prime := ⟨p.2⟩
    exact local_real_pos W m (p : ℕ) x hx
  have hlogbound : ∀ p : Nat.Primes,
      |Real.log (localR p)| ≤ 4 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
    intro p
    haveI : Fact ((p : ℕ)).Prime := ⟨p.2⟩
    have hpprime : (p : ℕ).Prime := p.2
    have hpposR : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hpprime.pos
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hpprime.two_le
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hpprime.one_le
    set z : ℝ := ((p : ℕ) : ℝ) ^ (-x) with hz_def
    set t : ℝ := (frobeniusTraceAtPrime m.minimalCurve (p : ℕ) : ℝ) with ht_def
    have ht : |t| ≤ ((p : ℕ) : ℝ) := by
      have h := hw_frobeniusTrace_norm_le_two m.minimalCurve (p : ℕ)
      rwa [Complex.norm_intCast] at h
    have hzpos : 0 < z := Real.rpow_pos_of_pos hpposR _
    have hp32x : ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) =
        ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * z := by
      rw [hz_def, ← Real.rpow_add hpposR, sub_eq_add_neg]
    have hzle2 : z ≤ 1 / 2 := by
      rw [hz_def]
      calc ((p : ℕ) : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-x) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-(5 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 1 / 2 := by
            calc (2 : ℝ) ^ (-(5 : ℝ) / 2) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    by_cases hbad : (p : ℕ) ∈ m.badPrimes
    · have ht1 : |t - 1| ≤ 1 := by
        have hdvd : ((p : ℕ) : ℤ) ∣ m.minimalCurve.Δ := by
          have h1 : (p : ℕ) ∣ m.minimalCurve.Δ.natAbs :=
            Nat.dvd_of_mem_primeFactors hbad
          exact Int.ofNat_dvd_left.mpr h1
        have h := frobeniusTraceAtPrime_sub_one_abs_le_of_dvd (M := m.minimalCurve)
          (p := (p : ℕ)) hdvd
        exact h
      have hlocal_eq : localR p = (1 - (t - 1) * z)⁻¹ := by
        simp [hl_def, if_pos hbad, ht_def, hz_def]
      have hd1 : |(1 - (t - 1) * z) - 1| ≤ 2 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
        have heq : (1 - (t - 1) * z) - 1 = -((t - 1) * z) := by ring
        rw [heq, abs_neg]
        calc |(t - 1) * z| = |t - 1| * z := by
              rw [abs_mul, abs_of_nonneg hzpos.le]
          _ ≤ 1 * z := mul_le_mul_of_nonneg_right ht1 hzpos.le
          _ = z := one_mul z
          _ ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
              rw [hp32x]
              have h1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
                Real.one_le_rpow hp1 (by norm_num)
              calc z = 1 * z := (one_mul z).symm
                _ ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * z :=
                    mul_le_mul_of_nonneg_right h1 hzpos.le
          _ ≤ 2 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
              have hnn : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) :=
                Real.rpow_nonneg (Nat.cast_nonneg _) _
              linarith
      have hsharp : |(1 - (t - 1) * z) - 1| ≤ 1 / 2 := by
        have heq : (1 - (t - 1) * z) - 1 = -((t - 1) * z) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_nonneg hzpos.le]
        calc |t - 1| * z ≤ 1 * z := mul_le_mul_of_nonneg_right ht1 hzpos.le
          _ = z := one_mul z
          _ ≤ 1 / 2 := hzle2
      have hdb : (1 : ℝ) / 2 ≤ (1 - (t - 1) * z) ∧ (1 - (t - 1) * z) ≤ 3 / 2 := by
        have h := abs_le.mp hsharp
        constructor <;> linarith [h.1, h.2]
      rw [hlocal_eq, Real.log_inv, abs_neg]
      calc |Real.log (1 - (t - 1) * z)|
          ≤ 2 * |(1 - (t - 1) * z) - 1| := log_abs_le _ hdb.1 hdb.2
        _ ≤ 4 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by linarith [hd1]
    · have hlocal_eq : localR p = (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2)⁻¹ := by
        simp [hl_def, if_neg hbad, ht_def, hz_def]
      have hpz_eq : ((p : ℕ) : ℝ) * z ^ 2 = ((p : ℕ) : ℝ) ^ (1 - 2 * x) := by
        calc ((p : ℕ) : ℝ) * z ^ 2
            = ((p : ℕ) : ℝ) ^ (1 : ℝ) * ((p : ℕ) : ℝ) ^ (-x * 2) := by
              rw [hz_def, ← Real.rpow_natCast, ← Real.rpow_mul hpposR.le, Real.rpow_one]
              simp only [Nat.cast_ofNat]
          _ = ((p : ℕ) : ℝ) ^ (1 - 2 * x) := by
              rw [← Real.rpow_add hpposR]
              congr 1
              push_cast
              ring
      have htz_eq : |t * z| ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
        calc |t * z| = |t| * z := by rw [abs_mul, abs_of_nonneg hzpos.le]
          _ ≤ ((p : ℕ) : ℝ) * z := mul_le_mul_of_nonneg_right ht hzpos.le
          _ = ((p : ℕ) : ℝ) ^ (1 - x) := by
              have h1 : ((p : ℕ) : ℝ) * z =
                  ((p : ℕ) : ℝ) ^ (1 : ℝ) * ((p : ℕ) : ℝ) ^ (-x) := by
                rw [hz_def, Real.rpow_one]
              rw [h1, ← Real.rpow_add hpposR]
              congr 1
          _ ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hpz_le : ((p : ℕ) : ℝ) * z ^ 2 ≤ ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
        rw [hpz_eq]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hd1 : |(1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1| ≤
          2 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by
        have heq : (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1 =
            -(t * z) + ((p : ℕ) : ℝ) * z ^ 2 := by ring
        rw [heq]
        calc |-(t * z) + ((p : ℕ) : ℝ) * z ^ 2|
            ≤ |t * z| + ((p : ℕ) : ℝ) * z ^ 2 := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_neg]
              congr 1
              exact abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℕ) : ℝ) * z ^ 2)
          _ ≤ 2 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by linarith [htz_eq, hpz_le]
      have hsharp : |(1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1| ≤ 1 / 2 := by
        have htz38 : |t * z| ≤ 3 / 8 := by
          calc |t * z| = |t| * z := by rw [abs_mul, abs_of_nonneg hzpos.le]
            _ ≤ ((p : ℕ) : ℝ) * z := mul_le_mul_of_nonneg_right ht hzpos.le
            _ = ((p : ℕ) : ℝ) ^ (1 - x) := by
                have h1 : ((p : ℕ) : ℝ) * z =
                    ((p : ℕ) : ℝ) ^ (1 : ℝ) * ((p : ℕ) : ℝ) ^ (-x) := by
                  rw [hz_def, Real.rpow_one]
                rw [h1, ← Real.rpow_add hpposR]
                congr 1
            _ ≤ (2 : ℝ) ^ (1 - x) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-((3 : ℝ) / 2)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ ≤ 3 / 8 := by
                have h8 : (8 : ℝ) / 3 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
                  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
                    Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
                  have h42 : (4 : ℝ) / 3 ≤ Real.sqrt 2 :=
                    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
                  linarith [h42]
                calc (2 : ℝ) ^ (-((3 : ℝ) / 2)) = ((2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
                      rw [Real.rpow_neg (by norm_num)]
                  _ ≤ ((8 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) h8
                  _ = 3 / 8 := by norm_num
        have hpz8 : ((p : ℕ) : ℝ) * z ^ 2 ≤ 1 / 8 := by
          rw [hpz_eq]
          calc ((p : ℕ) : ℝ) ^ (1 - 2 * x) ≤ (2 : ℝ) ^ (1 - 2 * x) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-(3 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 8 := by
                rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_neg (by norm_num), Real.rpow_natCast]
                norm_num
        have heq : (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1 =
            -(t * z) + ((p : ℕ) : ℝ) * z ^ 2 := by ring
        rw [heq]
        calc |-(t * z) + ((p : ℕ) : ℝ) * z ^ 2|
            ≤ |t * z| + ((p : ℕ) : ℝ) * z ^ 2 := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_neg]
              congr 1
              exact abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℕ) : ℝ) * z ^ 2)
          _ ≤ 1 / 2 := by linarith [htz38, hpz8]
      have hdb : (1 : ℝ) / 2 ≤ (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) ∧
          (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) ≤ 3 / 2 := by
        have h := abs_le.mp hsharp
        constructor <;> linarith [h.1, h.2]
      rw [hlocal_eq, Real.log_inv, abs_neg]
      calc |Real.log (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2)|
          ≤ 2 * |(1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1| := log_abs_le _ hdb.1 hdb.2
        _ ≤ 4 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x) := by linarith [hd1]
  have hsumlog : Summable (fun p : Nat.Primes => Real.log (localR p)) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => 4 * ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - x)) ?_
      (fun p => ?_)
    · exact ((Real.summable_nat_rpow.mpr (by linarith : (3 : ℝ) / 2 - x < -1)).comp_injective
        Subtype.val_injective).mul_left 4
    · rw [Real.norm_eq_abs]
      exact hlogbound p
  have hℝ : HasProd localR (Real.exp (∑' p : Nat.Primes, Real.log (localR p))) := by
    have h := hsumlog.hasSum.rexp
    have heq : (Real.exp ∘ (fun p : Nat.Primes => Real.log (localR p))) = localR :=
      funext fun p => Real.exp_log (hpos p)
    rwa [heq] at h
  have hℂ2 : HasProd (fun p : Nat.Primes => ((localR p : ℝ) : ℂ))
      ((Real.exp (∑' p : Nat.Primes, Real.log (localR p)) : ℝ) : ℂ) := by
    have h := hℝ.map Complex.ofRealHom
      (by simpa using (show Continuous (fun r : ℝ => ((r : ℝ) : ℂ)) from by fun_prop))
    exact h
  have huniq := hℂ2.unique hHasProdℂ
  rw [← huniq]
  simp only [Complex.ofReal_re]
  exact Real.exp_pos _

theorem coeff_LSeries_pos_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (m : GlobalMinimalModel W) (x : ℝ) (hx : (3 : ℝ) / 2 < x)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime], q ∉ m.badPrimes →
      (frobeniusTraceAtPrime m.minimalCurve q : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    0 < (LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ)).re := by
  classical
  have hf1 : LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp [(unconditionalHasseWeilDirichlet W m).coeff_one]
  have hsumNorm : Summable (‖LSeries.term (unconditionalHasseWeilDirichlet W m).coeff
        ((x : ℝ) : ℂ) ·‖) :=
    summable_norm_iff.mpr (coeff_LSeriesSummable_at_real_of_hasse W m x hx hhasse)
  have hHasProd : HasProd
      (fun p : Nat.Primes => ∑' e, LSeries.term
        (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) ((p : ℕ) ^ e))
      (∑' n, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ) n) :=
    EulerProduct.eulerProduct_hasProd hf1 (term_mul_coprime W m x) hsumNorm
      (by simp [LSeries.term_zero])
  set localR : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) ∈ m.badPrimes then
      (1 - ((@frobeniusTraceAtPrime m.minimalCurve (p : ℕ) ⟨p.2⟩ : ℝ) - 1) * ((p : ℕ) : ℝ) ^ (-x))⁻¹
    else
      (1 - (@frobeniusTraceAtPrime m.minimalCurve (p : ℕ) ⟨p.2⟩ : ℝ) * ((p : ℕ) : ℝ) ^ (-x) +
        ((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) ^ (-x)) ^ 2)⁻¹ with hl_def
  have hlocal : ∀ p : Nat.Primes,
      (∑' e, LSeries.term (unconditionalHasseWeilDirichlet W m).coeff
          ((x : ℝ) : ℂ) ((p : ℕ) ^ e)) = ((localR p : ℝ) : ℂ) := by
    intro p
    haveI : Fact ((p : ℕ)).Prime := ⟨p.2⟩
    exact coeff_local_factor_of_hasse W m (p : ℕ) x hx hhasse
  have hHasProdℂ : HasProd (fun p : Nat.Primes => ((localR p : ℝ) : ℂ))
      (LSeries (unconditionalHasseWeilDirichlet W m).coeff ((x : ℝ) : ℂ)) :=
    hHasProd.congr_fun (fun p => (hlocal p).symm)
  have hpos : ∀ p : Nat.Primes, 0 < localR p := by
    intro p
    haveI : Fact ((p : ℕ)).Prime := ⟨p.2⟩
    exact localR_pos_of_hasse W m (p : ℕ) x hx hhasse
  have hlogbound : ∀ p : Nat.Primes,
      |Real.log (localR p)| ≤ 12 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
    intro p
    haveI : Fact ((p : ℕ)).Prime := ⟨p.2⟩
    have hpprime : (p : ℕ).Prime := p.2
    have hpposR : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hpprime.pos
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hpprime.two_le
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hpprime.one_le
    set z : ℝ := ((p : ℕ) : ℝ) ^ (-x) with hz_def
    set t : ℝ := (frobeniusTraceAtPrime m.minimalCurve (p : ℕ) : ℝ) with ht_def
    have hzpos : 0 < z := Real.rpow_pos_of_pos hpposR _
    have hsqrtz : Real.sqrt ((p : ℕ) : ℝ) * z = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
      have h1 : ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x)
          = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p : ℕ) : ℝ) ^ (-x) := by
        rw [show ((1 : ℝ) / 2 - x) = (1 : ℝ) / 2 + (-x) by ring, Real.rpow_add hpposR]
      rw [hz_def, Real.sqrt_eq_rpow, h1]
    have hpz_eq : ((p : ℕ) : ℝ) * z ^ 2 = ((p : ℕ) : ℝ) ^ (1 - 2 * x) := by
      calc ((p : ℕ) : ℝ) * z ^ 2
          = ((p : ℕ) : ℝ) ^ (1 : ℝ) * ((p : ℕ) : ℝ) ^ (-x * 2) := by
            rw [hz_def, ← Real.rpow_natCast, ← Real.rpow_mul hpposR.le, Real.rpow_one]
            simp only [Nat.cast_ofNat]
        _ = ((p : ℕ) : ℝ) ^ (1 - 2 * x) := by
            rw [← Real.rpow_add hpposR]
            congr 1
            push_cast
            ring
    by_cases hbad : (p : ℕ) ∈ m.badPrimes
    · have ht1 : |t - 1| ≤ 1 := by
        have hdvd : ((p : ℕ) : ℤ) ∣ m.minimalCurve.Δ := by
          have h1 : (p : ℕ) ∣ m.minimalCurve.Δ.natAbs :=
            Nat.dvd_of_mem_primeFactors hbad
          exact Int.ofNat_dvd_left.mpr h1
        have h := frobeniusTraceAtPrime_sub_one_abs_le_of_dvd (M := m.minimalCurve)
          (p := (p : ℕ)) hdvd
        exact h
      have hlocal_eq : localR p = (1 - (t - 1) * z)⁻¹ := by
        simp [hl_def, if_pos hbad, ht_def, hz_def]
      have hzle : z ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
        have h1 : z = ((p : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
          rw [hz_def, ← Real.rpow_add hpposR]
          congr 1
          ring
        rw [h1]
        have h2 : ((p : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
        calc ((p : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x)
            ≤ 1 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := one_mul _
      have hd1 : |(1 - (t - 1) * z) - 1| ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
        have heq : (1 - (t - 1) * z) - 1 = -((t - 1) * z) := by ring
        rw [heq, abs_neg]
        calc |(t - 1) * z| = |t - 1| * z := by
              rw [abs_mul, abs_of_nonneg hzpos.le]
          _ ≤ 1 * z := mul_le_mul_of_nonneg_right ht1 hzpos.le
          _ = z := one_mul z
          _ ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := hzle
      have hsharp : |(1 - (t - 1) * z) - 1| ≤ 1 / 2 := by
        calc |(1 - (t - 1) * z) - 1| ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := hd1
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - x) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have hdb : (1 : ℝ) / 4 ≤ (1 - (t - 1) * z) ∧ (1 - (t - 1) * z) ≤ 5 / 2 := by
        have h := abs_le.mp hsharp
        constructor <;> linarith [h.1, h.2]
      rw [hlocal_eq, Real.log_inv, abs_neg]
      calc |Real.log (1 - (t - 1) * z)|
          ≤ 4 * |(1 - (t - 1) * z) - 1| := log_abs_le_quarter _ hdb.1 hdb.2
        _ ≤ 4 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by linarith [hd1]
        _ ≤ 12 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
            have hnn : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) :=
              Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
    · have ht : |t| ≤ 2 * Real.sqrt ((p : ℕ) : ℝ) :=
        abs_frob_le_sqrt _ (p : ℕ) (hhasse (p : ℕ) hbad)
      have hlocal_eq : localR p = (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2)⁻¹ := by
        simp [hl_def, if_neg hbad, ht_def, hz_def]
      have htz_eq : |t * z| ≤ 2 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
        calc |t * z| = |t| * z := by rw [abs_mul, abs_of_nonneg hzpos.le]
          _ ≤ (2 * Real.sqrt ((p : ℕ) : ℝ)) * z :=
              mul_le_mul_of_nonneg_right ht hzpos.le
          _ = 2 * (Real.sqrt ((p : ℕ) : ℝ) * z) := by ring
          _ = 2 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by rw [hsqrtz]
      have hpz_le : ((p : ℕ) : ℝ) * z ^ 2 ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
        rw [hpz_eq]
        have h1 : ((p : ℕ) : ℝ) ^ (1 - 2 * x)
            = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
          rw [← Real.rpow_add hpposR]
          congr 1
          ring
        rw [h1]
        have hnn : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hle1 : ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos hp1
          linarith
        calc ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x)
            ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) * 1 :=
              mul_le_mul_of_nonneg_left hle1 hnn
          _ = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := mul_one _
      have hd1 : |(1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1| ≤
          3 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by
        have heq : (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1 =
            -(t * z) + ((p : ℕ) : ℝ) * z ^ 2 := by ring
        rw [heq]
        calc |-(t * z) + ((p : ℕ) : ℝ) * z ^ 2|
            ≤ |t * z| + ((p : ℕ) : ℝ) * z ^ 2 := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_neg]
              congr 1
              exact abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℕ) : ℝ) * z ^ 2)
          _ ≤ 3 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by linarith [htz_eq, hpz_le]
      have hdb_lo : (1 : ℝ) / 4 ≤ 1 - t * z + ((p : ℕ) : ℝ) * z ^ 2 := by
        have hident : 1 - t * z + ((p : ℕ) : ℝ) * z ^ 2 =
            (1 - t * z / 2) ^ 2 + (1 - (t : ℝ) ^ 2 / (4 * ((p : ℕ) : ℝ))) * (((p : ℕ) : ℝ) * z ^ 2) := by
          field_simp [ne_of_gt hpposR]
          ring
        have hnonneg2 : (0 : ℝ) ≤ 1 - (t : ℝ) ^ 2 / (4 * ((p : ℕ) : ℝ)) := by
          have ht2 := hhasse (p : ℕ) hbad
          dsimp [t] at ht2 ⊢
          rw [sub_nonneg]
          rw [div_le_one (by positivity : (0 : ℝ) < 4 * ((p : ℕ) : ℝ))]
          nlinarith
        have htz : |t * z / 2| ≤ 1 / 2 := by
          have hznonneg' : 0 ≤ z := hzpos.le
          have h1 : |t * z / 2| = |t| * z / 2 := by
            rw [abs_div, abs_mul, abs_of_nonneg hznonneg']
            norm_num
          rw [h1]
          have h2 : |t| * z / 2 ≤ (2 * Real.sqrt ((p : ℕ) : ℝ)) * z / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hznonneg') (by norm_num)
          have h3 : (2 * Real.sqrt ((p : ℕ) : ℝ)) * z / 2 = Real.sqrt ((p : ℕ) : ℝ) * z := by ring
          have h4 : Real.sqrt ((p : ℕ) : ℝ) * z = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := hsqrtz
          have h5 : ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ 1 / 2 := by
            calc ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - x) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
          linarith [h2, h3, h4, h5]
        have hsq : (1 : ℝ) / 4 ≤ (1 - t * z / 2) ^ 2 := by
          have h := abs_le.mp htz
          nlinarith [sq_nonneg (1 - t * z / 2), h.1, h.2]
        rw [hident]
        have hnn : (0 : ℝ) ≤ (1 - (t : ℝ) ^ 2 / (4 * ((p : ℕ) : ℝ))) * (((p : ℕ) : ℝ) * z ^ 2) :=
          mul_nonneg hnonneg2 (by positivity)
        linarith [hsq, hnn]
      have hdb_hi : 1 - t * z + ((p : ℕ) : ℝ) * z ^ 2 ≤ 5 / 2 := by
        have h1 : 1 - t * z + ((p : ℕ) : ℝ) * z ^ 2 ≤ 1 + |t * z| + ((p : ℕ) : ℝ) * z ^ 2 := by
          have h2 : -(t * z) ≤ |t * z| := neg_le_abs _
          linarith [h2]
        have h2 : |t * z| ≤ 1 := by
          calc |t * z| ≤ 2 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := htz_eq
            _ ≤ 2 * (1 / 2 : ℝ) := by
                have h5 : ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ 1 / 2 := by
                  calc ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - x) :=
                        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
                    _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                    _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
                linarith [h5]
            _ = 1 := by norm_num
        have h3 : ((p : ℕ) : ℝ) * z ^ 2 ≤ 1 / 4 := by
          rw [hpz_eq]
          calc ((p : ℕ) : ℝ) ^ (1 - 2 * x) ≤ (2 : ℝ) ^ (1 - 2 * x) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 4 := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_neg (by norm_num), Real.rpow_natCast]
                norm_num
        linarith [h1, h2, h3]
      rw [hlocal_eq, Real.log_inv, abs_neg]
      calc |Real.log (1 - t * z + ((p : ℕ) : ℝ) * z ^ 2)|
          ≤ 4 * |(1 - t * z + ((p : ℕ) : ℝ) * z ^ 2) - 1| :=
            log_abs_le_quarter _ hdb_lo hdb_hi
        _ ≤ 12 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x) := by linarith [hd1]
  have hsumlog : Summable (fun p : Nat.Primes => Real.log (localR p)) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => 12 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - x)) ?_
      (fun p => ?_)
    · exact ((Real.summable_nat_rpow.mpr (by linarith : (1 : ℝ) / 2 - x < -1)).comp_injective
        Subtype.val_injective).mul_left 12
    · rw [Real.norm_eq_abs]
      exact hlogbound p
  have hℝ : HasProd localR (Real.exp (∑' p : Nat.Primes, Real.log (localR p))) := by
    have h := hsumlog.hasSum.rexp
    have heq : (Real.exp ∘ (fun p : Nat.Primes => Real.log (localR p))) = localR :=
      funext fun p => Real.exp_log (hpos p)
    rwa [heq] at h
  have hℂ2 : HasProd (fun p : Nat.Primes => ((localR p : ℝ) : ℂ))
      ((Real.exp (∑' p : Nat.Primes, Real.log (localR p)) : ℝ) : ℂ) := by
    have h := hℝ.map Complex.ofRealHom
      (by simpa using (show Continuous (fun r : ℝ => ((r : ℝ) : ℂ)) from by fun_prop))
    exact h
  have huniq := hℂ2.unique hHasProdℂ
  rw [← huniq]
  simp only [Complex.ofReal_re]
  exact Real.exp_pos _

theorem nf_pos_of_nonvanishing (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : ModularContinuationData W) {r : ℕ} {a : ℂ}
    (nf : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L r a)
    (hnv : ∀ s : ℝ, 1 < s → s ≤ 5 / 2 → M.L ((s : ℝ) : ℂ) ≠ 0) :
    0 < a.re := by
  classical
  set G : ℂ → ℂ := fun z => a + z * nf.remainder z with hG_def
  have hGcont : Continuous G :=
    continuous_const.add (continuous_id.mul nf.remainder_continuous)
  have hGreal : ∀ x : ℝ, (G ((x : ℝ) : ℂ)).im = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : G (((0 : ℝ) : ℂ)) = a := by simp [hG_def]
      rw [h0]
      exact nf_im_zero W M nf
    · have hexp := nf.expansion ((x : ℝ) : ℂ)
      have hLHS : (M.L (1 + ((x : ℝ) : ℂ))).im = 0 := by
        have e : (1 : ℂ) + ((x : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
        rw [e]
        exact modularL_real W M (1 + x)
      have him_eq := congrArg Complex.im hexp
      rw [hLHS] at him_eq
      have hpow : ((x : ℝ) : ℂ) ^ r = ((x ^ r : ℝ) : ℂ) := by simp
      rw [hpow] at him_eq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        at him_eq
      have hxr : (x : ℝ) ^ r ≠ 0 := pow_ne_zero r hx
      have h := mul_eq_zero.mp him_eq.symm
      rcases h with h | h
      · exact absurd h hxr
      · simpa [hG_def] using h
  set g : ℝ → ℝ := fun x => (G ((x : ℝ) : ℂ)).re with hg_def
  have hgcont : Continuous g := by
    have hofReal : Continuous (fun x : ℝ => ((x : ℝ) : ℂ)) := by fun_prop
    exact Complex.continuous_re.comp (hGcont.comp hofReal)
  have hgpos : ∀ x : ℝ, (3 : ℝ) / 2 < x → 0 < g x := by
    intro x hx32
    have hexp := nf.expansion ((x : ℝ) : ℂ)
    have hLHS : M.L (1 + ((x : ℝ) : ℂ)) =
        LSeries (unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))).coeff ((1 + x : ℝ) : ℂ) := by
      have e : (1 : ℂ) + ((x : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      exact M.matches_LSeries _ (by simp only [Complex.ofReal_re]; linarith)
    have hre := congrArg Complex.re hexp
    rw [hLHS] at hre
    have hposL := coeff_LSeries_pos W (Classical.choice (exists_globalMinimalModel W)) (1 + x)
      (by linarith)
    have hpow : ((x : ℝ) : ℂ) ^ r = ((x ^ r : ℝ) : ℂ) := by simp
    rw [hpow] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hxpow : (0 : ℝ) < x ^ r := pow_pos (by linarith) r
    have hpos6' : (0 : ℝ) < x ^ r * (G ((x : ℝ) : ℂ)).re := by
      show (0 : ℝ) < x ^ r * (a + ((x : ℝ) : ℂ) * nf.remainder ((x : ℝ) : ℂ)).re
      rw [← hre]
      exact hposL
    exact (mul_pos_iff_of_pos_left hxpow).mp hpos6'
  have hg2 : 0 < g 2 := hgpos 2 (by norm_num)
  have hg0 : g 0 = a.re := by simp [hg_def, hG_def]
  by_contra hneg
  have hre_neg : a.re < 0 := by
    rcases eq_or_lt_of_le (le_of_not_gt hneg) with h | h
    · exfalso
      apply nf.leading_ne_zero
      apply Complex.ext
      · simp [← h]
      · simp [nf_im_zero W M nf]
    · exact h
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g 2) := ⟨by rw [hg0]; exact hre_neg, hg2⟩
  obtain ⟨x0, hx0mem, hx0eq⟩ :=
    intermediate_value_Ioo (show (0 : ℝ) ≤ 2 by norm_num) hgcont.continuousOn hmem
  have hGx0 : G ((x0 : ℝ) : ℂ) = 0 := by
    apply Complex.ext
    · exact hx0eq
    · simp [hGreal x0]
  have hL0 : M.L (((1 + x0 : ℝ)) : ℂ) = 0 := by
    have hexp := nf.expansion ((x0 : ℝ) : ℂ)
    have e : (1 : ℂ) + ((x0 : ℝ) : ℂ) = ((1 + x0 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at hexp
    rw [hexp]
    have hG0 : a + ((x0 : ℝ) : ℂ) * nf.remainder ((x0 : ℝ) : ℂ) = 0 := hGx0
    simp [hG0]
  obtain ⟨hx0lo, hx0hi⟩ := hx0mem
  by_cases hxle : x0 ≤ (3 : ℝ) / 2
  · exact hnv (1 + x0) (by linarith) (by linarith) hL0
  · exact (ne_of_gt (hgpos x0 (lt_of_not_ge hxle))) hx0eq

theorem nf_pos_of_nonvanishing_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : ModularContinuationData W) {r : ℕ} {a : ℂ}
    (nf : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L r a)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime],
      q ∉ (Classical.choice (exists_globalMinimalModel W)).badPrimes →
      (frobeniusTraceAtPrime
        (Classical.choice (exists_globalMinimalModel W)).minimalCurve q : ℝ) ^ 2
        ≤ 4 * (q : ℝ))
    (hnv : ∀ s : ℝ, 1 < s → s ≤ 3 / 2 → M.L ((s : ℝ) : ℂ) ≠ 0) :
    0 < a.re := by
  classical
  set G : ℂ → ℂ := fun z => a + z * nf.remainder z with hG_def
  have hGcont : Continuous G :=
    continuous_const.add (continuous_id.mul nf.remainder_continuous)
  have hGreal : ∀ x : ℝ, (G ((x : ℝ) : ℂ)).im = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : G (((0 : ℝ) : ℂ)) = a := by simp [hG_def]
      rw [h0]
      exact nf_im_zero W M nf
    · have hexp := nf.expansion ((x : ℝ) : ℂ)
      have hLHS : (M.L (1 + ((x : ℝ) : ℂ))).im = 0 := by
        have e : (1 : ℂ) + ((x : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
        rw [e]
        exact modularL_real W M (1 + x)
      have him_eq := congrArg Complex.im hexp
      rw [hLHS] at him_eq
      have hpow : ((x : ℝ) : ℂ) ^ r = ((x ^ r : ℝ) : ℂ) := by simp
      rw [hpow] at him_eq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        at him_eq
      have hxr : (x : ℝ) ^ r ≠ 0 := pow_ne_zero r hx
      have h := mul_eq_zero.mp him_eq.symm
      rcases h with h | h
      · exact absurd h hxr
      · simpa [hG_def] using h
  set g : ℝ → ℝ := fun x => (G ((x : ℝ) : ℂ)).re with hg_def
  have hgcont : Continuous g := by
    have hofReal : Continuous (fun x : ℝ => ((x : ℝ) : ℂ)) := by fun_prop
    exact Complex.continuous_re.comp (hGcont.comp hofReal)
  have hgpos : ∀ x : ℝ, (1 : ℝ) / 2 < x → 0 < g x := by
    intro x hx12
    have hexp := nf.expansion ((x : ℝ) : ℂ)
    have hLHS : M.L (1 + ((x : ℝ) : ℂ)) =
        LSeries (unconditionalHasseWeilDirichlet W
          (Classical.choice (exists_globalMinimalModel W))).coeff ((1 + x : ℝ) : ℂ) := by
      have e : (1 : ℂ) + ((x : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      exact M.matches_LSeries _ (by simp only [Complex.ofReal_re]; linarith)
    have hre := congrArg Complex.re hexp
    rw [hLHS] at hre
    have hposL := coeff_LSeries_pos_of_hasse W
      (Classical.choice (exists_globalMinimalModel W)) (1 + x)
      (by linarith) hhasse
    have hpow : ((x : ℝ) : ℂ) ^ r = ((x ^ r : ℝ) : ℂ) := by simp
    rw [hpow] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hxpow : (0 : ℝ) < x ^ r := pow_pos (by linarith) r
    have hpos6' : (0 : ℝ) < x ^ r * (G ((x : ℝ) : ℂ)).re := by
      show (0 : ℝ) < x ^ r * (a + ((x : ℝ) : ℂ) * nf.remainder ((x : ℝ) : ℂ)).re
      rw [← hre]
      exact hposL
    exact (mul_pos_iff_of_pos_left hxpow).mp hpos6'
  have hg2 : 0 < g 2 := hgpos 2 (by norm_num)
  have hg0 : g 0 = a.re := by simp [hg_def, hG_def]
  by_contra hneg
  have hre_neg : a.re < 0 := by
    rcases eq_or_lt_of_le (le_of_not_gt hneg) with h | h
    · exfalso
      apply nf.leading_ne_zero
      apply Complex.ext
      · simp [← h]
      · simp [nf_im_zero W M nf]
    · exact h
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g 2) := ⟨by rw [hg0]; exact hre_neg, hg2⟩
  obtain ⟨x0, hx0mem, hx0eq⟩ :=
    intermediate_value_Ioo (show (0 : ℝ) ≤ 2 by norm_num) hgcont.continuousOn hmem
  have hGx0 : G ((x0 : ℝ) : ℂ) = 0 := by
    apply Complex.ext
    · exact hx0eq
    · simp [hGreal x0]
  have hL0 : M.L (((1 + x0 : ℝ)) : ℂ) = 0 := by
    have hexp := nf.expansion ((x0 : ℝ) : ℂ)
    have e : (1 : ℂ) + ((x0 : ℝ) : ℂ) = ((1 + x0 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at hexp
    rw [hexp]
    have hG0 : a + ((x0 : ℝ) : ℂ) * nf.remainder ((x0 : ℝ) : ℂ) = 0 := hGx0
    simp [hG0]
  obtain ⟨hx0lo, hx0hi⟩ := hx0mem
  by_cases hxle : x0 ≤ (1 : ℝ) / 2
  · exact hnv (1 + x0) (by linarith) (by linarith) hL0
  · exact (ne_of_gt (hgpos x0 (lt_of_not_ge hxle))) hx0eq

/- Nonvanishing input: nonvanishing of `M.L` at real points in `(1, 5/2]` is
   carried as an explicit hypothesis (`hnv`) below; no axiom is asserted for
   it. Positivity for arguments `> 5/2` is proved above via the Euler product
   (`coeff_LSeries_pos`). -/

/-- Positivity of the leading coefficient from the nonvanishing hypothesis
    `hnv`, by sign propagation from Euler-product positivity for `s > 5/2`. -/
theorem positivityRow_proved (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : ModularContinuationData W) {r : ℕ} {a : ℂ}
    (nf : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L r a)
    (hnv : ∀ s : ℝ, 1 < s → s ≤ 5 / 2 → M.L ((s : ℝ) : ℂ) ≠ 0) :
    0 < a.re :=
  nf_pos_of_nonvanishing W M nf hnv

/-- Positivity of the leading coefficient under the Hasse bound at good
    primes, from the nonvanishing hypothesis `hnv` on `(1, 3/2]`, by sign
    propagation from Euler-product positivity for `s > 3/2`. -/
theorem positivityRow_proved_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : ModularContinuationData W) {r : ℕ} {a : ℂ}
    (nf : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L r a)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime],
      q ∉ (Classical.choice (exists_globalMinimalModel W)).badPrimes →
      (frobeniusTraceAtPrime
        (Classical.choice (exists_globalMinimalModel W)).minimalCurve q : ℝ) ^ 2
        ≤ 4 * (q : ℝ))
    (hnv : ∀ s : ℝ, 1 < s → s ≤ 3 / 2 → M.L ((s : ℝ) : ℂ) ≠ 0) :
    0 < a.re :=
  nf_pos_of_nonvanishing_of_hasse W M nf hhasse hnv

/-- Full universal data assembled from the refined rows. -/
noncomputable def universalDataOfRows (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hcont : Nonempty (ModularContinuationData W))
    (hnv : ∀ (M : ModularContinuationData W) (s : ℝ),
      1 < s → s ≤ 5 / 2 → M.L ((s : ℝ) : ℂ) ≠ 0) :
    UniversalBSDCurveData W := by
  classical
  let basis := Classical.choose (freeBasisRow_proved W)
  let hgen := (Classical.choose_spec (freeBasisRow_proved W)).1
  let hgram := (Classical.choose_spec (freeBasisRow_proved W)).2
  let tower := Classical.choice (generalSelmerTowerRow_proved W)
  let a := Classical.choose (generalLeadingTermRow_proved W hcont)
  let nf := Classical.choice (Classical.choose_spec (generalLeadingTermRow_proved W hcont))
  set M := Classical.choice hcont with hM_def
  have hLeq : Millennium.BSD.LFunction W = M.L := by
    unfold Millennium.BSD.LFunction BSDResolution.continuedLFunction
    rw [dif_pos hcont]
  have nf_M : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L
      (Millennium.BSD.ellipticRank W) a := by
    rw [← hLeq]; exact nf
  have him : a.im = 0 := nf_im_zero W M nf_M
  have hpos : 0 < a.re := positivityRow_proved W M nf_M (hnv M)
  let periodData := Classical.choose (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him)
  let shaData := Classical.choose (Classical.choose_spec (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him))
  let tamagawaData := Classical.choose (Classical.choose_spec (Classical.choose_spec (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him)))
  let hlead := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him)))
  exact ⟨2, Millennium.BSD.ellipticRank W, tower, basis, hgen, hgram,
    periodData, shaData, tamagawaData, a, nf, hlead⟩

/-- Under the Hasse bound at good primes, the continued L-function is
    nonzero at real points above `3/2`, from Euler-product positivity and
    agreement with the Dirichlet series there. -/
theorem modularL_ne_zero_of_gt_three_halves_of_hasse
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (M : ModularContinuationData W)
    (hhasse : ∀ (q : ℕ) [Fact q.Prime],
      q ∉ (Classical.choice (exists_globalMinimalModel W)).badPrimes →
      (frobeniusTraceAtPrime
        (Classical.choice (exists_globalMinimalModel W)).minimalCurve q : ℝ) ^ 2
        ≤ 4 * (q : ℝ))
    {s : ℝ} (hs : (3 : ℝ) / 2 < s) :
    M.L ((s : ℝ) : ℂ) ≠ 0 := by
  classical
  have hpos := coeff_LSeries_pos_of_hasse W
    (Classical.choice (exists_globalMinimalModel W)) s hs hhasse
  have hm := M.matches_LSeries ((s : ℝ) : ℂ) (by
    simp only [Complex.ofReal_re]; linarith)
  rw [hm]
  intro h0
  rw [h0] at hpos
  simp at hpos

/-- Full universal data assembled from the refined rows, with the
    nonvanishing hypothesis narrowed to `(1, 3/2]` under the Hasse bound
    at good primes. -/
noncomputable def universalDataOfRows_of_hasse (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hcont : Nonempty (ModularContinuationData W))
    (hhasse : ∀ (q : ℕ) [Fact q.Prime],
      q ∉ (Classical.choice (exists_globalMinimalModel W)).badPrimes →
      (frobeniusTraceAtPrime
        (Classical.choice (exists_globalMinimalModel W)).minimalCurve q : ℝ) ^ 2
        ≤ 4 * (q : ℝ))
    (hnv : ∀ (M : ModularContinuationData W) (s : ℝ),
      1 < s → s ≤ 3 / 2 → M.L ((s : ℝ) : ℂ) ≠ 0) :
    UniversalBSDCurveData W := by
  classical
  let basis := Classical.choose (freeBasisRow_proved W)
  let hgen := (Classical.choose_spec (freeBasisRow_proved W)).1
  let hgram := (Classical.choose_spec (freeBasisRow_proved W)).2
  let tower := Classical.choice (generalSelmerTowerRow_proved W)
  let a := Classical.choose (generalLeadingTermRow_proved W hcont)
  let nf := Classical.choice (Classical.choose_spec (generalLeadingTermRow_proved W hcont))
  set M := Classical.choice hcont with hM_def
  have hLeq : Millennium.BSD.LFunction W = M.L := by
    unfold Millennium.BSD.LFunction BSDResolution.continuedLFunction
    rw [dif_pos hcont]
  have nf_M : EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W)) M.L
      (Millennium.BSD.ellipticRank W) a := by
    rw [← hLeq]; exact nf
  have him : a.im = 0 := nf_im_zero W M nf_M
  have hpos : 0 < a.re := positivityRow_proved_of_hasse W M nf_M hhasse (hnv M)
  let periodData := Classical.choose (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him)
  let shaData := Classical.choose (Classical.choose_spec (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him))
  let tamagawaData := Classical.choose (Classical.choose_spec (Classical.choose_spec (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him)))
  let hlead := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (leadingCoeffIdentity_of_pos W basis hgen hgram tower a hpos him)))
  exact ⟨2, Millennium.BSD.ellipticRank W, tower, basis, hgen, hgram,
    periodData, shaData, tamagawaData, a, nf, hlead⟩

theorem unconditional_rank_from_dual_frame_rows :
    Millennium.BSD.BSDRankConjecture :=
  Millennium.BSD_Witness.bsd_rank_proved

theorem unconditional_full_from_dual_frame_rows :
    Millennium.BSD.BSDFullConjecture := by
  intro W inst
  exact ⟨Millennium.BSD_Witness.bsd_rank_proved W, bsd_sha_finite W⟩

#print axioms unconditional_rank_from_dual_frame_rows
#print axioms unconditional_full_from_dual_frame_rows

end Imscribing.Millennium.BSDDualFrameClosure
