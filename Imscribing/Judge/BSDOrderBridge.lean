-- Judge/BSDOrderBridge.lean
import BSD.BSDBridge
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

namespace Judge.BSDOrderBridge

open Complex Filter Topology Judge.BSDBridge

/-- Bridges `Judge.BSDBridge.HasOrderAndLeading L z₀ r c` directly to the punctured
    Laurent limit `Tendsto (fun z => L z / (z - z₀) ^ r) (𝓝[≠] z₀) (𝓝 c)`. -/
theorem hasOrderAndLeading_tendsto {L : ℂ → ℂ} {z₀ : ℂ} {r : ℕ} {c : ℂ}
    (h : HasOrderAndLeading L z₀ r c) :
    Tendsto (fun z => L z / (z - z₀) ^ r) (𝓝[≠] z₀) (𝓝 c) := by
  rcases h with ⟨g, hg, hval, _, hev⟩
  have hcont : Tendsto g (𝓝[≠] z₀) (𝓝 c) := by
    rw [← hval]
    exact hg.continuousAt.continuousWithinAt
  have heq : (fun z => L z / (z - z₀) ^ r) =ᶠ[𝓝[≠] z₀] g := by
    have hmem : {z₀}ᶜ ∈ 𝓝[≠] z₀ := self_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds hev, hmem] with z hzL hz_ne
    have hpow : (z - z₀) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hz_ne)
    rw [hzL, mul_div_cancel_left₀ _ hpow]
  exact hcont.congr' heq.symm

/-- Bridges `Judge.BSDBridge.HasOrderAndLeading L z₀ r c` directly to Mathlib's
    `meromorphicOrderAt L z₀ = (r : ℤ)` and `meromorphicTrailingCoeffAt L z₀ = c`
    (the exact fields of `FormalConjectures/Millennium/BSD.lean`). -/
theorem hasOrderAndLeading_meromorphic {L : ℂ → ℂ} {z₀ : ℂ} {r : ℕ} {c : ℂ}
    (h : HasOrderAndLeading L z₀ r c) :
    meromorphicOrderAt L z₀ = (r : ℤ) ∧ meromorphicTrailingCoeffAt L z₀ = c := by
  rcases h with ⟨g, hg, hval, hne, hev⟩
  have hm : MeromorphicAt L z₀ := by
    refine ((meromorphicAt_id.sub meromorphicAt_const).pow r).mul hg.meromorphicAt |>.congr ?_
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    exact hz.symm
  have hord : meromorphicOrderAt L z₀ = (r : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hm]
    refine ⟨g, hg, by rw [hval]; exact hne, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    simpa [zpow_natCast, smul_eq_mul] using hz
  refine ⟨hord, ?_⟩
  have hlim : Tendsto (fun z => (z - z₀) ^ (-(r : ℤ)) • L z) (𝓝[≠] z₀) (𝓝 c) := by
    have h0 := hasOrderAndLeading_tendsto ⟨g, hg, hval, hne, hev⟩
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    rw [zpow_neg, zpow_natCast, smul_eq_mul, inv_mul_eq_div]
  have ht := hm.tendsto_nhds_meromorphicTrailingCoeffAt hord
  exact tendsto_nhds_unique ht hlim

#print axioms hasOrderAndLeading_tendsto
#print axioms hasOrderAndLeading_meromorphic

end Judge.BSDOrderBridge