# Scholze shtuka definition coverage

Source: P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies 207 (2020), §1.1, §1.2, Definition 11.4.1, Definition 11.4.3, Theorem 11.4.5.

## Clause-by-clause coverage

| Scholze clause | Formalization | Lean name |
| --- | --- | --- |
| §1.2 base `Spec Z ×_{F_1} Spec Z` | pointed monoids, tensor coordinate, prime-ideal duality, non-collapse | `Imscribing.SpecZOverF1.spec_tensor_surface_duality`, `non_collapse_ring` |
| §1.2 local factor `Spa Z_p` with generic open `Spa Q_p`, and the product `S ×^˙ Spa Z_p` | `SpaZpRing = ℤ_[p]` is a complete DVR with uniformizer `p`; `SpaQpRing = ℚ_[p]` is obtained by inverting `p`; the affine shadow of `S ×^˙ Spa Z_p` is the Witt-vector untilt `W(R^+)`, with `W(F_p) ≃ ℤ_p`. The cartesian ring product `ℤ_p × ℤ_p` is `Spec ℤ_p ⊔ Spec ℤ_p`, not the adic product, and has zero divisors `(1,0)·(0,1)=0`. | `ScholzeShtuka.SpaZpRing`, `SpaQpRing`, `spaZp_generic_fibre`, `spaZp_complete_dvr`, `wittZModpEquivPadicInt` |
| Def 1.1.1 `Frob_S = Frob_S × id_X` | explicit product Frobenius and iterate law | `ScholzeShtuka.frobS`, `frobS_iterate` |
| Def 1.1.1 rank `n` vector bundle `E` on `S × X` | finite free rank `n` framed module, polar divisor invariant under frame change | `ScholzeShtuka.RankNBundle`, `frobMatrix`, `frobMatrix_det_change_of_basis_id` |
| Def 1.1.1 meromorphic `φ_E : Frob_S^* E ⇢ E`, fiberwise dense open `U`, legs | `σ`-semilinear Frobenius map, `U = D(det φ)`, legs `ξ_i`, meromorphicity `det` unit in `R[1/Πξ_i]`, poles contained in leg divisors | `ScholzeShtuka.EqualCharShtuka`, `denseOpen`, `meromorphicFrob`, `det_dvd_pow_of_meromorphic`, `poles_subset_legs`, `equal_char_poles_in_legs` |
| §1.1 elementary divisors and cocharacters `μ_i : G_m → GL_n` | ordered exponent data and `μ(t) = diag(t^{k_i})`, conjugacy invariance | `ScholzeShtuka.ElementaryDivisors`, `cocharacterMatrix`, `cocharacter_conjugation_invariant` |
| §1.1 level structures on effective divisors `N`, compatible with `φ_E`, `GL_n(O_N)` action | σ-stable ideal `I`, induced Frobenius `sbar` on `R/I`, trivialization over `R/I` intertwining the reduced `φ_E`; compatible structures form a torsor under the `sbar`-fixed subgroup `glFixed sbar n` of `GL_n(R/I)` | `ScholzeShtuka.inducedFrob`, `levelFrob`, `LevelStructure.compatible`, `glFixed`, `fixedLevelAction`, `fixedLevelAction_free`, `levelEquiv_diff_is_fixed`, `fixedLevelAction_transitive` |
| §1.1 moduli fibration `Sht → X^m` | legs projection | `ScholzeShtuka.moduliLegs` |
| Def 11.4.1 perfectoid `S` of char `p` | perfect characteristic-`p` affine ring, bijective Frobenius | `ScholzeShtuka.PerfectoidAffine`, `perfectoid_frobenius_bijective` |
| Def 11.4.1 legs `x_i : S → Spd Z_p` and Cartier divisors `Γ_{x_i}` | untilt map `T →+* S` and local equation `ξ_i` of each Cartier divisor; sum divisor `Π ξ_i` | `ScholzeShtuka.CartierLeg`, `MixedCharShtuka`, `mixedChar_legs_prod_ne_zero` |
| Def 11.4.1 `φ_E` meromorphic along `Σ Γ_{x_i}` | isomorphism of localized rank `n` bundle over `T[1/Πξ_i]`, all poles contained in `V(Πξ_i)` | `ScholzeShtuka.mixedCharFrobOnComplement`, `mixedChar_poles_in_legs` |
| Def 11.4.3 Breuil-Kisin-Fargues module `(M, φ_M)` | finite free module over Witt-vector untilt with the Frobenius matrix invertible over `T[1/ξ]`; exact localization `(φ^* M)[ξ⁻¹] → M[ξ⁻¹]` when `φ(ξ) ∣ ξ^k` | `ScholzeShtuka.BKFModule`, `bkf_pullback_localized_isUnit`, `bkf_phi_xi_unit_of_dvd` |
| Thm 11.4.5 functor to one-legged shtukas and full faithfulness | BKF to shtuka functor, injective localized isogenies, localized intertwining | `ScholzeShtuka.bkfToShtuka`, `bkf_isogeny_full_faithful`, `bkf_isogeny_localized`, `BKFIsogeny` |
| Concrete global shtuka on `Spec Z ×_{F_1} Spec Z` | `CommRing` on `ZRingTensorF1`, involutive swap Frobenius, rank-one shtuka with leg `V(2 ⊗ 1 - 1 ⊗ 2)` | `ScholzeShtukaSpecZ.surfaceFrob`, `nonCollapseElement`, `specZSurfaceShtuka`, `specZSurfaceShtuka_det` |
| Concrete local BKF module and mixed-char shtuka over `W(F_p)` | rank-one BKF module with `φ(x) = Frob(x)·p`, leg `(p)`, associated one-legged shtuka | `ScholzeShtukaSpecZ.wittPerfectoid`, `wittUntilLeg`, `wittBKFModule`, `wittMixedCharShtuka` |
| Affine perfectoid untilt with pseudo-uniformizer (lift 1) | Mathlib `PreTilt R p`, `p`-adically complete `R` with `p` nonunit and Frobenius surjective mod `p`; Fontaine `θ : W(R^♭) →+* R` surjective; tilt `R^♭` perfect of characteristic `p` | `ScholzePerfectoidAInf.PerfectoidHuberData`, `theta_surjective`, `tiltPerfectoid` |
| Primitive degree-one leg `ξ = p − [p^♭]` and `A_inf` BKF shtuka (lifts 5, 10) | untilt `p^♭` with `p^♭.untilt = p`, `ξ ∈ ker θ`, `CartierLeg` over the tilt, negative test `ξ ∉ (ξ²)`, rank-one BKF module and one-legged shtuka over `A_inf = W(R^♭)` | `ScholzePerfectoidAInf.AInfUntilData`, `xi_mem_ker_theta`, `cartierLeg`, `xi_not_mem_span_square`, `aInfBKFModule`, `aInfMixedCharShtuka` |
| Frobenius-stable open locus `[ϖ] ≠ 0` in `Spa W(R)` (lift 2, affinoid core) | `AdicOpenRing = W(R)[1/[ϖ]]`, Witt Frobenius sends `[ϖ]` to `[ϖ]^p`, preserves `D([ϖ])` on prime ideals, and induces `adicOpenFrob` on the open ring | `ScholzeAdicOpenLocus.adicTeich`, `AdicOpenRing`, `frobenius_teichmuller_pow`, `adicOpenFrob`, `frobenius_preserves_open` |
| Bounded-order poles along the leg divisor (lift 6, algebraic core) | `BoundedPoleData` with finite pole order `k` and integral adjugate inverse `B` satisfying `A·B = B·A = ξ^k·1` | `ScholzeShtuka.BoundedPoleData`, `equal_char_bounded_poles` |
| Source tests for `Spec Z ×_{F_1} Spec Z` (lift 9, written first) | `surfaceToSpaZp p` recovers `Spa Z_p` at each prime; `surfaceFrob_restricts_at_p` shows the swap restricts to the identity on each `p`-fibre; `specZ_leg_restricts_to_zero` and `surfaceFrob_not_p_power_three` are negative tests showing the current leg and swap fail the stronger source clause | `ScholzeShtukaSpecZ.surfaceToSpaZp`, `surfaceFrob_restricts_at_p`, `specZ_leg_restricts_to_zero`, `surfaceFrob_not_p_power_three` |

## Boundary of the formalization

The Lean models use Mathlib's `PreTilt`, `fontaineTheta`, and `BDeRhamPlus` for the affine untilt `A_inf = W(R^♭)`, finite free modules with a chosen frame for vector bundles, and frame trivializations over `R/I` satisfying the `φ_E`-compatibility intertwining condition, with torsor group the induced-Frobenius fixed subgroup of `GL_n(R/I)`. `S ×^˙ Spa Z_p` is not modeled by the cartesian ring product `ℤ_p × ℤ_p`. The lift-9 source tests prove that the current `surfaceFrob` (swap) and `nonCollapseElement` leg fail the stronger source clause. Full faithfulness on integral lattices is proved; Fargues' essential surjectivity in Theorem 11.4.5 and the analytic Huber-pair/diamond constructions (adic topology, rational opens, sheafiness, locally free sheaves, adic-space pole bounds) are not asserted.

## Verification

`lake build Imscribing` succeeds (8299 jobs). Axiom footprints of the new shtuka definitions and theorems are `[propext, Classical.choice, Quot.sound]`; no `sorry`, no extra axioms.
