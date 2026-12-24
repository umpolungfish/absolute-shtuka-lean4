import Mathlib
import Imscribing.Millennium.TrilatticeBSDLeadingTerm

/-!
# Trilattice BSD: Sha, Tamagawa factors, and Tate duality

This layer replaces the independent natural-number placeholders for |Sha| and
the Tamagawa numbers by arithmetic structures:

* Sha is the kernel of simultaneous localization in global and local H^1.
* Each Tamagawa number is the cardinality of the local Neron component group.
* The global Cassels--Tate pairing is packaged as a perfect alternating map
  from Sha to its character dual.

The coefficient group in the Tate pairing is explicit and should be instantiated
with Q/Z.  It is left as a parameter here so that the arithmetic construction
does not pretend the missing Galois-cohomology and quotient infrastructure is
already present in Mathlib or in this repository.

The module also derives the BSD arithmetic-volume factors from these data and
proves the logarithmic product-to-sum identity.
-/

open scoped BigOperators

universe u v w z

namespace Imscribing.Millennium.TrilatticeBSD.LeadingTerm

/--
Global and local degree-one cohomology together with all localization maps.

For an elliptic curve E/Q, the intended instantiation is
  Global = H^1(Q,E), Local v = H^1(Q_v,E).
-/
structure ShaLocalizationData
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)] where
  localization : ∀ v, Global →+ Local v

namespace ShaLocalizationData

/--
The Tate--Shafarevich subgroup: global cohomology classes that become zero
under localization at every place.
-/
def shaSubgroup
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local) : AddSubgroup Global where
  carrier := {x | ∀ v, D.localization v x = 0}
  zero_mem' := by
    intro v
    simp
  add_mem' := by
    intro x y hx hy v
    simp [hx v, hy v]
  neg_mem' := by
    intro x hx v
    simp [hx v]

/-- Membership in Sha is exactly local triviality at every place. -/
theorem mem_shaSubgroup_iff
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local) (x : Global) :
    x ∈ D.shaSubgroup ↔ ∀ v, D.localization v x = 0 :=
  Iff.rfl

end ShaLocalizationData

/--
A finiteness witness for the kernel-defined Sha group. Keeping the Fintype
explicit makes its cardinality available without postulating an unrelated
natural number.
-/
structure FiniteShaWitness
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local) where
  fintype : Fintype D.shaSubgroup

namespace FiniteShaWitness

/-- The order of Sha, computed from the finite kernel. -/
def order
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    (F : FiniteShaWitness D) : ℕ := by
  letI := F.fintype
  exact Fintype.card D.shaSubgroup

/-- Sha contains its identity class, so its finite order is positive. -/
theorem order_pos
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    (F : FiniteShaWitness D) :
    0 < F.order := by
  unfold order
  letI := F.fintype
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨0, D.shaSubgroup.zero_mem⟩⟩

end FiniteShaWitness

/--
Global Cassels--Tate duality on Sha.

characterDual sends a Sha class to its additive character on Sha. The
coefficient group is intended to be Q/Z. perfect expresses nondegeneracy
together with surjectivity onto the character dual; alternating records the
elliptic-curve alternating form.
-/
structure CasselsTatePairingData
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    (D : ShaLocalizationData Place Global Local)
    (Coeff : Type z) [AddCommGroup Coeff] where
  characterDual : D.shaSubgroup →+ (D.shaSubgroup →+ Coeff)
  alternating : ∀ x, characterDual x x = 0
  perfect : Function.Bijective characterDual

namespace CasselsTatePairingData

/-- The pairing value on two Sha classes. -/
def pairing
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    {Coeff : Type z} [AddCommGroup Coeff]
    (T : CasselsTatePairingData D Coeff)
    (x y : D.shaSubgroup) : Coeff :=
  T.characterDual x y

theorem pairing_self_eq_zero
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {D : ShaLocalizationData Place Global Local}
    {Coeff : Type z} [AddCommGroup Coeff]
    (T : CasselsTatePairingData D Coeff)
    (x : D.shaSubgroup) :
    T.pairing x x = 0 :=
  T.alternating x

end CasselsTatePairingData

/--
The local Neron component-group data from which Tamagawa numbers are counted.

For each prime p, componentGroup p is intended to be Phi_p(F_p), the rational
points of the component group of the special fiber of the Neron model. At good
primes it may be taken to be the trivial group; only badPrimes enter the BSD
product. The identification with a constructed Neron model is supplied by the
arithmetic-geometry layer above this interface.
-/
structure TamagawaData where
  badPrimes : Finset ℕ
  badPrime : ∀ p ∈ badPrimes, Nat.Prime p
  componentGroup : ℕ → Type
  componentGroup_group : ∀ p, AddCommGroup (componentGroup p)
  componentGroup_fintype : ∀ p, Fintype (componentGroup p)

namespace TamagawaData

/-- The Tamagawa number c_p = #Phi_p(F_p). -/
def tamagawaNumber (D : TamagawaData) (p : ℕ) : ℕ := by
  letI := D.componentGroup_fintype p
  exact Fintype.card (D.componentGroup p)

/-- A component group has an identity, hence its Tamagawa number is positive. -/
theorem tamagawaNumber_pos (D : TamagawaData) (p : ℕ) :
    0 < D.tamagawaNumber p := by
  unfold tamagawaNumber
  letI := D.componentGroup_group p
  letI := D.componentGroup_fintype p
  exact Fintype.card_pos_iff.mpr ⟨0⟩

/-- The finite product of the local Tamagawa numbers at bad primes. -/
def tamagawaProduct (D : TamagawaData) : ℝ :=
  ∏ p ∈ D.badPrimes, (D.tamagawaNumber p : ℝ)

/-- Positivity of the Tamagawa product. -/
theorem tamagawaProduct_pos (D : TamagawaData) :
    0 < D.tamagawaProduct := by
  unfold tamagawaProduct
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast D.tamagawaNumber_pos p

end TamagawaData

/--
A realization of the repository's Tate--Shafarevich type by the local-global
kernel, together with finiteness and Cassels--Tate duality.

identifies_with_TateShafarevich is the bridge to the existing
Millennium.BSD.TateShafarevich W type. It is deliberately a field to be
constructed from Galois cohomology, not an axiom asserting that construction.
-/
structure EllipticShaData
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)]
    (Coeff : Type z) [AddCommGroup Coeff] where
  localization : ShaLocalizationData Place Global Local
  finite : FiniteShaWitness localization
  identifies_with_TateShafarevich :
    localization.shaSubgroup ≃ Millennium.BSD.TateShafarevich W
  casselsTate : CasselsTatePairingData localization Coeff

namespace EllipticShaData

/-- The order transported from the local-global kernel. -/
def order
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) : ℕ :=
  D.finite.order

/-- The order used in BSD is positive. -/
theorem order_pos
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    0 < D.order :=
  D.finite.order_pos

/-- Finiteness transports from the kernel model to the repository's Sha type. -/
noncomputable def tateShafarevichFintype
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    Fintype (Millennium.BSD.TateShafarevich W) := by
  letI := D.finite.fintype
  exact Fintype.ofEquiv D.localization.shaSubgroup
    D.identifies_with_TateShafarevich

/-- Consequently, the repository's Tate--Shafarevich type is finite. -/
theorem tateShafarevich_finite
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    Finite (Millennium.BSD.TateShafarevich W) := by
  letI := D.tateShafarevichFintype
  infer_instance

/-- The cardinality of the repository's Sha type is exactly the kernel order. -/
theorem tateShafarevich_card_eq_order
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticShaData W Place Global Local Coeff) :
    @Fintype.card (Millennium.BSD.TateShafarevich W)
      D.tateShafarevichFintype = D.order := by
  letI := D.finite.fintype
  letI := D.tateShafarevichFintype
  calc
    Fintype.card (Millennium.BSD.TateShafarevich W) =
        Fintype.card D.localization.shaSubgroup :=
      Fintype.card_congr D.identifies_with_TateShafarevich.symm
    _ = D.finite.order := rfl
    _ = D.order := rfl

end EllipticShaData

/--
The arithmetic side of BSD for a specific elliptic curve, built out of the
height pairing, real period, kernel-defined Sha, local Neron component groups,
and rational torsion order.
-/
structure EllipticBSDArithmeticFactors
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)]
    (Coeff : Type z) [AddCommGroup Coeff] where
  heightGram :
    Matrix (Fin (Millennium.BSD.ellipticRank W))
      (Fin (Millennium.BSD.ellipticRank W)) ℝ
  heightGram_pos : heightGram.PosDef
  realPeriod : ℝ
  realPeriod_pos : 0 < realPeriod
  sha : EllipticShaData W Place Global Local Coeff
  tamagawa : TamagawaData
  torsionOrder : ℕ
  torsionOrder_pos : 0 < torsionOrder

namespace EllipticBSDArithmeticFactors

/-- Convert the geometric data to the common arithmetic-factor interface. -/
def toBSDArithmeticFactors
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) :
    BSDArithmeticFactors (Millennium.BSD.ellipticRank W) where
  heightGram := D.heightGram
  heightGram_pos := D.heightGram_pos
  realPeriod := D.realPeriod
  realPeriod_pos := D.realPeriod_pos
  shaOrder := D.sha.order
  shaOrder_pos := D.sha.order_pos
  badPrimes := D.tamagawa.badPrimes
  badPrime := D.tamagawa.badPrime
  tamagawaNumber := D.tamagawa.tamagawaNumber
  tamagawaNumber_pos := by
    intro p hp
    exact D.tamagawa.tamagawaNumber_pos p
  torsionOrder := D.torsionOrder
  torsionOrder_pos := D.torsionOrder_pos

/-- The BSD arithmetic volume computed from Sha and Neron component groups. -/
noncomputable def arithmeticVolume
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) : ℝ :=
  D.toBSDArithmeticFactors.arithmeticVolume

/-- The geometric construction retains positivity of the full arithmetic volume. -/
theorem arithmeticVolume_pos
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) :
    0 < D.arithmeticVolume :=
  D.toBSDArithmeticFactors.arithmeticVolume_pos

/--
The log-volume conservation law: multiplication of global and local arithmetic
factors becomes addition, with the torsion normalization contributing twice
with negative sign.
-/
theorem log_arithmeticVolume_decomposition
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : EllipticBSDArithmeticFactors W Place Global Local Coeff) :
    Real.log D.arithmeticVolume =
      Real.log D.realPeriod +
      Real.log D.toBSDArithmeticFactors.regulator +
      Real.log (D.sha.order : ℝ) +
      (∑ p ∈ D.tamagawa.badPrimes,
        Real.log (D.tamagawa.tamagawaNumber p : ℝ)) -
      2 * Real.log (D.torsionOrder : ℝ) := by
  let A := D.toBSDArithmeticFactors
  have hPeriod : A.realPeriod ≠ 0 := ne_of_gt A.realPeriod_pos
  have hReg : A.regulator ≠ 0 := ne_of_gt A.regulator_pos
  have hSha : (A.shaOrder : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt A.shaOrder_pos
  have hTamagawa : A.tamagawaProduct ≠ 0 :=
    ne_of_gt A.tamagawaProduct_pos
  have hTorsion : (A.torsionOrder : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt A.torsionOrder_pos
  have hNumerator :
      A.realPeriod * A.regulator * (A.shaOrder : ℝ) *
        A.tamagawaProduct ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hPeriod hReg) hSha) hTamagawa
  have hDenominator : (A.torsionOrder : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hTorsion
  change Real.log A.arithmeticVolume = _
  unfold BSDArithmeticFactors.arithmeticVolume
  rw [Real.log_div hNumerator hDenominator]
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hPeriod hReg) hSha) hTamagawa]
  rw [Real.log_mul (mul_ne_zero hPeriod hReg) hSha]
  rw [Real.log_mul hPeriod hReg]
  rw [BSDArithmeticFactors.tamagawaProduct]
  rw [Real.log_prod (s := A.badPrimes)
    (f := fun p => (A.tamagawaNumber p : ℝ))
    (by
      intro p hp
      dsimp only
      exact_mod_cast (A.tamagawaNumber_pos p hp).ne')]
  rw [Real.log_pow]
  simp [A, arithmeticVolume, toBSDArithmeticFactors]

end EllipticBSDArithmeticFactors

/--
A fully geometric re-entry datum: rank/vanishing-order and leading-coefficient
identities share the Sha, Tate-pairing, and Tamagawa data that define its
arithmetic volume.
-/
structure BSDGeometricReentrantData
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Place : Type u) (Global : Type v) [AddCommGroup Global]
    (Local : Place → Type w) [∀ v, AddCommGroup (Local v)]
    (Coeff : Type z) [AddCommGroup Coeff] where
  arithmetic : EllipticBSDArithmeticFactors W Place Global Local Coeff
  analytic :
    AnalyticLeadingTerm (Millennium.BSD.LFunction W) (1 : ℂ)
      (Millennium.BSD.analyticRank W)
  rank_identity :
    Millennium.BSD.ellipticRank W = Millennium.BSD.analyticRank W
  leading_coefficient_identity :
    analytic.leadingCoefficient =
      Complex.ofReal arithmetic.arithmeticVolume


namespace BSDGeometricReentrantData

/-- Convert a geometric re-entry datum into the repository's `BSDReentrantData` interface. -/
def toBSDReentrantData
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : BSDGeometricReentrantData W Place Global Local Coeff) :
    BSDReentrantData W where
  arithmetic := D.arithmetic.toBSDArithmeticFactors
  analytic := D.analytic
  rank_identity := D.rank_identity
  leading_coefficient_identity := D.leading_coefficient_identity

/-- Extract `Millennium.BSD.BSDRankCertificate W` directly from the geometric re-entry datum. -/
theorem bsdRankCertificate
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : BSDGeometricReentrantData W Place Global Local Coeff) :
    Millennium.BSD.BSDRankCertificate W :=
  D.rank_identity

/-- Extract `Finite (Millennium.BSD.TateShafarevich W)` from the geometric re-entry datum. -/
theorem tateShafarevich_finite
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : BSDGeometricReentrantData W Place Global Local Coeff) :
    Finite (Millennium.BSD.TateShafarevich W) :=
  D.arithmetic.sha.tateShafarevich_finite

end BSDGeometricReentrantData

end Imscribing.Millennium.TrilatticeBSD.LeadingTerm
