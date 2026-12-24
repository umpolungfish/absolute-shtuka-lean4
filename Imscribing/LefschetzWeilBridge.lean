import Imscribing.SpecZOverF1Trilattice
import Imscribing.LefschetzZeta
import Init.Omega

namespace Imscribing.LefschetzWeilBridge

open Imscribing.SpecZOverF1
open Imscribing.LefschetzZeta
open PlasmaShtuka

/-! ## 1. Periodic Orbits, `p`-adic Multiplicity, and Krasner Prime Separation -/

private theorem natCast_mul_local (p m : Nat) :
    ((p * m : Nat) : Int) = (p : Int) * (m : Int) := by
  induction p with
  | zero => simp [Nat.zero_mul, Int.zero_mul]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul]
    have hcast : ((k * m + m : Nat) : Int) = ((k * m : Nat) : Int) + (m : Int) := by omega
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, ih, hsucc, Int.add_mul, Int.one_mul]

private theorem pow_ge_base (a k : Nat) (ha : 1 ≤ a) (hk : 0 < k) : a ≤ a ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      have h1 : a ^ 1 = a := by simp
      rw [h1]
      exact Nat.le_refl a
    | succ r ih =>
      have ih' := ih (by omega)
      have h1 : 1 ≤ a ^ (r + 1) := Nat.le_trans ha ih'
      rw [Nat.pow_succ]
      calc a = 1 * a := (Nat.one_mul a).symm
        _ ≤ a ^ (r + 1) * a := Nat.mul_le_mul_right a h1

theorem orbit_norm_ge_two (γ : ClosedPeriodicOrbit) : 2 ≤ γ.norm := by
  have hp2 : 2 ≤ γ.prime := γ.isPrime.1
  exact Nat.le_trans hp2 (pow_ge_base γ.prime γ.multiplicity (by omega) γ.mult_pos)

theorem orbit_vp_self (γ : ClosedPeriodicOrbit) :
    vp γ.prime γ.norm = γ.multiplicity :=
  vp_pow γ.isPrime

private theorem pow_pos_local (p e : Nat) (hp : 0 < p) : 0 < p ^ e := by
  induction e with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hp

private theorem vp_pow_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : q ≠ p)
    (k : Nat) : vp q (p ^ k) = 0 := by
  induction k with
  | zero =>
    change vp q 1 = 0
    exact vp_one hq.1
  | succ m ih =>
    have hppos : 0 < p := by have := hp.1; omega
    have hpmpos : 0 < p ^ m := pow_pos_local p m hppos
    rw [Nat.pow_succ, vp_mul hq hpmpos hppos, ih, vp_prime_ne hq hp hne]

theorem orbit_vp_other (γ : ClosedPeriodicOrbit) {q : Nat} (hq : IsPrime q)
    (hne : q ≠ γ.prime) : vp q γ.norm = 0 :=
  vp_pow_ne γ.isPrime hq hne γ.multiplicity

theorem exists_orbit_gt (N : Nat) : ∃ γ : ClosedPeriodicOrbit, N < γ.norm := by
  rcases exists_prime_gt N with ⟨p, hlt, hp⟩
  refine ⟨⟨p, hp, 1, by decide⟩, ?_⟩
  have h1 : p ^ 1 = p := by simp
  change N < p ^ 1
  rw [h1]
  exact hlt

def orbitToAdelic (γ : ClosedPeriodicOrbit) : AdelicPlasmaNumber :=
  composeAdelicPlasma (γ.norm : Int) (by have := γ.norm_pos; omega)

theorem orbit_arakelov_balance (γ : ClosedPeriodicOrbit) :
    prodPrimesUpTo γ.norm γ.norm = γ.norm :=
  prodPrimesUpTo_eq γ.norm γ.norm_pos

private theorem orbit_dvd_norm (γ : ClosedPeriodicOrbit) : γ.prime ∣ γ.norm := by
  cases hm : γ.multiplicity with
  | zero => exfalso; have := γ.mult_pos; omega
  | succ m =>
    refine ⟨γ.prime ^ m, ?_⟩
    dsimp [ClosedPeriodicOrbit.norm]
    rw [hm, Nat.pow_succ, Nat.mul_comm]

private theorem prime_not_dvd_pow {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hne : q ≠ p) (k : Nat) : ¬ (q ∣ p ^ k) := by
  induction k with
  | zero =>
    intro hd
    rcases hd with ⟨c, hc⟩
    have hq2 := hq.1
    cases c with
    | zero => simp at hc
    | succ m =>
      have h1 : 1 ≤ m + 1 := by omega
      have hge : q ≤ q * (m + 1) := by
        calc q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * (m + 1) := Nat.mul_le_mul_left q h1
      change 1 = q * (m + 1) at hc
      omega
  | succ m ih =>
    intro hd
    rw [Nat.pow_succ] at hd
    cases prime_dvd_mul hq hd with
    | inl hpm => exact ih hpm
    | inr hqp =>
      cases hp.2 q hqp with
      | inl h1 => have := hq.1; omega
      | inr hqe => exact hne hqe

theorem orbit_krasner_vanish (γ : ClosedPeriodicOrbit) :
    krasnerReduction (.prime γ.prime γ.isPrime) (γ.norm : Int) = .zero := by
  classical
  have hdvd : SpecZPoint.memIdeal (γ.norm : Int) (.prime γ.prime γ.isPrime) := by
    rcases orbit_dvd_norm γ with ⟨c, hc⟩
    refine ⟨(c : Int), ?_⟩
    rw [← natCast_mul_local]
    exact congrArg Int.ofNat hc
  simp [krasnerReduction, hdvd]

theorem orbit_krasner_unit (γ : ClosedPeriodicOrbit) {q : Nat} (hq : IsPrime q)
    (hne : q ≠ γ.prime) :
    krasnerReduction (.prime q hq) (γ.norm : Int) = .one := by
  classical
  have hndvd : ¬ SpecZPoint.memIdeal (γ.norm : Int) (.prime q hq) := by
    rintro ⟨k, hk⟩
    have h1 : γ.norm = q * k.natAbs := by
      have h := congrArg Int.natAbs hk
      rw [Int.natAbs_mul] at h
      exact h
    exact prime_not_dvd_pow γ.isPrime hq hne γ.multiplicity ⟨k.natAbs, h1⟩
  simp [krasnerReduction, hndvd]

theorem orbit_adelicState16_support (γ : ClosedPeriodicOrbit) {q : Nat}
    (hq : IsPrime q) (hne : q ≠ γ.prime) :
    adelicState16 (orbitToAdelic γ) (.prime γ.prime γ.isPrime) ⟨0, by decide⟩ = false ∧
    adelicState16 (orbitToAdelic γ) (.prime γ.prime γ.isPrime) ⟨1, by decide⟩ = true ∧
    adelicState16 (orbitToAdelic γ) (.prime q hq) ⟨0, by decide⟩ = true ∧
    adelicState16 (orbitToAdelic γ) (.prime q hq) ⟨1, by decide⟩ = false ∧
    adelicState16 (orbitToAdelic γ) (.prime γ.prime γ.isPrime) ⟨2, by decide⟩ = true := by
  have hv := orbit_krasner_vanish γ
  have hu := orbit_krasner_unit γ hq hne
  have hpos : 0 < (γ.norm : Int) := by have := γ.norm_pos; omega
  have hsign : SignHyper.signOfInt (γ.norm : Int) = .pos := by
    dsimp [SignHyper.signOfInt]
    rw [if_neg (by omega), if_neg (by omega)]
  dsimp [adelicState16, orbitToAdelic, composeAdelicPlasma]
  rw [hv, hu, hsign]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩


/-! ## 2. Weil Spectral Square Positivity and Arithmetic-Spectral Unification -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx0 : x < 0
  · have h1 : 0 < -x := by omega
    have h2 : 0 < (-x) * (-x) := Int.mul_pos h1 h1
    rw [Int.neg_mul, Int.mul_neg] at h2
    omega
  · by_cases hxz : x = 0
    · rw [hxz]; decide
    · have h1 : 0 < x := by omega
      have h2 : 0 < x * x := Int.mul_pos h1 h1
      omega

def weilSquareSum (amp : ZetaZero → Int) : List ZetaZero → Int
  | [] => 0
  | z :: rest => amp z * amp z + weilSquareSum amp rest

theorem weilSquareSum_nonneg (amp : ZetaZero → Int) (zeros : List ZetaZero) :
    0 ≤ weilSquareSum amp zeros := by
  induction zeros with
  | nil => dsimp [weilSquareSum]; omega
  | cons z rest ih =>
    dsimp [weilSquareSum]
    have hsq := int_sq_nonneg (amp z)
    omega

def offLinePenalty (penalty : ZetaZero → Int) : List ZetaZero → Int
  | [] => 0
  | z :: rest =>
    (if z.onCriticalLine then 0 else penalty z) + offLinePenalty penalty rest

theorem offLinePenalty_zero_of_RH (penalty : ZetaZero → Int) (zeros : List ZetaZero)
    (hRH : RiemannHypothesisOn zeros) : offLinePenalty penalty zeros = 0 := by
  induction zeros with
  | nil => rfl
  | cons z rest ih =>
    have hz : z.onCriticalLine = true := hRH z (by simp)
    have hrest : RiemannHypothesisOn rest := fun w hw => hRH w (by simp [hw])
    dsimp [offLinePenalty]
    rw [if_pos hz, ih hrest]
    omega

def signedWeilTrace (amp penalty : ZetaZero → Int) (zeros : List ZetaZero) : Int :=
  weilSquareSum amp zeros - offLinePenalty penalty zeros

theorem weil_positivity_of_RH (amp penalty : ZetaZero → Int) (zeros : List ZetaZero)
    (hRH : RiemannHypothesisOn zeros) :
    0 ≤ signedWeilTrace amp penalty zeros := by
  dsimp [signedWeilTrace]
  rw [offLinePenalty_zero_of_RH penalty zeros hRH]
  have hsq := weilSquareSum_nonneg amp zeros
  omega

/-- Full bridge theorem uniting `ExactLefschetzFormula`, Arakelov balance, `AdelicPlasmaNumber`
    orbit separation, Weil positivity, Weyl CCR, and Bell Yang-Baxter braiding. -/
theorem lefschetz_weil_plasma_bridge
    (γ : ClosedPeriodicOrbit) {q : Nat} (hq : IsPrime q) (hne : q ≠ γ.prime)
    (sys : LefschetzTraceSystem) (hexact : ExactLefschetzFormula sys)
    (amp penalty : ZetaZero → Int) (hRH : RiemannHypothesisOn sys.zeros)
    (f : List Int) (k : Nat) :
    prodPrimesUpTo γ.norm γ.norm = γ.norm ∧
    vp γ.prime γ.norm = γ.multiplicity ∧
    vp q γ.norm = 0 ∧
    totalCohomologicalTrace sys.testFn sys.zeros = totalGeometricTrace sys.testFn sys.orbits ∧
    0 ≤ signedWeilTrace amp penalty sys.zeros ∧
    adelicState16 (orbitToAdelic γ) (.prime γ.prime γ.isPrime) ⟨0, by decide⟩ ≠
      adelicState16 (orbitToAdelic γ) (.prime q hq) ⟨0, by decide⟩ ∧
    polyCoeff (derivP (shiftX f)) k - polyCoeff (shiftX (derivP f)) k = polyCoeff f k ∧
    matMul8 (matMul8 bellR12 bellR23) bellR12 = matMul8 (matMul8 bellR23 bellR12) bellR23 := by
  have hsupp := orbit_adelicState16_support γ hq hne
  refine ⟨orbit_arakelov_balance γ, orbit_vp_self γ, orbit_vp_other γ hq hne,
          hexact, weil_positivity_of_RH amp penalty sys.zeros hRH, ?_, poly_ccr f k, bell_ybe⟩
  rw [hsupp.1, hsupp.2.2.1]
  decide

end Imscribing.LefschetzWeilBridge