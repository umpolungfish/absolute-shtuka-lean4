import Imscribing.Shtuka.AbsoluteShtukaSpecZ

/-!
# Čech gauge for the displayed Spec-ℤ transition matrix

The transition matrix in `AbsoluteShtukaSpecZ` is unipotent.  This file does
more than show that it is invertible: it constructs gauge parameters on the
individual principal-open localizations `D(p)` and `D(q)`, maps them to the
overlap localization `D(pq)`, and proves the exact factorization

    U(1/(pq)) = U(-g_p) * U(g_q).

The gauges are the Bézout fractions `g_p = -gcdB(p,q)/p` and
`g_q = gcdA(p,q)/q`.  Thus the displayed cocycle is a Čech coboundary for
this two-open cover.  In particular its nonidentity as a matrix is not a
proof that it defines a nontrivial vector bundle.
-/

noncomputable section

namespace AbsoluteShtukaSpecZ.CechGauge

abbrev AwayP (cov : CoprimeOpenCover) := Localization.Away (cov.p : ℤ)
abbrev AwayQ (cov : CoprimeOpenCover) := Localization.Away (cov.q : ℤ)

/-- Restriction from the `D(p)` chart to the overlap `D(pq)`. -/
noncomputable def pToOverlap (cov : CoprimeOpenCover) :
    AwayP cov →+* OverlapRing cov :=
  IsLocalization.Away.awayToAwayRight (R := ℤ) (S := AwayP cov)
    (P := OverlapRing cov) (cov.p : ℤ) (cov.q : ℤ)

/-- Restriction from the `D(q)` chart to the overlap `D(pq)`. -/
noncomputable def qToOverlap (cov : CoprimeOpenCover) :
    AwayQ cov →+* OverlapRing cov :=
  IsLocalization.Away.awayToAwayLeft (R := ℤ) (S := AwayQ cov)
    (P := OverlapRing cov) (cov.q : ℤ) (cov.p : ℤ)

@[simp] theorem pToOverlap_algebraMap (cov : CoprimeOpenCover) (z : ℤ) :
    pToOverlap cov (algebraMap ℤ (AwayP cov) z) =
      algebraMap ℤ (OverlapRing cov) z := by
  exact IsLocalization.Away.awayToAwayRight_eq (R := ℤ) (S := AwayP cov)
    (P := OverlapRing cov) (cov.p : ℤ) (cov.q : ℤ) z

@[simp] theorem qToOverlap_algebraMap (cov : CoprimeOpenCover) (z : ℤ) :
    qToOverlap cov (algebraMap ℤ (AwayQ cov) z) =
      algebraMap ℤ (OverlapRing cov) z := by
  exact IsLocalization.Away.awayToAwayLeft_eq (R := ℤ) (S := AwayQ cov)
    (P := OverlapRing cov) (cov.q : ℤ) (cov.p : ℤ) z

/-- The `p`-inverse on the overlap, written using the `q`-chart denominator. -/
theorem pToOverlap_invSelf (cov : CoprimeOpenCover) :
    pToOverlap cov (IsLocalization.Away.invSelf (cov.p : ℤ)) =
      algebraMap ℤ (OverlapRing cov) (cov.q : ℤ) * invPQ cov := by
  let P : OverlapRing cov := algebraMap ℤ (OverlapRing cov) (cov.p : ℤ)
  have hpUnit : IsUnit P :=
    IsLocalization.Away.isUnit_of_dvd (R := ℤ) (S := OverlapRing cov)
      (x := (cov.p : ℤ) * (cov.q : ℤ)) (show (cov.p : ℤ) ∣
        (cov.p : ℤ) * (cov.q : ℤ) from ⟨cov.q, rfl⟩)
  have h₁ : P * pToOverlap cov
      (IsLocalization.Away.invSelf (cov.p : ℤ)) = 1 := by
    have h := congrArg (pToOverlap cov)
      (IsLocalization.Away.mul_invSelf (R := ℤ) (S := AwayP cov) (cov.p : ℤ))
    simpa [P] using h
  have h₂ : P * (algebraMap ℤ (OverlapRing cov) (cov.q : ℤ) * invPQ cov) = 1 := by
    calc
      P * (algebraMap ℤ (OverlapRing cov) (cov.q : ℤ) * invPQ cov) =
          algebraMap ℤ (OverlapRing cov)
            ((cov.p : ℤ) * (cov.q : ℤ)) * invPQ cov := by
              simp only [P, ← map_mul]
              ring
      _ = 1 := IsLocalization.Away.mul_invSelf
        (R := ℤ) (S := OverlapRing cov)
        ((cov.p : ℤ) * (cov.q : ℤ))
  exact (IsUnit.mul_left_inj hpUnit).mp (h₁.trans h₂.symm)

/-- The `q`-inverse on the overlap, written using the `p`-chart denominator. -/
theorem qToOverlap_invSelf (cov : CoprimeOpenCover) :
    qToOverlap cov (IsLocalization.Away.invSelf (cov.q : ℤ)) =
      algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) * invPQ cov := by
  let Q : OverlapRing cov := algebraMap ℤ (OverlapRing cov) (cov.q : ℤ)
  have hqUnit : IsUnit Q :=
    IsLocalization.Away.isUnit_of_dvd (R := ℤ) (S := OverlapRing cov)
      (x := (cov.p : ℤ) * (cov.q : ℤ)) (show (cov.q : ℤ) ∣
        (cov.p : ℤ) * (cov.q : ℤ) from ⟨cov.p, by ring⟩)
  have h₁ : Q * qToOverlap cov
      (IsLocalization.Away.invSelf (cov.q : ℤ)) = 1 := by
    have h := congrArg (qToOverlap cov)
      (IsLocalization.Away.mul_invSelf (R := ℤ) (S := AwayQ cov) (cov.q : ℤ))
    simpa [Q] using h
  have h₂ : Q * (algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) * invPQ cov) = 1 := by
    calc
      Q * (algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) * invPQ cov) =
          algebraMap ℤ (OverlapRing cov)
            ((cov.q : ℤ) * (cov.p : ℤ)) * invPQ cov := by
              simp only [Q, ← map_mul]
      _ = algebraMap ℤ (OverlapRing cov)
            ((cov.p : ℤ) * (cov.q : ℤ)) * invPQ cov := by
              rw [mul_comm (cov.q : ℤ) (cov.p : ℤ)]
      _ = 1 := IsLocalization.Away.mul_invSelf
        (R := ℤ) (S := OverlapRing cov)
        ((cov.p : ℤ) * (cov.q : ℤ))
  exact (IsUnit.mul_left_inj hqUnit).mp (h₁.trans h₂.symm)

/-- Bézout gauge on the `D(p)` chart. -/
noncomputable def gaugeP (cov : CoprimeOpenCover) : AwayP cov :=
  -(algebraMap ℤ (AwayP cov) (Nat.gcdB cov.p cov.q)) *
    IsLocalization.Away.invSelf (cov.p : ℤ)

/-- Bézout gauge on the `D(q)` chart. -/
noncomputable def gaugeQ (cov : CoprimeOpenCover) : AwayQ cov :=
  algebraMap ℤ (AwayQ cov) (Nat.gcdA cov.p cov.q) *
    IsLocalization.Away.invSelf (cov.q : ℤ)

/-- Images of the two local gauge parameters in the overlap ring. -/
noncomputable def gaugePOnOverlap (cov : CoprimeOpenCover) : OverlapRing cov :=
  pToOverlap cov (gaugeP cov)

noncomputable def gaugeQOnOverlap (cov : CoprimeOpenCover) : OverlapRing cov :=
  qToOverlap cov (gaugeQ cov)

/-- The overlap difference of the local Bézout gauges is exactly `1/(pq)`. -/
theorem gaugeQ_sub_gaugeP (cov : CoprimeOpenCover) :
    gaugeQOnOverlap cov - gaugePOnOverlap cov = invPQ cov := by
  have hcop : Nat.Coprime cov.p cov.q :=
    (Nat.coprime_primes cov.hp cov.hq).mpr cov.hne
  have hbez : (1 : ℤ) = (cov.p : ℤ) * Nat.gcdA cov.p cov.q +
      (cov.q : ℤ) * Nat.gcdB cov.p cov.q := by
    have h := Nat.gcd_eq_gcd_ab cov.p cov.q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hbezR :
      algebraMap ℤ (OverlapRing cov) (Nat.gcdA cov.p cov.q) *
          algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) +
      algebraMap ℤ (OverlapRing cov) (Nat.gcdB cov.p cov.q) *
          algebraMap ℤ (OverlapRing cov) (cov.q : ℤ) = 1 := by
    have h := congrArg (algebraMap ℤ (OverlapRing cov)) hbez
    simp only [map_add, map_mul, map_one] at h
    calc
      _ = algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) *
            algebraMap ℤ (OverlapRing cov) (Nat.gcdA cov.p cov.q) +
          algebraMap ℤ (OverlapRing cov) (cov.q : ℤ) *
            algebraMap ℤ (OverlapRing cov) (Nat.gcdB cov.p cov.q) := by ring
      _ = 1 := h
  rw [show gaugePOnOverlap cov =
        -(algebraMap ℤ (OverlapRing cov) (Nat.gcdB cov.p cov.q)) *
          (algebraMap ℤ (OverlapRing cov) (cov.q : ℤ) * invPQ cov) by
        simp [gaugePOnOverlap, gaugeP, pToOverlap_invSelf],
      show gaugeQOnOverlap cov =
        algebraMap ℤ (OverlapRing cov) (Nat.gcdA cov.p cov.q) *
          (algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) * invPQ cov) by
        simp [gaugeQOnOverlap, gaugeQ, qToOverlap_invSelf]]
  calc
    _ = (algebraMap ℤ (OverlapRing cov) (Nat.gcdA cov.p cov.q) *
          algebraMap ℤ (OverlapRing cov) (cov.p : ℤ) +
        algebraMap ℤ (OverlapRing cov) (Nat.gcdB cov.p cov.q) *
          algebraMap ℤ (OverlapRing cov) (cov.q : ℤ)) * invPQ cov := by ring
    _ = invPQ cov := by rw [hbezR]; ring

/-- The upper-unipotent matrix with overlap parameter `t`. -/
def upperUnipotent {R : Type*} [CommRing R] (t : R) :
    Matrix (Fin 2) (Fin 2) R := !![1, t; 0, 1]

theorem upperUnipotent_mul {R : Type*} [CommRing R] (x y : R) :
    upperUnipotent x * upperUnipotent y = upperUnipotent (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperUnipotent, Matrix.mul_apply] <;> ring

/-- The source's transition matrix is the coboundary of the explicit local
    Bézout gauges.  This is the concrete Čech compatibility/trivialization
    identity for the two-chart presentation. -/
theorem baseGluingMatrix_factorization (cov : CoprimeOpenCover) :
    baseGluingMatrix cov =
      upperUnipotent (-(gaugePOnOverlap cov)) *
        upperUnipotent (gaugeQOnOverlap cov) := by
  calc
    baseGluingMatrix cov = upperUnipotent (invPQ cov) := rfl
    _ = upperUnipotent (-(gaugePOnOverlap cov) + gaugeQOnOverlap cov) := by
      congr 1
      rw [← gaugeQ_sub_gaugeP]
      ring
    _ = upperUnipotent (-(gaugePOnOverlap cov)) *
        upperUnipotent (gaugeQOnOverlap cov) :=
      (upperUnipotent_mul _ _).symm

/-- Stabilized upper-unipotent transition on a rank-(n+2) free module.  The
    matrix is `I + t E₀₁`, i.e. the original 2×2 transition with an identity
    block on the remaining coordinates. -/
def upperUnipotentStabilized {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  1 + Matrix.single (0 : Fin (n + 2)) 1 t

/-- The source's stabilized cocycle is exactly `I + t E₀₁`. -/
theorem stabilizedCocycle_eq_upperUnipotent (cov : CoprimeOpenCover) (n : ℕ) :
    stabilizedCocycle cov n = upperUnipotentStabilized n (invPQ cov) := by
  ext i j
  simp [stabilizedCocycle, upperUnipotentStabilized, Matrix.single, Matrix.one_apply]

/-- Multiplication of stabilized upper-unipotents adds their parameters. -/
theorem upperUnipotentStabilized_mul {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    upperUnipotentStabilized n x * upperUnipotentStabilized n y =
      upperUnipotentStabilized n (x + y) := by
  let e : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    Matrix.single (0 : Fin (n + 2)) 1 x
  let f : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    Matrix.single (0 : Fin (n + 2)) 1 y
  have hef : e * f = 0 := by
    dsimp [e, f]
    exact Matrix.single_mul_single_of_ne (0 : Fin (n + 2)) 1 0
      (by decide : (1 : Fin (n + 2)) ≠ 0) y
  have hsum : f + e = Matrix.single (0 : Fin (n + 2)) 1 (x + y) := by
    ext i j
    simp [e, f, Matrix.single]
    ring
  change (1 + e) * (1 + f) = 1 + Matrix.single (0 : Fin (n + 2)) 1 (x + y)
  simp only [mul_add, add_mul, mul_one, one_mul, hef, zero_add, ← add_assoc]
  rw [hsum]
  rfl

/-- **Full stabilized Čech factorization.**  Thus the displayed transition at
    every rank `n+2` is a coboundary of the two local Bézout gauges, not merely
    the rank-two transition.  This is the exact transition identity used by
    the finite-product sheaf in `twistedRankSheaf`. -/
theorem stabilizedCocycle_factorization (cov : CoprimeOpenCover) (n : ℕ) :
    stabilizedCocycle cov n =
      upperUnipotentStabilized n (-(gaugePOnOverlap cov)) *
        upperUnipotentStabilized n (gaugeQOnOverlap cov) := by
  calc
    stabilizedCocycle cov n = upperUnipotentStabilized n (invPQ cov) :=
      stabilizedCocycle_eq_upperUnipotent cov n
    _ = upperUnipotentStabilized n
          (-(gaugePOnOverlap cov) + gaugeQOnOverlap cov) := by
      congr 1
      rw [← gaugeQ_sub_gaugeP]
      ring
    _ = upperUnipotentStabilized n (-(gaugePOnOverlap cov)) *
          upperUnipotentStabilized n (gaugeQOnOverlap cov) :=
      (upperUnipotentStabilized_mul n _ _).symm

end AbsoluteShtukaSpecZ.CechGauge

#print axioms AbsoluteShtukaSpecZ.CechGauge.pToOverlap_invSelf
#print axioms AbsoluteShtukaSpecZ.CechGauge.qToOverlap_invSelf
#print axioms AbsoluteShtukaSpecZ.CechGauge.gaugeQ_sub_gaugeP
#print axioms AbsoluteShtukaSpecZ.CechGauge.baseGluingMatrix_factorization
#print axioms AbsoluteShtukaSpecZ.CechGauge.stabilizedCocycle_eq_upperUnipotent
#print axioms AbsoluteShtukaSpecZ.CechGauge.upperUnipotentStabilized_mul
#print axioms AbsoluteShtukaSpecZ.CechGauge.stabilizedCocycle_factorization
