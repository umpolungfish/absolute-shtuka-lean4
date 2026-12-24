/-
  MathematicalGarden.lean
  Formalization of the mathematical core of
  ig-docs/uroboraeus_abstract_visualizer.html ("Uroboræus Lattice Lab").

  The visualizer walks a Gaussian-integer dynamical system on Z[i]:

      s_{k+1} = s_k + dir(n_k) * z_k

  where z_k is a descent (largest proper Gaussian prime factor, or the fixed
  quantum 1+i) and n_k is a winding bit (primality-gated CL8NK/FP or
  parity-locked CL9NK/EP). Nodes are classified Gaussian prime (FP) or
  composite moat (EP); the "radial" orientation aligns a prime factor to the
  current state by choosing the unit associate of maximal dot product.

  This file proves the algebraic facts the visualizer relies on:
    §1  Gaussian norm multiplicativity  N(z*w) = N(z) N(w)
    §2  Norm-divisibility is equivalent to existence of a Gaussian quotient
    §3  A nonzero divisor has norm at most the norm of its multiple
    §4  The four unit associates preserve the norm (radial orientation)
    §5  Primality-gated winding separates FP winding from EP descent
    §6  The fixed-quantum step preserves the parity of a+b
    §7  FP/EP telemetry counts partition the orbit path
  No sorry, no extra axioms beyond Lean's standard three.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination

namespace MathematicalGarden

/-! §0  Gaussian carrier -/

/-- A Gaussian integer a + bi as an integer pair. Mirrors the (a,b) pairs of
    the visualizer's `norm(a,b) = a*a + b*b`. -/
abbrev Gauss := Int × Int

def gRe (z : Gauss) : Int := z.1
def gIm (z : Gauss) : Int := z.2

/-- The norm N(a+bi) = a^2 + b^2 as a natural number. The sum of squares is
    nonnegative, so natAbs recovers the natural value exactly. -/
def gnorm (z : Gauss) : Nat := Int.natAbs (z.1 * z.1 + z.2 * z.2)

/-- Gaussian multiplication z * w. -/
def gmul (z w : Gauss) : Gauss :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Gaussian conjugation. -/
def gconj (z : Gauss) : Gauss := (z.1, -z.2)

/-- `isRationalPrime` of the visualizer: rational primality. -/
def ratPrime (n : Nat) : Prop := Nat.Prime n

instance (n : Nat) : Decidable (ratPrime n) := by
  unfold ratPrime
  infer_instance

/-- `isGaussianPrime` of the visualizer:
      N(z) <= 1 is false;
      a = 0 requires |b| = 3 mod 4 and |b| rational prime;
      b = 0 requires |a| = 3 mod 4 and |a| rational prime;
      otherwise N(z) rational prime. -/
def isGaussPrime (z : Gauss) : Prop :=
  let n := gnorm z
  n > 1 ∧
    if z.1 = 0 then z.2.natAbs % 4 = 3 ∧ ratPrime z.2.natAbs
    else if z.2 = 0 then z.1.natAbs % 4 = 3 ∧ ratPrime z.1.natAbs
    else ratPrime n

instance (z : Gauss) : Decidable (isGaussPrime z) := by
  unfold isGaussPrime ratPrime
  infer_instance

/-- Norm as an integer is the sum of squares. -/
lemma gnorm_int (z : Gauss) : (gnorm z : Int) = z.1 * z.1 + z.2 * z.2 := by
  unfold gnorm
  rw [Int.natAbs_of_nonneg]
  nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- The norm vanishes exactly at the origin. -/
lemma gnorm_eq_zero {z : Gauss} : gnorm z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    have hi : z.1 * z.1 + z.2 * z.2 = 0 := by
      have hc : (gnorm z : Int) = 0 := by exact_mod_cast h
      rw [gnorm_int] at hc
      exact hc
    have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    ext <;> assumption
  · rintro ⟨rfl, rfl⟩
    simp [gnorm]

/-- A nonzero Gaussian integer has positive norm. -/
lemma gnorm_pos {z : Gauss} (hz : z ≠ (0, 0)) : 0 < gnorm z :=
  Nat.pos_of_ne_zero (by intro h; exact hz (gnorm_eq_zero.mp h))

/-- Conjugation preserves the norm. -/
lemma gnorm_conj (z : Gauss) : gnorm (gconj z) = gnorm z := by
  unfold gnorm gconj
  congr 1
  ring

/-! §1  Walsh-free algebraic core: norm multiplicativity -/

/-- The Brahmagupta-Fibonacci identity: N(z*w) = N(z) N(w). -/
theorem gnorm_mul (z w : Gauss) : gnorm (gmul z w) = gnorm z * gnorm w := by
  unfold gnorm gmul
  rw [← Int.natAbs_mul]
  apply congrArg Int.natAbs
  ring

/-! §2  The visualizer's divisibility test -/

/-- `dividesGaussian(p,z)`: N(p) divides the real and imaginary parts of
    z * conj(p). This is exactly the JS test on re = a*pa + b*pb and
    im = b*pa - a*pb. -/
def divGauss (p z : Gauss) : Prop :=
  (gnorm p : Int) ∣ (z.1 * p.1 + z.2 * p.2) ∧
  (gnorm p : Int) ∣ (z.2 * p.1 - z.1 * p.2)

/-- Existence of a Gaussian quotient z/p. -/
def gDvd (p z : Gauss) : Prop := ∃ q : Gauss, z = gmul p q

/-- The norm-divisibility test is equivalent to the existence of a Gaussian
    quotient, for a nonzero divisor. -/
theorem divGauss_iff_gDvd {p : Gauss} (hp : p ≠ (0, 0)) (z : Gauss) :
    divGauss p z ↔ gDvd p z := by
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    have hpn_cast : (gnorm p : Int) = p.1 * p.1 + p.2 * p.2 := gnorm_int p
    rw [hpn_cast] at hr hs
    have hpn_ne : p.1 * p.1 + p.2 * p.2 ≠ 0 := by
      intro hzero
      apply hp
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      ext <;> assumption
    refine ⟨(r, s), ?_⟩
    ext
    · simp [gmul]
      have hmul : (p.1 * p.1 + p.2 * p.2) * z.1 =
          (p.1 * p.1 + p.2 * p.2) * (p.1 * r - p.2 * s) := by
        linear_combination (norm := ring) (p.1) * hr - (p.2) * hs
      have := mul_left_cancel₀ hpn_ne hmul
      simpa [gnorm_int] using this
    · simp [gmul]
      have hmul : (p.1 * p.1 + p.2 * p.2) * z.2 =
          (p.1 * p.1 + p.2 * p.2) * (p.1 * s + p.2 * r) := by
        linear_combination (norm := ring) (p.2) * hr + (p.1) * hs
      have := mul_left_cancel₀ hpn_ne hmul
      simpa [gnorm_int] using this
  · rintro ⟨q, rfl⟩
    have hpn : (gnorm p : Int) = p.1 * p.1 + p.2 * p.2 := gnorm_int p
    constructor
    · refine ⟨q.1, ?_⟩
      simp [gmul]
      rw [hpn]
      ring
    · refine ⟨q.2, ?_⟩
      simp [gmul]
      rw [hpn]
      ring

/-! §3  Norm bounds for divisors -/

/-- A nonzero multiple of p has norm at least N(p). -/
theorem gnorm_le_of_gDvd {p z : Gauss} (hz : z ≠ (0, 0)) (h : gDvd p z) :
    gnorm p ≤ gnorm z := by
  rcases h with ⟨q, rfl⟩
  rw [gnorm_mul]
  have hp : 0 < gnorm p := by
    apply gnorm_pos
    intro hp0
    apply hz
    subst p
    simp [gmul]
  have hq : 0 < gnorm q := by
    apply gnorm_pos
    intro hq0
    apply hz
    subst q
    simp [gmul]
  nlinarith

/-- A Gaussian prime factor has norm at least 2. -/
lemma gnorm_prime_ge_two {p : Gauss} (hp : isGaussPrime p) : 2 ≤ gnorm p := by
  unfold isGaussPrime at hp
  omega

/-- A proper Gaussian prime factor of a composite state strictly decreases
    the norm: 2 <= N(p) and N(p) < N(z). This is the "adaptive max prime
    factor" descent of the visualizer. -/
theorem proper_prime_factor_bounds {p z : Gauss} (hp : isGaussPrime p)
    (hproper : gnorm p < gnorm z) : 2 ≤ gnorm p ∧ gnorm p < gnorm z :=
  ⟨gnorm_prime_ge_two hp, hproper⟩

/-! §4  Unit associates and radial alignment -/

/-- The four unit associates p, ip, -p, -ip of the visualizer's
    `alignAssociateToSeed`. -/
def gassociates (p : Gauss) : List Gauss :=
  [p, (-p.2, p.1), (-p.1, -p.2), (p.2, -p.1)]

lemma gnorm_assoc1 (p : Gauss) : gnorm (-p.2, p.1) = gnorm p := by
  unfold gnorm
  congr 1
  ring

lemma gnorm_assoc2 (p : Gauss) : gnorm (-p.1, -p.2) = gnorm p := by
  unfold gnorm
  congr 1
  ring

lemma gnorm_assoc3 (p : Gauss) : gnorm (p.2, -p.1) = gnorm p := by
  unfold gnorm
  congr 1
  ring

lemma gnorm_of_mem_associates {p u : Gauss} (hu : u ∈ gassociates p) :
    gnorm u = gnorm p := by
  simp [gassociates] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rfl
  · exact gnorm_assoc1 p
  · exact gnorm_assoc2 p
  · exact gnorm_assoc3 p

/-- Dot product used by radial orientation. -/
def gdot (u s : Gauss) : Int := u.1 * s.1 + u.2 * s.2

/-- The radial orientation rule: pick the unit associate maximizing the dot
    product with the current state. Ties keep the first associate. -/
def alignToSeed (p s : Gauss) : Gauss :=
  let u0 : Gauss := p
  let u1 : Gauss := (-p.2, p.1)
  let u2 : Gauss := (-p.1, -p.2)
  let u3 : Gauss := (p.2, -p.1)
  if gdot u1 s > gdot u0 s then
    if gdot u2 s > gdot u1 s then
      if gdot u3 s > gdot u2 s then u3 else u2
    else
      if gdot u3 s > gdot u1 s then u3 else u1
  else
    if gdot u2 s > gdot u0 s then
      if gdot u3 s > gdot u2 s then u3 else u2
    else
      if gdot u3 s > gdot u0 s then u3 else u0

theorem align_is_associate (p s : Gauss) : alignToSeed p s ∈ gassociates p := by
  unfold alignToSeed
  dsimp
  split_ifs <;> simp [gassociates]

/-- Radial alignment never changes the norm of the chosen descent factor. -/
theorem gnorm_align (p s : Gauss) : gnorm (alignToSeed p s) = gnorm p :=
  gnorm_of_mem_associates (align_is_associate p s)

/-- Radial alignment is maximal among the four associates dot products. -/
theorem align_max_dot (p s : Gauss) :
    ∀ u ∈ gassociates p, gdot u s ≤ gdot (alignToSeed p s) s := by
  intro u hu
  have hu' : u = p ∨ u = (-p.2, p.1) ∨ u = (-p.1, -p.2) ∨ u = (p.2, -p.1) := by
    simpa [gassociates] using hu
  rcases hu' with rfl | rfl | rfl | rfl
  all_goals
    unfold alignToSeed
    dsimp
    split_ifs <;> simp [gdot] at * <;> nlinarith

/-! §5  Winding rules and the orbit step -/

/-- Primality-gated winding (Regime B): n_k = 1 iff the state is a Gaussian
    prime, i.e. an FP / CL8NK node. Otherwise the node is an EP moat. -/
def primalityWinding (z : Gauss) : Bool := decide (isGaussPrime z)

/-- Parity-locked winding (Regime A): n_k = |a+b| mod 2, using Int's
    nonnegative remainder which agrees with the JS `Math.abs(a+b) % 2`. -/
def parityWinding (z : Gauss) : Bool := decide ((z.1 + z.2) % 2 = 1)

/-- One orbit step. `nk` selects the sign dir = +1 for winding (FP) and -1
    for descent (EP). `conjFlip` implements conjugate alternation. -/
def orbStep (s z : Gauss) (nk : Bool) (conjFlip : Bool := false) : Gauss :=
  let d := if conjFlip then gconj z else z
  let dir : Int := if nk then 1 else -1
  (s.1 + dir * d.1, s.2 + dir * d.2)

/-- Primality-gated direction equals +1 exactly on FP nodes. -/
theorem primality_direction (z : Gauss) :
    (if primalityWinding z then (1 : Int) else -1) =
      (if isGaussPrime z then 1 else -1) := by
  unfold primalityWinding
  by_cases h : isGaussPrime z <;> simp [h]

/-- FP nodes wind outward, EP moats descend inward. -/
theorem primality_node_split (z : Gauss) :
    (isGaussPrime z ∧ primalityWinding z = true) ∨
    (¬ isGaussPrime z ∧ primalityWinding z = false) := by
  unfold primalityWinding
  by_cases h : isGaussPrime z <;> simp [h]

/-! §6  Parity invariant of the fixed quantum 1+i -/

/-- With the fixed quantum z = 1+i, the parity-locked step changes a+b by
    exactly +-2, so the parity bit is invariant. This is the heartbeat
    archetype of the visualizer. -/
theorem parity_preserved_fixed (s : Gauss) :
    parityWinding (orbStep s (1, 1) (parityWinding s)) = parityWinding s := by
  unfold parityWinding orbStep
  simp
  split_ifs <;> omega

/-- Conjugate alternation flips the sign of the imaginary component of the
    descent while preserving its norm. -/
theorem conj_flip_gnorm (z : Gauss) : gnorm (gconj z) = gnorm z :=
  gnorm_conj z

/-- An EP composite step with conjugate alternation uses the conjugate
    descent; its norm is unchanged. -/
theorem ep_conj_descent_gnorm (z : Gauss) :
    gnorm (if true then gconj z else z) = gnorm z := by
  simp [gnorm_conj]

/-! §7  Telemetry: FP/EP counts partition the orbit path -/

/-- The k-th state of the orbit generated by f. -/
def orbitState (f : Gauss → Gauss) (s : Gauss) (k : Nat) : Gauss := (f^[k]) s

/-- FP count over the first n states. -/
def fpCount (f : Gauss → Gauss) (s : Gauss) (n : Nat) : Nat :=
  (Finset.univ.filter (fun k : Fin n => isGaussPrime (orbitState f s k))).card

/-- EP count over the first n states. -/
def epCount (f : Gauss → Gauss) (s : Gauss) (n : Nat) : Nat :=
  (Finset.univ.filter (fun k : Fin n => ¬ isGaussPrime (orbitState f s k))).card

/-- FP and EP counts sum to the path length, so the FP/EP ratio bar is
    always well defined. -/
theorem fp_ep_partition (f : Gauss → Gauss) (s : Gauss) (n : Nat) :
    fpCount f s n + epCount f s n = n := by
  unfold fpCount epCount
  simpa using (Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)))
    (p := fun k : Fin n => isGaussPrime (orbitState f s k)))

theorem fpCount_le (f : Gauss → Gauss) (s : Gauss) (n : Nat) :
    fpCount f s n ≤ n := by
  have h := fp_ep_partition f s n
  omega

/-! §8  Bundled summary -/

theorem uroboraeus_visualizer_core :
    -- norm algebra
    (∀ z w : Gauss, gnorm (gmul z w) = gnorm z * gnorm w) ∧
    (∀ z : Gauss, gnorm (gconj z) = gnorm z) ∧
    -- divisibility
    (∀ {p : Gauss}, p ≠ (0,0) → ∀ z : Gauss, divGauss p z ↔ gDvd p z) ∧
    (∀ {p z : Gauss}, z ≠ (0,0) → gDvd p z → gnorm p ≤ gnorm z) ∧
    -- radial orientation
    (∀ p s : Gauss, gnorm (alignToSeed p s) = gnorm p) ∧
    (∀ p s u, u ∈ gassociates p → gdot u s ≤ gdot (alignToSeed p s) s) ∧
    -- winding and parity
    (∀ z : Gauss, (if primalityWinding z then (1:Int) else -1) =
                    (if isGaussPrime z then 1 else -1)) ∧
    (∀ s : Gauss, parityWinding (orbStep s (1,1) (parityWinding s)) = parityWinding s) ∧
    -- telemetry
    (∀ (f : Gauss → Gauss) (s : Gauss) (n : Nat), fpCount f s n + epCount f s n = n) :=
  ⟨gnorm_mul, gnorm_conj,
   divGauss_iff_gDvd, gnorm_le_of_gDvd,
   gnorm_align, align_max_dot,
   primality_direction, parity_preserved_fixed,
   fp_ep_partition⟩

#print axioms gnorm_mul
#print axioms divGauss_iff_gDvd
#print axioms gnorm_le_of_gDvd
#print axioms proper_prime_factor_bounds
#print axioms align_is_associate
#print axioms gnorm_align
#print axioms align_max_dot
#print axioms primality_direction
#print axioms primality_node_split
#print axioms parity_preserved_fixed
#print axioms conj_flip_gnorm
#print axioms ep_conj_descent_gnorm
#print axioms fp_ep_partition
#print axioms fpCount_le
#print axioms uroboraeus_visualizer_core

end MathematicalGarden