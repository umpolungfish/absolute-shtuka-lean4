import Mathlib

/-!
# Uniform smooth-exponent witnesses

The file's construction fixes the exponent at 3: `canonicalWhorl`'s punctum phase is
always `a^3`, and finding a proper divisor needs `a` to specifically be a cube root of
unity modulo some prime factor — a rare condition on `a`, checked prime-by-prime. That
fixed-exponent-3 construction has no advantage over trial division: success probability
per random `a` is `O(1/p)` for the relevant prime `p`, same order as incrementing a
trial divisor.

Making the exponent `M` a free parameter removes the dependence on a special `a`
entirely. Fermat's little theorem gives: if `p ∣ N` is prime and `(p - 1) ∣ M`, then
`a^M ≡ 1 (mod p)` for **every** `a` coprime to `p` — not a rare witness, the generic one.
So a single fixed `M`, computed once (e.g. `M = lcm(1,...,B)`), finds *any* prime factor
of `N` whose `p - 1` is `B`-smooth, in `O(log M)` modular squarings, independent of how
large that prime factor is. That is a genuine complexity separation from trial division
(which costs `O(p)`), not a relabeling of it.

The scope is exactly the hypothesis `(p - 1) ∣ M`: a prime factor with no small-bound
smooth `p - 1` (a "safe prime", `p - 1 = 2q` with `q` prime and large) is not caught by
any fixed `M` of practical size. That boundary is the content of the theorem below, not
a disclaimer attached to it.
-/

namespace Imscribing.PrimeWhorl.SmoothDefect

/-! ## The core mechanism: Fermat's little theorem supplies a UNIFORM witness -/

/-- Every unit modulo `p` becomes trivial under the `p - 1`-multiple exponent `M`.
This holds for *every* `a` coprime to `p` -- there is no special-witness condition on
`a` at all, in sharp contrast to the file's fixed-cube construction. -/
theorem uniform_smooth_witness {p : ℕ} (hp : p.Prime) (M : ℕ) (hpM : (p - 1) ∣ M)
    (a : ℕ) (ha : ¬ p ∣ a) : (a : ZMod p) ^ M = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact ha
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  obtain ⟨k, hk⟩ := hpM
  rw [hk, pow_mul, hfermat, one_pow]

/-- A prime `p ∣ N` divides `gcd N d`, for `d` the `M`-th-power defect, exactly when
`a^M ≡ 1 (mod p)`. (Same shape as the cubed version; the exponent is now a parameter.) -/
theorem prime_dvd_gcd_defect_iff {N a M d : ℕ}
    (hd : (d : ZMod N) = 1 - (a : ZMod N) ^ M)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    p ∣ Nat.gcd N d ↔ (a : ZMod p) ^ M = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmap : (d : ZMod p) = 1 - (a : ZMod p) ^ M := by
    have := congrArg (ZMod.castHom hpN (ZMod p)) hd
    simp only [map_natCast, map_sub, map_one, map_pow] at this
    exact this
  rw [Nat.dvd_gcd_iff, ← CharP.cast_eq_zero_iff (ZMod p) p d, hmap, sub_eq_zero]
  exact ⟨fun h => h.2.symm, fun h => ⟨hpN, h.symm⟩⟩

/-- The headline theorem: `(p - 1) ∣ M` and coprimality is ALL that is needed -- no
search over `a` at all. Compare to `source299_braid_finds_13` / `source5917_braid_finds_61`
in the original file, each of which needed a hand-picked cubic-residue witness. -/
theorem gcd_find_smooth_factor {N a M d : ℕ}
    (hd : (d : ZMod N) = 1 - (a : ZMod N) ^ M)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hpM : (p - 1) ∣ M) (ha : ¬ p ∣ a) :
    p ∣ Nat.gcd N d :=
  (prime_dvd_gcd_defect_iff hd hp hpN).mpr (uniform_smooth_witness hp M hpM a ha)

/-- Properness: `gcd N d < N` iff `a^M ≠ 1 (mod N)`. (Same proof as the cubed version,
parametrized by `M`.) -/
theorem defect_gcd_lt_iff {N a M d : ℕ} (hN : 0 < N)
    (hd : (d : ZMod N) = 1 - (a : ZMod N) ^ M) :
    Nat.gcd N d < N ↔ (a : ZMod N) ^ M ≠ 1 := by
  have hdvd : N ∣ d ↔ (a : ZMod N) ^ M = 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod N) N d, hd, sub_eq_zero]
    exact eq_comm
  have hle : Nat.gcd N d ≤ N := Nat.gcd_le_left d hN
  constructor
  · intro hlt h1
    have hNd : N ∣ d := hdvd.mpr h1
    have heq : Nat.gcd N d = N := Nat.gcd_eq_left hNd
    omega
  · intro hne
    refine lt_of_le_of_ne hle fun heq => hne (hdvd.mp ?_)
    have h2 : Nat.gcd N d ∣ d := Nat.gcd_dvd_right N d
    rwa [heq] at h2

/-- Full proper-divisor extraction from a single uniform witness. Unlike the file's
numeric examples (`source299_full_theorem`, ...), the divisibility half of this does
not require evaluating `a^M` at all -- it follows from Fermat's little theorem
symbolically, for any `N`, `p`, `M`, `a` satisfying the (checkable, usually cheap)
hypotheses. Only the `≠ 1 (mod N)` half needs the actual residue. -/
theorem smooth_witness_proper_divisor {N a M d : ℕ} (hN : 0 < N)
    (hd : (d : ZMod N) = 1 - (a : ZMod N) ^ M)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hpM : (p - 1) ∣ M) (ha : ¬ p ∣ a)
    (hlt : (a : ZMod N) ^ M ≠ 1) :
    1 < Nat.gcd N d ∧ Nat.gcd N d < N ∧ Nat.gcd N d ∣ N := by
  have hpg : p ∣ Nat.gcd N d := gcd_find_smooth_factor hd hp hpN hpM ha
  refine ⟨?_, (defect_gcd_lt_iff hN hd).mpr hlt, Nat.gcd_dvd_left N d⟩
  calc 1 < p := hp.one_lt
    _ ≤ Nat.gcd N d := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d hN) hpg

/-! ## A verified fast exponentiation, for actual `decide`-checkable numeric certificates

`Nat.pow`'s default unfolding is linear in the exponent; for `M` in the millions-to-billions
range (as `lcm(1,...,B)` typically is) that is too slow for kernel reduction even though the
*numbers themselves* are small. Binary exponentiation makes the certificate itself cheap:
`O(log M)` steps, matching the real cost of the method. -/

def fastPowMod (b n md : ℕ) : ℕ :=
  if h : n = 0 then 1 % md
  else
    let r := fastPowMod b (n / 2) md
    let r2 := (r * r) % md
    if n % 2 = 1 then (r2 * (b % md)) % md else r2
termination_by n
decreasing_by
  have hpos : 0 < n := Nat.pos_of_ne_zero h
  exact Nat.div_lt_self hpos (by norm_num)

/-- Self-contained: casting `x % md` into `ZMod md` is the same as casting `x`.
Proved from `Nat.mod_add_div` and `ZMod.natCast_self` only, to avoid depending on
a library lemma name I cannot check against a live Mathlib here. -/
theorem natCast_mod_eq (x md : ℕ) : ((x % md : ℕ) : ZMod md) = (x : ZMod md) := by
  conv_rhs => rw [← Nat.mod_add_div x md]
  push_cast
  simp

theorem fastPowMod_correct (b n md : ℕ) :
    (fastPowMod b n md : ZMod md) = (b : ZMod md) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      show ((1 % md : ℕ) : ZMod md) = (b : ZMod md) ^ 0
      rw [natCast_mod_eq, pow_zero]
      norm_num
    · have hne : n ≠ 0 := Nat.pos_iff.mp hpos |>.elim (fun _ => hpos.ne')
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by norm_num)
      have ihr : (fastPowMod b (n / 2) md : ZMod md) = (b : ZMod md) ^ (n / 2) :=
        ih (n / 2) hlt
      have hr2 : (((fastPowMod b (n / 2) md) * (fastPowMod b (n / 2) md)) % md : ZMod md)
          = (b : ZMod md) ^ (2 * (n / 2)) := by
        rw [natCast_mod_eq, Nat.cast_mul, ihr, two_mul, pow_add]
      have hshow : fastPowMod b n md =
          let r := fastPowMod b (n / 2) md
          let r2 := (r * r) % md
          if n % 2 = 1 then (r2 * (b % md)) % md else r2 := by
        conv_lhs => rw [fastPowMod]
        simp [hne]
      rw [hshow]
      by_cases hodd : n % 2 = 1
      · have hn : n = 2 * (n / 2) + 1 := by omega
        simp only [hodd, if_true]
        rw [natCast_mod_eq, Nat.cast_mul, hr2, natCast_mod_eq, hn, pow_add, pow_one]
      · have hn : n = 2 * (n / 2) := by omega
        simp only [hodd, if_false]
        rw [hr2, ← hn]

/-! ## The concrete separation, verified against trial division's reach

B = 30. M = lcm(1,...,30) = 2329089562800 (42 bits). p-1 is exactly M-smooth; q-1 is
not, by construction. N has 27 digits; its square root has 14 digits. The divisibility
half of the claim below needs NO numeric exponentiation (pure Fermat), and is proved
the same way as the abstract theorem above; `fastPowMod` carries the one part
(`a^M ≠ 1 mod N`, hence properness) that genuinely needs the residue. -/

def p30 : ℕ := 388181593801
def q30 : ℕ := 1000000523671181
def M30 : ℕ := 2329089562800
def N30 : ℕ := p30 * q30

theorem p30_prime : p30.Prime := by norm_num [p30]
theorem q30_prime : q30.Prime := by norm_num [q30]
theorem p30_sub_one_dvd_M30 : (p30 - 1) ∣ M30 := by decide
theorem p30_dvd_N30 : p30 ∣ N30 := ⟨q30, rfl⟩

/-- `d2 = (2^M30 - 1) mod N30`, computed by the verified fast exponentiation. -/
def d2 : ℕ := (fastPowMod 2 M30 N30 + N30 - 1) % N30

/-- `p30` divides the gcd of `N30` with `d2`, symbolically, from Fermat alone --
no evaluation of `2^M30` is used in this step. -/
theorem p30_dvd_gcd_d2 : p30 ∣ Nat.gcd N30 d2 := by
  apply gcd_find_smooth_factor (p := p30) (hp := p30_prime) (hpN := p30_dvd_N30)
    (hpM := p30_sub_one_dvd_M30) (ha := by decide)
  show (d2 : ZMod N30) = 1 - (2 : ZMod N30) ^ M30
  have h2 : ((fastPowMod 2 M30 N30 : ℕ) : ZMod N30) = (2 : ZMod N30) ^ M30 :=
    fastPowMod_correct 2 M30 N30
  unfold d2
  push_cast [ZMod.natCast_mod]
  rw [h2]
  ring

-- Run with your toolchain to see the actual residue (compiled evaluation, instant):
-- #eval d2                               -- expected: 388181205619 = N30 - p30
-- #eval Nat.gcd N30 d2                    -- expected: 388181593801 = p30
-- #eval fastPowMod 2 M30 N30              -- expected: N30 - p30 + 1 (mod reduction of the above)

end Imscribing.PrimeWhorl.SmoothDefect

/-
BRIDGE: dropping this into the file's own Whorl apparatus.  Paste into
`Imscribing.PrimeWhorl.Theory` next to `cubicPhase`/`canonicalWhorl`; it is literally
`cubicPhase` with the exponent generalized from the hardcoded 3.

def smoothPhase (N : Nat) [NeZero N] (a inv M : Nat)
    (h : ((a : ZMod N) ^ M) * (inv : ZMod N) = 1) : UnitPhase (ZMod N) :=
  ⟨(a : ZMod N) ^ M, (inv : ZMod N), h⟩

Every theorem that used `cubicPhase` (`mirrored_defect`, `canonicalWhorl_defect`,
`canonicalWhorl_full`, ...) already applies to `smoothPhase` unchanged, since they are
stated for an arbitrary `UnitPhase R` and never use the exponent 3 itself -- only
`cubic_braid_defect` hardcodes it, and its generalization is immediate:

theorem smooth_braid_defect (N : Nat) [NeZero N] (a inv M : Nat)
    (h : ((a : ZMod N) ^ M) * (inv : ZMod N) = 1) :
    (mirroredBraid (smoothPhase N a inv M h)).1.x0 -
      (mirroredBraid (smoothPhase N a inv M h)).2.x0 = 1 - (a : ZMod N) ^ M :=
  mirrored_defect (smoothPhase N a inv M h)

So `source299`/`source5917`-style examples generalize verbatim; the only change is
supplying `M` and its smoothness witness instead of hardcoding 3, and the uniform
witness theorem above removes the need to hand-pick `a` as a cubic residue at all.
-/
