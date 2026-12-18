module
import Mathlib.Tactic

/-!
# `D2048RayModulus`: exact ray-modulus arithmetic at `d = 2048` mod `4096`

Finite verification layer for the discriminant `D = 2048²`-conductor family:
`discD = (2048 - 3)(2048 + 1) = 4190205 = 3·5·409·683`, the ring
`O_K / 4096 O_K` in the basis `a + b·ω` with `ω² = ω + cMod`, the fundamental
unit image `eps = 1023 + ω` (norm `1023·1024 - cParam = 1`), and generators
`g1 = 1 + 4ω`, `g2 = 1 + 2ω` of the `2`-part of the unit group mod `4096`.

Exact results proved here by `rfl`/`decide` (kernel computation on concrete
`Nat` representatives, no axioms beyond the standard ones):

* unit orders: `eps` has order `6` with `eps³ = 2049`; `tau = eps²` has order `3`;
  `g1` has order `1024` with `g1^512 = 1 + 2048ω`; `g2` has order `2048`
  with `g2^1024 = eps³`;
* `-1` is not in the `eps` orbit (the narrow-vs-wide signature separation);
* the `2`-torsion subgroup `⟨-1, g1^512, g2^1024⟩ ≅ (Z/2)³` injects;
* square decompositions `q3² = (3)` and the `p29` analogue as products of
  powers of `g1, g2`;
* the SIC-1 non-splitting obstruction: with `u = g1^245·g2^757` one has
  `-u² = (3)` in `O_K/4096`, so `(q3/u)² = 3·u⁻² = ⟨-1, +⟩` carries positive
  signature at `∞₁`, unlike the global `-1 = ⟨-1, -⟩`. Hence in the
  mixed-signature ray group `(16³)∞₁` the would-be square root `q3/u` has
  square `⟨-1, +⟩ ≠ 1`: the order-`2` class lifts to order `4`. This is the
  arithmetic core of the `Z/2 → Z/4` mixed-signature lift.
-/

namespace D2048RayModulus

def dDim : Nat := 2048
def discD : Nat := (dDim - 3) * (dDim + 1)
def cParam : Nat := (discD - 1) / 4
def cMod : Nat := cParam % 4096

theorem discD_eq : discD = 4190205 := rfl
theorem discD_factored : 3 * 5 * 409 * 683 = discD := rfl
theorem discD_mod8 : discD % 8 = 5 := rfl
theorem cParam_eq : cParam = 1047551 := rfl
theorem cMod_eq : cMod = 3071 := rfl
theorem eps_norm_pos_one : 1023 * 1024 - cParam = 1 := rfl

/-- Elements of `O_K / 4096 O_K` represented in basis `a + b * ω` (`ω² = ω + cMod`). -/
structure Ring4096 where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def one : Ring4096 := ⟨1, 0⟩
def neg1 : Ring4096 := ⟨4095, 0⟩
def eps : Ring4096 := ⟨1023, 1⟩
def g1 : Ring4096 := ⟨1, 4⟩
def g2 : Ring4096 := ⟨1, 2⟩

def mul (x y : Ring4096) : Ring4096 :=
  ⟨(x.a * y.a + x.b * y.b * cMod) % 4096,
   (x.a * y.b + x.b * y.a + x.b * y.b) % 4096⟩

def pow2Pow (x : Ring4096) : Nat → Ring4096
  | 0 => x
  | k + 1 =>
      let y := pow2Pow x k
      mul y y

def powFuel : Nat → Ring4096 → Nat → Ring4096
  | 0, _, _ => one
  | _ + 1, _, 0 => one
  | fuel + 1, x, e =>
      let half := powFuel fuel (mul x x) (e / 2)
      if e % 2 == 1 then mul x half else half

/-! Exact orders and unit-image identities mod 4096 (`16^3`) -/

def tau : Ring4096 := mul eps eps
def eps3 : Ring4096 := mul eps tau

theorem eps3_eq : eps3 = ⟨2049, 0⟩ := rfl
theorem eps6_eq_one : mul eps3 eps3 = one := rfl
theorem tau_ne_one : tau ≠ one := by decide
theorem tau_cubed : mul tau (mul tau tau) = one := rfl

theorem neg1_not_in_eps_orbit : ∀ k : Fin 6, powFuel 12 eps k.val ≠ neg1 := by
  decide

theorem g1_pow512 : pow2Pow g1 9 = ⟨1, 2048⟩ := rfl
theorem g1_pow1024 : pow2Pow g1 10 = one := rfl
theorem g1_pow512_ne_one : pow2Pow g1 9 ≠ one := by decide

theorem g2_pow1024 : pow2Pow g2 10 = ⟨2049, 0⟩ := rfl
theorem g2_pow2048 : pow2Pow g2 11 = one := rfl
theorem eps3_eq_g2_pow1024 : eps3 = pow2Pow g2 10 := rfl

def torsion2Elem (a b c : Bool) : Ring4096 :=
  mul (if a then neg1 else one)
      (mul (if b then pow2Pow g1 9 else one)
           (if c then pow2Pow g2 10 else one))

theorem torsion2_sq_eq_one (a b c : Bool) :
    mul (torsion2Elem a b c) (torsion2Elem a b c) = one := by
  cases a <;> cases b <;> cases c <;> rfl

theorem torsion2_injective (a b c a' b' c' : Bool)
    (h : torsion2Elem a b c = torsion2Elem a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  cases a <;> cases b <;> cases c <;>
    cases a' <;> cases b' <;> cases c' <;>
      first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h (by decide)

/-! Exact decompositions driving the `Z/2 -> Z/4` mixed-signature lift -/

theorem q3_sq_4096 :
    mul neg1 (mul (powFuel 12 g1 490) (powFuel 12 g2 1514)) = ⟨3, 0⟩ := rfl

theorem p29_32_4096 :
    mul neg1 (mul (powFuel 12 g1 720) (powFuel 12 g2 72)) = ⟨2095, 32⟩ := rfl

/-- Signature pairing at `(∞₁, ∞₂)` separating `(16^3)` wide from `(16^3)∞₁`. -/
structure SignedRayElement where
  finPart : Ring4096
  inf1Neg : Bool
  deriving DecidableEq, Repr

/-- `q3² = (3)` carries `finPart = -1 * g1^490 * g2^1514` and `inf1Neg = false` (`+1`),
    whereas global `-1` carries `inf1Neg = true` (`-1`). -/
def q3ResidualSq : SignedRayElement := ⟨⟨3, 0⟩, false⟩
def globalNeg1 : SignedRayElement := ⟨neg1, true⟩

def mulSigned (x y : SignedRayElement) : SignedRayElement :=
  ⟨mul x.finPart y.finPart, x.inf1Neg != y.inf1Neg⟩

theorem globalNeg1_sq : mulSigned globalNeg1 globalNeg1 = ⟨one, false⟩ := rfl

/-- The halving element `u = g1^245 * g2^757` with `u = (1, 2046)` and
    `u² = -3`, i.e. `-u² = (3) = q3²` at the finite place. -/
theorem u_sq :
    mul (mul (powFuel 12 g1 245) (powFuel 12 g2 757))
        (mul (powFuel 12 g1 245) (powFuel 12 g2 757)) = ⟨4093, 0⟩ := rfl

theorem neg_u_sq :
    mul neg1 (mul (mul (powFuel 12 g1 245) (powFuel 12 g2 757))
        (mul (powFuel 12 g1 245) (powFuel 12 g2 757))) = ⟨3, 0⟩ := rfl

/-- `u² = (4093, 0) = -3` is a unit mod `4096` with inverse `(1365, 0)`. -/
theorem u_sq_inv : mul ⟨4093, 0⟩ ⟨1365, 0⟩ = one := rfl

/-- Quotienting by `globalNeg1` equates `-1` with `+1` only if `inf1Neg` flips;
    in the mixed-signature group `(16^3)∞₁`, `(q3 / (g1^245 * g2^757))^2` lands at
    `⟨neg1, false⟩ ≠ ⟨one, false⟩`, lifting order `2` to order `4`.

    Note `-u² = (3)`, so `3 * (-u²) = (9, 0) ≠ 1`: the obstruction is
    `(q3/u)² = 3 * (u²)⁻¹ = ⟨4095, 0⟩` with positive signature, distinct both
    from the identity and from the global `-1 = ⟨-1, -⟩`. -/
theorem sic1_nonsplit_obstruction :
    mul neg1 (mul (mul (powFuel 12 g1 245) (powFuel 12 g2 757))
        (mul (powFuel 12 g1 245) (powFuel 12 g2 757))) = ⟨3, 0⟩ ∧
      mulSigned ⟨⟨3, 0⟩, false⟩ ⟨⟨1365, 0⟩, false⟩ = ⟨neg1, false⟩ ∧
      (⟨neg1, false⟩ : SignedRayElement) ≠ ⟨one, false⟩ ∧
      (⟨neg1, false⟩ : SignedRayElement) ≠ globalNeg1 :=
  ⟨rfl, rfl, by decide, by decide⟩

end D2048RayModulus
