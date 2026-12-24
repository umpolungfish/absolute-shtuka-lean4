import Init.Paraconsistent

namespace Imscribing.BSD.Carrier

open Lean

enable_trilattice

def maskVoid : Sixteen3 := Sixteen3.none
def maskN    : Sixteen3 := Sixteen3.ofMask 1
def maskT    : Sixteen3 := Sixteen3.ofMask 2
def maskF    : Sixteen3 := Sixteen3.ofMask 4
def maskGLUT : Sixteen3 := Sixteen3.ofMask 6
def maskB    : Sixteen3 := Sixteen3.ofMask 8
def maskAll  : Sixteen3 := Sixteen3.all

/-- Op 9: negate rank equality between descent and analytic sides. -/
def negateRankMismatch (x : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i x maskF

/-- Ops 10, 19, 29: paraconsistent hold of analytic/Euler/parity tensions. -/
reentry bsdParaconsistentHold (f : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i f maskGLUT

/-- Op 30: lock the full BSD Taylor formula at [B]. -/
reentry bsdTotalLock (f : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i f maskAll

theorem bsdParaconsistentHold_eq : bsdParaconsistentHold = maskGLUT := rfl
theorem bsdTotalLock_eq : bsdTotalLock = maskAll := rfl

theorem bsd_mismatch_monotone (x : Sixteen3) :
    Sixteen3.le_i x (negateRankMismatch x) = true := by
  cases x with
  | mk hN hT hF hB => cases hN <;> cases hT <;> cases hF <;> cases hB <;> rfl

/-- Frobenius twist: swap the T and F axes. -/
def frobTwistBSD (x : Sixteen3) : Sixteen3 :=
  Sixteen3.ofBelnap x.hasN x.hasF x.hasT x.hasB

/-- Split `E` into its truth and falsity strata. -/
def deltaBSD (x : Sixteen3) : Sixteen3 × Sixteen3 :=
  (Sixteen3.ofBelnap false x.hasT false x.hasB,
   frobTwistBSD (Sixteen3.ofBelnap x.hasN false x.hasF false))

/-- Fuse the strata back. -/
def muBSD (p : Sixteen3 × Sixteen3) : Sixteen3 :=
  let a := p.1
  let b := frobTwistBSD p.2
  Sixteen3.ofBelnap b.hasN a.hasT b.hasF a.hasB

theorem muBSD_comp_deltaBSD (x : Sixteen3) : muBSD (deltaBSD x) = x := by
  cases x with
  | mk hN hT hF hB => rfl

#print axioms bsdParaconsistentHold_eq
#print axioms bsdTotalLock_eq
#print axioms bsd_mismatch_monotone
#print axioms muBSD_comp_deltaBSD

end Imscribing.BSD.Carrier
