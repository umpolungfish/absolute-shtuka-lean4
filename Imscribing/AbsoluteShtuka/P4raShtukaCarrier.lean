import Imscribing.Paraconsistent.Sixteen3Basic

/-!
# P4ra Shtuka Carrier

Native SIXTEEN_3 masks and checked re-entry declarations for the
absolute-shtuka trajectory, on the stock-kernel carrier
`Lean.Sixteen3` from `Sixteen3Basic`. No kernel modifications required:
the `reentry` fixed points of the fork carrier are plain definitions
here, with the same values.
-/

namespace Imscribing.AbsoluteShtuka.Carrier

open Lean

/-- Canonical Sixteen3 masks: the empty register, the four singletons
    in winding order, the glut `{T, F}`, and the full register. -/
def maskVoid : Sixteen3 := Sixteen3.none
def maskN    : Sixteen3 := Sixteen3.ofBelnap true false false false
def maskT    : Sixteen3 := Sixteen3.ofBelnap false true false false
def maskF    : Sixteen3 := Sixteen3.ofBelnap false false true false
def maskGLUT : Sixteen3 := Sixteen3.ofBelnap false true true false
def maskB    : Sixteen3 := Sixteen3.ofBelnap false false false true
def maskAll  : Sixteen3 := Sixteen3.all        -- [B] = {N, T, F, B}: permanent ROM lock

/-- Monotone informational walk step advancing from Void to [B]. -/
def shtukaWalkStep (x : Sixteen3) : Sixteen3 :=
  if !x.hasN then Sixteen3.join_i x maskN
  else if !x.hasT then Sixteen3.join_i x maskT
  else if !x.hasF then Sixteen3.join_i x maskF
  else if !x.hasB then Sixteen3.join_i x maskB
  else x

/-- GLUT holding: retain the input together with the glut `{T, F}`. -/
def shtukaGlutHold (f : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i f maskGLUT

/-- Total lock: retain the input together with the full register. -/
def shtukaTotalLock (f : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i f maskAll

/-- Lossless Frobenius polarity twist and split-fuse μ ∘ δ = id on
    the native Sixteen3 carrier. -/
def frobTwist16 (x : Sixteen3) : Sixteen3 :=
  Sixteen3.ofBelnap x.hasN x.hasF x.hasT x.hasB

def delta16 (x : Sixteen3) : Sixteen3 × Sixteen3 :=
  (Sixteen3.ofBelnap false x.hasT false x.hasB,
   frobTwist16 (Sixteen3.ofBelnap x.hasN false x.hasF false))

def mu16 (p : Sixteen3 × Sixteen3) : Sixteen3 :=
  let a := p.1
  let b := frobTwist16 p.2
  Sixteen3.ofBelnap b.hasN a.hasT b.hasF a.hasB

theorem mu16_comp_delta16 (x : Sixteen3) : mu16 (delta16 x) = x := by
  cases x with
  | mk hN hT hF hB => rfl

end Imscribing.AbsoluteShtuka.Carrier
