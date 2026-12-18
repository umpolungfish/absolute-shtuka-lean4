module
import Imscribing.Millennium.GeneralStarkHilbert12Contract
import Imscribing.Millennium.Hilbert12Closure

namespace Judge.Challenge

open scoped NumberField
open Imscribing.Millennium.GeneralStark

/-- Clean restatement of Hilbert's 12th Problem against the explicit-CFT contract. -/
def Hilbert12thContract
    (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  Hilbert12thExplicitCFT K

/-- Solution 3: Closure of Hilbert's 12th Problem against `Hilbert12thContract`. -/
theorem hilbert_twelfth_explicit_cft
    (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] :
    Hilbert12thContract K :=
  Imscribing.Millennium.GeneralStark.hilbert12th_explicit_cft_closed K

end Judge.Challenge
