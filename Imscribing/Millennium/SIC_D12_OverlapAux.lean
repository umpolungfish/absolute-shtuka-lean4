module
import Imscribing.Millennium.SIC_D12_OverlapBase

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace SIC.D12.Embedding
open SIC.D12.ExistenceRing

/-- zeta powers through exponent 12 have canonical 7-bit keys. -/
theorem zpow_canon_all :
    ((List.range 13).all fun n =>
      (zpow n).all fun p => decide (p.1 < 128)) = true := by
  native_decide

/-- Both coordinate and conjugate-coordinate keys lie in the 7-bit domain. -/
theorem rZ_keys_canon :
    (List.range 12).all (fun k =>
      ((rZ k).all fun p => decide (p.1 < 128)) &&
      ((rZB k).all fun p => decide (p.1 < 128))) = true := by
  native_decide

end SIC.D12.Embedding
