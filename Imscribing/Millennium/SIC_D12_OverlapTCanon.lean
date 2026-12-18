module
import Imscribing.Millennium.SIC_D12_OverlapBase

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace SIC.D12.Embedding
open SIC.D12.ExistenceRing

theorem tCanon_0 : tCanonRow 0 = true := by native_decide

theorem tCanon_1 : tCanonRow 1 = true := by native_decide

theorem tCanon_2 : tCanonRow 2 = true := by native_decide

theorem tCanon_3 : tCanonRow 3 = true := by native_decide

theorem tCanon_4 : tCanonRow 4 = true := by native_decide

theorem tCanon_5 : tCanonRow 5 = true := by native_decide

theorem tCanon_6 : tCanonRow 6 = true := by native_decide

theorem tCanon_7 : tCanonRow 7 = true := by native_decide

theorem tCanon_8 : tCanonRow 8 = true := by native_decide

theorem tCanon_9 : tCanonRow 9 = true := by native_decide

theorem tCanon_10 : tCanonRow 10 = true := by native_decide

theorem tCanon_11 : tCanonRow 11 = true := by native_decide

end SIC.D12.Embedding
