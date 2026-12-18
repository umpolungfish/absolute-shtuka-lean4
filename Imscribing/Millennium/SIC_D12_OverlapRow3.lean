module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_3_0 : ocabConjSlice 3 0 4 = true := by native_decide
theorem ocabConj_3_4 : ocabConjSlice 3 4 4 = true := by native_decide
theorem ocabConj_3_8 : ocabConjSlice 3 8 4 = true := by native_decide
theorem oabCanon_3_0 : oabCanonSlice 3 0 6 = true := by native_decide
theorem ocabCanon_3_0 : ocabCanonSlice 3 0 6 = true := by native_decide
theorem oabCanon_3_6 : oabCanonSlice 3 6 6 = true := by native_decide
theorem ocabCanon_3_6 : ocabCanonSlice 3 6 6 = true := by native_decide

    end SIC.D12.Embedding
