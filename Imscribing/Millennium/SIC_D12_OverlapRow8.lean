module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_8_0 : ocabConjSlice 8 0 4 = true := by native_decide
theorem ocabConj_8_4 : ocabConjSlice 8 4 4 = true := by native_decide
theorem ocabConj_8_8 : ocabConjSlice 8 8 4 = true := by native_decide
theorem oabCanon_8_0 : oabCanonSlice 8 0 6 = true := by native_decide
theorem ocabCanon_8_0 : ocabCanonSlice 8 0 6 = true := by native_decide
theorem oabCanon_8_6 : oabCanonSlice 8 6 6 = true := by native_decide
theorem ocabCanon_8_6 : ocabCanonSlice 8 6 6 = true := by native_decide

    end SIC.D12.Embedding
