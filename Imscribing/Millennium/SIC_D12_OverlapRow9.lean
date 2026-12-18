module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_9_0 : ocabConjSlice 9 0 4 = true := by native_decide
theorem ocabConj_9_4 : ocabConjSlice 9 4 4 = true := by native_decide
theorem ocabConj_9_8 : ocabConjSlice 9 8 4 = true := by native_decide
theorem oabCanon_9_0 : oabCanonSlice 9 0 6 = true := by native_decide
theorem ocabCanon_9_0 : ocabCanonSlice 9 0 6 = true := by native_decide
theorem oabCanon_9_6 : oabCanonSlice 9 6 6 = true := by native_decide
theorem ocabCanon_9_6 : ocabCanonSlice 9 6 6 = true := by native_decide

    end SIC.D12.Embedding
