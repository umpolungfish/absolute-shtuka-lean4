module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_1_0 : ocabConjSlice 1 0 4 = true := by native_decide
theorem ocabConj_1_4 : ocabConjSlice 1 4 4 = true := by native_decide
theorem ocabConj_1_8 : ocabConjSlice 1 8 4 = true := by native_decide
theorem oabCanon_1_0 : oabCanonSlice 1 0 6 = true := by native_decide
theorem ocabCanon_1_0 : ocabCanonSlice 1 0 6 = true := by native_decide
theorem oabCanon_1_6 : oabCanonSlice 1 6 6 = true := by native_decide
theorem ocabCanon_1_6 : ocabCanonSlice 1 6 6 = true := by native_decide

    end SIC.D12.Embedding
