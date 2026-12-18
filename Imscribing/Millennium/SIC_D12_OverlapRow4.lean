module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_4_0 : ocabConjSlice 4 0 4 = true := by native_decide
theorem ocabConj_4_4 : ocabConjSlice 4 4 4 = true := by native_decide
theorem ocabConj_4_8 : ocabConjSlice 4 8 4 = true := by native_decide
theorem oabCanon_4_0 : oabCanonSlice 4 0 6 = true := by native_decide
theorem ocabCanon_4_0 : ocabCanonSlice 4 0 6 = true := by native_decide
theorem oabCanon_4_6 : oabCanonSlice 4 6 6 = true := by native_decide
theorem ocabCanon_4_6 : ocabCanonSlice 4 6 6 = true := by native_decide

    end SIC.D12.Embedding
