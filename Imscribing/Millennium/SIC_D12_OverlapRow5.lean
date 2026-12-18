module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_5_0 : ocabConjSlice 5 0 4 = true := by native_decide
theorem ocabConj_5_4 : ocabConjSlice 5 4 4 = true := by native_decide
theorem ocabConj_5_8 : ocabConjSlice 5 8 4 = true := by native_decide
theorem oabCanon_5_0 : oabCanonSlice 5 0 6 = true := by native_decide
theorem ocabCanon_5_0 : ocabCanonSlice 5 0 6 = true := by native_decide
theorem oabCanon_5_6 : oabCanonSlice 5 6 6 = true := by native_decide
theorem ocabCanon_5_6 : ocabCanonSlice 5 6 6 = true := by native_decide

    end SIC.D12.Embedding
