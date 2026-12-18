module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_10_0 : ocabConjSlice 10 0 4 = true := by native_decide
theorem ocabConj_10_4 : ocabConjSlice 10 4 4 = true := by native_decide
theorem ocabConj_10_8 : ocabConjSlice 10 8 4 = true := by native_decide
theorem oabCanon_10_0 : oabCanonSlice 10 0 6 = true := by native_decide
theorem ocabCanon_10_0 : ocabCanonSlice 10 0 6 = true := by native_decide
theorem oabCanon_10_6 : oabCanonSlice 10 6 6 = true := by native_decide
theorem ocabCanon_10_6 : ocabCanonSlice 10 6 6 = true := by native_decide

    end SIC.D12.Embedding
