module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_11_0 : ocabConjSlice 11 0 4 = true := by native_decide
theorem ocabConj_11_4 : ocabConjSlice 11 4 4 = true := by native_decide
theorem ocabConj_11_8 : ocabConjSlice 11 8 4 = true := by native_decide
theorem oabCanon_11_0 : oabCanonSlice 11 0 6 = true := by native_decide
theorem ocabCanon_11_0 : ocabCanonSlice 11 0 6 = true := by native_decide
theorem oabCanon_11_6 : oabCanonSlice 11 6 6 = true := by native_decide
theorem ocabCanon_11_6 : ocabCanonSlice 11 6 6 = true := by native_decide

    end SIC.D12.Embedding
