module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_7_0 : ocabConjSlice 7 0 4 = true := by native_decide
theorem ocabConj_7_4 : ocabConjSlice 7 4 4 = true := by native_decide
theorem ocabConj_7_8 : ocabConjSlice 7 8 4 = true := by native_decide
theorem oabCanon_7_0 : oabCanonSlice 7 0 6 = true := by native_decide
theorem ocabCanon_7_0 : ocabCanonSlice 7 0 6 = true := by native_decide
theorem oabCanon_7_6 : oabCanonSlice 7 6 6 = true := by native_decide
theorem ocabCanon_7_6 : ocabCanonSlice 7 6 6 = true := by native_decide

    end SIC.D12.Embedding
