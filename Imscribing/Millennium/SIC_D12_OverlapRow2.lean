module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_2_0 : ocabConjSlice 2 0 4 = true := by native_decide
theorem ocabConj_2_4 : ocabConjSlice 2 4 4 = true := by native_decide
theorem ocabConj_2_8 : ocabConjSlice 2 8 4 = true := by native_decide
theorem oabCanon_2_0 : oabCanonSlice 2 0 6 = true := by native_decide
theorem ocabCanon_2_0 : ocabCanonSlice 2 0 6 = true := by native_decide
theorem oabCanon_2_6 : oabCanonSlice 2 6 6 = true := by native_decide
theorem ocabCanon_2_6 : ocabCanonSlice 2 6 6 = true := by native_decide

    end SIC.D12.Embedding
