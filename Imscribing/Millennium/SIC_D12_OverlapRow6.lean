module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_6_0 : ocabConjSlice 6 0 4 = true := by native_decide
theorem ocabConj_6_4 : ocabConjSlice 6 4 4 = true := by native_decide
theorem ocabConj_6_8 : ocabConjSlice 6 8 4 = true := by native_decide
theorem oabCanon_6_0 : oabCanonSlice 6 0 6 = true := by native_decide
theorem ocabCanon_6_0 : ocabCanonSlice 6 0 6 = true := by native_decide
theorem oabCanon_6_6 : oabCanonSlice 6 6 6 = true := by native_decide
theorem ocabCanon_6_6 : ocabCanonSlice 6 6 6 = true := by native_decide

    end SIC.D12.Embedding
