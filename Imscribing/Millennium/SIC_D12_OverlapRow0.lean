module
import Imscribing.Millennium.SIC_D12_OverlapBase

    set_option Elab.async false
    set_option maxRecDepth 16000
    set_option maxHeartbeats 10000000

    namespace SIC.D12.Embedding

    open SIC.D12.ExistenceRing

    theorem ocabConj_0_0 : ocabConjSlice 0 0 4 = true := by native_decide
theorem ocabConj_0_4 : ocabConjSlice 0 4 4 = true := by native_decide
theorem ocabConj_0_8 : ocabConjSlice 0 8 4 = true := by native_decide
theorem oabCanon_0_0 : oabCanonSlice 0 0 6 = true := by native_decide
theorem ocabCanon_0_0 : ocabCanonSlice 0 0 6 = true := by native_decide
theorem oabCanon_0_6 : oabCanonSlice 0 6 6 = true := by native_decide
theorem ocabCanon_0_6 : ocabCanonSlice 0 6 6 = true := by native_decide

    end SIC.D12.Embedding
