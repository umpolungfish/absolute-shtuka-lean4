import Mathlib
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open LinearMap Submodule Module Filter
open scoped InnerProductSpace Topology ContDiff

/-! ## Module 1 — single-space finite-dimensional core -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def hodgeLaplacian (d : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  d.comp d.adjoint + d.adjoint.comp d

lemma inner_apply_adjoint (d : V →ₗ[ℝ] V) (x y : V) :
    ⟪d x, y⟫_ℝ = ⟪x, d.adjoint y⟫_ℝ :=
  calc ⟪d x, y⟫_ℝ = ⟪y, d x⟫_ℝ := real_inner_comm _ _
    _ = ⟪d.adjoint y, x⟫_ℝ := (LinearMap.adjoint_inner_left d x y).symm
    _ = ⟪x, d.adjoint y⟫_ℝ := real_inner_comm _ _

theorem ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint (d : V →ₗ[ℝ] V) :
    LinearMap.ker (hodgeLaplacian d) = LinearMap.ker d ⊓ LinearMap.ker d.adjoint := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : ⟪hodgeLaplacian d x, x⟫_ℝ = 0 := by rw [hx, inner_zero_left]
    have hexpand : ⟪hodgeLaplacian d x, x⟫_ℝ = ‖d.adjoint x‖ ^ 2 + ‖d x‖ ^ 2 := by
      have e1 : ⟪d (d.adjoint x), x⟫_ℝ = ‖d.adjoint x‖ ^ 2 := by
        rw [inner_apply_adjoint, real_inner_self_eq_norm_sq]
      have e2 : ⟪d.adjoint (d x), x⟫_ℝ = ‖d x‖ ^ 2 := by
        rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      calc ⟪hodgeLaplacian d x, x⟫_ℝ
          = ⟪d (d.adjoint x) + d.adjoint (d x), x⟫_ℝ := by
            simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply]
        _ = ⟪d (d.adjoint x), x⟫_ℝ + ⟪d.adjoint (d x), x⟫_ℝ := inner_add_left _ _ _
        _ = ‖d.adjoint x‖ ^ 2 + ‖d x‖ ^ 2 := by rw [e1, e2]
    rw [hexpand] at h0
    have hsq1 : ‖d.adjoint x‖ ^ 2 = 0 := by
      have h1 := sq_nonneg (‖d.adjoint x‖); have h2 := sq_nonneg (‖d x‖); linarith
    have hsq2 : ‖d x‖ ^ 2 = 0 := by
      have h1 := sq_nonneg (‖d.adjoint x‖); have h2 := sq_nonneg (‖d x‖); linarith
    have h1 : d.adjoint x = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq1)
    have h2 : d x = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq2)
    exact mem_inf.mpr ⟨LinearMap.mem_ker.mpr h2, LinearMap.mem_ker.mpr h1⟩
  · intro x hx
    rw [mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker]
    have hexpand : hodgeLaplacian d x = d (d.adjoint x) + d.adjoint (d x) := by
      simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply]
    rw [hexpand, hx.1, hx.2, map_zero, map_zero, add_zero]

lemma range_le_ker_of_sq_zero (d : V →ₗ[ℝ] V) (hd : d.comp d = 0) : range d ≤ LinearMap.ker d := by
  intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [LinearMap.mem_ker]
  have h : d (d y) = (d.comp d) y := rfl
  rw [h, hd, LinearMap.zero_apply]

lemma ker_eq_orthogonal_range_adjoint (d : V →ₗ[ℝ] V) :
    LinearMap.ker d = Submodule.orthogonal (range d.adjoint) := by
  apply le_antisymm
  · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
    have hself : ⟪d x, d x⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_left]
      exact hx _ (mem_range.mpr ⟨d x, rfl⟩)
    exact inner_self_eq_zero.mp hself

lemma ker_adjoint_eq_orthogonal_range (d : V →ₗ[ℝ] V) :
    LinearMap.ker d.adjoint = Submodule.orthogonal (range d) := by
  apply le_antisymm
  · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [inner_apply_adjoint, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
    have hself : ⟪d.adjoint x, d.adjoint x⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_left, real_inner_comm]
      exact hx _ (mem_range.mpr ⟨d.adjoint x, rfl⟩)
    exact inner_self_eq_zero.mp hself

theorem finite_dimensional_hodge_decomposition (d : V →ₗ[ℝ] V) (hd : d.comp d = 0) :
    ⊤ = LinearMap.ker (hodgeLaplacian d) ⊔ range d ⊔ range d.adjoint ∧
    (LinearMap.ker (hodgeLaplacian d)) ⊓ (range d) = ⊥ ∧
    (LinearMap.ker (hodgeLaplacian d)) ⊓ (range d.adjoint) = ⊥ ∧
    (range d) ⊓ (range d.adjoint) = ⊥ := by
  have hlap := ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint d
  have hrange := range_le_ker_of_sq_zero d hd
  have hker := ker_eq_orthogonal_range_adjoint d
  have hkeradj := ker_adjoint_eq_orthogonal_range d
  have htop1 : ⊤ = LinearMap.ker d ⊔ range d.adjoint := by sorry
  have htop2 : ⊤ = LinearMap.ker d.adjoint ⊔ range d := by sorry
  have hsplit : LinearMap.ker d = (LinearMap.ker d ⊓ LinearMap.ker d.adjoint) ⊔ range d := by
    apply le_antisymm
    · intro x hx
      have hx2 : x ∈ LinearMap.ker d.adjoint ⊔ range d := by rw [← htop2]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx2
      have hyker : y ∈ LinearMap.ker d := by
        have h1 : d (y + z) = 0 := LinearMap.mem_ker.mp hx
        have h2 : d z = 0 := LinearMap.mem_ker.mp (hrange hz)
        rw [LinearMap.mem_ker]; rw [map_add d y z, h2, add_zero] at h1; exact h1
      exact Submodule.mem_sup.mpr ⟨y, mem_inf.mpr ⟨hyker, hy⟩, z, hz, rfl⟩
    · exact sup_le inf_le_left hrange
  have hdecomp : ⊤ = LinearMap.ker (hodgeLaplacian d) ⊔ range d ⊔ range d.adjoint := by
    rw [hlap, ← hsplit]; exact htop1
  have hinter1 : LinearMap.ker (hodgeLaplacian d) ⊓ range d = ⊥ := by
    rw [hlap]; apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hadj : d.adjoint (d y) = 0 := LinearMap.mem_ker.mp hx1.2
      have hself : ⟪d y, d y⟫_ℝ = 0 := by rw [inner_apply_adjoint, hadj, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter2 : LinearMap.ker (hodgeLaplacian d) ⊓ range d.adjoint = ⊥ := by
    rw [hlap]; apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : d (d.adjoint y) = 0 := LinearMap.mem_ker.mp hx1.1
      have hself : ⟪d.adjoint y, d.adjoint y⟫_ℝ = 0 := by
        rw [LinearMap.adjoint_inner_left, hd0, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter3 : range d ⊓ range d.adjoint = ⊥ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := mem_range.mp (mem_inf.mp hx).1
      obtain ⟨z, hz⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : d (d y) = 0 := LinearMap.mem_ker.mp (hrange (mem_range.mpr ⟨y, rfl⟩))
      have hself : ⟪x, x⟫_ℝ = 0 := by
        have e : ⟪x, x⟫_ℝ = ⟪d y, d.adjoint z⟫_ℝ := by rw [hy, hz]
        rw [e, ← inner_apply_adjoint d (d y) z, hd0, inner_zero_left]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  exact ⟨hdecomp, hinter1, hinter2, hinter3⟩

/-! ## Module 2 — graded three-space interface (the per-degree form statement)
    `U = Ω^{k-1}`, `V = Ω^k`, `W = Ω^{k+1}`, `d : U → V`, `e : V → W`, `e ∘ d = 0`. -/

namespace HodgeDegree

variable {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

lemma inner_map_adjoint (d : U →ₗ[ℝ] V) (x : U) (y : V) :
    ⟪d x, y⟫_ℝ = ⟪x, d.adjoint y⟫_ℝ :=
  calc ⟪d x, y⟫_ℝ = ⟪y, d x⟫_ℝ := real_inner_comm _ _
    _ = ⟪d.adjoint y, x⟫_ℝ := (LinearMap.adjoint_inner_left d x y).symm
    _ = ⟪x, d.adjoint y⟫_ℝ := real_inner_comm _ _

lemma range_d_le_ker_e (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    range d ≤ LinearMap.ker e := by
  intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [LinearMap.mem_ker]
  have : e (d y) = (e.comp d) y := rfl
  rw [this, h, LinearMap.zero_apply]

lemma range_eAdj_le_ker_dAdj (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    range e.adjoint ≤ LinearMap.ker d.adjoint := by
  intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [LinearMap.mem_ker]
  have h0 : ∀ z : U, ⟪d.adjoint (e.adjoint y), z⟫_ℝ = 0 := by
    intro z
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
    have hd0 : e (d z) = 0 := LinearMap.mem_ker.mp (range_d_le_ker_e d e h (mem_range.mpr ⟨z, rfl⟩))
    rw [hd0, inner_zero_right]
  exact inner_self_eq_zero.mp (h0 _)

lemma ker_e_eq_orth (e : V →ₗ[ℝ] W) : LinearMap.ker e = Submodule.orthogonal (range e.adjoint) := by
  apply le_antisymm
  · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
    have hself : ⟪e x, e x⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_left]
      exact hx _ (mem_range.mpr ⟨e x, rfl⟩)
    exact inner_self_eq_zero.mp hself

lemma ker_dAdj_eq_orth (d : U →ₗ[ℝ] V) :
    LinearMap.ker d.adjoint = Submodule.orthogonal (range d) := by
  apply le_antisymm
  · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [inner_map_adjoint d z x, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
    have hself : ⟪d.adjoint x, d.adjoint x⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_left, real_inner_comm]
      exact hx _ (mem_range.mpr ⟨d.adjoint x, rfl⟩)
    exact inner_self_eq_zero.mp hself

theorem hodge_decomposition_degree (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    ⊤ = (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊔ range d ⊔ range e.adjoint ∧
    (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊓ range d = ⊥ ∧
    (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊓ range e.adjoint = ⊥ ∧
    range d ⊓ range e.adjoint = ⊥ := by
  have hre := range_d_le_ker_e d e h
  have hker_e := ker_e_eq_orth e
  have hker_dAdj := ker_dAdj_eq_orth d
  have htop_e : ⊤ = LinearMap.ker e ⊔ range e.adjoint := by sorry
  have htop_dAdj : ⊤ = LinearMap.ker d.adjoint ⊔ range d := by sorry
  have hsplit : LinearMap.ker e = (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊔ range d := by
    apply le_antisymm
    · intro x hx
      have hx2 : x ∈ LinearMap.ker d.adjoint ⊔ range d := by rw [← htop_dAdj]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx2
      have hyker : y ∈ LinearMap.ker e := by
        have h1 : e (y + z) = 0 := LinearMap.mem_ker.mp hx
        have h2 : e z = 0 := LinearMap.mem_ker.mp (hre hz)
        rw [LinearMap.mem_ker]; rw [map_add e y z, h2, add_zero] at h1; exact h1
      exact Submodule.mem_sup.mpr ⟨y, mem_inf.mpr ⟨hyker, hy⟩, z, hz, rfl⟩
    · exact sup_le inf_le_left hre
  have hdecomp : ⊤ = (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊔ range d ⊔ range e.adjoint := by
    rw [← hsplit]; exact htop_e
  have hinter1 : (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊓ range d = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hadj : d.adjoint (d y) = 0 := LinearMap.mem_ker.mp hx1.2
      have hself : ⟪d y, d y⟫_ℝ = 0 := by
        rw [inner_map_adjoint d y (d y), hadj, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter2 : (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊓ range e.adjoint = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have he : e (e.adjoint y) = 0 := LinearMap.mem_ker.mp hx1.1
      have hself : ⟪e.adjoint y, e.adjoint y⟫_ℝ = 0 := by
        rw [LinearMap.adjoint_inner_left, he, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter3 : range d ⊓ range e.adjoint = ⊥ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := mem_range.mp (mem_inf.mp hx).1
      obtain ⟨z, hz⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : e (d y) = 0 := LinearMap.mem_ker.mp (hre (mem_range.mpr ⟨y, rfl⟩))
      have hself : ⟪x, x⟫_ℝ = 0 := by
        have e1 : ⟪x, x⟫_ℝ = ⟪d y, e.adjoint z⟫_ℝ := by rw [hy, hz]
        have e2 : ⟪d y, e.adjoint z⟫_ℝ = ⟪e (d y), z⟫_ℝ := by sorry
        rw [e1, e2, hd0, inner_zero_left]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  exact ⟨hdecomp, hinter1, hinter2, hinter3⟩

end HodgeDegree

/-! ## Module 3 — `S¹`, Fourier-coefficient model and full analytic completion -/

namespace Circle

open AddCircle

