import ExcitationUpperBound.Analysis.Forms.RayleighQuotient
import ExcitationUpperBound.Analysis.Forms.VariationalOrder

/-!
# Injective transport of finite-dimensional trial spaces

The injective-transport assertion of blueprint `lem:bp-minmax-transport`
(`VariationalOrderAndTransport`). The range of the given linear map is
the target trial space; normalization is used only in the scalar estimate.
-/

namespace SpatialVariational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- An injective linear transport satisfying a uniform Rayleigh-quotient
bound yields an upper bound for the target min-max value. -/
theorem minmaxValue_le_of_injective_transport
    (q : Spatial.Operators.AlgebraicForm E) (r : Spatial.Operators.AlgebraicForm F)
    {n : ℕ} (hn : 0 < n) (V : Submodule ℂ E)
    (hV : V ∈ trialSubspaces (E := E) n)
    (T : V →ₗ[ℂ] F) (hT : Function.Injective T)
    {b : ℝ} (hr : ∀ v, b * ‖v‖ ^ 2 ≤ energy r v)
    {A B : ℝ} (hA : 0 ≤ A)
    (hquot : ∀ u : V, u ≠ 0 →
      energy r (T u) / ‖T u‖ ^ 2 ≤ A * (energy q (u : E) / ‖(u : E)‖ ^ 2) + B) :
    minmaxValue r n ≤ A * rayleighSup q V + B := by
  letI : FiniteDimensional ℂ V := hV.1
  let W : Submodule ℂ F := LinearMap.range T
  have hW : W ∈ trialSubspaces (E := F) n := by
    refine ⟨inferInstance, ?_⟩
    exact (LinearMap.finrank_range_of_inj hT).trans hV.2
  letI : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hW.2]; exact hn)
  apply (minmaxValue_le_rayleighSup r hr hn hW).trans
  apply rayleighSup_le_of_unit_bound r W
  intro v hv
  have hvF : ‖(v : F)‖ = 1 := hv
  have hv0 : (v : F) ≠ 0 := norm_pos_iff.mp (by rw [hvF]; norm_num)
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp v.property
  have hu0 : u ≠ 0 := by
    intro hz
    apply hv0
    rw [← hu, hz, map_zero]
  have hnormalize : energy r (v : F) = energy r (T u) / ‖T u‖ ^ 2 := by
    rw [hu, hvF, one_pow, div_one]
  calc
    energy r (v : F) = energy r (T u) / ‖T u‖ ^ 2 := hnormalize
    _ ≤ A * (energy q (u : E) / ‖(u : E)‖ ^ 2) + B := hquot u hu0
    _ ≤ A * rayleighSup q V + B := by
      have h := mul_le_mul_of_nonneg_left (rayleighQuotient_le_rayleighSup q V hu0) hA
      linarith

end SpatialVariational
