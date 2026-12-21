import StrongCoupling.Spatial.Analysis.WeakDerivatives
import StrongCoupling.Spatial.Interaction.Model.Coefficient
import ExcitationUpperBound.Analysis.SmoothConvolution
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem weakCutoffL2_eventually_inverseNorm (R : ℝ) (hR : 0 < R) (χ : Spatial.OnePhonon) :
    ∃ L : ℝ, 0 < L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*weakCutoffL2 R χ k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*weakCutoffL2 R χ k := by
  have hc : IsCompact (tsupport (weakPlateauScaled R)) := weakPlateauScaled_hasCompactSupport R hR
  obtain ⟨b,hb⟩ := hc.isBounded.subset_ball (0 : Spatial.EuclideanSpace3)
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro Λ hΛ
  filter_upwards [weakCutoffL2_ae R χ] with k hk
  by_cases hp : weakPlateauScaled R k=0
  · rw [hk,hp,Complex.ofReal_zero,zero_smul,mul_zero,mul_zero]
  · have hmem : k ∈ tsupport (weakPlateauScaled R) := subset_tsupport _ hp
    have hnorm : ‖k‖ ≤ Λ := by
      have hkb := hb hmem
      rw [Metric.mem_ball,dist_zero_right] at hkb
      exact hkb.le.trans ((le_max_right _ _).trans hΛ)
    simp only [SpatialInteraction.Model.cutoff,if_pos hnorm,SpatialInteraction.Model.v,Real.sqrt_one,one_div]

end Spatial.Analysis
