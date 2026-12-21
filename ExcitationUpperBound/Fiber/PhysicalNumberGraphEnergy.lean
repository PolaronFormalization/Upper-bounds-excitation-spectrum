import ExcitationUpperBound.Fiber.ConfigurationFullSpaceSlices
import ExcitationUpperBound.Analysis.Coherent.CoherentBudgetNumberEnergy
import ExcitationUpperBound.Fiber.OriginalDensityCondensationVariance
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Exact original shifted half-number energy on every actual form state. -/
theorem freeFormNumberMap_norm_sq (u : Spatial.Bosons.FreeFormDomain) :
    ‖freeFormNumberMap u‖ ^ 2 = ‖u.val‖ ^ 2 +
      ‖Spatial.Bosons.physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 := by
  have he : (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume
      (originalNumberGraphFamily u) = u.val := by
    apply Lp.ext
    filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL
      (originalNumberGraphFamily u), originalNumberGraphFamily_embedding_ae u] with x hx hu
    exact hx.trans hu
  have hn := electronNumberGraph_numberHalf_physical (originalNumberGraphFamily u) (uniformRootInput u) he
  have h := electronNumberGraph_norm_energy (originalNumberGraphFamily u)
  have hg : ‖originalNumberGraphFamily u‖ = ‖freeFormNumberMap u‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [hg, he, hn] at h
  exact h

/-- The exact square-root decay rate used by the source interaction bound. -/
theorem physicalNumberGraph_decay (C₁ α : ℝ) (hC : 0 ≤ C₁) (ha : 1 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (hmean : α⁻¹ ^ 2 * ‖Spatial.Bosons.physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    α⁻¹ * ‖freeFormNumberMap u‖ ≤ Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29) := by
  have hp : 0 < α := by linarith
  have hn := freeFormNumberMap_norm_sq u
  rw [hunit] at hn
  have hi := inv_sq_le_densityObservableRate α ha
  have hr : (α ^ (-(1 : ℝ) / 29)) ^ 2 = densityObservableRate α := by
    rw [← Real.rpow_mul_natCast hp.le]
    unfold densityObservableRate
    congr 1
    norm_num
  have hs := Real.sq_sqrt (by linarith : 0 ≤ C₁ + 1)
  have hsq : (α⁻¹ * ‖freeFormNumberMap u‖) ^ 2 ≤
      (Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29)) ^ 2 := by
    rw [mul_pow, mul_pow, hs, hr, hn]
    nlinarith only [hmean, hi]
  exact (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hp.le _))).mp hsq

end Spatial.Analysis
