import ExcitationUpperBound.Analysis.CenteredEmpiricalDensityObservable
import ExcitationUpperBound.Fiber.PhysicalCenteredDensityCutoff
import ExcitationUpperBound.Fiber.PhysicalDensityScaledVariance
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original empirical density variance as the norm of the ACTUAL physical
density vector, with its original cutoff domain derived. -/
theorem originalEmpiricalDensity_variance_norm (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α r : ℝ) (N : ℕ) (U : Spatial.Bosons.physicalNumberOperator.domain)
    (hu : (cutoff Spatial.Bosons.Sector N).compLp U.val = U.val) :
    Integrable (fun cfg : OriginalConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2) (originalConfigurationMeasure U.val) ∧
    (∫ cfg : OriginalConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2 ∂originalConfigurationMeasure U.val) =
      ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U - (r : ℂ) • U.val‖ ^ 2 := by
  obtain ⟨hi, he⟩ := originalEmpiricalDensity_variance_cutoff_norm g hg C hC hb α r N U.val hu
  exact ⟨hi, he.trans (congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => ‖v‖ ^ 2)
    (physicalCenteredDensityCutoff_eq g hg C hC hb α r N U hu))⟩

/-- Exact source variance estimate against the original physical Born law,
including every collision/repeated index, on the same input number window. -/
theorem originalEmpiricalDensity_weyl_variance_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α : ℝ) (hα : α ≠ 0) (φ : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.physicalNumberOperator.domain) (N : ℕ)
    (hu : (cutoff Spatial.Bosons.Sector N).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val) :
    Integrable (fun cfg : OriginalConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (originalConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ∧
    (∫ cfg : OriginalConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂originalConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ≤
      C ^ 2 * (2 * α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 +
        8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
          ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := by
  obtain ⟨hi, he⟩ := originalEmpiricalDensity_variance_norm g hg C hC hb α
    (∫ y, g y ∂fieldDensityMeasure φ) N (constantWeylNumberInput ((α : ℂ) • φ) U) hu
  exact ⟨hi, he.trans_le (physicalDensity_scaled_variance g hg C hC hb α hα φ U)⟩

end Spatial.Analysis
