import ExcitationUpperBound.Fiber.OriginalEmpiricalDensityVariance
import ExcitationUpperBound.Fock.DisplacedStateNumberSecondMoment
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def densityObservableRate (α : ℝ) : ℝ := α ^ (-(2 : ℝ) / 29)

def densityCondensationVarianceConstant (C₀ C₁ : ℝ) (φ : Spatial.Bosons.OneBoson) : ℝ :=
  2 * displacedNumberMomentConstant C₀ φ * C₁ + 8 * ‖φ‖ ^ 2 * (C₁ + 1)

theorem inv_sq_le_densityObservableRate (α : ℝ) (ha : 1 ≤ α) : α⁻¹ ^ 2 ≤ densityObservableRate α := by
  have he : α⁻¹ ^ 2 = α ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
  exact he.le.trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))

/-- Source alpha^(-2/29) variance from the ACTUAL half-number moment and
original hard cutoff. The strong second moment is proved, not assumed. -/
theorem originalDensity_condensation_variance (C₀ C₁ : ℝ) (hC : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (φ : Spatial.Bosons.OneBoson) (α : ℝ) (ha : 1 ≤ α) (U : Spatial.Bosons.physicalNumberOperator.domain)
    (hunit : ‖U.val‖ ^ 2 = 1)
    (hcut : (cutoff Spatial.Bosons.Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val)
    (hmean : α⁻¹ ^ 2 * ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 ≤
      C₁ * densityObservableRate α)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) :
    Integrable (fun cfg : OriginalConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (originalConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ∧
    (∫ cfg : OriginalConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂originalConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ≤
      B ^ 2 * densityCondensationVarianceConstant C₀ C₁ φ * densityObservableRate α := by
  have hα : α ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  obtain ⟨hi, hv⟩ := originalEmpiricalDensity_weyl_variance_bound g hg B hB hb α hα φ U ⌊C₀ * α ^ 2⌋₊ hcut
  refine ⟨hi, ?_⟩
  let K := displacedNumberMomentConstant C₀ φ
  let ε := densityObservableRate α
  have hK : 0 ≤ K := by
    dsimp only [K, displacedNumberMomentConstant]
    positivity
  have hs := displacedStateNumberSecondMoment C₀ α hC ha φ U hcut
  have hN : α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 ≤ K * (C₁ * ε) := by
    calc
      _ ≤ K * (α⁻¹ ^ 2 * ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2) := by
        simpa only [mul_assoc] using hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean hK
  have hZ : α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
      ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2) ≤ (C₁ + 1) * ε := by
    rw [hunit, mul_add, mul_one]
    calc
      _ ≤ ε + C₁ * ε := add_le_add (inv_sq_le_densityObservableRate α ha) hmean
      _ = _ := by ring
  have hbudget := add_le_add (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 8 * ‖φ‖ ^ 2))
  have hbudget' : 2 * α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 +
      8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
        ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2) ≤
      2 * (K * (C₁ * ε)) + 8 * ‖φ‖ ^ 2 * ((C₁ + 1) * ε) := by
    simpa only [mul_assoc] using hbudget
  calc
    _ ≤ B ^ 2 * (2 * α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 +
      8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
        ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := hv
    _ ≤ B ^ 2 * (2 * (K * (C₁ * ε)) + 8 * ‖φ‖ ^ 2 * ((C₁ + 1) * ε)) :=
      mul_le_mul_of_nonneg_left hbudget' (sq_nonneg B)
    _ = _ := by dsimp only [densityCondensationVarianceConstant, K, ε]; ring

end Spatial.Analysis
