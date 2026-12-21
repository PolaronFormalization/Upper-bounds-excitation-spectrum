import ExcitationUpperBound.Fiber.PhysicalDensityCenteredVariance
import ExcitationUpperBound.Analysis.BoundedDensityReferencePairing
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact source coupling-scaled centered density bound, on the original
physical strong number domain and original unnormalized field density. -/
theorem physicalDensity_scaled_variance (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α : ℝ) (hα : α ≠ 0) (φ : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.physicalNumberOperator.domain) :
    ‖((α⁻¹ ^ 2 : ℝ) : ℂ) •
          physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput ((α : ℂ) • φ) U) -
        ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) •
          (constantWeylNumberInput ((α : ℂ) • φ) U).val‖ ^ 2 ≤
      C ^ 2 * (2 * α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 +
        8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
          ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := by
  let V := constantWeylNumberInput ((α : ℂ) • φ) U
  let c := ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ)
  let d := ⟪(α : ℂ) • φ, boundedDensityTest g hg C hb ((α : ℂ) • φ)⟫_ℂ
  let D := physicalBoundedDensityOnNumber g hg C hC hb V
  let Z := ‖U.val‖ ^ 2 + ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2
  have hr : α⁻¹ ^ 2 * α ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hα, one_pow]
  have hc : ((α⁻¹ ^ 2 : ℝ) : ℂ) * d = c := by
    have hd := boundedDensityTest_scaled_pairing_reference g hg C hb α φ
    change d = ((α ^ 2 : ℝ) : ℂ) * c at hd
    rw [hd, ← mul_assoc, ← Complex.ofReal_mul, hr, Complex.ofReal_one, one_mul]
  have hv : ((α⁻¹ ^ 2 : ℝ) : ℂ) • (D - d • V.val) =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • D - c • V.val := by
    rw [smul_sub, smul_smul, hc]
  have hn : ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • D - c • V.val‖ ^ 2 =
      α⁻¹ ^ 4 * ‖D - d • V.val‖ ^ 2 := by
    rw [← hv, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg α⁻¹)]
    ring
  have h := physicalDensity_centered_variance g hg C hC hb ((α : ℂ) • φ) U
  have hs := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ α⁻¹ ^ 4)
  have hcancel : α⁻¹ ^ 4 * α ^ 2 = α⁻¹ ^ 2 := by
    calc
      _ = α⁻¹ ^ 2 * (α⁻¹ ^ 2 * α ^ 2) := by ring
      _ = _ := by rw [hr, mul_one]
  calc
    _ = α⁻¹ ^ 4 * ‖D - d • V.val‖ ^ 2 := hn
    _ ≤ α⁻¹ ^ 4 * (C ^ 2 * (2 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 +
        8 * ‖(α : ℂ) • φ‖ ^ 2 * Z)) := hs
    _ = C ^ 2 * (2 * α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 +
        8 * ‖φ‖ ^ 2 * (α⁻¹ ^ 4 * α ^ 2) * Z) := by
      rw [real_smul_oneBoson_norm_sq]
      ring
    _ = _ := by rw [hcancel]

end Spatial.Analysis
