import ExcitationUpperBound.Fock.Density.BoundedDensityTest
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
import ExcitationUpperBound.Analysis.L2DensityMeasure
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The Weyl scalar is the integral against the ORIGINAL unnormalized field
density. No probability normalization is introduced. -/
theorem boundedDensityTest_pairing_reference (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hb : ∀ y, |g y| ≤ C) (φ : Spatial.Bosons.OneBoson) :
    ⟪φ, boundedDensityTest g hg C hb φ⟫_ℂ =
      ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, ((‖φ y‖ ^ 2 * g y : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [boundedDensityTest_ae g hg C hb φ] with y hy
      have hi : inner ℂ (φ y) (φ y) = ((‖φ y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ y)
      rw [hy, inner_smul_right, hi, Complex.ofReal_mul, mul_comm]
    _ = ((∫ y, ‖φ y‖ ^ 2 * g y : ℝ) : ℂ) := integral_ofReal
    _ = _ := congrArg Complex.ofReal (integral_l2DensityMeasure volume φ g).symm

theorem boundedDensityTest_scaled_pairing_reference (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hb : ∀ y, |g y| ≤ C) (α : ℝ) (φ : Spatial.Bosons.OneBoson) :
    ⟪(α : ℂ) • φ, boundedDensityTest g hg C hb ((α : ℂ) • φ)⟫_ℂ =
      ((α ^ 2 : ℝ) : ℂ) * ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    boundedDensityTest_pairing_reference]
  push_cast
  ring

theorem real_smul_oneBoson_norm_sq (α : ℝ) (φ : Spatial.Bosons.OneBoson) :
    ‖(α : ℂ) • φ‖ ^ 2 = α ^ 2 * ‖φ‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end Spatial.Analysis
