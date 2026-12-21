import ExcitationUpperBound.Analysis.Potential.YukawaDerivative
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The source's actual Euclidean gradient, identified with the canonical
Fréchet differential by the existing Riesz isometry. No gradient at the
singular point is asserted to exist. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma yukawaGradient_component (μ : ℝ) (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    gradient (yukawaKernel μ) x j = fderiv ℝ (yukawaKernel μ) x (momentumAxis j) := by
  have he : ⟪gradient (yukawaKernel μ) x, momentumAxis j⟫_ℝ =
      fderiv ℝ (yukawaKernel μ) x (momentumAxis j) := inner_gradient_left
  simpa only [momentumAxis, EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using he

theorem norm_gradient_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    ‖gradient (yukawaKernel μ) x‖ = yukawaGradientRadialDensity μ x := by
  change ‖(InnerProductSpace.toDual ℝ Spatial.EuclideanSpace3).symm
    (fderiv ℝ (yukawaKernel μ) x)‖ = _
  rw [(InnerProductSpace.toDual ℝ Spatial.EuclideanSpace3).symm.norm_map]
  exact norm_fderiv_yukawaKernel hμ hx

/-- The exact weighted integrability assertion for the actual Euclidean
gradient. Its weak-derivative interpretation is supplied separately by the
cutoff integration-by-parts argument. -/
theorem integrable_exp_mul_yukawa_and_gradient {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (haμ : a < Real.sqrt μ) :
    Integrable (fun x : Spatial.EuclideanSpace3 => Real.exp (a * ‖x‖) *
      (‖yukawaKernel μ x‖ + ‖gradient (yukawaKernel μ) x‖)) volume := by
  have hi := (integrable_exp_mul_yukawaKernel hμ ha haμ).add
    (integrable_exp_mul_yukawaGradientRadialDensity hμ ha haμ)
  have hn : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  apply hi.congr
  filter_upwards [hn] with x hx
  change Real.exp (a * ‖x‖) * yukawaKernel μ x +
    Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x =
      Real.exp (a * ‖x‖) * (‖yukawaKernel μ x‖ + ‖gradient (yukawaKernel μ) x‖)
  rw [Real.norm_of_nonneg (yukawaKernel_nonneg μ x), norm_gradient_yukawaKernel hμ hx]
  ring

end Spatial.Analysis
