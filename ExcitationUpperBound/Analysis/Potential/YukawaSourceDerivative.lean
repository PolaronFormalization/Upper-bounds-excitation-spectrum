import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionSmoothDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Further differentiation of the Yukawa-gradient convolution places the
derivative on the source. No second derivative of the singular kernel is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace Spatial.Analysis

private lemma hasDerivAt_kernel_convolution_source
    (K : Spatial.EuclideanSpace3 → ℝ) (hK : Integrable K volume)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ 1 F)
    (C B : ℝ) (hFb : ∀ y, ‖F y‖ ≤ C)
    (l : Fin 3) (hDb : ∀ y, ‖fderiv ℝ F y (momentumAxis l)‖ ≤ B)
    (x : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, K y • F (x + s • momentumAxis l - y))
      (∫ y, K y • fderiv ℝ F (x + t • momentumAxis l - y) (momentumAxis l)) t := by
  have hDc : Continuous (fun y => fderiv ℝ F y (momentumAxis l)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmeas (s : ℝ) : AEStronglyMeasurable
      (fun y => K y • F (x + s • momentumAxis l - y))
      (volume : Measure Spatial.EuclideanSpace3) := by
    have hc : Continuous (fun y : Spatial.EuclideanSpace3 => F (x + s • momentumAxis l - y)) :=
      hF.continuous.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hint : Integrable (fun y => K y • F (x + t • momentumAxis l - y))
      (volume : Measure Spatial.EuclideanSpace3) := by
    have hc : Continuous (fun y : Spatial.EuclideanSpace3 => F (x + t • momentumAxis l - y)) :=
      hF.continuous.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.smul_bdd C hc.aestronglyMeasurable
      (Eventually.of_forall (fun y => hFb _))
  have hDmeas : AEStronglyMeasurable
      (fun y => K y • fderiv ℝ F (x + t • momentumAxis l - y) (momentumAxis l))
      (volume : Measure Spatial.EuclideanSpace3) := by
    have hc : Continuous (fun y : Spatial.EuclideanSpace3 =>
        fderiv ℝ F (x + t • momentumAxis l - y) (momentumAxis l)) :=
      hDc.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hbound : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, ∀ s ∈ (univ : Set ℝ),
      ‖K y • fderiv ℝ F (x + s • momentumAxis l - y) (momentumAxis l)‖ ≤ ‖K y‖ * B := by
    apply Eventually.of_forall
    intro y s _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hDb _) (norm_nonneg (K y))
  have hdiff : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun q : ℝ => K y • F (x + q • momentumAxis l - y))
        (K y • fderiv ℝ F (x + s • momentumAxis l - y) (momentumAxis l)) s := by
    apply Eventually.of_forall
    intro y s _
    have hd := ((hF.differentiable one_ne_zero).segment_hasDerivAt
      (x - y) (momentumAxis l) s).const_smul (K y)
    have halg (q : ℝ) : x + q • momentumAxis l - y = (x - y) + q • momentumAxis l := by
      abel
    simpa only [Pi.smul_def, halg] using hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
    (F := fun (q : ℝ) (y : Spatial.EuclideanSpace3) => K y • F (x + q • momentumAxis l - y))
    (F' := fun (q : ℝ) (y : Spatial.EuclideanSpace3) =>
      K y • fderiv ℝ F (x + q • momentumAxis l - y) (momentumAxis l))
    (x₀ := t) (s := (univ : Set ℝ))
    (bound := fun y : Spatial.EuclideanSpace3 => ‖K y‖ * B) (Filter.univ_mem)
    (Eventually.of_forall hmeas) hint hDmeas hbound (hK.norm.mul_const B) hdiff).2

/-- Differentiate the actual first-kernel-derivative convolution by moving
one further coordinate derivative onto the smooth bounded source. -/
theorem yukawaDirectionalConvolution_hasDerivAt_source {μ : ℝ} (hμ : 0 < μ)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ 1 F)
    (C B : ℝ) (hFb : ∀ y, ‖F y‖ ≤ C) (j l : Fin 3)
    (hDb : ∀ y, ‖fderiv ℝ F y (momentumAxis l)‖ ≤ B)
    (x : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => yukawaDirectionalConvolution μ j F (x + s • momentumAxis l))
      (yukawaDirectionalConvolution μ j
        (fun y => fderiv ℝ F y (momentumAxis l)) (x + t • momentumAxis l)) t :=
  hasDerivAt_kernel_convolution_source _ (integrable_yukawaKernel_directional hμ (momentumAxis j))
    F hF C B hFb l hDb x t

end Spatial.Analysis
