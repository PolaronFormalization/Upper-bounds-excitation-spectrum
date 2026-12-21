import ExcitationUpperBound.Analysis.Potential.YukawaGradient
import ExcitationUpperBound.Analysis.Potential.YukawaWeakDerivative

/-! The quantitative weighted-kernel step for exponential derivative decay.
This module proves bounds for the actual directional Yukawa convolution;
identification with classical electron derivatives is a separate step. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The actual directional kernel convolution, with the derivative on Y. -/
def yukawaDirectionalConvolution (μ : ℝ) (j : Fin 3)
    (F : Spatial.EuclideanSpace3 → ℂ) (x : Spatial.EuclideanSpace3) : ℂ :=
  ∫ y, (fderiv ℝ (yukawaKernel μ) y (momentumAxis j)) • F (x - y)

lemma integrable_exp_mul_yukawaDirectional {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (haμ : a < Real.sqrt μ) (j : Fin 3) :
    Integrable (fun y : Spatial.EuclideanSpace3 => Real.exp (a * ‖y‖) *
      ‖fderiv ℝ (yukawaKernel μ) y (momentumAxis j)‖) volume := by
  have hm : AEStronglyMeasurable
      (fun y : Spatial.EuclideanSpace3 => Real.exp (a * ‖y‖) *
        ‖fderiv ℝ (yukawaKernel μ) y (momentumAxis j)‖)
      (volume : Measure Spatial.EuclideanSpace3) := by
    apply Measurable.aestronglyMeasurable
    have he : Measurable (fun y : Spatial.EuclideanSpace3 => Real.exp (a * ‖y‖)) := by
      fun_prop
    simpa only [Pi.mul_def] using he.mul
      (measurable_fderiv_apply_const ℝ (yukawaKernel μ) (momentumAxis j)).norm
  apply (integrable_exp_mul_yukawa_and_gradient hμ ha haμ).mono' hm
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rw [← yukawaGradient_component]
    exact (PiLp.norm_apply_le (gradient (yukawaKernel μ) y) j).trans
      (le_add_of_nonneg_left (norm_nonneg _)))

/-- A decaying source has an everywhere absolutely convergent directional
Yukawa convolution, with exactly the same exponent. -/
theorem yukawaDirectionalConvolution_exponential_bound {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (haμ : a < Real.sqrt μ) (hC : 0 ≤ C)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : Continuous F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => (fderiv ℝ (yukawaKernel μ) y (momentumAxis j)) • F (x - y)) volume ∧
    ‖yukawaDirectionalConvolution μ j F x‖ ≤
      (C * ∫ y : Spatial.EuclideanSpace3, Real.exp (a * ‖y‖) *
        ‖fderiv ℝ (yukawaKernel μ) y (momentumAxis j)‖) * Real.exp (-a * ‖x‖) := by
  let D := fun y => fderiv ℝ (yukawaKernel μ) y (momentumAxis j)
  let W := fun y : Spatial.EuclideanSpace3 => Real.exp (a * ‖y‖) * ‖D y‖
  let G := fun y => D y • F (x - y)
  have hW : Integrable W volume := integrable_exp_mul_yukawaDirectional hμ ha haμ j
  have hGmeas : AEStronglyMeasurable G (volume : Measure Spatial.EuclideanSpace3) := by
    have hc : Continuous (fun y => F (x - y)) := hF.comp (continuous_const.sub continuous_id)
    simpa only [G, Pi.smul_def'] using
      (integrable_yukawaKernel_directional hμ (momentumAxis j)).aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hb (y : Spatial.EuclideanSpace3) :
      ‖G y‖ ≤ (C * Real.exp (-a * ‖x‖)) * W y := by
    have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      calc
        ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hexp : Real.exp (-a * ‖x - y‖) ≤
        Real.exp (-a * ‖x‖) * Real.exp (a * ‖y‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsource : ‖F (x - y)‖ ≤
        C * (Real.exp (-a * ‖x‖) * Real.exp (a * ‖y‖)) :=
      (hdec (x - y)).trans (mul_le_mul_of_nonneg_left hexp hC)
    change ‖D y • F (x - y)‖ ≤
      (C * Real.exp (-a * ‖x‖)) * (Real.exp (a * ‖y‖) * ‖D y‖)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hsource (norm_nonneg (D y))).trans_eq (by ring)
  have hG : Integrable G volume :=
    (hW.const_mul (C * Real.exp (-a * ‖x‖))).mono' hGmeas (Eventually.of_forall hb)
  refine ⟨hG, ?_⟩
  change ‖∫ y, G y‖ ≤ (C * ∫ y, W y) * Real.exp (-a * ‖x‖)
  calc
    _ ≤ ∫ y, ‖G y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * Real.exp (-a * ‖x‖)) * W y :=
      integral_mono hG.norm (hW.const_mul _) hb
    _ = _ := by rw [integral_const_mul]; ring

end Spatial.Analysis
