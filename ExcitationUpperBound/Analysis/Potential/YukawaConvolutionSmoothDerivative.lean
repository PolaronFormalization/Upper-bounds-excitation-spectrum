import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionCutoff
import ExcitationUpperBound.Analysis.SegmentCalculus
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Passage from compact smooth Yukawa sources to actual smooth exponentially
bounded sources, through uniform convergence of both functions and derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff Convolution
namespace Spatial.Analysis

private lemma differentiable_yukawaConvolution_compactTest {μ : ℝ} (hμ : 0 < μ)
    (φ : CompactSchwartzTest) : Differentiable ℝ (yukawaConvolution μ φ.val) := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have heq : (yukawaKernel μ ⋆[L, volume] φ.val) = yukawaConvolution μ φ.val := by
    funext x
    exact (yukawaConvolution_kernel_first μ φ.val x).symm
  intro x
  have hd := φ.property.hasFDerivAt_convolution_right L
    (yukawaKernel_integrable hμ).locallyIntegrable (φ.val.smooth 1) x
  rw [heq] at hd
  exact hd.differentiableAt

/-- The actual ordinary Yukawa convolution has the asserted derivative on
every coordinate line. This is a proved uniform derivative-limit assertion,
not a distributional identity supplied as a hypothesis. -/
theorem yukawaConvolution_hasDerivAt_segment {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (j : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => yukawaConvolution μ F (x + s • momentumAxis j))
      (yukawaDirectionalConvolution μ j F (x + t • momentumAxis j)) t := by
  let R := fun n : ℕ => (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let φ := fun n => yukawaSourceCutoff F hF (R n) (hR n)
  have hrad : Tendsto (fun n : ℕ => a * R n) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have heps : Tendsto (fun n : ℕ => C * Real.exp (-a * R n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrad).const_mul C
  have hDY : Tendsto (fun n : ℕ => (C * Real.exp (-a * R n)) *
      ∫ y : Spatial.EuclideanSpace3, ‖fderiv ℝ (yukawaKernel μ) y (momentumAxis j)‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using heps.mul_const
      (∫ y : Spatial.EuclideanSpace3, ‖fderiv ℝ (yukawaKernel μ) y (momentumAxis j)‖)
  have hY : Tendsto (fun n : ℕ => (C * Real.exp (-a * R n)) *
      ∫ y : Spatial.EuclideanSpace3, ‖yukawaKernel μ y‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using heps.mul_const
      (∫ y : Spatial.EuclideanSpace3, ‖yukawaKernel μ y‖)
  have herr (n : ℕ) := yukawaSourceCutoff_convolution_errors hμ ha hC F hF hdec (R n) (hR n)
  have huniform : TendstoUniformly
      (fun (n : ℕ) (s : ℝ) => yukawaDirectionalConvolution μ j (φ n).val (x + s • momentumAxis j))
      (fun s => yukawaDirectionalConvolution μ j F (x + s • momentumAxis j)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hDY.eventually (gt_mem_nhds hε)] with n hn s
    rw [dist_eq_norm, norm_sub_rev]
    exact ((herr n).2 j (x + s • momentumAxis j)).trans_lt hn
  have hderiv : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      HasDerivAt (fun q : ℝ => yukawaConvolution μ (φ n).val (x + q • momentumAxis j))
        (yukawaDirectionalConvolution μ j (φ n).val (x + s • momentumAxis j)) s := by
    apply Eventually.of_forall
    intro n s
    have hd := (differentiable_yukawaConvolution_compactTest hμ (φ n)).segment_hasDerivAt
      x (momentumAxis j) s
    rw [fderiv_yukawaConvolution_compactTest hμ (φ n) j] at hd
    exact hd
  have hpoint : ∀ s : ℝ, Tendsto
      (fun n => yukawaConvolution μ (φ n).val (x + s • momentumAxis j)) atTop
      (𝓝 (yukawaConvolution μ F (x + s • momentumAxis j))) := by
    intro s
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (herr n).1 (x + s • momentumAxis j)) hY
  exact hasDerivAt_of_tendstoUniformly huniform hderiv hpoint t

/-- If an already differentiable representative equals the actual Yukawa
convolution, its ordinary coordinate derivative is the directional-kernel
convolution. The preceding theorem supplies the derivative identity. -/
theorem fderiv_yukawaConvolution_of_differentiable_representative {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (g : Spatial.EuclideanSpace3 → ℂ) (hg : Differentiable ℝ g)
    (heq : g = yukawaConvolution μ F) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ g x (momentumAxis j) = yukawaDirectionalConvolution μ j F x := by
  have h1 := hg.segment_hasDerivAt x (momentumAxis j) (0 : ℝ)
  have h2 := yukawaConvolution_hasDerivAt_segment hμ ha hC F hF hdec j x (0 : ℝ)
  rw [← heq] at h2
  simpa only [zero_smul, add_zero] using h1.unique h2

end Spatial.Analysis
