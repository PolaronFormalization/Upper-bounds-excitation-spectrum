import ExcitationUpperBound.Analysis.Riesz.RieszExponentialKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem rieszConvolution_fderiv_data_of_exp
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    {a B C : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h0 : ∀ x, |ρ x| ≤ B*Real.exp (-a*‖x‖))
    (h1 : ∀ x, ‖fderiv ℝ ρ x‖ ≤ C*Real.exp (-a*‖x‖))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => rieszKernelOne z • fderiv ℝ ρ (y-z)) volume ∧
      HasFDerivAt (rieszBoundedDensityConvolution ρ)
        (∫ z, rieszKernelOne z • fderiv ℝ ρ (y-z)) y := by
  let F (x z : Spatial.EuclideanSpace3) : ℝ := rieszKernelOne z*ρ (x-z)
  let D (x z : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 →L[ℝ] ℝ :=
    rieszKernelOne z • fderiv ℝ ρ (x-z)
  let K : ℝ := C*Real.exp (a*(‖y‖+1))
  let g (z : Spatial.EuclideanSpace3) : ℝ := K*(‖rieszKernelOne z‖*Real.exp (-a*‖z‖))
  have hg : Integrable g volume := (integrable_rieszKernelOne_exp ha).const_mul K
  have hiExp : Integrable (fun x : Spatial.EuclideanSpace3 => B*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (integrable_spatial_norm_pow_mul_exp 0 ha).const_mul B
  have hiρ : Integrable ρ volume := hiExp.mono' hρ.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using h0 x))
  have hA : ∀ x, |ρ x| ≤ B := fun x => (h0 x).trans
    ((mul_le_mul_of_nonneg_left (spatial_exp_negative_norm_le_one ha.le x) hB).trans_eq (mul_one _))
  have hFm : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (F x) volume := by
    apply Eventually.of_forall
    intro x
    have hc : Continuous (fun z : Spatial.EuclideanSpace3 => ρ (x-z)) :=
      hρ.continuous.comp (continuous_const.sub continuous_id)
    exact measurable_rieszKernelOne.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hFi : Integrable (F y) volume := integrable_rieszBoundedDensityConvolution ρ hiρ B hA y
  have hDm : AEStronglyMeasurable (D y) volume := by
    have hc : Continuous (fun z : Spatial.EuclideanSpace3 => fderiv ℝ ρ (y-z)) :=
      (hρ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
    exact measurable_rieszKernelOne.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hDb : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball y 1, ‖D x z‖ ≤ g z := by
    filter_upwards [] with z
    intro x hx
    have hs := spatial_exp_difference_local_bound ha.le x y z (Metric.mem_ball.mp hx).le
    calc
      ‖D x z‖ = ‖rieszKernelOne z‖*‖fderiv ℝ ρ (x-z)‖ := norm_smul _ _
      _ ≤ ‖rieszKernelOne z‖*(C*Real.exp (-a*‖x-z‖)) := mul_le_mul_of_nonneg_left (h1 (x-z)) (norm_nonneg _)
      _ ≤ ‖rieszKernelOne z‖*(C*(Real.exp (a*(‖y‖+1))*Real.exp (-a*‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC) (norm_nonneg _)
      _ = g z := by dsimp only [g,K]; ring
  have hDi : Integrable (D y) volume := hg.mono' hDm
    (hDb.mono (fun z hz => hz y (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))))
  have hdiff : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball y 1, HasFDerivAt (fun x => F x z) (D x z) x := by
    filter_upwards [] with z
    intro x _
    have hsub : HasFDerivAt (fun t : Spatial.EuclideanSpace3 => t-z)
        (ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) x := (hasFDerivAt_id x).sub_const z
    have hd := (((hρ.differentiable (by simp)) (x-z)).hasFDerivAt.comp x hsub).const_smul (rieszKernelOne z)
    simp only [Function.comp_def,ContinuousLinearMap.comp_id,smul_eq_mul] at hd
    convert hd using 1 <;> rfl
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1)) hFm hFi hDm hDb hg hdiff
  refine ⟨hDi,?_⟩
  convert hd using 1 <;> rfl

end Spatial.Analysis
