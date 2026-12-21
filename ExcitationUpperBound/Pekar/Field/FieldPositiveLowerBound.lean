import ExcitationUpperBound.Pekar.Field.FieldConvolutionGeometry
import ExcitationUpperBound.Analysis.Riesz.RieszDensityChangeVariables
import ExcitationUpperBound.Analysis.Riesz.RieszKernelPositiveLower
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

theorem integral_pekarSmoothDensity_unitBall_pos :
    0 < ∫ x in Metric.ball (0 : Spatial.EuclideanSpace3) 1, pekarSmoothDensity x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun x => (pekarSmoothDensity_pos x).le))
    integrable_pekarSmoothDensity.integrableOn).mpr
  have hs : Function.support pekarSmoothDensity=univ := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (pekarSmoothDensity_pos x).ne'
  rw [hs,univ_inter]
  exact Metric.measure_ball_pos (μ := volume) 0 zero_lt_one

/-- The source lower tail for the SAME ordinary representative of the ORIGINAL
chosen field. The single singular point is excluded only on a volume-null set. -/
theorem pekarFieldConvolutionRepresentative_positive_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Spatial.EuclideanSpace3,
      c/(1+‖y‖)^2 ≤ pekarFieldConvolutionRepresentative y := by
  let m : ℝ := ∫ x in Metric.ball (0 : Spatial.EuclideanSpace3) 1, pekarSmoothDensity x
  have hm : 0 < m := integral_pekarSmoothDensity_unitBall_pos
  let c : ℝ := m/(2*Real.pi^2)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  intro y
  let C : ℝ := 1/(2*Real.pi^2*(1+‖y‖)^2)
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_bounded
  have hi := integrable_rieszBoundedDensity_electronIntegrand pekarSmoothDensity integrable_pekarSmoothDensity A hA y
  have hminor : Integrable ((Metric.ball (0 : Spatial.EuclideanSpace3) 1).indicator
      (fun x => C*pekarSmoothDensity x)) volume :=
    (integrable_pekarSmoothDensity.const_mul C).indicator measurableSet_ball
  have hpoint : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      (Metric.ball (0 : Spatial.EuclideanSpace3) 1).indicator (fun x => C*pekarSmoothDensity x) x ≤
        rieszKernelOne (y-x)*pekarSmoothDensity x := by
    filter_upwards [show ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ y from by rw [ae_iff]; simp] with x hxy
    by_cases hx : x ∈ Metric.ball (0 : Spatial.EuclideanSpace3) 1
    · rw [indicator_of_mem hx]
      apply mul_le_mul_of_nonneg_right _ (pekarSmoothDensity_pos x).le
      apply rieszKernelOne_lower_of_norm_bound (y-x) (sub_ne_zero.mpr hxy.symm) (1+‖y‖) (by positivity)
      have hxn : ‖x‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
      exact (norm_sub_le y x).trans (by linarith)
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (rieszKernelOne_nonneg _) (pekarSmoothDensity_pos x).le
  have h := integral_mono_ae hminor hi hpoint
  rw [integral_indicator measurableSet_ball,integral_const_mul] at h
  rw [←rieszBoundedDensityConvolution_electronIntegral] at h
  calc
    c/(1+‖y‖)^2 = C*m := by dsimp only [c,C]; rw [div_div]; ring
    _ ≤ pekarFieldConvolutionRepresentative y := h

end Spatial.Analysis
