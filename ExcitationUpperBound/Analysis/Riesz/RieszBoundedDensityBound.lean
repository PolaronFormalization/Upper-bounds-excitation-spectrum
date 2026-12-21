import ExcitationUpperBound.Analysis.Riesz.RieszBoundedDensityConvolution
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def rieszNearKernelNormMass : ℝ := ∫ z : Spatial.EuclideanSpace3, ‖rieszKernelOneNear z‖

theorem rieszNearKernelNormMass_nonneg : 0 ≤ rieszNearKernelNormMass := integral_nonneg (fun _ => norm_nonneg _)

/-- Original-kernel pointwise bound from the actual density's L-infinity and
L1 bounds; no singular convolution value is assumed to exist. -/
theorem rieszBoundedDensityConvolution_bound
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Integrable ρ volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) (y : Spatial.EuclideanSpace3) :
    ‖rieszBoundedDensityConvolution ρ y‖ ≤
      A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x, ‖ρ x‖) := by
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integrable_comp_of_integrable hρ
  change Integrable (fun z => ρ (y-z)) volume at ht
  have hnear := integrable_rieszKernelOneNear.norm.const_mul A
  have hfar := ht.norm.const_mul (1/(2*Real.pi^2))
  have hb (z : Spatial.EuclideanSpace3) : ‖rieszKernelOne z*ρ (y-z)‖ ≤
      A*‖rieszKernelOneNear z‖+(1/(2*Real.pi^2))*‖ρ (y-z)‖ := by
    have hρA : ‖ρ (y-z)‖ ≤ A := by simpa only [Real.norm_eq_abs] using hA (y-z)
    calc
      _ ≤ ‖rieszKernelOneNear z*ρ (y-z)‖+‖rieszKernelOneFar z*ρ (y-z)‖ := by
        rw [rieszKernelOne_unit_split,add_mul]
        exact norm_add_le _ _
      _ = ‖rieszKernelOneNear z‖*‖ρ (y-z)‖+‖rieszKernelOneFar z‖*‖ρ (y-z)‖ := by rw [norm_mul,norm_mul]
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_left hρA (norm_nonneg _)).trans_eq (mul_comm _ _))
        (mul_le_mul_of_nonneg_right (rieszKernelOneFar_norm_bound z) (norm_nonneg _))
  have h := norm_integral_le_of_norm_le (hnear.add hfar) (Eventually.of_forall hb)
  simp only [Pi.add_apply] at h
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).measurableEmbedding (fun x => ‖ρ x‖)
  rw [integral_add hnear hfar,integral_const_mul,integral_const_mul,he] at h
  exact h

end Spatial.Analysis
