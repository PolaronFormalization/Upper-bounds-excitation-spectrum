import ExcitationUpperBound.Analysis.Riesz.RieszBoundedDensityBound
import ExcitationUpperBound.Analysis.Riesz.RieszExponentialKernel
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem rieszBoundedDensityConvolution_radius_bound
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Continuous ρ)
    {a B R : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hmajorant : ∀ x, |ρ x| ≤ B*Real.exp (-a*R)*Real.exp (-a*‖x‖))
    (y : Spatial.EuclideanSpace3) :
    |rieszBoundedDensityConvolution ρ y| ≤
      B*(rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖)))*Real.exp (-a*R) := by
  let A : ℝ := B*Real.exp (-a*R)
  have hA : 0 ≤ A := mul_nonneg hB (Real.exp_pos _).le
  have hpoint (x : Spatial.EuclideanSpace3) : ‖ρ x‖ ≤ A*Real.exp (-a*‖x‖) := by
    simpa only [Real.norm_eq_abs,A] using hmajorant x
  have hiExp : Integrable (fun x : Spatial.EuclideanSpace3 => A*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (integrable_spatial_norm_pow_mul_exp 0 ha).const_mul A
  have hiρ : Integrable ρ volume := hiExp.mono' hρ.aestronglyMeasurable (Eventually.of_forall hpoint)
  have hL1 := integral_mono_ae hiρ.norm hiExp (Eventually.of_forall hpoint)
  rw [integral_const_mul] at hL1
  have hAb : ∀ x, |ρ x| ≤ A := by
    intro x
    have h := (hpoint x).trans ((mul_le_mul_of_nonneg_left
      (spatial_exp_negative_norm_le_one ha.le x) hA).trans_eq (mul_one _))
    simpa only [Real.norm_eq_abs] using h
  have hb := rieszBoundedDensityConvolution_bound ρ hiρ A hAb y
  rw [Real.norm_eq_abs] at hb
  calc
    _ ≤ A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x, ‖ρ x‖) := hb
    _ ≤ A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(A*(∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1 (by positivity))
    _ = _ := by dsimp only [A]; ring

end Spatial.Analysis
