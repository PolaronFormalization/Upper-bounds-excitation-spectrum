import ExcitationUpperBound.Analysis.Riesz.RieszBoundedDensityConvolution
import ExcitationUpperBound.Pekar.Decay.ExponentialMoments
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem spatial_exp_negative_norm_le_one {a : ℝ} (ha : 0 ≤ a) (x : Spatial.EuclideanSpace3) :
    Real.exp (-a*‖x‖) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (norm_nonneg _))

theorem integrable_rieszKernelOne_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Spatial.EuclideanSpace3 => ‖rieszKernelOne z‖*Real.exp (-a*‖z‖)) volume := by
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using integrable_spatial_norm_pow_mul_exp 0 ha
  have hb : ∀ x : Spatial.EuclideanSpace3, |Real.exp (-a*‖x‖)| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact spatial_exp_negative_norm_le_one ha.le x
  have h := integrable_rieszBoundedDensityConvolution (fun x => Real.exp (-a*‖x‖)) hi 1 hb 0
  simp only [zero_sub,norm_neg] at h
  have he : (fun z : Spatial.EuclideanSpace3 => ‖rieszKernelOne z‖*Real.exp (-a*‖z‖))=
      (fun z => rieszKernelOne z*Real.exp (-a*‖z‖)) := by
    funext z
    rw [Real.norm_eq_abs,abs_of_nonneg (rieszKernelOne_nonneg z)]
  rw [he]
  exact h

theorem spatial_exp_difference_local_bound {a : ℝ} (ha : 0 ≤ a)
    (x y z : Spatial.EuclideanSpace3) (hx : dist x y ≤ 1) :
    Real.exp (-a*‖x-z‖) ≤ Real.exp (a*(‖y‖+1))*Real.exp (-a*‖z‖) := by
  have h1 := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right] at h1
  have h2 := norm_sub_le x (x-z)
  rw [sub_sub_cancel] at h2
  have hn : ‖z‖ ≤ ‖x-z‖+‖y‖+1 := by linarith only [h1,h2,hx]
  have hm := mul_le_mul_of_nonneg_left hn ha
  have h3 : -a*‖x-z‖ ≤ a*(‖y‖+1)+(-a*‖z‖) := by nlinarith only [hm]
  calc
    _ ≤ Real.exp (a*(‖y‖+1)+(-a*‖z‖)) := Real.exp_le_exp.mpr h3
    _ = _ := Real.exp_add _ _

end Spatial.Analysis
