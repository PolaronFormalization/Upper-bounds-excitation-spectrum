import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffDensities
import ExcitationUpperBound.Analysis.Riesz.RieszCompactDerivativeTransfer
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarNearDensity_kernel_separation (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) :
    ∀ x ∈ tsupport (pekarNearDensity R), 2*(R/2) < ‖y-x‖ := by
  intro x hx
  have hxs := pekarNearDensity_support R hR hx
  have hxn : ‖x‖ ≤ 2*R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hxs
  have ht : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
    calc
      _ = ‖(y-x)+x‖ := congrArg norm (sub_add_cancel y x).symm
      _ ≤ _ := norm_add_le _ _
  linarith only [hR,hy,hxn,ht]

theorem pekarNearDensity_word_transfer (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) (w : List (Fin 3)) :
    Integrable (fun x => rieszKernelOne (y-x)*coordinateWordDerivative w (pekarNearDensity R) x) volume ∧
    Integrable (fun x => coordinateWordDerivative w.reverse rieszKernelOne (y-x)*pekarNearDensity R x) volume ∧
    (∫ x, rieszKernelOne (y-x)*coordinateWordDerivative w (pekarNearDensity R) x)=
      ∫ x, coordinateWordDerivative w.reverse rieszKernelOne (y-x)*pekarNearDensity R x :=
  riesz_compact_word_transfer (R/2) (half_pos hR) (pekarNearDensity R)
    (pekarNearDensity_contDiff R) (pekarNearDensity_hasCompactSupport R hR) y
    (pekarNearDensity_kernel_separation R hR y hy) w

end Spatial.Analysis
