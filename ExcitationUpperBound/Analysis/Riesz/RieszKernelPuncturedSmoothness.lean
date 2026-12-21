import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import ExcitationUpperBound.Analysis.Riesz.RieszHeatKernels
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_contDiffOn_open
    (f : Spatial.EuclideanSpace3 → ℝ) (s : Set Spatial.EuclideanSpace3) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (w : List (Fin 3)) :
    ContDiffOn ℝ ∞ (coordinateWordDerivative w f) s := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mp ih |>.2
    exact hd.clm_apply contDiffOn_const

theorem rieszKernelOne_contDiffOn_punctured :
    ContDiffOn ℝ ∞ rieszKernelOne ({0}ᶜ : Set Spatial.EuclideanSpace3) := by
  change ContDiffOn ℝ ∞ (fun z : Spatial.EuclideanSpace3 => 1/(2*Real.pi^2*‖z‖^2)) {0}ᶜ
  apply contDiffOn_const.div (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn)
  intro z hz
  have hne : z ≠ 0 := hz
  exact mul_ne_zero (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

theorem rieszKernelOne_word_contDiffOn_punctured (w : List (Fin 3)) :
    ContDiffOn ℝ ∞ (coordinateWordDerivative w rieszKernelOne) ({0}ᶜ : Set Spatial.EuclideanSpace3) :=
  coordinateWordDerivative_contDiffOn_open rieszKernelOne {0}ᶜ isClosed_singleton.isOpen_compl
    rieszKernelOne_contDiffOn_punctured w

end Spatial.Analysis
