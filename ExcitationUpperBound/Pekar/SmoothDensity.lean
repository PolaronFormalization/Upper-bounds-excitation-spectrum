import ExcitationUpperBound.Pekar.Minimizers.CenteredReferenceProperties
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- The actual smooth density of the original centered electron representative. -/
def pekarSmoothDensity (x : Spatial.EuclideanSpace3) : ℝ := ‖pekarCenteredRepresentative x‖^2

theorem pekarSmoothDensity_contDiff : ContDiff ℝ ∞ pekarSmoothDensity :=
  (contDiff_norm_sq ℂ).comp pekarCenteredRepresentative_contDiff

theorem pekarSmoothDensity_ae : pekarSmoothDensity =ᵐ[volume] sobolevCoulombDensity pekarCenteredMinimizer := by
  filter_upwards [pekarCenteredRepresentative_ae] with x hx
  exact congrArg (fun z : ℂ => ‖z‖^2) hx.symm

theorem integrable_pekarSmoothDensity : Integrable pekarSmoothDensity volume :=
  (memLp_one_iff_integrable.mp (sobolevCoulombDensity_memLp_one pekarCenteredMinimizer)).congr pekarSmoothDensity_ae.symm

theorem integral_pekarSmoothDensity : (∫ x, pekarSmoothDensity x)=1 := by
  calc
    _ = ∫ x, ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) x‖^2 := integral_congr_ae pekarSmoothDensity_ae
    _ = ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖^2 := (l2_norm_sq (𝕜 := ℂ) _).symm
    _ = 1 := pekarCenteredMinimizer_mass

theorem pekarSmoothDensity_pos (x : Spatial.EuclideanSpace3) : 0 < pekarSmoothDensity x := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  have hp := pekarCenteredRepresentative_pos x
  rw [hz,Complex.zero_re] at hp
  exact lt_irrefl (0:ℝ) hp

theorem pekarSmoothDensity_radial (x y : Spatial.EuclideanSpace3) (hxy : ‖x‖=‖y‖) :
    pekarSmoothDensity x=pekarSmoothDensity y := by
  unfold pekarSmoothDensity
  rw [pekarCenteredRepresentative_radial x y hxy]

theorem pekarSmoothDensity_complexSquare (x : Spatial.EuclideanSpace3) :
    pekarSmoothDensity x=(pekarCenteredRepresentative x*pekarCenteredRepresentative x).re := by
  rw [pekarSmoothDensity,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,pekarCenteredRepresentative_im]
  ring

end Spatial.Analysis
