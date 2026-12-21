import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCutoffInteractionCovariance
import ExcitationUpperBound.Analysis.Translation.MomentumCubeLocalizedKernel

/-! Exact electron-ball support of the original localized state and its
physical Fock root representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The original localized state vanishes outside its radius-L electron
ball, as an actual almost-everywhere Fock-valued statement. -/
theorem electronLocalization_zero_outside_ball
    (L : ℝ) (hL : 0 < L) (y : Spatial.EuclideanSpace3)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      x ∉ Metric.closedBall y L → electronLocalization L y w x = 0 := by
  filter_upwards [electronLocalization_ae L y w] with x hx
  intro hnot
  have hdist : L < ‖x - y‖ := by
    have hh : ¬ dist x y ≤ L := by
      simpa only [Metric.mem_closedBall] using hnot
    simpa only [dist_eq_norm] using lt_of_not_ge hh
  rw [hx, electronLocalizationCoefficient_eq_zero_of_norm_gt L hL x y hdist]
  simp only [Complex.ofReal_zero, zero_smul]

/-- The physical root representative of the localized form state also
vanishes outside the same electron ball. -/
theorem electronLocalization_rootRepresentative_zero_outside_ball
    (L : ℝ) (hL : 0 < L) (y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      x ∉ Metric.closedBall y L →
        fiberRootRepresentative (grossFormRootMap
          (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) x = 0 := by
  filter_upwards [electronLocalization_form_rootRepresentative_ae L y u hy] with x hx
  intro hnot
  have hdist : L < ‖x - y‖ := by
    have hh : ¬ dist x y ≤ L := by
      simpa only [Metric.mem_closedBall] using hnot
    simpa only [dist_eq_norm] using lt_of_not_ge hh
  rw [hx, electronLocalizationCoefficient_eq_zero_of_norm_gt L hL x y hdist]
  simp only [Complex.ofReal_zero, zero_smul]

end Spatial.Analysis
