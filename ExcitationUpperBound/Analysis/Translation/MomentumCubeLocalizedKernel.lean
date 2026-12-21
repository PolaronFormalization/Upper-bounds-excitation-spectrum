import ExcitationUpperBound.Analysis.Translation.MomentumCubeApproximation
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import StrongCoupling.Spatial.Fock.FiberFields

/-! The actual electron-dependent localized finite-mode residual kernel.
This is independent of the still-separate singular-form/localization passage. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma momentumCube_modulation_eq_phaseAt (f : Spatial.OnePhonon)
    (x : Spatial.EuclideanSpace3) : modulation x f = phaseAt f x := by
  apply Lp.ext
  filter_upwards [modulation_ae x f, phaseAt_ae f x] with k hm hp
  rw [hm, hp]
  change physicalPhase x k * f k = physicalPhase k x * f k
  rw [physicalPhase_comm]

lemma continuous_momentumCubePhysicalPacket (Λ : ℝ) (hΛ : 0 < Λ) :
    Continuous (momentumCubePhysicalPacket Λ hΛ) := by
  have hphase := phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)
  have hc := (physicalFourierUnitary (H := ℂ)).symm.continuous.comp hphase
  apply hc.congr
  intro x
  change physicalFourierUnitary.symm (phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x) =
    physicalFourierUnitary.symm (modulation x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ))
  rw [momentumCube_modulation_eq_phaseAt]

/-- Source finite-mode residual, localized only in the electron coordinate. -/
def momentumCubeLocalizedResidual (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  (Metric.closedBall y L).indicator (fun x => momentumCubePhysicalPacket Λ hΛ x -
    momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)) x

lemma momentumCubeLocalizedResidual_aestronglyMeasurable (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    AEStronglyMeasurable (momentumCubeLocalizedResidual Λ h L hΛ y)
      (volume : Measure Spatial.EuclideanSpace3) := by
  have hc : Continuous (fun x => momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)) :=
    (continuous_momentumCubePhysicalPacket Λ hΛ).sub
      ((momentumCubePhysicalProjection Λ h hΛ y).continuous.comp
        (continuous_momentumCubePhysicalPacket Λ hΛ))
  exact (hc.stronglyMeasurable.indicator measurableSet_closedBall).aestronglyMeasurable

def momentumCubeLocalizedErrorBound (Λ h L : ℝ) : ℝ :=
  momentumCubeErrorConstant * h * L * Real.sqrt Λ

lemma momentumCubeLocalizedErrorBound_nonneg (Λ h L : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L) :
    0 ≤ momentumCubeLocalizedErrorBound Λ h L :=
  mul_nonneg (mul_nonneg (mul_nonneg momentumCubeErrorConstant_nonneg hh) hL) (Real.sqrt_nonneg _)

lemma momentumCubeLocalizedResidual_norm_le (Λ h L : ℝ) (hΛ : 0 < Λ)
    (hh : 0 < h) (hL : 0 ≤ L) (y x : Spatial.EuclideanSpace3) :
    ‖momentumCubeLocalizedResidual Λ h L hΛ y x‖ ≤ momentumCubeLocalizedErrorBound Λ h L := by
  unfold momentumCubeLocalizedResidual
  by_cases hx : x ∈ Metric.closedBall y L
  · rw [indicator_of_mem hx]
    have hd : ‖x - y‖ ≤ L := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (momentumCubePhysicalProjection_error_le Λ h hΛ hh x y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (mul_nonneg momentumCubeErrorConstant_nonneg hh.le))
        (Real.sqrt_nonneg _))
  · rw [indicator_of_notMem hx, norm_zero]
    exact momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL

/-- Existing concrete BosonKernel, not an assumed interaction packet. -/
def momentumCubeResidualKernel (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonKernel Spatial.Bosons.ElectronL2 :=
  Spatial.Bosons.fiberKernel (momentumCubeLocalizedResidual Λ h L hΛ y)
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
    (Eventually.of_forall (momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y))

lemma momentumCubeResidualKernel_norm_le (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) :
    ‖momentumCubeResidualKernel Λ h L hΛ hh hL y‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
  Spatial.Bosons.fiberKernel_norm _ _ (momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL) _

end Spatial.Analysis
