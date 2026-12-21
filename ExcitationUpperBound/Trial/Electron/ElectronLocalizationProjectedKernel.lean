import ExcitationUpperBound.Trial.Electron.ElectronLocalizationProjectedCarrier

/-! Literal Fourier-side projected packet and its physical Fock field kernel.
The packet is the existing rank-controlled weighted-cube projection applied
to the Gross phase factor, on the same one-boson carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal Fourier-side P_y v_(≤Λ,x) packet. -/
def momentumCubeFourierProjectedPacket
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)

theorem momentumCubeFourierProjectedPacket_continuous
    (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Continuous (momentumCubeFourierProjectedPacket Λ h hΛ y) := by
  have hc : Continuous (momentumCubeCutoffPacket Λ hΛ) :=
    (phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)).congr
      (fun x => (momentumCubeCutoffPacket_eq_phaseAt Λ hΛ x).symm)
  exact (momentumCubeProjection Λ h hΛ y).continuous.comp hc

theorem momentumCubeFourierProjectedPacket_norm_le
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierProjectedPacket Λ h hΛ y x‖ ≤
      ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ := by
  calc
    _ ≤ ‖momentumCubeCutoffPacket Λ hΛ x‖ := by
      change ‖(momentumCubeSpan Λ h hΛ y).starProjection
        (momentumCubeCutoffPacket Λ hΛ x)‖ ≤ _
      exact (momentumCubeSpan Λ h hΛ y).norm_starProjection_apply_le _
    _ = _ := by
      rw [momentumCubeCutoffPacket_eq_phaseAt]
      exact phaseAt_norm _ _

/-- Actual BosonKernel for the projected finite-mode field on the original
Fourier-side phonon carrier. -/
def momentumCubeFourierProjectedKernel
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonKernel ElectronL2 :=
  fiberKernel
    (momentumCubeFourierProjectedPacket Λ h hΛ y)
    (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
    (Eventually.of_forall
      (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y))

theorem momentumCubeFourierProjectedKernel_norm_le
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierProjectedKernel Λ h hΛ y‖ ≤
      ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ := by
  exact fiberKernel_norm _ _ (norm_nonneg _) _

/-- On the localization ball, the literal projected packet plus the
representation-correct residual is exactly the original Gross phase packet. -/
theorem momentumCubeFourierProjectedPacket_add_residual
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3)
    (hx : x ∈ Metric.closedBall y L) :
    momentumCubeFourierProjectedPacket Λ h hΛ y x +
      momentumCubeFourierLocalizedResidual Λ h L hΛ y x =
      phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x := by
  rw [momentumCubeFourierLocalizedResidual_eq_indicator,
    Set.indicator_of_mem hx]
  change momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x) +
    (momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)) = _
  rw [← momentumCubeCutoffPacket_eq_phaseAt]
  abel

end Spatial.Analysis
