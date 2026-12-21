import ExcitationUpperBound.Trial.Electron.ElectronLocalizationProjectedSupport
import ExcitationUpperBound.Analysis.Translation.MomentumCubePhysicalRank

/-! The weighted-cube projection is transported only on the one-phonon
carrier. Gross's phase kernel uses the Fourier-side packet, while the
previously proved cube residual was expressed after the one-particle
physical Fourier inverse. These one-particle equalities transfer the same
rank and scalar norm estimate; no Fock Fourier transport is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The existing Fourier-side cutoff packet is literally the Gross phase
factor at coupling one. -/
theorem momentumCubeCutoffPacket_eq_phaseAt (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) :
    momentumCubeCutoffPacket Λ hΛ x =
      phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x := by
  apply Lp.ext
  filter_upwards [modulation_ae x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    phaseAt_ae (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x] with k hm hp
  change (modulation x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)) k = _
  rw [hm, hp]
  change physicalPhase x k * SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k =
    physicalPhase k x * SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k
  rw [physicalPhase_comm]

/-- Fourier-side residual of the literal weighted-cell projection. -/
def momentumCubeFourierResidual (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  momentumCubeCutoffPacket Λ hΛ x -
    momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)

/-- Exact one-particle Fourier transport of the previously proved physical
residual. -/
theorem momentumCubeFourierResidual_eq_fourier (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    momentumCubeFourierResidual Λ h hΛ y x =
      physicalFourierUnitary
        (momentumCubePhysicalPacket Λ hΛ x -
          momentumCubePhysicalProjection Λ h hΛ y
            (momentumCubePhysicalPacket Λ hΛ x)) := by
  rw [map_sub, momentumCubePhysicalProjection_fourier]
  change _ = physicalFourierUnitary (physicalFourierUnitary.symm _) -
    momentumCubeProjection Λ h hΛ y
      (physicalFourierUnitary (physicalFourierUnitary.symm _))
  simp only [physicalFourierUnitary.apply_symm_apply]
  rfl

/-- The Fourier-side projection residual has exactly the accepted scalar
norm bound, transported from the physical one-particle estimate. -/
theorem momentumCubeFourierResidual_norm_le
    (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y x : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierResidual Λ h hΛ y x‖ ≤
      momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ := by
  rw [momentumCubeFourierResidual_eq_fourier]
  rw [physicalFourierUnitary.norm_map]
  exact momentumCubePhysicalProjection_error_le Λ h hΛ hh x y

/-- The same Fourier-side projection has the manuscript rank bound. -/
theorem momentumCubeFourierProjection_rank_le
    (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubeProjection Λ h hΛ y).range : ℝ) ≤
      (2 * Λ / h + 3) ^ 3 := by
  unfold momentumCubeProjection
  rw [Submodule.range_starProjection]
  exact momentumCubeSpan_finrank_le Λ h hΛ hh y

/-- Localized Fourier-side residual profile, with the original physical
residual transported by the one-particle Fourier unitary only. -/
def momentumCubeFourierLocalizedResidual
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  physicalFourierUnitary (momentumCubeLocalizedResidual Λ h L hΛ y x)

theorem momentumCubeFourierLocalizedResidual_eq_indicator
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    momentumCubeFourierLocalizedResidual Λ h L hΛ y x =
      (Metric.closedBall y L).indicator
        (momentumCubeFourierResidual Λ h hΛ y) x := by
  by_cases hx : x ∈ Metric.closedBall y L
  · simp only [momentumCubeFourierLocalizedResidual,
      momentumCubeLocalizedResidual, indicator_of_mem hx]
    exact (momentumCubeFourierResidual_eq_fourier Λ h hΛ y x).symm
  · simp only [momentumCubeFourierLocalizedResidual,
      momentumCubeLocalizedResidual, indicator_of_notMem hx, map_zero]

/-- The actual Fourier-side residual kernel for the Gross phase field. -/
def momentumCubeFourierResidualKernel
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonKernel ElectronL2 :=
  fiberKernel
    (momentumCubeFourierLocalizedResidual Λ h L hΛ y)
    (physicalFourierUnitary.continuous.comp_aestronglyMeasurable
      (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y))
    (Eventually.of_forall (fun x => by
      rw [momentumCubeFourierLocalizedResidual, physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x))

/-- The representation-correct residual kernel has the same norm bound
as the accepted physical residual kernel. -/
theorem momentumCubeFourierResidualKernel_norm_le
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierResidualKernel Λ h L hΛ hh hL y‖ ≤
      momentumCubeLocalizedErrorBound Λ h L := by
  exact fiberKernel_norm _ _
    (momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL) _

end Spatial.Analysis
