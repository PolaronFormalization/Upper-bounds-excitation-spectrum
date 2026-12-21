import ExcitationUpperBound.Pekar.Minimizers.MinimizerAllSobolev
import ExcitationUpperBound.Analysis.Sobolev.SobolevAllOrderRepresentative
import ExcitationUpperBound.Pekar.PotentialAllOrder
import ExcitationUpperBound.Pekar.StrictPositivity

/-! One smooth representative of the original real Pekar minimizer and its
actual Coulomb Euler potential, after the finite-order bootstrap. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace Spatial.Analysis

theorem pekar_real_minimizer_smooth (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0) :
    ContDiff ℝ ∞ (pekarMinimizerRepresentative u) ∧
      (∀ w : List (Fin 3),
        Continuous (coordinateWordDerivative w (pekarMinimizerRepresentative u)) ∧
        Tendsto (coordinateWordDerivative w (pekarMinimizerRepresentative u))
          (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
        Bornology.IsBounded (range
          (coordinateWordDerivative w (pekarMinimizerRepresentative u)))) ∧
      ContDiff ℝ ∞ (pekarCoulombPotential u) := by
  have hall := exists_pekar_minimizer_all_sobolev u hmass henergy hu
  have hrep := continuous_representative_smooth_of_all_sobolev_orders
    (u.val (SobolevMultiIndex.zero 1)) hall
    (continuous_pekarMinimizerRepresentative u)
    (pekarMinimizerRepresentative_ae u hmass henergy).symm
  exact ⟨hrep.1, hrep.2, pekarCoulombPotential_contDiff_infty_of_allSobolev u hu hall⟩

end Spatial.Analysis
