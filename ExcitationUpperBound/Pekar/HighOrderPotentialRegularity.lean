import ExcitationUpperBound.Pekar.HighOrderDensityIdentification
import ExcitationUpperBound.Analysis.Sobolev.SobolevSquarePotential

/-! The original Pekar Euler potential inherits finite classical regularity
from the verified high-order square and exact density normalization. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarCoulombPotential_contDiff_of_highOrder {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0) :
    ContDiff ℝ m (pekarCoulombPotential u) := by
  have he : pekarCoulombPotential u = fun x => (1 / (2 * Real.pi) : ℂ) *
      coulombPotential ((sobolevProduct hm v v).val (SobolevMultiIndex.zero m)) x := by
    funext x
    exact pekarCoulombPotential_eq_highOrder_square hm u v hv hu x
  rw [he]
  exact contDiff_const.mul (sobolevSquare_coulombPotential_contDiff hm v)

end Spatial.Analysis
