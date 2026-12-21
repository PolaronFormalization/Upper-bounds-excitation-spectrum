import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorSquare
import ExcitationUpperBound.Analysis.Riesz.RieszSobolevOperator

/-! The I₁ injectivity needed for the Pekar response operator. It follows
from the previously proved homogeneous value injection and gradient isometry. -/
noncomputable section
namespace Spatial.Analysis

theorem rieszSobolevOperator_injective : Function.Injective rieszSobolevOperator := by
  intro u v huv
  have hg : rieszHomogeneousGradient u = rieszHomogeneousGradient v := by
    apply homogeneousSobolevValue_injective
    exact huv
  have hz : rieszHomogeneousGradient (u - v) = 0 := by
    rw [map_sub, hg, sub_self]
  have hn : ‖u - v‖ = 0 := by
    rw [← rieszHomogeneousGradient_norm, hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end Spatial.Analysis
