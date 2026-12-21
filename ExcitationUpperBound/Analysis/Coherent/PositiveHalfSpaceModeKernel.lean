import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeNormal
import ExcitationUpperBound.Pekar.PolarizationKernel

/-! The literal positive reflected Coulomb kernel in the open half-space. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def positiveHalfSpaceModeKernel (n : Spatial.EuclideanSpace3)
    (x y : Spatial.EuclideanSpace3) : ℝ :=
  2 * pekarUnitChoquardRadialProfile ‖x‖ *
    pekarUnitChoquardRadialProfile ‖y‖ *
      (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹)

theorem positiveHalfSpaceModeKernel_pos
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    {x y : Spatial.EuclideanSpace3}
    (hx : x ∈ positiveNormalHalfSpace n)
    (hy : y ∈ positiveNormalHalfSpace n) (hxy : x ≠ y) :
    0 < positiveHalfSpaceModeKernel n x y := by
  have hgap : 0 < ‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹ := by
    have he : halfSpaceReflection n 0 y = normalReflection n y := by
      rw [halfSpaceReflection_apply]
      simp only [zero_smul, sub_zero, add_zero]
    rw [← he]
    exact halfSpaceReflection_coulomb_kernel_gap_pos n hn 0 hx hy hxy
  exact mul_pos
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
      (pekarUnitChoquardRadialProfile_pos _))
      (pekarUnitChoquardRadialProfile_pos _)) hgap

end Spatial.Analysis
