import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeKernel

/-! Symmetry of the literal reflected half-space kernel. -/
noncomputable section
namespace Spatial.Analysis

theorem positiveHalfSpaceModeKernel_symmetric
    (n : Spatial.EuclideanSpace3)
    (x y : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeKernel n x y = positiveHalfSpaceModeKernel n y x := by
  have hs (z : Spatial.EuclideanSpace3) :
      halfSpaceReflection n 0 z = normalReflection n z := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  have hcross : ‖x - normalReflection n y‖ =
      ‖y - normalReflection n x‖ := by
    have he := (halfSpaceReflection n 0).isometry.dist_eq
      x (halfSpaceReflection n 0 y)
    rw [halfSpaceReflection_involutive] at he
    simp only [dist_eq_norm] at he
    rw [← hs x, ← hs y]
    calc
      ‖x - halfSpaceReflection n 0 y‖ =
          ‖halfSpaceReflection n 0 x - y‖ := he.symm
      _ = ‖y - halfSpaceReflection n 0 x‖ := norm_sub_rev _ _
  unfold positiveHalfSpaceModeKernel
  rw [norm_sub_rev x y, hcross]
  ring

end Spatial.Analysis
