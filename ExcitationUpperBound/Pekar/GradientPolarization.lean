import ExcitationUpperBound.Pekar.Density.DensityMapBounds

/-! The exact gradient quadratic expansion on the original H¹ graph,
needed for the normalized Pekar quartic identity. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Spatial.Analysis

def sobolevGradientInnerReal (u v : SobolevWeakSpace 1) : ℝ :=
  ∑ j : Fin 3, ⟪u.val (sobolevFirstIndex j), v.val (sobolevFirstIndex j)⟫_ℝ

theorem sobolevGradientNorm_add_sq (u v : SobolevWeakSpace 1) :
    sobolevGradientNorm (u + v) ^ 2 =
      sobolevGradientNorm u ^ 2 + 2 * sobolevGradientInnerReal u v +
        sobolevGradientNorm v ^ 2 := by
  have hsq (w : SobolevWeakSpace 1) :
      sobolevGradientNorm w ^ 2 =
        ∑ j : Fin 3, ‖w.val (sobolevFirstIndex j)‖ ^ 2 := by
    unfold sobolevGradientNorm
    exact Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  rw [hsq, hsq, hsq]
  simp only [sobolevGradientInnerReal]
  have hcoord (j : Fin 3) : (u + v).val (sobolevFirstIndex j) =
      u.val (sobolevFirstIndex j) + v.val (sobolevFirstIndex j) := rfl
  simp_rw [hcoord, norm_add_sq_real]
  simp only [sum_add_distrib, ← mul_sum]

end Spatial.Analysis
