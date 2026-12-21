import ExcitationUpperBound.Pekar.QuarticNormalizedExpansion

/-! The concrete lower-degree norm inputs for the prescribed cubic remainder. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma pekar_quartic_mass_sq_le (z : SobolevWeakSpace 1) :
    ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [sobolevOrderOne_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma pekar_quartic_gradient_sq_le (z : SobolevWeakSpace 1) :
    sobolevGradientNorm z ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [sobolevOrderOne_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma pekar_quartic_density_norm_le (z : SobolevWeakSpace 1) :
    ‖pekarDensityField z‖ ≤ pekarDensityMapConstant * ‖z‖ ^ 2 :=
  pekarDensityField_norm_le_quadratic z

end Spatial.Analysis
