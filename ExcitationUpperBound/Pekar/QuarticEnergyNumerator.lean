import ExcitationUpperBound.Pekar.GradientPolarization
import ExcitationUpperBound.Pekar.JointSecondVariation

/-! Exact normalized Pekar energy numerator on the original H¹ and Riesz
field carriers, before Euler cancellation and cubic remainder estimates. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekarDensityField_add_expanded (u z : SobolevWeakSpace 1) :
    pekarDensityField (u + z) = pekarDensityField u +
      (2 : ℝ) • sobolevCrossDensityField u z + pekarDensityField z := by
  exact riesz_sobolevCoulombDensity_add u z

/-- The exact rational numerator of the normalized electron energy. -/
theorem pekarNormalizedTangent_energy_one_numerator
    (u z : SobolevWeakSpace 1) :
    pekarElectronEnergy (pekarNormalizedTangent u z 1) =
      ((1 + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) *
          (sobolevGradientNorm u ^ 2 + 2 * sobolevGradientInnerReal u z +
            sobolevGradientNorm z ^ 2) -
        ‖pekarDensityField u + (2 : ℝ) • sobolevCrossDensityField u z +
          pekarDensityField z‖ ^ 2) /
        (1 + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 2 := by
  have he := pekarNormalizedTangent_energy u z 1
  simp only [one_pow, one_smul, mul_one] at he
  change pekarElectronEnergy (pekarNormalizedTangent u z 1) =
    ((sobolevGradientNorm (u + z) ^ 2 - ‖pekarDensityField (u + z)‖ ^ 2) +
      ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 * sobolevGradientNorm (u + z) ^ 2) /
      (1 + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 2 at he
  rw [pekarDensityField_add_expanded, sobolevGradientNorm_add_sq] at he
  convert he using 1
  ring

end Spatial.Analysis
