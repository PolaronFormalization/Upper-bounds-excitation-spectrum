import ExcitationUpperBound.Pekar.QuarticEulerCancellation
import ExcitationUpperBound.Pekar.NormalizedSecondVariation

/-! Exact normalized Pekar energy expansion into its constrained quadratic
coefficient and literal cubic/quartic terms on the original H¹ carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekar_normalized_energy_exact_quartic (u z : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), z.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0) :
    pekarElectronEnergy (pekarNormalizedTangent u z 1) - pekarMassEnergy 1 =
      (pekarElectronVariationQuadratic u z -
        3 * pekarMassEnergy 1 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        2 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 * sobolevGradientInnerReal u z -
        4 * ⟪sobolevCrossDensityField u z, pekarDensityField z⟫_ℝ +
        ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 * sobolevGradientNorm z ^ 2 -
        ‖pekarDensityField z‖ ^ 2 -
        pekarMassEnergy 1 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 4) /
        (1 + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 2 := by
  rw [pekarNormalizedTangent_energy, pekarElectronEnergy_real_quartic]
  simp only [one_pow, one_smul, mul_one]
  rw [henergy, pekar_minimizer_tangent_linear_zero u z hmass henergy horth,
    sobolevGradientNorm_add_sq,
    pekar_minimizer_kinetic_energy u hmass henergy]
  simp only [mul_zero, add_zero]
  have hden : 1 + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

end Spatial.Analysis
