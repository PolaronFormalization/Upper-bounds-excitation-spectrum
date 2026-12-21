import ExcitationUpperBound.Pekar.Minimizers.CenteredReferenceProperties
import ExcitationUpperBound.Pekar.JointSecondVariation

/-! The field paired with the single centered Pekar minimizer, together
with the exact electron-first field square used downstream. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

def pekarChosenField : Spatial.OnePhonon :=
  pekarDensityField pekarCenteredMinimizer

def pekarJointEnergy (u : SobolevWeakSpace 1) (η : Spatial.OnePhonon) : ℝ :=
  sobolevGradientNorm u ^ 2 - 2 * (⟪η, pekarDensityField u⟫_ℂ).re + ‖η‖ ^ 2

private lemma pekarChosenField_real_inner (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

theorem pekarJointEnergy_square (u : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    pekarJointEnergy u η = pekarElectronEnergy u + ‖η - pekarDensityField u‖ ^ 2 := by
  unfold pekarJointEnergy pekarElectronEnergy
  rw [norm_sub_sq_real]
  rw [pekarChosenField_real_inner]
  ring

theorem pekarJointEnergy_ge_electron (u : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    pekarElectronEnergy u ≤ pekarJointEnergy u η := by
  rw [pekarJointEnergy_square]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem pekarChosenField_jointEnergy :
    pekarJointEnergy pekarCenteredMinimizer pekarChosenField = pekarMassEnergy 1 := by
  rw [pekarJointEnergy_square]
  simp only [pekarChosenField, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  exact pekarCenteredMinimizer_energy

end Spatial.Analysis
