import ExcitationUpperBound.Pekar.LinearizedFormScaling
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundPotentialCLM

/-! Local potential and gradient intertwining for the exact physical
linearized-form scaling. All operators are the existing physical maps. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The normalized bounded potential is precisely μ⁻¹ times the physical
potential conjugated by the existing unitary dilation. -/
theorem pekarUnitPotential_dilation (u : Spatial.OnePhonon) :
    positiveHalfSpaceGroundPotentialCLM
      (dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos u) =
    (-3 * pekarMassEnergy 1)⁻¹ •
      dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos
        (pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
          pekarCenteredMinimizer_energy u) := by
  rw [pekarPotentialCLM_apply]
  let a := pekarUnitChoquardScale
  let μ := -3 * pekarMassEnergy 1
  let v := pekarPotentialMul pekarCenteredMinimizer u
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure Spatial.EuclideanSpace3) (inv_ne_zero pekarUnitChoquardScale_pos.ne')).ae
      (pekarPotentialMul_ae pekarCenteredMinimizer u)
  apply Lp.ext
  filter_upwards [positiveHalfSpaceGroundPotentialCLM_ae
    (dilationUnitary a pekarUnitChoquardScale_pos u),
    dilationClass_ae a pekarUnitChoquardScale_pos u,
    dilationClass_ae a pekarUnitChoquardScale_pos v,
    Lp.coeFn_smul μ⁻¹ (dilationUnitary a pekarUnitChoquardScale_pos v), hp]
      with x hV hu hv hm hp
  rw [← hV, hm]
  change pekarUnitChoquardPotential x * dilationClass a pekarUnitChoquardScale_pos u x =
    μ⁻¹ • dilationClass a pekarUnitChoquardScale_pos v x
  rw [hu, hv]
  simp only [dilationRepresentative, Complex.real_smul, smul_eq_mul]
  change v (a⁻¹ • x) = pekarCoulombPotential pekarCenteredMinimizer (a⁻¹ • x) *
    u (a⁻¹ • x) at hp
  rw [hp, pekarUnitChoquardPotential_eq]
  have hμcast : ((μ⁻¹ : ℝ) : ℂ) = (-3 * (pekarMassEnergy 1 : ℂ))⁻¹ := by
    dsimp only [μ]
    push_cast
    rfl
  rw [← hμcast]
  change ((μ⁻¹ : ℝ) : ℂ) * pekarCoulombPotential pekarCenteredMinimizer (a⁻¹ • x) *
      ((dilationAmplitude a : ℂ) * u (a⁻¹ • x)) = _
  ring

/-- Exact gradient pairing under the original complex H¹ dilation. -/
theorem pekarLinearized_gradient_dilation (h k : SobolevWeakSpace 1) :
    ⟪sobolevGradientCLM (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos h),
      sobolevGradientCLM (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos k)⟫_ℂ =
      ((pekarUnitChoquardScale⁻¹ ^ 2 : ℝ) : ℂ) *
        ⟪sobolevGradientCLM h, sobolevGradientCLM k⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [sobolevGradientCLM_apply, sobolevDilation_first]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_real_right, smul_eq_mul]
  rw [(dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos).inner_map_map
    (𝕜 := ℂ) (h.val (sobolevFirstIndex j)) (k.val (sobolevFirstIndex j))]
  push_cast
  simp only [pow_two, mul_assoc]
  with_unfolding_all rfl

end Spatial.Analysis
