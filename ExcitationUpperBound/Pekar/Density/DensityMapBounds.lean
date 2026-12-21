import ExcitationUpperBound.Pekar.Density.DensityMapContinuity
import ExcitationUpperBound.Pekar.ScalarScaling
import ExcitationUpperBound.Analysis.Riesz.RieszRealDensity
import ExcitationUpperBound.Pekar.Field.ChosenField

/-! The remaining exact scalar bounds of lem:v5-mod-density. The joint
functional is the coordinator's existing definition. Its normalized-electron
infimum is treated literally, without introducing a competing definition. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

lemma pekarDensityField_zero : pekarDensityField (0 : SobolevWeakSpace 1) = 0 := by
  have h := pekarDensityField_real_smul 0 (0 : SobolevWeakSpace 1)
  simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero] using h

/-- The existing complex field carrier contains the genuinely real density field. -/
lemma pekarDensityField_real_ae (u : SobolevWeakSpace 1) :
    ∀ᵐ x ∂volume, (pekarDensityField u x).im = 0 :=
  rieszDual_realDensity_im_ae (sobolevCoulombDensity_memLp_one u) (sobolevCoulombDensity_memLp_three u)

/-- Source quadratic density bound with exactly J=C_S^(3/2). -/
theorem pekarDensityField_norm_le_quadratic (u : SobolevWeakSpace 1) :
    ‖pekarDensityField u‖ ≤ pekarDensityMapConstant * ‖u‖ ^ 2 := by
  have hz : ‖u.val (SobolevMultiIndex.zero 1)‖ ≤ ‖u‖ := by
    have he := sobolevOrderOne_norm_sq u
    nlinarith [norm_nonneg u, norm_nonneg (u.val (SobolevMultiIndex.zero 1)),
      sq_nonneg (sobolevGradientNorm u)]
  have h := pekarDensityField_sub_norm_le u (0 : SobolevWeakSpace 1)
  have hzero : (0 : SobolevWeakSpace 1).val (SobolevMultiIndex.zero 1) = (0 : Spatial.OnePhonon) :=
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_zero
  rw [norm_zero, hzero, pekarDensityField_zero, sub_zero, sub_zero, add_zero] at h
  calc
    _ ≤ pekarDensityMapConstant * ‖u‖ * ‖u.val (SobolevMultiIndex.zero 1)‖ := h
    _ ≤ pekarDensityMapConstant * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left hz
      (mul_nonneg pekarDensityMapConstant_pos.le (norm_nonneg u))
    _ = _ := by ring

/-- Normalized source bound with d=C_S^3, reusing verified coercivity. -/
theorem pekarDensityField_normalized_norm_sq_le (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1) :
    ‖pekarDensityField u‖ ^ 2 ≤ pekarCoercivityConstant * sobolevGradientNorm u := by
  have hn : ‖u.val (SobolevMultiIndex.zero 1)‖ = 1 := by nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  simpa only [hn, one_pow, mul_one] using pekarDensityField_norm_sq_le u

def pekarUnitSublevelBound : ℝ := Real.sqrt (pekarCoercivityConstant ^ 2 + 3)

/-- Exact normalized sublevel bound M=√(d²+3). -/
theorem pekar_unit_sublevel_norm_le (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u ≤ pekarMassEnergy 1 + 1) :
    ‖u‖ ≤ pekarUnitSublevelBound := by
  have h6 : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hmass, one_pow]
  have he := pekar_sobolev_norm_sq_le u
  rw [hmass, h6, mul_one] at he
  have hb : ‖u‖ ^ 2 ≤ pekarCoercivityConstant ^ 2 + 3 := by
    linarith [pekarMassEnergy_one_neg]
  have hs := Real.sq_sqrt (show 0 ≤ pekarCoercivityConstant ^ 2 + 3 by positivity)
  unfold pekarUnitSublevelBound
  nlinarith [norm_nonneg u, Real.sqrt_nonneg (pekarCoercivityConstant ^ 2 + 3)]

/-- The exact field square includes arbitrary complex field vectors. -/
theorem pekarJointEnergy_excess_square (u : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    pekarJointEnergy u η - pekarMassEnergy 1 =
      pekarElectronEnergy u - pekarMassEnergy 1 + ‖η - pekarDensityField u‖ ^ 2 := by
  rw [pekarJointEnergy_square]
  ring

/-- The two scalar squares give the exact source global field growth bound. -/
theorem pekarJointEnergy_growth_lower_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1) (η : Spatial.OnePhonon) :
    (1 / 2 : ℝ) * ‖η‖ ^ 2 - pekarCoercivityConstant ^ 2 ≤ pekarJointEnergy u η := by
  have hσ := pekarDensityField_normalized_norm_sq_le u hmass
  have ht : ‖η‖ ≤ ‖η - pekarDensityField u‖ + ‖pekarDensityField u‖ := by
    calc
      _ = ‖η - pekarDensityField u + pekarDensityField u‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg η) ht 2
  have he := pekarJointEnergy_square u η
  unfold pekarElectronEnergy at he
  nlinarith [sq_nonneg (‖η - pekarDensityField u‖ - ‖pekarDensityField u‖),
    sq_nonneg (sobolevGradientNorm u - pekarCoercivityConstant)]

lemma pekarJointEnergy_values_nonempty (η : Spatial.OnePhonon) :
    ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) ''
      {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}).Nonempty :=
  ⟨pekarJointEnergy pekarCenteredMinimizer η,
    ⟨pekarCenteredMinimizer, pekarCenteredMinimizer_mass, rfl⟩⟩

lemma bddBelow_pekarJointEnergy_values (η : Spatial.OnePhonon) :
    BddBelow ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) ''
      {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}) := by
  refine ⟨(1 / 2 : ℝ) * ‖η‖ ^ 2 - pekarCoercivityConstant ^ 2, ?_⟩
  rintro E ⟨u, hu, rfl⟩
  exact pekarJointEnergy_growth_lower_bound u hu η

/-- Lower bounds for the actual normalized-electron infimum, with no
attainment or extra field regularity premise. -/
theorem pekarJointEnergy_infimum_lower_bound (η : Spatial.OnePhonon) :
    max (pekarMassEnergy 1) ((1 / 2 : ℝ) * ‖η‖ ^ 2 - pekarCoercivityConstant ^ 2) ≤
      sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) ''
        {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}) := by
  apply le_csInf (pekarJointEnergy_values_nonempty η)
  rintro E ⟨u, hu, rfl⟩
  exact max_le ((pekarMassEnergy_le hu).trans (pekarJointEnergy_ge_electron u η))
    (pekarJointEnergy_growth_lower_bound u hu η)

/-- A finite actual competitor supplies the matching real upper bound. -/
theorem pekarJointEnergy_infimum_upper_bound (η : Spatial.OnePhonon) :
    sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) ''
      {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}) ≤
      pekarJointEnergy pekarCenteredMinimizer η :=
  csInf_le (bddBelow_pekarJointEnergy_values η)
    ⟨pekarCenteredMinimizer, pekarCenteredMinimizer_mass, rfl⟩

end Spatial.Analysis
