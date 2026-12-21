import ExcitationUpperBound.Pekar.JointSecondVariation

/-! The actual electron form is nonnegative at an actual Pekar minimizer.
This is the spectral-free first input to the electron gap/reduced-inverse branch. -/
noncomputable section
open Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The source electron form a, with the actual multiplier 3 e(1) and
Coulomb pairing represented by the original Riesz density fields. -/
def pekarElectronForm (u h : SobolevWeakSpace 1) : ℝ :=
  sobolevGradientNorm h ^ 2 - 3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
    2 * ⟪pekarDensityField u, pekarDensityField h⟫_ℝ

private lemma densityField_real_smul_as_real (c : ℝ) (h : SobolevWeakSpace 1) :
    pekarDensityField (c • h) = (c ^ 2 : ℝ) • pekarDensityField h := by
  rw [pekarDensityField_real_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (E := Spatial.OnePhonon)
    (c ^ 2) (pekarDensityField h)).symm

lemma pekarElectronForm_real_smul (u h : SobolevWeakSpace 1) (c : ℝ) :
    pekarElectronForm u (c • h) = c ^ 2 * pekarElectronForm u h := by
  unfold pekarElectronForm
  rw [sobolevGradientNorm_real_smul_sq, densityField_real_smul_as_real, real_inner_smul_right]
  change c ^ 2 * sobolevGradientNorm h ^ 2 -
      3 * pekarMassEnergy 1 * ‖c • h.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      2 * (c ^ 2 * ⟪pekarDensityField u, pekarDensityField h⟫_ℝ) = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

@[simp] lemma pekarElectronForm_zero (u : SobolevWeakSpace 1) :
    pekarElectronForm u 0 = 0 := by
  simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
    pekarElectronForm_real_smul u u 0

/-- The electron quadratic coefficient is a minus the actual density-map
square. This identifies the form with the already verified joint calculation. -/
lemma pekarElectronForm_eq_constrained_plus_cross (u h : SobolevWeakSpace 1) :
    pekarElectronForm u h = pekarElectronVariationQuadratic u h -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
      4 * ‖sobolevCrossDensityField u h‖ ^ 2 := by
  unfold pekarElectronForm pekarElectronVariationQuadratic
  ring

/-- Fixed-field comparison with an actual normalized trial vector proves
nonnegativity on the entire original H¹ graph, not only tangent directions. -/
theorem pekarElectronForm_nonneg (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (h : SobolevWeakSpace 1) :
    0 ≤ pekarElectronForm u h := by
  by_cases hzero : ‖h.val (SobolevMultiIndex.zero 1)‖ = 0
  · have hh : h = 0 := sobolevWeakSpace_zero_of_zeroth_zero h (norm_eq_zero.mp hzero)
    simpa only [hh, pekarElectronForm_zero] using (le_refl (0 : ℝ))
  · let c := ‖h.val (SobolevMultiIndex.zero 1)‖⁻¹
    have hr : 0 < ‖h.val (SobolevMultiIndex.zero 1)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hc : 0 < c := inv_pos.mpr hr
    have hcunit : c ^ 2 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
      dsimp [c]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hzero)]
    have hmtrial : ‖(c • h).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
      change ‖c • h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact hcunit
    have hj : pekarMassEnergy 1 ≤ sobolevGradientNorm (c • h) ^ 2 +
        ‖pekarDensityField u‖ ^ 2 - 2 * ⟪pekarDensityField u, pekarDensityField (c • h)⟫_ℝ := by
      calc
        _ ≤ pekarElectronEnergy (c • h) := pekarMassEnergy_le hmtrial
        _ ≤ pekarElectronEnergy (c • h) + ‖pekarDensityField u - pekarDensityField (c • h)‖ ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        _ = _ := by
          unfold pekarElectronEnergy
          rw [norm_sub_sq_real]
          ring
    rw [sobolevGradientNorm_real_smul_sq, densityField_real_smul_as_real, real_inner_smul_right,
      pekar_minimizer_interaction_energy u hmass henergy] at hj
    have hscaled : 0 ≤ c ^ 2 * pekarElectronForm u h := by
      have heq : 3 * pekarMassEnergy 1 * (c ^ 2 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2) =
          3 * pekarMassEnergy 1 := by rw [hcunit, mul_one]
      unfold pekarElectronForm
      nlinarith
    by_contra hn
    have hneg : c ^ 2 * pekarElectronForm u h < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (lt_of_not_ge hn)
    exact (not_lt_of_ge hscaled) hneg

/-- The original minimizer is an actual zero vector of the diagonal form. -/
theorem pekarElectronForm_self (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) : pekarElectronForm u u = 0 := by
  have hself : ⟪pekarDensityField u, pekarDensityField u⟫_ℝ = ‖pekarDensityField u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℝ) (pekarDensityField u)).symm
  unfold pekarElectronForm
  rw [hmass, hself]
  have hm := (pekar_minimizer_multiplier u hmass henergy).1
  linarith

end Spatial.Analysis
