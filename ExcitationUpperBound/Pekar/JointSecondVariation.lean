import ExcitationUpperBound.Pekar.NormalizedSecondVariation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The elementary normalized joint Pekar second variation, on the original
electron graph and L² field. No reduced inverse or spectral assumption enters. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

lemma pekarNormalizedTangent_densityField (u h : SobolevWeakSpace 1) (t : ℝ) :
    pekarDensityField (pekarNormalizedTangent u h t) =
      (1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2)⁻¹ •
        pekarDensityField (u + t • h) := by
  let A := 1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2
  have hA : 0 < A := pekarNormalizedTangent_den_pos h t
  have hc : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  unfold pekarNormalizedTangent
  rw [pekarDensityField_real_smul]
  change (((((Real.sqrt A)⁻¹) ^ 2 : ℝ) : ℂ)) • pekarDensityField (u + t • h) =
    A⁻¹ • pekarDensityField (u + t • h)
  rw [hc]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) A⁻¹ _).symm

/-- Normalization has no first-order effect on the actual density curve. -/
theorem hasDerivAt_pekarNormalizedTangent_densityField (u h : SobolevWeakSpace 1) :
    HasDerivAt (fun t : ℝ => pekarDensityField (pekarNormalizedTangent u h t))
      ((2 : ℝ) • sobolevCrossDensityField u h) 0 := by
  let s := ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2
  have hA : HasDerivAt (fun t : ℝ => 1 + s * t ^ 2) (0 : ℝ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul s).const_add 1
  have hc : HasDerivAt (fun t : ℝ => (1 + s * t ^ 2)⁻¹) (0 : ℝ) 0 := by
    simpa [Pi.inv_def] using hA.inv (by simp)
  have heq : (fun t : ℝ => pekarDensityField (pekarNormalizedTangent u h t)) =
      (fun t => (1 + s * t ^ 2)⁻¹ • pekarDensityField (u + t • h)) := by
    funext t
    exact pekarNormalizedTangent_densityField u h t
  rw [heq]
  simpa only [Pi.smul_def', zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
    inv_one, one_smul, zero_smul] using
      hc.smul (hasDerivAt_pekarDensityField_real_variation u h)

/-- The field-square contribution to the normalized joint Hessian is an
actual L² norm limit, not a formal vector Taylor expansion. -/
theorem pekar_normalized_field_square_second_variation
    (u h : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    Tendsto (fun t : ℝ => ‖pekarDensityField u + t • η -
        pekarDensityField (pekarNormalizedTangent u h t)‖ ^ 2 / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (‖η - (2 : ℝ) • sobolevCrossDensityField u h‖ ^ 2)) := by
  let d := fun t : ℝ => pekarDensityField u + t • η -
    pekarDensityField (pekarNormalizedTangent u h t)
  have hd : HasDerivAt d (η - (2 : ℝ) • sobolevCrossDensityField u h) 0 := by
    simpa only [d, Pi.add_def, Pi.sub_def, Pi.smul_def, id_eq, zero_add, one_smul] using
      ((hasDerivAt_const (0 : ℝ) (pekarDensityField u)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const η)).sub
          (hasDerivAt_pekarNormalizedTangent_densityField u h)
  have h0 : d 0 = 0 := by simp [d, pekarNormalizedTangent]
  have hs : Tendsto (fun t : ℝ => t⁻¹ • d t) (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (η - (2 : ℝ) • sobolevCrossDensityField u h)) := by
    simpa only [zero_add, h0, sub_zero] using hd.tendsto_slope_zero
  have hn := hs.norm.pow 2
  simpa only [d, Function.comp_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow, div_eq_mul_inv, mul_comm] using hn

/-- The exact normalized joint limit, before any operator square completion. -/
theorem pekar_minimizer_joint_second_variation (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0)
    (η : Spatial.OnePhonon) :
    Tendsto (fun t : ℝ => (pekarElectronEnergy (pekarNormalizedTangent u h t) +
        ‖pekarDensityField u + t • η - pekarDensityField (pekarNormalizedTangent u h t)‖ ^ 2 -
        pekarMassEnergy 1) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (pekarElectronVariationQuadratic u h -
        3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        ‖η - (2 : ℝ) • sobolevCrossDensityField u h‖ ^ 2)) := by
  have ht := (pekar_minimizer_normalized_second_variation u h hmass henergy horth).add
    (pekar_normalized_field_square_second_variation u h η)
  apply ht.congr'
  exact Eventually.of_forall (fun t => by ring)

/-- Expanding the field square cancels exactly the density-map square in
the electron quadratic coefficient. All fields are the original Riesz images. -/
lemma pekar_joint_quadratic_square_identity (u h : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    pekarElectronVariationQuadratic u h -
        3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        ‖η - (2 : ℝ) • sobolevCrossDensityField u h‖ ^ 2 =
      sobolevGradientNorm h ^ 2 - 3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
        2 * ⟪pekarDensityField u, pekarDensityField h⟫_ℝ + ‖η‖ ^ 2 -
        4 * ⟪η, sobolevCrossDensityField u h⟫_ℝ := by
  unfold pekarElectronVariationQuadratic
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul]
  norm_num
  <;> ring

theorem pekar_minimizer_joint_quadratic_nonneg (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0)
    (η : Spatial.OnePhonon) :
    0 ≤ pekarElectronVariationQuadratic u h -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
      ‖η - (2 : ℝ) • sobolevCrossDensityField u h‖ ^ 2 :=
  add_nonneg (pekar_minimizer_constrained_quadratic_nonneg u h hmass henergy horth) (sq_nonneg _)

end Spatial.Analysis
