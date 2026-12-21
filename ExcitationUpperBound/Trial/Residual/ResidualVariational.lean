import ExcitationUpperBound.Pekar.Field.FieldEnergyEnvelope
import ExcitationUpperBound.Pekar.Field.FieldEnergyMeasurable
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The residual-valued variational inequality, developed in the source's
square-summable scalar H¹ coordinates. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal Topology
namespace Spatial.Analysis

/-- The defining scalar variational bound without a normalization premise.
The zero-mass case uses uniqueness of the original weak derivatives. -/
theorem pekarJointEnergy_unnormalized_lower_bound (u : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    sInf ((fun v : SobolevWeakSpace 1 => pekarJointEnergy v η) '' pekarNormalizedSet) *
        ‖u.val (SobolevMultiIndex.zero 1)‖^2 ≤
      sobolevGradientNorm u ^ 2 - 2*(⟪η,pekarDensityField u⟫_ℂ).re +
        ‖η‖^2 * ‖u.val (SobolevMultiIndex.zero 1)‖^2 := by
  by_cases hz : ‖u.val (SobolevMultiIndex.zero 1)‖=0
  · have hu : u=0 := sobolevWeakSpace_zero_of_zeroth_zero u (norm_eq_zero.mp hz)
    have hg : sobolevGradientNorm u ^ 2=0 := by
      rw [hu]
      have h := sobolevGradientNorm_real_smul_sq 0 (0 : SobolevWeakSpace 1)
      simpa only [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using h
    rw [hz,hg,hu,pekarDensityField_zero,inner_zero_right]
    simp
  · let c : ℝ := ‖u.val (SobolevMultiIndex.zero 1)‖⁻¹
    have hc : 0 < c := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    have hcunit : c^2 * ‖u.val (SobolevMultiIndex.zero 1)‖^2=1 := by
      dsimp [c]
      rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hz)]
    have hm : c • u ∈ pekarNormalizedSet := by
      change ‖c • u.val (SobolevMultiIndex.zero 1)‖^2=1
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact hcunit
    have hvar := csInf_le (bddBelow_pekarJointEnergy_values η) ⟨c • u,hm,rfl⟩
    have hscale : pekarJointEnergy (c • u) η =
        c^2 * (sobolevGradientNorm u ^ 2-2*(⟪η,pekarDensityField u⟫_ℂ).re) + ‖η‖^2 := by
      unfold pekarJointEnergy
      rw [sobolevGradientNorm_real_smul_sq,pekarDensityField_real_smul,inner_smul_right]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    change sInf ((fun v : SobolevWeakSpace 1 => pekarJointEnergy v η) '' pekarNormalizedSet) ≤
      pekarJointEnergy (c • u) η at hvar
    rw [hscale] at hvar
    have hsub : sInf ((fun v : SobolevWeakSpace 1 => pekarJointEnergy v η) '' pekarNormalizedSet) - ‖η‖^2 ≤
        c^2 * (sobolevGradientNorm u ^ 2-2*(⟪η,pekarDensityField u⟫_ℂ).re) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg ‖u.val (SobolevMultiIndex.zero 1)‖)
    rw [← mul_assoc,mul_comm (‖u.val (SobolevMultiIndex.zero 1)‖^2) (c^2),hcunit,one_mul] at hmul
    nlinarith only [hmul]

/-- Absolute summability of the actual Riesz density fields of a residual
H¹ Hilbert sum; this precedes all infinite potential-pairing manipulations. -/
theorem pekarResidualDensityField_summable_norm {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    Summable (fun j => ‖pekarDensityField (u j)‖) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  exact (hs.mul_left pekarDensityMapConstant).of_nonneg_of_le
    (fun j => norm_nonneg _) (fun j => pekarDensityField_norm_le_quadratic (u j))

def pekarResidualDensityField {I : Type*} (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    Spatial.OnePhonon := ∑' j, pekarDensityField (u j)

theorem pekarResidualDensityField_hasSum {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    HasSum (fun j => pekarDensityField (u j)) (pekarResidualDensityField u) :=
  (pekarResidualDensityField_summable_norm u).of_norm.hasSum

theorem pekarResidualMass_summable {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    Summable (fun j => ‖(u j).val (SobolevMultiIndex.zero 1)‖^2) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  apply hs.of_nonneg_of_le (fun j => sq_nonneg _)
  intro j
  have he := sobolevOrderOne_norm_sq (u j)
  nlinarith [sq_nonneg (sobolevGradientNorm (u j))]

theorem pekarResidualKinetic_summable {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    Summable (fun j => sobolevGradientNorm (u j)^2) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  apply hs.of_nonneg_of_le (fun j => sq_nonneg _)
  intro j
  have he := sobolevOrderOne_norm_sq (u j)
  nlinarith [sq_nonneg ‖(u j).val (SobolevMultiIndex.zero 1)‖]

def pekarResidualMassSq {I : Type*} (u : lp (fun _ : I => SobolevWeakSpace 1) 2) : ℝ :=
  ∑' j, ‖(u j).val (SobolevMultiIndex.zero 1)‖^2

def pekarResidualKineticEnergy {I : Type*} (u : lp (fun _ : I => SobolevWeakSpace 1) 2) : ℝ :=
  ∑' j, sobolevGradientNorm (u j)^2

theorem pekarResidualDensityField_pairing_hasSum {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) (η : Spatial.OnePhonon) :
    HasSum (fun j => (⟪η,pekarDensityField (u j)⟫_ℂ).re)
      (⟪η,pekarResidualDensityField u⟫_ℂ).re := by
  have hc := (pekarResidualDensityField_hasSum u).mapL (innerSL ℂ η)
  have hr := hc.mapL Complex.reCLM
  exact hr

/-- The residual-valued variational inequality in the exact scalar H¹
coordinates. Identification with the pointwise vector density follows below. -/
theorem pekarResidual_variational_lower_bound {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) (η : Spatial.OnePhonon) :
    sInf ((fun v : SobolevWeakSpace 1 => pekarJointEnergy v η) '' pekarNormalizedSet) *
        pekarResidualMassSq u ≤
      pekarResidualKineticEnergy u - 2*(⟪η,pekarResidualDensityField u⟫_ℂ).re +
        ‖η‖^2 * pekarResidualMassSq u := by
  have hm := (pekarResidualMass_summable u).hasSum
  have hk := (pekarResidualKinetic_summable u).hasSum
  have hp := pekarResidualDensityField_pairing_hasSum u η
  have henergy := (hk.sub (hp.mul_left 2)).add (hm.mul_left (‖η‖^2))
  have hleft := hm.mul_left
    (sInf ((fun v : SobolevWeakSpace 1 => pekarJointEnergy v η) '' pekarNormalizedSet))
  have he := hasSum_le (fun j => pekarJointEnergy_unnormalized_lower_bound (u j) η) hleft henergy
  exact he

private theorem density_interaction_scalar_bound (d a b f q : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hq : q^2 ≤ d*a^3*b) :
    2*f*q ≤ f^2*a^2 + d/2*(a^2+b^2) := by
  by_cases hz : a=0
  · subst a
    have hq0 : q=0 := by nlinarith [hq,sq_nonneg q]
    rw [hq0]
    nlinarith [mul_nonneg hd (sq_nonneg b)]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have hpos := mul_nonneg (show 0 ≤ d*a^2/2 by positivity) (sq_nonneg (a-b))
    have hsq := sq_nonneg (f*a^2-q)
    have hscaled : (2*f*q)*a^2 ≤ (f^2*a^2+d/2*(a^2+b^2))*a^2 := by
      nlinarith only [hq,hpos,hsq]
    by_contra h
    have hgt := mul_lt_mul_of_pos_right (lt_of_not_ge h) (sq_pos_of_pos hap)
    exact (not_lt_of_ge hscaled) hgt

/-- Exact scalar absolute interaction bound, homogeneous in the electron. -/
theorem pekarDensityField_absolute_interaction (u : SobolevWeakSpace 1) (η : Spatial.OnePhonon) :
    2*‖⟪η,pekarDensityField u⟫_ℂ‖ ≤
      ‖η‖^2 * ‖u.val (SobolevMultiIndex.zero 1)‖^2 +
        pekarCoercivityConstant/2 *
          (‖u.val (SobolevMultiIndex.zero 1)‖^2+sobolevGradientNorm u ^ 2) := by
  calc
    _ ≤ 2*‖η‖*‖pekarDensityField u‖ := by
      nlinarith [norm_inner_le_norm (𝕜 := ℂ) η (pekarDensityField u)]
    _ ≤ _ := density_interaction_scalar_bound _ _ _ _ _
      pekarCoercivityConstant_pos.le (norm_nonneg _) (pekarDensityField_norm_sq_le u)

/-- Exact vector interaction bound, with d=C_S³ and no normalized-mass premise. -/
theorem pekarResidual_absolute_interaction {I : Type*}
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) (η : Spatial.OnePhonon) :
    2*‖⟪η,pekarResidualDensityField u⟫_ℂ‖ ≤
      ‖η‖^2 * pekarResidualMassSq u + pekarCoercivityConstant/2 *
        (pekarResidualMassSq u+pekarResidualKineticEnergy u) := by
  have hn : Summable (fun j => ‖⟪η,pekarDensityField (u j)⟫_ℂ‖) :=
    ((pekarResidualDensityField_summable_norm u).mul_left ‖η‖).of_nonneg_of_le
      (fun j => norm_nonneg _) (fun j => norm_inner_le_norm _ _)
  have hm := (pekarResidualMass_summable u).hasSum
  have hk := (pekarResidualKinetic_summable u).hasSum
  have hright := (hm.mul_left (‖η‖^2)).add ((hm.add hk).mul_left (pekarCoercivityConstant/2))
  have hleft := hn.hasSum.mul_left 2
  have hb := hasSum_le (fun j => pekarDensityField_absolute_interaction (u j) η) hleft hright
  have hp : HasSum (fun j => ⟪η,pekarDensityField (u j)⟫_ℂ)
      ⟪η,pekarResidualDensityField u⟫_ℂ :=
    (pekarResidualDensityField_hasSum u).mapL (innerSL ℂ η)
  calc
    _ = 2*‖∑' j, ⟪η,pekarDensityField (u j)⟫_ℂ‖ := by rw [hp.tsum_eq]
    _ ≤ 2*∑' j, ‖⟪η,pekarDensityField (u j)⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (by norm_num)
    _ ≤ _ := hb

end Spatial.Analysis
