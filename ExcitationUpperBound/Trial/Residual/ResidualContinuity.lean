import ExcitationUpperBound.Trial.Residual.ResidualDensities

/-! The exact residual density-map continuity estimate, by scalar estimates
and discrete Cauchy–Schwarz, retaining the L² difference norm. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Topology ENNReal
namespace Spatial.Analysis
variable {I : Type*}

def pekarResidualMassCoordinates (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    lp (fun _ : I => ℝ) 2 :=
  ⟨fun j => ‖(u j).val (SobolevMultiIndex.zero 1)‖, by
    apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using pekarResidualMass_summable u⟩

theorem pekarResidualMassCoordinates_norm_sq
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ‖pekarResidualMassCoordinates u‖^2 = pekarResidualMassSq u := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (pekarResidualMassCoordinates u)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarResidualMassCoordinates,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),pekarResidualMassSq] using h

theorem pekarResidualDensityField_sub_norm_le
    (u v : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ‖pekarResidualDensityField u - pekarResidualDensityField v‖ ≤
      pekarDensityMapConstant * (‖u‖ + ‖v‖) * ‖pekarResidualMassCoordinates (u-v)‖ := by
  let a : lp (fun _ : I => ℝ) 2 := lp.toNorm u + lp.toNorm v
  let b := pekarResidualMassCoordinates (u-v)
  have hp : ((2 : ℝ≥0∞).toReal).HolderConjugate (2 : ℝ≥0∞).toReal := by
    norm_num
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have ha (j : I) : ‖a j‖ = ‖u j‖+‖v j‖ := by
    change ‖‖u j‖+‖v j‖‖ = _
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hb (j : I) : ‖b j‖ = ‖(u j).val (SobolevMultiIndex.zero 1) -
      (v j).val (SobolevMultiIndex.zero 1)‖ := by
    change ‖‖((u-v) j).val (SobolevMultiIndex.zero 1)‖‖ = _
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    rfl
  have hs := (pekarResidualDensityField_summable_norm u).of_norm.sub
    (pekarResidualDensityField_summable_norm v).of_norm
  have hmajor := ((lp.summable_mul hp a b).mul_left pekarDensityMapConstant)
  have hle (j : I) : ‖pekarDensityField (u j)-pekarDensityField (v j)‖ ≤
      pekarDensityMapConstant*(‖a j‖*‖b j‖) := by
    rw [ha,hb,← mul_assoc]
    exact pekarDensityField_sub_norm_le (u j) (v j)
  have hnorm : Summable (fun j => ‖pekarDensityField (u j)-pekarDensityField (v j)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    _ = ‖∑' j, (pekarDensityField (u j)-pekarDensityField (v j))‖ := by
      unfold pekarResidualDensityField
      rw [((pekarResidualDensityField_summable_norm u).of_norm).tsum_sub
        (pekarResidualDensityField_summable_norm v).of_norm]
    _ ≤ ∑' j, ‖pekarDensityField (u j)-pekarDensityField (v j)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j, pekarDensityMapConstant*(‖a j‖*‖b j‖) := hnorm.tsum_le_tsum hle hmajor
    _ = pekarDensityMapConstant*(∑' j, ‖a j‖*‖b j‖) := tsum_mul_left
    _ ≤ pekarDensityMapConstant*(‖a‖*‖b‖) :=
      mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' hp a b) pekarDensityMapConstant_pos.le
    _ ≤ pekarDensityMapConstant*((‖u‖+‖v‖)*‖b‖) := by
      apply mul_le_mul_of_nonneg_left _ pekarDensityMapConstant_pos.le
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg b)
      simpa only [a,lp.norm_toNorm] using norm_add_le (lp.toNorm u) (lp.toNorm v)
    _ = _ := by ring

end Spatial.Analysis
