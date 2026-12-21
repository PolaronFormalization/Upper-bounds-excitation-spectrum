import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddConverse

/-! Real scalar closure of the original normalized L₊ source and form,
derived from the literal Coulomb source rather than assumed linearity. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma reflectionOdd_three_smul_re (c : ℝ) (a b d : ℂ) :
    (((c : ℂ) • a).re + ((c : ℂ) • b).re - ((c : ℂ) • d).re) =
      c * (a.re + b.re - d.re) := by
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem reflectionOdd_linearizedSource_real_smul
    (c : ℝ) (h : SobolevWeakSpace 1) :
    pekarUnitLinearizedSource (c • h) = c • pekarUnitLinearizedSource h := by
  apply Lp.ext
  filter_upwards [pekarUnitLinearizedSource_ae (c • h),
    pekarUnitLinearizedSource_ae h,
    Lp.coeFn_smul c (pekarUnitLinearizedSource h),
    Lp.coeFn_smul c (h.val (SobolevMultiIndex.zero 1))]
      with x hsum hh hs hval
  rw [hsum, hs]
  simp only [Pi.smul_apply]
  rw [hh]
  change (c • h).val (SobolevMultiIndex.zero 1) x =
    c • h.val (SobolevMultiIndex.zero 1) x at hval
  rw [hval, pekarUnitLinearizedCoulomb_real_smul]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

theorem positiveHalfSpaceGround_realForm_smul_left
    (c : ℝ) (h k : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm (c • h) k =
      c * unitLinearizedRealForm h k := by
  have hs : pekarUnitLinearizedSource
      (SobolevRealWeakSpace.toComplex (c • h)) =
      c • pekarUnitLinearizedSource (SobolevRealWeakSpace.toComplex h) := by
    change pekarUnitLinearizedSource (c • SobolevRealWeakSpace.toComplex h) = _
    exact reflectionOdd_linearizedSource_real_smul c _
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  change (⟪sobolevGradientCLM (c • SobolevRealWeakSpace.toComplex h),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex k)⟫_ℂ +
      ⟪(c • SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
        (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ -
      ⟪pekarUnitLinearizedSource (c • SobolevRealWeakSpace.toComplex h),
        (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = _
  have hgrad : sobolevGradientCLM (c • SobolevRealWeakSpace.toComplex h) =
      c • sobolevGradientCLM (SobolevRealWeakSpace.toComplex h) :=
    sobolevGradientCLM.map_smul_of_tower c _
  have hzero : (c • SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1) =
      c • (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1) := rfl
  change pekarUnitLinearizedSource (c • SobolevRealWeakSpace.toComplex h) = _ at hs
  rw [hgrad, hzero, hs]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    Complex.sub_re, Complex.add_re]
  change (((c : ℂ) •
      ⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h),
        sobolevGradientCLM (SobolevRealWeakSpace.toComplex k)⟫_ℂ).re +
      ((c : ℂ) •
        ⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
          (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re -
      ((c : ℂ) •
        ⟪pekarUnitLinearizedSource (SobolevRealWeakSpace.toComplex h),
          (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re) = _
  exact reflectionOdd_three_smul_re c _ _ _

end Spatial.Analysis
