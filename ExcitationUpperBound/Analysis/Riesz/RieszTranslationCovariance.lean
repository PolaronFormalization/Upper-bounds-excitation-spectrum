import ExcitationUpperBound.Analysis.Riesz.RieszRealField
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations

/-! Exact translation covariance of the primary and dual Riesz extensions,
proved on actual singular test convolutions and extended by their existing
boundedness and compact-test density. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma covariance_sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← covariance_sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- Translation is literal inside the absolutely convergent test convolution. -/
lemma rieszTestConvolution_translate (a x : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    rieszTestConvolution (CompactSchwartzTest.translate a φ) x =
      rieszTestConvolution φ (x - a) := by
  rw [rieszTestConvolution_apply, rieszTestConvolution_apply]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change rieszKernelOne y • (CompactSchwartzTest.translate a φ).val (x - y) =
      rieszKernelOne y • φ.val ((x - a) - y)
    rw [CompactSchwartzTest.translate_apply]
    have he : (x - y) - a = (x - a) - y := by abel
    rw [he])

private lemma rieszSobolevOperator_translate_test (a : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    rieszSobolevOperator (lpTranslation 2 a (CompactSchwartzTest.toLp 2 φ)) =
      lpTranslation 6 a (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ)) := by
  rw [← CompactSchwartzTest.toLp_translate 2 a φ]
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
      (rieszSobolevOperator_test_ae φ)
  filter_upwards [rieszSobolevOperator_test_ae (CompactSchwartzTest.translate a φ),
    lpTranslation_ae 6 a (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ)), hpull]
      with x hl hr ht
  rw [hl, hr, ht, rieszTestConvolution_translate]

/-- The original bounded L²→L⁶ Riesz map commutes with x−a translation. -/
theorem rieszSobolevOperator_translation (a : Spatial.EuclideanSpace3)
    (f : Spatial.OnePhonon) :
    rieszSobolevOperator (lpTranslation 2 a f) = lpTranslation 6 a (rieszSobolevOperator f) := by
  have he : (fun f : Spatial.OnePhonon => rieszSobolevOperator (lpTranslation 2 a f)) =
      (fun f : Spatial.OnePhonon => lpTranslation 6 a (rieszSobolevOperator f)) := by
    apply Continuous.ext_on (CompactSchwartzTest.denseRange_toLp 2 (by norm_num))
      (rieszSobolevOperator.continuous.comp (lpTranslation 2 a).continuous)
      ((lpTranslation 6 a).continuous.comp rieszSobolevOperator.continuous)
    rintro f ⟨φ, rfl⟩
    exact rieszSobolevOperator_translate_test a φ
  exact congrFun he f

private lemma rieszDualSobolevOperator_translate_test (a : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    rieszDualSobolevOperator (lpTranslation (6 / 5) a (CompactSchwartzTest.toLp (6 / 5) φ)) =
      lpTranslation 2 a (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)) := by
  rw [← CompactSchwartzTest.toLp_translate (6 / 5) a φ]
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
      (rieszDualSobolevOperator_test_ae φ)
  filter_upwards [rieszDualSobolevOperator_test_ae (CompactSchwartzTest.translate a φ),
    lpTranslation_ae 2 a (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)), hpull]
      with x hl hr ht
  rw [hl, hr, ht, rieszTestConvolution_translate]

/-- The actual dual L^(6/5)→L² extension has the same covariance. -/
theorem rieszDualSobolevOperator_translation (a : Spatial.EuclideanSpace3)
    (f : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3)) :
    rieszDualSobolevOperator (lpTranslation (6 / 5) a f) =
      lpTranslation 2 a (rieszDualSobolevOperator f) := by
  have hp : (6 / 5 : ℝ≥0∞) ≠ ⊤ := by
    rw [← covariance_sixFifths_coe]
    exact ENNReal.coe_ne_top
  have he : (fun f : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3) =>
      rieszDualSobolevOperator (lpTranslation (6 / 5) a f)) =
      (fun f : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3) =>
        lpTranslation 2 a (rieszDualSobolevOperator f)) := by
    apply Continuous.ext_on (CompactSchwartzTest.denseRange_toLp (6 / 5) hp)
      (rieszDualSobolevOperator.continuous.comp (lpTranslation (6 / 5) a).continuous)
      ((lpTranslation 2 a).continuous.comp rieszDualSobolevOperator.continuous)
    rintro f ⟨φ, rfl⟩
    exact rieszDualSobolevOperator_translate_test a φ
  exact congrFun he f

end Spatial.Analysis
