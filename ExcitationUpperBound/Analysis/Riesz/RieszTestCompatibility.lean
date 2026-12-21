import ExcitationUpperBound.Analysis.Riesz.RieszDualSobolevOperator
import ExcitationUpperBound.Analysis.Riesz.RieszTestSymmetry

/-! Compatibility of both actual Riesz extensions with their common continuous
spatial convolution on compact tests. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The dual extension gives the actual square-integrable spatial convolution
on every compact test, with no pointwise Fourier assertion for arbitrary L² data. -/
theorem rieszDualSobolevOperator_test (φ : CompactSchwartzTest) :
    rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ) =
      rieszTestConvolutionLp φ := by
  apply (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).eq_of_inner_left ℂ
  intro ψ
  rw [rieszDualSobolevOperator_pairing]
  calc
    _ = ∫ x, star (φ.val x) * rieszTestConvolution ψ x := by
      apply integral_congr_ae
      filter_upwards [CompactSchwartzTest.toLp_ae (6 / 5) φ,
        rieszSobolevOperator_test_ae ψ] with x hφ hψ
      rw [hφ, hψ]
    _ = ⟪CompactSchwartzTest.toLp 2 φ, rieszTestConvolutionLp ψ⟫_ℂ :=
      integral_star_test_mul_rieszTestConvolution φ ψ
    _ = _ := inner_rieszTestConvolution_symmetric φ ψ

/-- The dual test value has the same continuous ordinary-convolution representative. -/
theorem rieszDualSobolevOperator_test_ae (φ : CompactSchwartzTest) :
    rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ) =ᵐ[volume]
      rieszTestConvolution φ := by
  rw [rieszDualSobolevOperator_test]
  exact rieszTestConvolutionLp_ae φ

/-- Although their target exponents differ, the two initial extensions agree
as measurable functions on every compact test. -/
theorem rieszSobolevOperator_test_agrees_dual (φ : CompactSchwartzTest) :
    rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ) =ᵐ[volume]
      rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ) :=
  (rieszSobolevOperator_test_ae φ).trans (rieszDualSobolevOperator_test_ae φ).symm

end Spatial.Analysis
