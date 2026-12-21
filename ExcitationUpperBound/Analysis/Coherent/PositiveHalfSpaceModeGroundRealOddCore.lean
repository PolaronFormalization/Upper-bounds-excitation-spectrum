import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealZeroExtension
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundInside

/-! The real compact odd core is the standard compact odd extension of
the projected interior test, in the original weak Sobolev graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceOddRealSobolev_eq_compactOdd
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ) =
      compactTestToSobolev 1
        (compactHalfSpaceOddExtension n (positiveHalfSpaceRealCompactTest n φ)) := by
  change compactTestToSobolev 1
    (CompactSchwartzTest.ofRealFunction (positiveHalfSpaceOddRealCore n φ)
      (positiveHalfSpaceOddRealCore_smooth n φ)
      (positiveHalfSpaceOddRealCore_compact n φ)) = _
  congr 1
  ext x
  rw [CompactSchwartzTest.ofRealFunction_apply]
  simp only [positiveHalfSpaceOddRealCore, positiveHalfSpaceRealCompactTest_apply,
    compactHalfSpaceOddExtension, CompactSchwartzTest.add_apply,
    CompactSchwartzTest.smul_apply, CompactSchwartzTest.compOrthogonal_apply,
    Complex.add_re, Complex.mul_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    neg_mul, one_mul, zero_mul, sub_eq_add_neg]
  push_cast
  ring

theorem positiveHalfSpaceOddRealSobolev_restrict
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)) =
      halfSpaceSobolevRestriction n
        (compactTestToSobolev 1 (positiveHalfSpaceRealCompactTest n φ).val) := by
  rw [positiveHalfSpaceOddRealSobolev_eq_compactOdd]
  exact halfSpaceSobolevRestriction_compactHalfSpaceOddExtension n hn
    (positiveHalfSpaceRealCompactTest n φ)

end Spatial.Analysis
