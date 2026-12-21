import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddRealMode
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeNormal
import ExcitationUpperBound.Pekar.EllipticTesting

/-! The already proved compact weak Laplacian equation for the literal
positive mode is exactly zero of the original linearized test pairing
against each compact H¹ graph test. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_mode_compactPairing_zero
    (n : Spatial.EuclideanSpace3) (φ : CompactSchwartzTest) :
    unitLinearizedTestPairing (positiveHalfSpaceModeSobolev n)
      (compactTestToSobolev 1 φ) = 0 := by
  let u := positiveHalfSpaceModeSobolev n
  let f := pekarUnitLinearizedSource u
  have hsecond (j : Fin 3) :
      (compactTestToSobolev 2 φ).val (SobolevMultiIndex.pureAxis 2 j) =
        CompactSchwartzTest.toLp 2
          (CompactSchwartzTest.coordinateDerivative j
            (CompactSchwartzTest.coordinateDerivative j φ)) := by
    change CompactSchwartzTest.toLp 2
      (sobolevTestDerivative (SobolevMultiIndex.pureAxis 2 j) φ) = _
    rw [sobolevTestDerivative_pureAxis_two]
  have hw := positiveHalfSpaceMode_normal_weak_equation n φ
  change ⟪u.val (SobolevMultiIndex.zero 1),
      sobolevEllipticTestOperator 1 (compactTestToSobolev 2 φ)⟫_ℂ =
      ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ at hw
  rw [sobolevEllipticTestOperator_apply, inner_add_right, inner_neg_right,
    inner_sum, inner_smul_right, compactTestToSobolev_zeroth] at hw
  simp_rw [hsecond] at hw
  rw [← sobolevGradient_compactTest_inner] at hw
  simp only [Complex.ofReal_one, one_mul] at hw
  unfold unitLinearizedTestPairing
  rw [compactTestToSobolev_zeroth]
  change ⟪sobolevGradientCLM u, sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℂ +
      ⟪u.val (SobolevMultiIndex.zero 1), CompactSchwartzTest.toLp 2 φ⟫_ℂ -
      ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ = 0
  linear_combination hw

end Spatial.Analysis
