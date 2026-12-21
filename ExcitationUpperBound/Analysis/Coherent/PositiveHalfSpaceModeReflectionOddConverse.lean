import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddCompactNull

/-! Density extends the genuine compact weak L₊ equation of the positive
mode to the original full H¹ real form; its actual real representative is
odd and belongs to that full real weak-form nullspace. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_mode_fullPairing_zero
    (n : Spatial.EuclideanSpace3) (k : SobolevWeakSpace 1) :
    unitLinearizedTestPairing (positiveHalfSpaceModeSobolev n) k = 0 := by
  let u := positiveHalfSpaceModeSobolev n
  have hcont : Continuous (fun k : SobolevWeakSpace 1 =>
      unitLinearizedTestPairing u k) := by
    have hg : Continuous (fun k : SobolevWeakSpace 1 =>
        ⟪sobolevGradientCLM u, sobolevGradientCLM k⟫_ℂ) :=
      ((innerSL ℂ (sobolevGradientCLM u)).continuous.comp
        sobolevGradientCLM.continuous)
    have hm : Continuous (fun k : SobolevWeakSpace 1 =>
        ⟪u.val (SobolevMultiIndex.zero 1),
          k.val (SobolevMultiIndex.zero 1)⟫_ℂ) :=
      ((innerSL ℂ (u.val (SobolevMultiIndex.zero 1))).continuous.comp
        (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous)
    have hs : Continuous (fun k : SobolevWeakSpace 1 =>
        ⟪pekarUnitLinearizedSource u,
          k.val (SobolevMultiIndex.zero 1)⟫_ℂ) :=
      ((innerSL ℂ (pekarUnitLinearizedSource u)).continuous.comp
        (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous)
    exact (hg.add hm).sub hs
  have he := (denseRange_compactTestToSobolev 1).equalizer
    hcont continuous_const (funext fun φ =>
      positiveHalfSpaceGround_mode_compactPairing_zero n φ)
  exact congrFun he k

theorem positiveHalfSpaceGround_realMode_form_null
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (k : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm (positiveHalfSpaceGround_realMode n hn) k = 0 := by
  unfold unitLinearizedRealForm
  rw [positiveHalfSpaceGround_realMode_toComplex n hn,
    positiveHalfSpaceGround_mode_fullPairing_zero n (SobolevRealWeakSpace.toComplex k)]
  simp

theorem positiveHalfSpaceGround_realMode_odd
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    sobolevRealOrthogonalIsometry (normalReflection n)
      (positiveHalfSpaceGround_realMode n hn) =
      -positiveHalfSpaceGround_realMode n hn := by
  apply Subtype.ext
  change (sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceGround_realMode n hn))).val =
      (-SobolevRealWeakSpace.toComplex (positiveHalfSpaceGround_realMode n hn)).val
  rw [positiveHalfSpaceGround_realMode_toComplex n hn,
    positiveHalfSpaceModeSobolev_odd n hn]

end Spatial.Analysis
