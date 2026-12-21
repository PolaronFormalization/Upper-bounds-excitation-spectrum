import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddZeroth

/-! A real odd vector in the literal full-space weak-form kernel has zero
half-space form, so the audited half-space equality case applies directly. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realOddNull_half_mode_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (h : SobolevRealWeakSpace 1)
    (hodd : sobolevRealOrthogonalIsometry (normalReflection n) h = -h)
    (hnull : ∀ k : SobolevRealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∃ c : ℝ,
      (positiveHalfSpaceGround_realOddRestriction n hn h hodd).val.val
        (SobolevMultiIndex.zero 1) =ᵐ[
          (volume : Measure Spatial.EuclideanSpace3).restrict
            (positiveNormalHalfSpace n)]
        (fun x => c • positiveHalfSpaceModeRepresentative n x) := by
  let v := positiveHalfSpaceGround_realOddRestriction n hn h hodd
  have hz : positiveHalfSpaceGround_realForm n hn v = 0 := by
    unfold positiveHalfSpaceGround_realForm
    rw [positiveHalfSpaceGround_realOddExtension_restrict n hn h hodd,
      hnull h, mul_zero]
  exact positiveHalfSpaceGround_realForm_eq_zero_iff_mode_ae n hn v hz

end Spatial.Analysis
