import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddSobolev

/-! The first actual weak coordinates of the compact real odd core are its
ordinary Fréchet directional derivatives. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma positiveHalfSpaceOddRealSobolev_first_ae
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) (j : Fin 3) :
    (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
      (sobolevFirstIndex j) =ᵐ[volume]
        (fun x => ((fderiv ℝ (positiveHalfSpaceOddRealCore n φ) x
          (momentumAxis j) : ℝ) : ℂ)) := by
  let F := positiveHalfSpaceOddRealCore n φ
  let ψ := CompactSchwartzTest.ofRealFunction F
    (positiveHalfSpaceOddRealCore_smooth n φ)
    (positiveHalfSpaceOddRealCore_compact n φ)
  change (compactTestToSobolev 1 ψ).val (sobolevFirstIndex j) =ᵐ[volume] _
  rw [compactTestToSobolev_first_coordinate]
  filter_upwards [CompactSchwartzTest.toLp_ae 2
    (CompactSchwartzTest.coordinateDerivative j ψ)] with x hx
  rw [hx, CompactSchwartzTest.coordinateDerivative_apply]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    (((positiveHalfSpaceOddRealCore_smooth n φ).differentiable (by simp)) x).hasFDerivAt
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 => (F y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ F x)) x at hd
  change (fderiv ℝ (fun y : Spatial.EuclideanSpace3 => (F y : ℂ)) x)
    (momentumAxis j) = _
  rw [hd.fderiv]
  rfl

end Spatial.Analysis
