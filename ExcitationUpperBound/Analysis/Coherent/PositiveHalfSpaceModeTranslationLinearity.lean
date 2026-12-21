import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddKernel
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeLinearity

/-! The actual fixed-real translation modes depend linearly on their direction. -/
noncomputable section
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realDerivativeMode_axis_sum
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    positiveHalfSpaceGround_realDerivativeMode n hn =
      ∑ j : Fin 3, (n j : ℝ) •
        positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
          (momentumAxis_norm j) := by
  have hm (v : Spatial.EuclideanSpace3) (hv : ‖v‖ = 1) :
      (positiveHalfSpaceGround_realDerivativeMode v hv).val =
        -(positiveHalfSpaceModeSobolev v).val := by
    have he := congrArg (fun g : SobolevWeakSpace 1 => g.val)
      (positiveHalfSpaceGround_realMode_toComplex v hv)
    change (positiveHalfSpaceGround_realMode v hv).val =
      (positiveHalfSpaceModeSobolev v).val at he
    change (-positiveHalfSpaceGround_realMode v hv).val = _
    rw [Submodule.coe_neg, he]
  apply Subtype.ext
  change (positiveHalfSpaceGround_realDerivativeMode n hn).val =
    (Submodule.subtype (sobolevRealWeakGraph 1))
      (∑ j : Fin 3, (n j : ℝ) •
        positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
          (momentumAxis_norm j))
  rw [map_sum]
  simp only [map_smul, Submodule.subtype_apply, hm]
  have he := congrArg (fun g : SobolevWeakSpace 1 => g.val)
    (positiveHalfSpaceModeSobolev_eq_axis_sum n)
  change (positiveHalfSpaceModeSobolev n).val =
    (Submodule.subtype (sobolevWeakGraph 1))
      (∑ j : Fin 3, (n j : ℝ) •
        positiveHalfSpaceModeSobolev (momentumAxis j)) at he
  rw [map_sum] at he
  simp only [ContinuousLinearMap.map_smul_of_tower,
    Submodule.subtype_apply] at he
  rw [he]
  simp only [Submodule.coe_smul_of_tower, Finset.sum_neg_distrib, smul_neg]

end Spatial.Analysis
