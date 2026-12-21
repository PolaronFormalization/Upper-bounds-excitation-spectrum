import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealProjection
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! The genuine real part of an interior compact test remains an interior
compact test, and ordinary coordinate differentiation commutes with Re. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Spatial.Analysis

def positiveHalfSpaceRealCompactTest (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : HalfSpaceCompactTest n :=
  ⟨positiveHalfSpaceRealCoreTest n φ, by
    change tsupport (Complex.ofReal ∘ Complex.re ∘ φ.val.val) ⊆
      positiveNormalHalfSpace n
    exact (tsupport_comp_subset (by simp : Complex.ofReal (0 : ℝ) = 0) _).trans
      ((tsupport_comp_subset (by simp : Complex.re (0 : ℂ) = 0) _).trans
        φ.property)⟩

@[simp] theorem positiveHalfSpaceRealCompactTest_apply
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) :
    (positiveHalfSpaceRealCompactTest n φ).val.val x =
      ((φ.val.val x).re : ℂ) := rfl

private theorem realCompactTest_coordinate_derivative
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (((CompactSchwartzTest.coordinateDerivative j φ.val).val x).re : ℂ) =
      (CompactSchwartzTest.coordinateDerivative j
        (positiveHalfSpaceRealCompactTest n φ).val).val x := by
  rw [CompactSchwartzTest.coordinateDerivative_apply,
    CompactSchwartzTest.coordinateDerivative_apply]
  have hd := Complex.reCLM.hasFDerivAt.comp x
    φ.val.val.differentiableAt.hasFDerivAt
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 => (φ.val.val y).re)
    (Complex.reCLM.comp (fderiv ℝ φ.val.val x)) x at hd
  have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ =>
    L (momentumAxis j)) hd.fderiv
  change fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j) =
    (fderiv ℝ φ.val.val x (momentumAxis j)).re at he
  rw [show (positiveHalfSpaceRealCompactTest n φ).val.val =
      (fun y => ((φ.val.val y).re : ℂ)) from funext fun _ => rfl]
  have hd' := Complex.ofRealCLM.hasFDerivAt.comp x
    (((Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))).differentiable
      (by simp)) x).hasFDerivAt
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 => ((φ.val.val y).re : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ (fun y => (φ.val.val y).re) x)) x at hd'
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re]
  exact congrArg (fun r : ℝ => (r : ℂ)) he.symm

private theorem realCompactTest_derivative_coordinate
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (β : SobolevMultiIndex 1) (x : Spatial.EuclideanSpace3) :
    (((sobolevTestDerivative β φ.val).val x).re : ℂ) =
      (sobolevTestDerivative β (positiveHalfSpaceRealCompactTest n φ).val).val x := by
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexMap_surjective β
  cases o with
  | none =>
      simp only [sobolevOrderOneIndexMap, sobolevTestDerivative_zero]
      exact (positiveHalfSpaceRealCompactTest_apply n φ x).symm
  | some j =>
      simp only [sobolevOrderOneIndexMap]
      simp only [sobolevTestDerivative_firstIndex]
      exact realCompactTest_coordinate_derivative n φ j x

theorem halfSpaceRealProjection_compactCore
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val)) =
      halfSpaceSobolevRestriction n
        (compactTestToSobolev 1 (positiveHalfSpaceRealCompactTest n φ).val) := by
  ext β : 1
  apply Lp.ext
  let ψ := (positiveHalfSpaceRealCompactTest n φ).val
  have hp := halfSpaceRealProjection_coordinate_ae n
    (halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val)) β
  have hr₀ := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
    ((compactTestToSobolev 1 φ.val).val β)
  have hr₁ := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
    ((compactTestToSobolev 1 ψ).val β)
  have hd₀ := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (CompactSchwartzTest.toLp_ae 2 (sobolevTestDerivative β φ.val))
  have hd₁ := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (CompactSchwartzTest.toLp_ae 2 (sobolevTestDerivative β ψ))
  filter_upwards [hp, hr₀, hr₁, hd₀, hd₁] with x hp hr₀ hr₁ hd₀ hd₁
  change (halfSpaceRealProjection n
    (halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val)) β) x =
      (halfSpaceSobolevRestriction n (compactTestToSobolev 1 ψ) β) x
  rw [hp, halfSpaceSobolevRestriction_apply,
    halfSpaceSobolevRestriction_apply]
  rw [hr₀, hr₁]
  change (compactTestToSobolev 1 φ.val).val β x =
    (sobolevTestDerivative β φ.val).val x at hd₀
  change (compactTestToSobolev 1 ψ).val β x =
    (sobolevTestDerivative β ψ).val x at hd₁
  rw [hd₀, hd₁]
  exact realCompactTest_derivative_coordinate n φ β x

end Spatial.Analysis
