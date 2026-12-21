import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundProduct
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundTestingLocal
import ExcitationUpperBound.Pekar.CompactGroundStateTransform

/-! The exact directional ground-state algebra for the real compact trial
and the glued quotient, before integration over the positive half-space. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

private lemma coordinateDerivative_ofRealFunction
    (F : Spatial.EuclideanSpace3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    (CompactSchwartzTest.coordinateDerivative j
      (CompactSchwartzTest.ofRealFunction F hF hFc)).val x =
        ((fderiv ℝ F x (momentumAxis j) : ℝ) : ℂ) := by
  rw [CompactSchwartzTest.coordinateDerivative_apply]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hF.differentiable (by simp) x).hasFDerivAt)
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 => (F y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ F x)) x at hd
  change fderiv ℝ (fun y : Spatial.EuclideanSpace3 => (F y : ℂ)) x
    (momentumAxis j) = _
  rw [hd.fderiv]
  rfl

theorem positiveHalfSpaceGround_directional_identity
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2 -
      (fderiv ℝ (fun y => (positiveHalfSpaceModeRepresentative n y).re) x
        (momentumAxis j)) *
      (fderiv ℝ (positiveHalfSpaceGroundSquareFunction n φ) x
        (momentumAxis j)) =
      ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
          (momentumAxis j)) ^ 2 := by
  let p : Spatial.EuclideanSpace3 → ℝ := fun y =>
    (positiveHalfSpaceModeRepresentative n y).re
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  have h := compact_groundState_directional_identity p hp
    (positiveHalfSpaceGroundRatioTest n φ).val j x
  rw [positiveHalfSpaceGroundProduct_eq_realCore,
    positiveHalfSpaceGroundEuler_eq_squareTest] at h
  dsimp only [positiveHalfSpaceRealCoreTest, positiveHalfSpaceGroundSquareTest,
    positiveHalfSpaceGroundRatioTest] at h
  rw [coordinateDerivative_ofRealFunction
      (fun y => (φ.val.val y).re)
      (Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞)))
      (φ.val.property.comp_left (g := Complex.re) (by simp)) j x,
    coordinateDerivative_ofRealFunction
      (positiveHalfSpaceGroundSquareFunction n φ)
      (positiveHalfSpaceGroundSquareFunction_smooth n φ)
      (positiveHalfSpaceGroundSquareFunction_compact n φ) j x,
    coordinateDerivative_ofRealFunction
      (positiveHalfSpaceGroundRatioFunction n φ)
      (positiveHalfSpaceGroundRatioFunction_smooth n φ)
      (positiveHalfSpaceGroundRatioFunction_compact n φ) j x] at h
  simpa only [p, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_re, CompactSchwartzTest.ofRealFunction_apply] using h

end Spatial.Analysis
