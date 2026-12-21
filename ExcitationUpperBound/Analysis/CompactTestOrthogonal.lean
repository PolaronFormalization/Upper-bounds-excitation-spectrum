import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactTests
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure

/-! Actual orthogonal pullback of the compact core and of the original L²
classes. The coordinate formula is the ordinary real Fréchet chain rule. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Spatial.Analysis
namespace CompactSchwartzTest

def compOrthogonal (φ : CompactSchwartzTest)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) : CompactSchwartzTest :=
  ofFunction (fun x => φ.val (U x))
    ((φ.val.smooth (⊤ : ℕ∞)).comp U.toLinearIsometry.toContinuousLinearMap.contDiff)
    (φ.property.comp_homeomorph U.toHomeomorph)

@[simp] lemma compOrthogonal_apply (φ : CompactSchwartzTest)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) : (compOrthogonal φ U).val x = φ.val (U x) := rfl

lemma fderiv_compOrthogonal_apply (φ : CompactSchwartzTest)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (compOrthogonal φ U).val x v = fderiv ℝ φ.val (U x) (U v) := by
  have hc : HasFDerivAt (fun y : Spatial.EuclideanSpace3 => φ.val (U y))
      ((fderiv ℝ φ.val (U x)).comp U.toLinearIsometry.toContinuousLinearMap) x :=
    φ.val.differentiableAt.hasFDerivAt.comp x U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ (fun y : Spatial.EuclideanSpace3 => φ.val (U y)) x v = _
  exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L v) hc.fderiv

/-- The exact three-coordinate chain rule on the actual original compact core. -/
lemma coordinateDerivative_compOrthogonal_apply (φ : CompactSchwartzTest)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (coordinateDerivative j (compOrthogonal φ U)).val x =
      ∑ k : Fin 3, (U (momentumAxis j)) k • (coordinateDerivative k φ).val (U x) := by
  rw [coordinateDerivative_apply, fderiv_compOrthogonal_apply]
  have hv : U (momentumAxis j) =
      ∑ k : Fin 3, (U (momentumAxis j)) k • momentumAxis k := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, momentumAxis]
      using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (U (momentumAxis j))).symm
  calc
    _ = (fderiv ℝ φ.val (U x))
        (∑ k : Fin 3, (U (momentumAxis j)) k • momentumAxis k) :=
      congrArg (fun v => fderiv ℝ φ.val (U x) v) hv
    _ = ∑ k : Fin 3, (U (momentumAxis j)) k •
        fderiv ℝ φ.val (U x) (momentumAxis k) := by rw [map_sum]; simp only [map_smul]
    _ = _ := by simp only [coordinateDerivative_apply]

end CompactSchwartzTest

/-- Genuine pullback on the existing OnePhonon carrier; no new Hilbert space. -/
def orthogonalPullback
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    Spatial.OnePhonon →ₗᵢ[ℂ] Spatial.OnePhonon :=
  Lp.compMeasurePreservingₗᵢ ℂ U (measurePreserving_spatialOrthogonal U)

lemma orthogonalPullback_ae
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    orthogonalPullback U u =ᵐ[volume] (fun x => u (U x)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_spatialOrthogonal U)

lemma orthogonalPullback_symm_apply
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    orthogonalPullback U (orthogonalPullback U.symm u) = u := by
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (orthogonalPullback_ae U.symm u)
  filter_upwards [orthogonalPullback_ae U (orthogonalPullback U.symm u), hp] with x hx hi
  calc
    _ = orthogonalPullback U.symm u (U x) := hx
    _ = u (U.symm (U x)) := hi
    _ = _ := congrArg u (U.symm_apply_apply x)

lemma orthogonalPullback_compactTest
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (φ : CompactSchwartzTest) :
    orthogonalPullback U (CompactSchwartzTest.toLp 2 φ) =
      CompactSchwartzTest.toLp 2 (CompactSchwartzTest.compOrthogonal φ U) := by
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (CompactSchwartzTest.toLp_ae 2 φ)
  filter_upwards [orthogonalPullback_ae U (CompactSchwartzTest.toLp 2 φ), hp,
    CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.compOrthogonal φ U)] with x hx hi hc
  calc
    _ = CompactSchwartzTest.toLp 2 φ (U x) := hx
    _ = φ.val (U x) := hi
    _ = (CompactSchwartzTest.compOrthogonal φ U).val x := rfl
    _ = _ := hc.symm

end Spatial.Analysis
