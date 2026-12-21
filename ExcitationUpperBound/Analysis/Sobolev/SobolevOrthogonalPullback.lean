import ExcitationUpperBound.Analysis.Sobolev.SobolevOrthogonalCoordinates
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation

/-! Orthogonal pullback preserves the original closed order-one weak graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma continuous_sobolevOrthogonalCoordinates
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    Continuous (sobolevOrthogonalCoordinates U) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro β
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    simp only [Equiv.symm_apply_apply]
    change Continuous (fun g : SobolevAmbient 1 =>
      orthogonalPullback U (g (SobolevMultiIndex.zero 1)))
    exact (orthogonalPullback U).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : SobolevMultiIndex 1 => Spatial.OnePhonon) _)
  | some j =>
    simp only [Equiv.symm_apply_apply]
    change Continuous (fun g : SobolevAmbient 1 =>
      ∑ k : Fin 3, (U (momentumAxis j)) k • orthogonalPullback U (g (sobolevFirstIndex k)))
    apply continuous_finsetSum
    intro k _
    exact ((orthogonalPullback U).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : SobolevMultiIndex 1 => Spatial.OnePhonon)
        (sobolevFirstIndex k))).const_smul ((U (momentumAxis j)) k)

lemma sobolevOrthogonalCoordinates_compactTest
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    sobolevOrthogonalCoordinates U (compactTestToSobolev 1 φ).val =
      (compactTestToSobolev 1 (CompactSchwartzTest.compOrthogonal φ U)).val := by
  apply WithLp.ofLp_injective 2
  funext β
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change sobolevOrderOneCoordinates _ _ (SobolevMultiIndex.zero 1) =
      CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1) _)
    rw [sobolevOrderOneCoordinates_zero, sobolevTestDerivative_zero]
    change orthogonalPullback U (CompactSchwartzTest.toLp 2
      (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ)) = _
    rw [sobolevTestDerivative_zero, orthogonalPullback_compactTest]
  | some j =>
    change sobolevOrderOneCoordinates _ _ (sobolevFirstIndex j) =
      CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex j) _)
    rw [sobolevOrderOneCoordinates_first, sobolevTestDerivative_firstIndex]
    change (∑ k : Fin 3, (U (momentumAxis j)) k • orthogonalPullback U
      (CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex k) φ))) = _
    simp only [sobolevTestDerivative_firstIndex]
    exact (orthogonalPullback_compactTest_derivative U φ j).symm

lemma sobolevOrthogonalCoordinates_mem
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) : sobolevOrthogonalCoordinates U g.val ∈ sobolevWeakGraph 1 := by
  refine (denseRange_compactTestToSobolev 1).induction_on
    (p := fun h : SobolevWeakSpace 1 =>
      sobolevOrthogonalCoordinates U h.val ∈ sobolevWeakGraph 1) g ?_ ?_
  · exact (isClosed_sobolevWeakGraph 1).preimage
      ((continuous_sobolevOrthogonalCoordinates U).comp continuous_subtype_val)
  · intro φ
    rw [sobolevOrthogonalCoordinates_compactTest]
    exact (compactTestToSobolev 1 _).property

/-- Pullback by a genuine orthogonal map, in the original order-one weak graph. -/
def sobolevOrthogonalPullback
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) : SobolevWeakSpace 1 :=
  ⟨sobolevOrthogonalCoordinates U g.val, sobolevOrthogonalCoordinates_mem U g⟩

lemma sobolevOrthogonalPullback_norm
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) : ‖sobolevOrthogonalPullback U g‖ = ‖g‖ :=
  sobolevOrthogonalCoordinates_norm U g.val

@[simp] lemma sobolevOrthogonalPullback_zero
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) :
    (sobolevOrthogonalPullback U g).val (SobolevMultiIndex.zero 1) =
      orthogonalPullback U (g.val (SobolevMultiIndex.zero 1)) :=
  sobolevOrderOneCoordinates_zero _ _

lemma sobolevOrthogonalPullback_symm_apply
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) :
    sobolevOrthogonalPullback U (sobolevOrthogonalPullback U.symm g) = g := by
  apply sobolevWeakSpace_zeroth_injective 1
  simp only [sobolevOrthogonalPullback_zero, orthogonalPullback_symm_apply]

end Spatial.Analysis
