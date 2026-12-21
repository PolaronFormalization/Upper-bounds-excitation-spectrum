import ExcitationUpperBound.Analysis.CompactTestOrthogonal
import ExcitationUpperBound.Analysis.OrthogonalGradientEnergy
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction

/-! Actual orthogonal pullback of the four original order-one coordinates. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma orthogonalPullback_compactTest_derivative
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) (j : Fin 3) :
    CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j
      (CompactSchwartzTest.compOrthogonal φ U)) =
      ∑ k : Fin 3, (U (momentumAxis j)) k • orthogonalPullback U
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ)) := by
  apply Lp.ext
  have hterms : ∀ k : Fin 3,
      ((U (momentumAxis j)) k • orthogonalPullback U
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ)) :
        Spatial.OnePhonon) =ᵐ[volume]
      (fun x => (U (momentumAxis j)) k •
        (CompactSchwartzTest.coordinateDerivative k φ).val (U x)) := by
    intro k
    have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
      (CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative k φ))
    filter_upwards [Lp.coeFn_smul ((U (momentumAxis j)) k)
      (orthogonalPullback U (CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative k φ))),
      orthogonalPullback_ae U (CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative k φ)), hp] with x hs ht hv
    exact hs.trans (congrArg (fun z : ℂ => (U (momentumAxis j)) k • z) (ht.trans hv))
  have hsum := (Lp.coeFn_finsetSum Finset.univ (fun k : Fin 3 =>
    (U (momentumAxis j)) k • orthogonalPullback U
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ)))).trans
    (eventuallyEq_sum (fun k _ => hterms k))
  filter_upwards [CompactSchwartzTest.toLp_ae 2
    (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.compOrthogonal φ U)),
    hsum] with x hl hr
  exact hl.trans ((CompactSchwartzTest.coordinateDerivative_compOrthogonal_apply φ U j x).trans hr.symm)

def sobolevOrthogonalCoordinates
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevAmbient 1) : SobolevAmbient 1 :=
  sobolevOrderOneCoordinates (orthogonalPullback U (g (SobolevMultiIndex.zero 1)))
    (fun j => ∑ k : Fin 3, (U (momentumAxis j)) k •
      orthogonalPullback U (g (sobolevFirstIndex k)))

lemma sobolevOrthogonalCoordinates_norm
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevAmbient 1) : ‖sobolevOrthogonalCoordinates U g‖ = ‖g‖ := by
  have hs : ‖sobolevOrthogonalCoordinates U g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      sum_sobolevOrderOneIndex, sum_sobolevOrderOneIndex]
    simp only [sobolevOrthogonalCoordinates, sobolevOrderOneCoordinates_zero,
      sobolevOrderOneCoordinates_first, LinearIsometry.norm_map]
    rw [l2_sum_norm_sq_orthogonal_gradient_mix]
    simp only [LinearIsometry.norm_map]
  nlinarith [norm_nonneg (sobolevOrthogonalCoordinates U g), norm_nonneg g]

end Spatial.Analysis
