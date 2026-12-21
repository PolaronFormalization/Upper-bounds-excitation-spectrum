import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierNormBounds

/-! The exact first-order Fourier norm, rather than only polynomial comparison constants. -/
noncomputable section
open MeasureTheory Finset
namespace Spatial.Analysis

lemma sobolevCoordinateMonomial_firstIndex (j : Fin 3) (k : Spatial.EuclideanSpace3) :
    sobolevCoordinateMonomial (sobolevFirstIndex j) k = k j := by
  classical
  simp [sobolevCoordinateMonomial, sobolevFirstIndex_apply]

lemma sobolevOrderOne_weighted_integrand (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) :
    ‖sobolevWeightedFourier 1 u k‖ ^ 2 =
      ∑ β : SobolevMultiIndex 1,
        ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ^ 2 := by
  have hz : sobolevCoordinateMonomial (SobolevMultiIndex.zero 1) k = 1 := by
    simp [sobolevCoordinateMonomial, SobolevMultiIndex.zero]
  rw [sobolevWeightedFourier_norm_sq, sum_sobolevOrderOneIndex]
  simp only [pow_one, hz, Complex.ofReal_one, one_mul,
    sobolevCoordinateMonomial_firstIndex, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  ring

/-- For m=1 the physical polynomial weight gives exactly the existing graph norm. -/
theorem sobolevOrderOne_weightedFourierClass_norm_sq (g : SobolevWeakSpace 1) :
    ‖sobolevWeightedFourierClass g‖ ^ 2 = ‖g‖ ^ 2 := by
  rw [sobolevWeightedFourierClass_norm_sq, ← integral_sobolevCoordinateMomentSum g]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (sobolevOrderOne_weighted_integrand _)

/-- The exact source norm is the L2 norm plus the three squared weak-gradient norms. -/
theorem sobolevOrderOne_weightedFourierClass_norm_sq_gradient (g : SobolevWeakSpace 1) :
    ‖sobolevWeightedFourierClass g‖ ^ 2 =
      ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 + sobolevGradientNorm g ^ 2 := by
  rw [sobolevOrderOne_weightedFourierClass_norm_sq, sobolevOrderOne_norm_sq]

end Spatial.Analysis
