import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierNormBounds

/-! The concrete order downcast for the existing scalar Sobolev graphs.
Monotonicity of the already defined radial Fourier weight preserves the same
zeroth L² class; no additional Sobolev carrier or restriction operator is used. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma sobolevPolynomialWeight_mono {n m : ℕ} (hnm : n ≤ m)
    (k : Spatial.EuclideanSpace3) :
    sobolevPolynomialWeight n k ≤ sobolevPolynomialWeight m k := by
  apply (sq_le_sq₀ (sobolevPolynomialWeight_nonneg n k) (sobolevPolynomialWeight_nonneg m k)).mp
  rw [sobolevPolynomialWeight_sq, sobolevPolynomialWeight_sq]
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖k‖]) hnm

lemma memLp_sobolevWeightedFourier_of_order_le {n m : ℕ} (hnm : n ≤ m)
    (g : SobolevWeakSpace m) :
    MemLp (sobolevWeightedFourier n (g.val (SobolevMultiIndex.zero m))) 2
      (volume : Measure Spatial.EuclideanSpace3) := by
  apply (memLp_sobolevWeightedFourier_of_graph g).of_le_mul (c := 1)
    (aestronglyMeasurable_sobolevWeightedFourier n _)
  filter_upwards [] with k
  change ‖(sobolevPolynomialWeight n k : ℂ) *
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k‖ ≤
    1 * ‖(sobolevPolynomialWeight m k : ℂ) *
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k‖
  rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg n k),
    Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]
  exact mul_le_mul_of_nonneg_right (sobolevPolynomialWeight_mono hnm k) (norm_nonneg _)

/-- Every lower order is represented in its original graph by the same
actual L² electron class. This is the even-to-all-orders bootstrap adapter. -/
theorem exists_sobolevWeakSpace_of_order_le {n m : ℕ} (hnm : n ≤ m)
    (g : SobolevWeakSpace m) :
    ∃ h : SobolevWeakSpace n,
      h.val (SobolevMultiIndex.zero n) = g.val (SobolevMultiIndex.zero m) :=
  (exists_sobolevWeakSpace_iff_weightedFourier n _).mpr
    (memLp_sobolevWeightedFourier_of_order_le hnm g)

end Spatial.Analysis
