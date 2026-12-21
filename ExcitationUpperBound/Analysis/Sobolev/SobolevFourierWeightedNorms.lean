import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierWeights
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The polynomial Fourier weight on the existing scalar Sobolev graph.
Membership is deduced from the proved finite-moment comparisons.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Spatial.Analysis

def sobolevPolynomialWeight (m : ℕ) (k : Spatial.EuclideanSpace3) : ℝ :=
  (1 + ‖k‖ ^ 2) ^ ((m : ℝ) / 2)

lemma sobolevPolynomialWeight_nonneg (m : ℕ) (k : Spatial.EuclideanSpace3) :
    0 ≤ sobolevPolynomialWeight m k := Real.rpow_nonneg (by positivity) _

lemma continuous_sobolevPolynomialWeight (m : ℕ) : Continuous (sobolevPolynomialWeight m) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const
    (fun k => Or.inl (by positivity : (1 + ‖k‖ ^ 2 : ℝ) ≠ 0))

lemma sobolevPolynomialWeight_sq (m : ℕ) (k : Spatial.EuclideanSpace3) :
    sobolevPolynomialWeight m k ^ 2 = (1 + ‖k‖ ^ 2) ^ m := by
  calc
    _ = ((1 + ‖k‖ ^ 2) ^ ((m : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ = (1 + ‖k‖ ^ 2) ^ (((m : ℝ) / 2) * 2) :=
      (Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖k‖ ^ 2) _ _).symm
    _ = (1 + ‖k‖ ^ 2) ^ (m : ℝ) := by congr 1; ring
    _ = _ := Real.rpow_natCast _ _

/-- The actual weighted Fourier representative; it does not introduce another carrier. -/
def sobolevWeightedFourier (m : ℕ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  (sobolevPolynomialWeight m k : ℂ) * physicalFourierUnitary u k

lemma aestronglyMeasurable_sobolevWeightedFourier (m : ℕ) (u : Spatial.OnePhonon) :
    AEStronglyMeasurable (sobolevWeightedFourier m u) volume :=
  (Complex.continuous_ofReal.comp (continuous_sobolevPolynomialWeight m)).aestronglyMeasurable.mul
    (Lp.memLp (physicalFourierUnitary u)).aestronglyMeasurable

lemma sobolevWeightedFourier_norm_sq (m : ℕ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) :
    ‖sobolevWeightedFourier m u k‖ ^ 2 =
      (1 + ‖k‖ ^ 2) ^ m * ‖physicalFourierUnitary u k‖ ^ 2 := by
  rw [sobolevWeightedFourier, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k), mul_pow,
    sobolevPolynomialWeight_sq]

lemma aestronglyMeasurable_sobolevCoordinateMoment {m : ℕ} (β : SobolevMultiIndex m)
    (u : Spatial.OnePhonon) :
    AEStronglyMeasurable (fun k => (sobolevCoordinateMonomial β k : ℂ) *
      physicalFourierUnitary u k) volume :=
  (Complex.continuous_ofReal.comp (continuous_sobolevCoordinateMonomial β)).aestronglyMeasurable.mul
    (Lp.memLp (physicalFourierUnitary u)).aestronglyMeasurable

lemma sobolevCoordinateMoment_norm_le_weighted {m : ℕ} (β : SobolevMultiIndex m)
    (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) :
    ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ≤
      ‖sobolevWeightedFourier m u k‖ := by
  have hb := sobolevCoordinateMonomial_norm_sq_le β k
  rw [← sobolevPolynomialWeight_sq] at hb
  have hnorm : ‖(sobolevCoordinateMonomial β k : ℂ)‖ ≤ sobolevPolynomialWeight m k := by
    nlinarith [norm_nonneg (sobolevCoordinateMonomial β k : ℂ),
      sobolevPolynomialWeight_nonneg m k]
  rw [norm_mul, sobolevWeightedFourier, norm_mul]
  simp only [Complex.norm_real] at hnorm ⊢
  rw [Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]
  exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

lemma sobolevWeightedFourier_norm_sq_le_sum (m : ℕ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) :
    ‖sobolevWeightedFourier m u k‖ ^ 2 ≤ (4 : ℝ) ^ m *
      ∑ β : SobolevMultiIndex m,
        ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ^ 2 := by
  rw [sobolevWeightedFourier_norm_sq]
  have hb := mul_le_mul_of_nonneg_right (polynomialWeight_le_sobolevFourierWeight m k)
    (sq_nonneg ‖physicalFourierUnitary u k‖)
  unfold sobolevFourierWeight at hb
  simpa only [Finset.sum_mul, norm_mul, mul_pow, mul_assoc] using hb

/-- The weighted `L²` condition is equivalent to all the actual admitted Fourier moments. -/
theorem memLp_sobolevWeightedFourier_iff (m : ℕ) (u : Spatial.OnePhonon) :
    MemLp (sobolevWeightedFourier m u) 2 volume ↔
      ∀ β : SobolevMultiIndex m,
        MemLp (fun k => (sobolevCoordinateMonomial β k : ℂ) *
          physicalFourierUnitary u k) 2 volume := by
  constructor
  · intro hw β
    have hb : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
        ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ≤
          1 * ‖sobolevWeightedFourier m u k‖ :=
      Eventually.of_forall (fun k => by simpa only [one_mul] using
        (sobolevCoordinateMoment_norm_le_weighted β u k))
    exact hw.of_le_mul (aestronglyMeasurable_sobolevCoordinateMoment β u) hb
  · intro hm
    have hi (β : SobolevMultiIndex m) : Integrable (fun k =>
        ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (aestronglyMeasurable_sobolevCoordinateMoment β u)).mp (hm β)
    have hsum : Integrable (fun k => ∑ β : SobolevMultiIndex m,
        ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ^ 2) volume :=
      integrable_finsetSum Finset.univ (fun β _ => hi β)
    apply (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_sobolevWeightedFourier m u)).mpr
    apply (hsum.const_mul ((4 : ℝ) ^ m)).mono'
      ((aestronglyMeasurable_sobolevWeightedFourier m u).norm.pow 2)
    exact Eventually.of_forall (fun k => by
      change ‖‖sobolevWeightedFourier m u k‖ ^ 2‖ ≤ (4 : ℝ) ^ m *
        ∑ β : SobolevMultiIndex m,
          ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sobolevWeightedFourier_norm_sq_le_sum m u k)

/-- The exact polynomial-weight characterization of the original complex weak Sobolev graph. -/
theorem exists_sobolevWeakSpace_iff_weightedFourier (m : ℕ) (u : Spatial.OnePhonon) :
    (∃ g : SobolevWeakSpace m, g.val (SobolevMultiIndex.zero m) = u) ↔
      MemLp (fun k => (((1 + ‖k‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        physicalFourierUnitary u k) 2 volume := by
  rw [exists_sobolevWeakSpace_iff_coordinate_moments]
  exact (memLp_sobolevWeightedFourier_iff m u).symm

end Spatial.Analysis
