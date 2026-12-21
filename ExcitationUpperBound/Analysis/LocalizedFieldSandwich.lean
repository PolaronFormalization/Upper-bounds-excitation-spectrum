import ExcitationUpperBound.Analysis.LocalizedSobolevOperators
import ExcitationUpperBound.Analysis.FieldSandwichUniformBounds

/-! Strong field sandwiches with the actual compact electron overlap.
The bound is uniform in the ultraviolet cutoff and translated field center,
and has the precise spatial support needed for projection integrals. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

theorem electronSobolevValueOperator_norm_le
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    ‖electronSobolevValueOperator T‖ ≤ ‖T‖ :=
  ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).opNorm_comp_le T).trans
    (mul_le_of_le_one_left (norm_nonneg T) (sobolevCoordinateCLM_norm_le 1 _))

theorem electronSobolevDerivativeOperator_norm_le
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (j : Fin 3) :
    ‖electronSobolevDerivativeOperator T j‖ ≤ ‖T‖ :=
  ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).opNorm_comp_le T).trans
    (mul_le_of_le_one_left (norm_nonneg T) (sobolevCoordinateCLM_norm_le 1 _))

theorem electronSandwichDerivativeSize_sobolev_bound
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (j : Fin 3) :
    electronSandwichDerivativeSize T S j ≤ 2 * ‖T‖ * ‖S‖ := by
  unfold electronSandwichDerivativeSize
  exact (add_le_add
    (mul_le_mul (electronSobolevDerivativeOperator_norm_le T j)
      (electronSobolevValueOperator_norm_le S) (norm_nonneg _) (norm_nonneg T))
    (mul_le_mul (electronSobolevValueOperator_norm_le T)
      (electronSobolevDerivativeOperator_norm_le S j) (norm_nonneg _) (norm_nonneg T))).trans
        (le_of_eq (by ring))

def fieldSandwichSobolevConstant (r c : ℝ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  12 * Real.sqrt (14 * unitBallVolume) * |c| * ‖A‖ * r +
    2 * ‖A‖ * (Real.sqrt (7 * unitBallVolume) * |c|) * r

theorem fieldSandwichSobolevConstant_nonneg {r : ℝ} (hr : 0 ≤ r)
    (c : ℝ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    0 ≤ fieldSandwichSobolevConstant r c A := by
  unfold fieldSandwichSobolevConstant
  positivity

theorem fieldSandwichUniformConstant_sobolev_bound
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) {r : ℝ} (hr : 0 ≤ r)
    (c : ℝ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    fieldSandwichUniformConstant T S r c A ≤ fieldSandwichSobolevConstant r c A * ‖T‖ * ‖S‖ := by
  have hsum : (∑ j : Fin 3, electronSandwichDerivativeSize T S j) ≤ 6 * ‖T‖ * ‖S‖ := by
    calc
      _ ≤ ∑ _j : Fin 3, 2 * ‖T‖ * ‖S‖ := Finset.sum_le_sum
        (fun j _ => electronSandwichDerivativeSize_sobolev_bound T S j)
      _ = _ := by simp; ring
  unfold fieldSandwichUniformConstant fieldSandwichUltravioletConstant
  calc
    _ ≤ 2 * Real.sqrt (14 * unitBallVolume) * |c| * ‖A‖ * r * (6*‖T‖*‖S‖) +
        2 * ‖T‖ * ‖S‖ * ‖A‖ * (Real.sqrt (7 * unitBallVolume) * |c|) * r := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hsum (by positivity)
      · gcongr
        · exact electronSobolevValueOperator_norm_le T
        · exact electronSobolevValueOperator_norm_le S
    _ = _ := by unfold fieldSandwichSobolevConstant; ring

/-- A compact envelope for the overlap of the two original radius-`2R`
cutoffs. The closed-ball boundary is harmless and includes the exact zero. -/
def cutoffOverlapEnvelope (R : ℝ) : Spatial.EuclideanSpace3 → ℝ :=
  (Metric.closedBall 0 (4*R)).indicator (fun _ => 1)

theorem cutoffOverlapEnvelope_nonneg (R : ℝ) (y : Spatial.EuclideanSpace3) :
    0 ≤ cutoffOverlapEnvelope R y := by
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem cutoffOverlapEnvelope_le_one (R : ℝ) (y : Spatial.EuclideanSpace3) :
    cutoffOverlapEnvelope R y ≤ 1 := by
  unfold cutoffOverlapEnvelope
  by_cases hy : y ∈ Metric.closedBall 0 (4*R)
  · simp [hy]
  · simp [hy]

theorem cutoffOverlapEnvelope_measurable (R : ℝ) : Measurable (cutoffOverlapEnvelope R) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

variable {I : Type*}
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (z : Spatial.EuclideanSpace3)
  (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
  (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)

theorem cutoffFieldSandwich_sobolev_norm (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖cutoffFieldSandwich m hm hr hb hp A z b T S c ℓ‖ ≤
      fieldSandwichSobolevConstant r c A * ‖T‖ * ‖S‖ :=
  (cutoffFieldSandwich_uniform_norm m hm hr hb hp A z b T S c ℓ hℓ).trans
    (fieldSandwichUniformConstant_sobolev_bound T S hr c A)

theorem singularFieldSandwich_sobolev_norm (c : ℝ) :
    ‖singularFieldSandwich m hm hr hb hp A z b T S c‖ ≤
      fieldSandwichSobolevConstant r c A * ‖T‖ * ‖S‖ :=
  (singularFieldSandwich_uniform_norm m hm hr hb hp A z b T S c).trans
    (fieldSandwichUniformConstant_sobolev_bound T S hr c A)

def localizedFieldSandwichConstant
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (r c : ℝ)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  fieldSandwichSobolevConstant r c A * ‖T‖ * (sobolevCutoffUniformConstant 1)^2 * ‖S‖

include hr in
theorem localizedFieldSandwichConstant_nonneg (c : ℝ) :
    0 ≤ localizedFieldSandwichConstant T S r c A := by
  unfold localizedFieldSandwichConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (fieldSandwichSobolevConstant_nonneg hr c A)
    (norm_nonneg T)) (sq_nonneg _)) (norm_nonneg S)

theorem localizedCutoffFieldSandwich_norm (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖cutoffFieldSandwich m hm hr hb hp A z b T (localizedSobolevOperator R hR y S) c ℓ‖ ≤
      localizedFieldSandwichConstant T S r c A := by
  exact (cutoffFieldSandwich_sobolev_norm m hm hr hb hp A z b T
    (localizedSobolevOperator R hR y S) c ℓ hℓ).trans
      ((mul_le_mul_of_nonneg_left (localizedSobolevOperator_uniform_norm R hR hlarge y S)
        (mul_nonneg (fieldSandwichSobolevConstant_nonneg hr c A) (norm_nonneg T))).trans
          (le_of_eq (by unfold localizedFieldSandwichConstant; ring)))

theorem localizedSingularFieldSandwich_norm (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (c : ℝ) :
    ‖singularFieldSandwich m hm hr hb hp A z b T (localizedSobolevOperator R hR y S) c‖ ≤
      localizedFieldSandwichConstant T S r c A := by
  exact (singularFieldSandwich_sobolev_norm m hm hr hb hp A z b T
    (localizedSobolevOperator R hR y S) c).trans
      ((mul_le_mul_of_nonneg_left (localizedSobolevOperator_uniform_norm R hR hlarge y S)
        (mul_nonneg (fieldSandwichSobolevConstant_nonneg hr c A) (norm_nonneg T))).trans
          (le_of_eq (by unfold localizedFieldSandwichConstant; ring)))

theorem localizedCutoffFieldSandwich_envelope (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖cutoffFieldSandwich m hm hr hb hp A z b T (localizedSobolevOperator R hR y S) c ℓ‖ ≤
      localizedFieldSandwichConstant T S r c A * cutoffOverlapEnvelope R y := by
  by_cases hy : y ∈ Metric.closedBall 0 (4*R)
  · simpa only [cutoffOverlapEnvelope, Set.indicator_of_mem hy, mul_one] using
      localizedCutoffFieldSandwich_norm m hm hr hb hp A z b T S R hR hlarge y c ℓ hℓ
  · have hy' : 4*R ≤ ‖y‖ := le_of_lt (by simpa only [Metric.mem_closedBall,
      dist_zero_right, not_le] using hy)
    have hbnd := cutoffFieldSandwich_sobolev_norm m hm hr hb hp A z b T
      (localizedSobolevOperator R hR y S) c ℓ hℓ
    have hzero : ‖(0 : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)‖ = 0 :=
      ContinuousLinearMap.opNorm_zero
    rw [localizedSobolevOperator_eq_zero R hR y hy' S, hzero, mul_zero] at hbnd
    simpa only [cutoffOverlapEnvelope, Set.indicator_of_notMem hy, mul_zero,
      localizedSobolevOperator_eq_zero R hR y hy' S] using hbnd

theorem localizedSingularFieldSandwich_envelope (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (c : ℝ) :
    ‖singularFieldSandwich m hm hr hb hp A z b T (localizedSobolevOperator R hR y S) c‖ ≤
      localizedFieldSandwichConstant T S r c A * cutoffOverlapEnvelope R y := by
  by_cases hy : y ∈ Metric.closedBall 0 (4*R)
  · simpa only [cutoffOverlapEnvelope, Set.indicator_of_mem hy, mul_one] using
      localizedSingularFieldSandwich_norm m hm hr hb hp A z b T S R hR hlarge y c
  · have hy' : 4*R ≤ ‖y‖ := le_of_lt (by simpa only [Metric.mem_closedBall,
      dist_zero_right, not_le] using hy)
    have hbnd := singularFieldSandwich_sobolev_norm m hm hr hb hp A z b T
      (localizedSobolevOperator R hR y S) c
    have hzero : ‖(0 : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)‖ = 0 :=
      ContinuousLinearMap.opNorm_zero
    rw [localizedSobolevOperator_eq_zero R hR y hy' S, hzero, mul_zero] at hbnd
    simpa only [cutoffOverlapEnvelope, Set.indicator_of_notMem hy, mul_zero,
      localizedSobolevOperator_eq_zero R hR y hy' S] using hbnd

end Spatial.Analysis
