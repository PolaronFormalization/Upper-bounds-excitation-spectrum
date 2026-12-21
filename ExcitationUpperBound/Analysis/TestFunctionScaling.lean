import ExcitationUpperBound.Analysis.Radial.RadialTestFunctions
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Scaled fixed test functions, with exact higher-derivative powers.
Blueprint CompactTestFunctions and the cutoff/mollifier inputs to S01--S02.
-/
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
namespace Spatial.Analysis

def spatialCutoff (R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  unitSpatialCutoff (R⁻¹ • x)

def spatialMollifier (ε : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (ε ^ 3)⁻¹ * unitRadialMollifier (ε⁻¹ • x)

theorem spatialCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (spatialCutoff R) :=
  unitSpatialCutoff_contDiff.comp (contDiff_id.const_smul R⁻¹)

theorem spatialMollifier_contDiff (ε : ℝ) : ContDiff ℝ ∞ (spatialMollifier ε) :=
  contDiff_const.mul (unitRadialMollifier_contDiff.comp (contDiff_id.const_smul ε⁻¹))

theorem spatialCutoff_nonneg (R : ℝ) (x : Spatial.EuclideanSpace3) :
    0 ≤ spatialCutoff R x := unitSpatialCutoff_nonneg _

theorem spatialCutoff_le_one (R : ℝ) (x : Spatial.EuclideanSpace3) :
    spatialCutoff R x ≤ 1 := unitSpatialCutoff_le_one _

theorem spatialCutoff_eq_one {R : ℝ} (hR : 0 < R)
    {x : Spatial.EuclideanSpace3} (hx : ‖x‖ ≤ R) : spatialCutoff R x = 1 := by
  apply unitSpatialCutoff_eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
  exact (div_le_one hR).mpr hx

theorem spatialCutoff_eq_zero {R : ℝ} (hR : 0 < R)
    {x : Spatial.EuclideanSpace3} (hx : 2 * R ≤ ‖x‖) : spatialCutoff R x = 0 := by
  apply unitSpatialCutoff_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
  exact (le_div_iff₀ hR).mpr hx

theorem spatialCutoff_support {R : ℝ} (hR : 0 < R) :
    tsupport (spatialCutoff R) ⊆ Metric.closedBall (0 : Spatial.EuclideanSpace3) (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change unitSpatialCutoff (R⁻¹ • x) ≠ 0 at hx
  have hb := unitSpatialCutoff_support (subset_tsupport _ hx)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (div_le_iff₀ hR).mp hb

theorem spatialCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (spatialCutoff R) :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) (spatialCutoff_support hR)

theorem spatialMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : Spatial.EuclideanSpace3) :
    0 ≤ spatialMollifier ε x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (unitRadialMollifier_nonneg _)

theorem spatialMollifier_support {ε : ℝ} (hε : 0 < ε) :
    tsupport (spatialMollifier ε) ⊆ Metric.closedBall (0 : Spatial.EuclideanSpace3) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hu : unitRadialMollifier (ε⁻¹ • x) ≠ 0 := by
    intro hz
    exact hx (by simp only [spatialMollifier, hz, mul_zero])
  have hb := unitRadialMollifier_support (subset_tsupport _ hu)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_eq_div] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [one_mul] using (div_le_iff₀ hε).mp hb

theorem spatialMollifier_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (spatialMollifier ε) :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) ε).of_isClosed_subset
    (isClosed_tsupport _) (spatialMollifier_support hε)

theorem spatialMollifier_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ x, spatialMollifier ε x ∂volume) = 1 := by
  unfold spatialMollifier
  rw [integral_const_mul, scale_integral ε⁻¹ (inv_ne_zero hε.ne') unitRadialMollifier
    unitRadialMollifier_contDiff.continuous.stronglyMeasurable, unitRadialMollifier_integral]
  rw [mul_one, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hε.le) _))]
  rw [inv_pow]
  exact mul_inv_cancel₀ (inv_ne_zero (pow_ne_zero _ hε.ne'))

/-- Every derivative slot receives exactly one dilation factor. -/
theorem iteratedFDeriv_spatial_dilation {f : Spatial.EuclideanSpace3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (a : ℝ) (x : Spatial.EuclideanSpace3) :
    iteratedFDeriv ℝ n (fun y => f (a • y)) x =
      a ^ n • iteratedFDeriv ℝ n f (a • x) :=
  congrFun (iteratedFDeriv_comp_const_smul a (hf.of_le (by simp) : ContDiff ℝ n f)) x

theorem iteratedFDeriv_spatialCutoff (n : ℕ) (R : ℝ) (x : Spatial.EuclideanSpace3) :
    iteratedFDeriv ℝ n (spatialCutoff R) x =
      (R⁻¹) ^ n • iteratedFDeriv ℝ n unitSpatialCutoff (R⁻¹ • x) :=
  iteratedFDeriv_spatial_dilation unitSpatialCutoff_contDiff n R⁻¹ x

theorem iteratedFDeriv_spatialMollifier (n : ℕ) (ε : ℝ) (x : Spatial.EuclideanSpace3) :
    iteratedFDeriv ℝ n (spatialMollifier ε) x =
      (ε⁻¹) ^ (3 + n) • iteratedFDeriv ℝ n unitRadialMollifier (ε⁻¹ • x) := by
  change iteratedFDeriv ℝ n
    (fun y => (ε ^ 3)⁻¹ • unitRadialMollifier (ε⁻¹ • y)) x = _
  have hf : ContDiff ℝ ∞ (fun y : Spatial.EuclideanSpace3 =>
      unitRadialMollifier (ε⁻¹ • y)) :=
    unitRadialMollifier_contDiff.comp (contDiff_id.const_smul ε⁻¹)
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp) :
      ContDiff ℝ n (fun y => unitRadialMollifier (ε⁻¹ • y))).contDiffAt,
    iteratedFDeriv_spatial_dilation unitRadialMollifier_contDiff, smul_smul]
  simp only [pow_add, inv_pow]

/-- Constants are chosen from the fixed cutoff before the dilation or point. -/
theorem spatialCutoff_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : Spatial.EuclideanSpace3,
      ‖iteratedFDeriv ℝ n (spatialCutoff R) x‖ ≤ C * (R⁻¹) ^ n := by
  obtain ⟨C, hC, hb⟩ := unitSpatialCutoff_hasCompactSupport.exists_bound_iteratedFDeriv
    unitSpatialCutoff_contDiff n
  refine ⟨C, hC, ?_⟩
  intro R hR x
  rw [iteratedFDeriv_spatialCutoff, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  exact (mul_le_mul_of_nonneg_left (hb n le_rfl _)
    (pow_nonneg (inv_nonneg.mpr hR.le) n)).trans_eq (mul_comm _ _)

/-- The extra inverse cube is the spatial normalization in dimension three. -/
theorem spatialMollifier_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : Spatial.EuclideanSpace3,
      ‖iteratedFDeriv ℝ n (spatialMollifier ε) x‖ ≤ C * (ε⁻¹) ^ (3 + n) := by
  obtain ⟨C, hC, hb⟩ := unitRadialMollifier_hasCompactSupport.exists_bound_iteratedFDeriv
    unitRadialMollifier_contDiff n
  refine ⟨C, hC, ?_⟩
  intro ε hε x
  rw [iteratedFDeriv_spatialMollifier, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) (3 + n))]
  exact (mul_le_mul_of_nonneg_left (hb n le_rfl _)
    (pow_nonneg (inv_nonneg.mpr hε.le) (3 + n))).trans_eq (mul_comm _ _)

/-- Ordered coordinate derivatives obey the same uniform cutoff bound. -/
theorem spatialCutoff_coordinate_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : Spatial.EuclideanSpace3,
      ∀ j : Fin n → Fin 3,
      ‖iteratedFDeriv ℝ n (spatialCutoff R) x (fun i => momentumAxis (j i))‖ ≤
        C * (R⁻¹) ^ n := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_derivative_bound n
  refine ⟨C, hC, ?_⟩
  intro R hR x j
  have h := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (hb R hR x) (fun i => (momentumAxis_norm (j i)).le)
  simpa only [Finset.prod_const_one, mul_one] using h

theorem spatialMollifier_coordinate_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : Spatial.EuclideanSpace3,
      ∀ j : Fin n → Fin 3,
      ‖iteratedFDeriv ℝ n (spatialMollifier ε) x (fun i => momentumAxis (j i))‖ ≤
        C * (ε⁻¹) ^ (3 + n) := by
  obtain ⟨C, hC, hb⟩ := spatialMollifier_derivative_bound n
  refine ⟨C, hC, ?_⟩
  intro ε hε x j
  have h := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (hb ε hε x) (fun i => (momentumAxis_norm (j i)).le)
  simpa only [Finset.prod_const_one, mul_one] using h

theorem spatialCutoff_radial (R : ℝ) {x y : Spatial.EuclideanSpace3}
    (h : ‖x‖ = ‖y‖) : spatialCutoff R x = spatialCutoff R y := by
  apply unitSpatialCutoff_radial
  simp only [norm_smul, h]

theorem spatialMollifier_radial (ε : ℝ) {x y : Spatial.EuclideanSpace3}
    (h : ‖x‖ = ‖y‖) : spatialMollifier ε x = spatialMollifier ε y := by
  unfold spatialMollifier
  rw [unitRadialMollifier_radial (show ‖ε⁻¹ • x‖ = ‖ε⁻¹ • y‖ by simp only [norm_smul, h])]

end Spatial.Analysis
