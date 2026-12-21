import ExcitationUpperBound.Analysis.Oscillator.RealLineFourier
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded

/-! The compact Schwartz core and fixed real-line cutoff/mollifier for
`lem:v5-osc-fourier`. This module does not assert simultaneous approximation. -/
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace RealLineTestFunctions

abbrev CompactSchwartzTest :=
  {f : SchwartzMap ℝ ℂ // HasCompactSupport (f : ℝ → ℂ)}

namespace CompactSchwartzTest

def ofFunction (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    CompactSchwartzTest := ⟨hc.toSchwartzMap hs, hc⟩

@[simp] lemma ofFunction_apply (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ) : (ofFunction f hs hc).val x = f x := rfl

def toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CompactSchwartzTest) :
    Lp ℂ p (volume : Measure ℝ) := SchwartzMap.toLpCLM ℂ ℂ p volume f.val

lemma toLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CompactSchwartzTest) :
    toLp p f =ᵐ[volume] (f.val : ℝ → ℂ) := f.val.coeFn_toLp p volume

lemma continuous_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (toLp p) :=
  (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℝ)).continuous.comp continuous_subtype_val

/-- Density uses the real-line specialization of the pinned generic smooth density theorem. -/
theorem denseRange_toLp_two : DenseRange (toLp 2) := by
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  change Dense (Set.range (toLp 2))
  apply hd.mono
  rintro u ⟨g, hug, hgc, hgs⟩
  refine ⟨ofFunction g hgs hgc, ?_⟩
  apply Lp.ext
  exact (toLp_ae 2 (ofFunction g hgs hgc)).trans hug.symm

end CompactSchwartzTest

/-- The fixed scalar profile specified in the real-line source proof. -/
def cutoff (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)

lemma cutoff_contDiff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

lemma cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _
lemma cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

lemma cutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : cutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

lemma cutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : cutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

lemma cutoff_support : tsupport cutoff ⊆ Metric.closedBall (0 : ℝ) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra h
  exact hx (cutoff_eq_zero (le_of_lt (lt_of_not_ge h)))

lemma cutoff_hasCompactSupport : HasCompactSupport cutoff :=
  (isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset (isClosed_tsupport _) cutoff_support

lemma cutoff_integrable : Integrable cutoff (volume : Measure ℝ) :=
  cutoff_contDiff.continuous.integrable_of_hasCompactSupport cutoff_hasCompactSupport

def scaledCutoff (R x : ℝ) : ℝ := cutoff (R⁻¹ * x)

lemma scaledCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (scaledCutoff R) :=
  cutoff_contDiff.comp (contDiff_const.mul contDiff_id)
lemma scaledCutoff_nonneg (R x : ℝ) : 0 ≤ scaledCutoff R x := cutoff_nonneg _
lemma scaledCutoff_le_one (R x : ℝ) : scaledCutoff R x ≤ 1 := cutoff_le_one _

lemma scaledCutoff_eq_one {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    scaledCutoff R x = 1 := by
  apply cutoff_eq_one
  rw [abs_mul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
  exact (div_le_one hR).mpr hx

lemma scaledCutoff_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    scaledCutoff R x = 0 := by
  apply cutoff_eq_zero
  rw [abs_mul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
  exact (le_div_iff₀ hR).mpr hx

lemma scaledCutoff_support {R : ℝ} (hR : 0 < R) :
    tsupport (scaledCutoff R) ⊆ Metric.closedBall (0 : ℝ) (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra h
  exact hx (scaledCutoff_eq_zero hR (le_of_lt (lt_of_not_ge h)))

lemma scaledCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (scaledCutoff R) :=
  (isCompact_closedBall (0 : ℝ) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) (scaledCutoff_support hR)

lemma deriv_scaledCutoff (R x : ℝ) :
    deriv (scaledCutoff R) x = R⁻¹ * deriv cutoff (R⁻¹ * x) :=
  deriv_comp_mul_left R⁻¹ cutoff x

lemma scaledCutoff_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : ℝ, ‖deriv (scaledCutoff R) x‖ ≤ C / R := by
  obtain ⟨C, hC⟩ := cutoff_hasCompactSupport.deriv.exists_bound_of_continuous
    (cutoff_contDiff.continuous_deriv (by simp))
  refine ⟨C, (norm_nonneg (deriv cutoff 0)).trans (hC 0), ?_⟩
  intro R hR x
  rw [deriv_scaledCutoff, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    R⁻¹ * ‖deriv cutoff (R⁻¹ * x)‖ ≤ R⁻¹ * C :=
      mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hR.le)
    _ = C / R := by rw [div_eq_mul_inv, mul_comm]

/-- The normalization is taken from the actual fixed profile. -/
def cutoffMass : ℝ := ∫ x, cutoff x

lemma cutoffMass_pos : 0 < cutoffMass := by
  apply cutoff_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    cutoff_hasCompactSupport cutoff_nonneg (x := 0)
  rw [cutoff_eq_one (by norm_num : |(0 : ℝ)| ≤ 1)]
  norm_num

def mollifier (x : ℝ) : ℝ := cutoffMass⁻¹ * cutoff x

lemma mollifier_contDiff : ContDiff ℝ ∞ mollifier := contDiff_const.mul cutoff_contDiff
lemma mollifier_nonneg (x : ℝ) : 0 ≤ mollifier x :=
  mul_nonneg (inv_nonneg.mpr cutoffMass_pos.le) (cutoff_nonneg x)

lemma mollifier_support : tsupport mollifier ⊆ Metric.closedBall (0 : ℝ) 2 :=
  (tsupport_mul_subset_right : tsupport (fun x => cutoffMass⁻¹ * cutoff x) ⊆
    tsupport cutoff).trans cutoff_support

lemma mollifier_hasCompactSupport : HasCompactSupport mollifier :=
  (isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset
    (isClosed_tsupport _) mollifier_support

lemma mollifier_integrable : Integrable mollifier (volume : Measure ℝ) :=
  mollifier_contDiff.continuous.integrable_of_hasCompactSupport mollifier_hasCompactSupport

lemma mollifier_integral : (∫ x, mollifier x) = 1 := by
  unfold mollifier
  rw [integral_const_mul]
  exact inv_mul_cancel₀ cutoffMass_pos.ne'

def scaledMollifier (ε x : ℝ) : ℝ := ε⁻¹ * mollifier (ε⁻¹ * x)

lemma scaledMollifier_contDiff (ε : ℝ) : ContDiff ℝ ∞ (scaledMollifier ε) :=
  contDiff_const.mul (mollifier_contDiff.comp (contDiff_const.mul contDiff_id))

lemma scaledMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ scaledMollifier ε x := mul_nonneg (inv_nonneg.mpr hε.le) (mollifier_nonneg _)

lemma scaledMollifier_support {ε : ℝ} (hε : 0 < ε) :
    tsupport (scaledMollifier ε) ⊆ Metric.closedBall (0 : ℝ) (2 * ε) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hu : mollifier (ε⁻¹ * x) ≠ 0 := by
    intro hz
    exact hx (by simp only [scaledMollifier, hz, mul_zero])
  have hb := mollifier_support (subset_tsupport _ hu)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
    abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div] at hb
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact (div_le_iff₀ hε).mp hb

lemma scaledMollifier_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (scaledMollifier ε) :=
  (isCompact_closedBall (0 : ℝ) (2 * ε)).of_isClosed_subset
    (isClosed_tsupport _) (scaledMollifier_support hε)

lemma scaledMollifier_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ x, scaledMollifier ε x) = 1 := by
  unfold scaledMollifier
  rw [integral_const_mul]
  have hs := RealLineFourier.scale_integral ε⁻¹ (inv_ne_zero hε.ne') mollifier
    mollifier_contDiff.continuous.stronglyMeasurable
  change (∫ x, mollifier (ε⁻¹ * x)) = |(ε⁻¹)⁻¹| * ∫ x, mollifier x at hs
  rw [hs, inv_inv, abs_of_pos hε, mollifier_integral, mul_one]
  exact inv_mul_cancel₀ hε.ne'

end RealLineTestFunctions
