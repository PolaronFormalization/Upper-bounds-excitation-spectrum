import ExcitationUpperBound.Analysis.Oscillator.RealLineCompactTests
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.RealDeriv

/-! A genuine smooth scalar truncation for the zero-set argument. The bump is
the already verified fixed real-line cutoff, not a new assumed profile. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace RealLineTestFunctions

/-- Smooth compact function equal to the identity near zero. -/
def truncationProfile (t : ℝ) : ℝ := t * cutoff t

lemma truncationProfile_contDiff : ContDiff ℝ ∞ truncationProfile :=
  contDiff_id.mul cutoff_contDiff

lemma truncationProfile_hasCompactSupport : HasCompactSupport truncationProfile :=
  cutoff_hasCompactSupport.mul_left

@[simp] lemma truncationProfile_zero : truncationProfile 0 = 0 := by simp [truncationProfile]

lemma truncationProfile_eq_self {t : ℝ} (ht : |t| ≤ 1) : truncationProfile t = t := by
  rw [truncationProfile, cutoff_eq_one ht, mul_one]

lemma truncationProfile_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : truncationProfile t = 0 := by
  rw [truncationProfile, cutoff_eq_zero ht, mul_zero]

lemma norm_truncationProfile_le (t : ℝ) : ‖truncationProfile t‖ ≤ ‖t‖ := by
  rw [truncationProfile, norm_mul, Real.norm_of_nonneg (cutoff_nonneg t)]
  exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one t)

@[simp] lemma deriv_truncationProfile_zero : deriv truncationProfile 0 = 1 := by
  unfold truncationProfile
  change deriv (id * cutoff) 0 = 1
  rw [deriv_mul differentiableAt_id (cutoff_contDiff.differentiable (by simp) 0)]
  change deriv id 0 * cutoff 0 + (0 : ℝ) * deriv cutoff 0 = 1
  simp only [deriv_id, one_mul, zero_mul, add_zero]
  exact cutoff_eq_one (by norm_num)

lemma deriv_truncationProfile_eq_zero {t : ℝ} (ht : 2 < |t|) : deriv truncationProfile t = 0 := by
  apply deriv_of_notMem_tsupport
  intro hmem
  have hsub : tsupport truncationProfile ⊆ tsupport cutoff := tsupport_mul_subset_right
  have hb := cutoff_support (hsub hmem)
  have hab : |t| ≤ 2 := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hb
  exact (not_le_of_gt ht) hab

lemma exists_truncationProfile_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv truncationProfile t‖ ≤ C := by
  obtain ⟨C, hC⟩ := truncationProfile_hasCompactSupport.deriv.exists_bound_of_continuous
    (truncationProfile_contDiff.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The actual scaled function εF(t/ε). -/
def scaledTruncation (ε t : ℝ) : ℝ := ε * truncationProfile (ε⁻¹ * t)

lemma scaledTruncation_contDiff (ε : ℝ) : ContDiff ℝ ∞ (scaledTruncation ε) :=
  contDiff_const.mul (truncationProfile_contDiff.comp (contDiff_const.mul contDiff_id))

@[simp] lemma scaledTruncation_zero (ε : ℝ) : scaledTruncation ε 0 = 0 := by
  simp [scaledTruncation]

lemma scaledTruncation_eq (ε t : ℝ) (hε : ε ≠ 0) :
    scaledTruncation ε t = t * cutoff (ε⁻¹ * t) := by
  unfold scaledTruncation truncationProfile
  field_simp [hε]

lemma norm_scaledTruncation_le (ε t : ℝ) (hε : ε ≠ 0) :
    ‖scaledTruncation ε t‖ ≤ ‖t‖ := by
  rw [scaledTruncation_eq ε t hε, norm_mul,
    Real.norm_of_nonneg (cutoff_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one _)

lemma deriv_scaledTruncation (ε t : ℝ) (hε : ε ≠ 0) :
    deriv (scaledTruncation ε) t = deriv truncationProfile (ε⁻¹ * t) := by
  unfold scaledTruncation
  rw [deriv_const_mul_field, deriv_comp_mul_left]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]

lemma scaledTruncation_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε ≤ |t|) :
    scaledTruncation ε t = 0 := by
  unfold scaledTruncation
  rw [truncationProfile_eq_zero, mul_zero]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
  exact (le_div_iff₀ hε).mpr ht

lemma deriv_scaledTruncation_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε < |t|) :
    deriv (scaledTruncation ε) t = 0 := by
  rw [deriv_scaledTruncation ε t hε.ne']
  apply deriv_truncationProfile_eq_zero
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
  exact (lt_div_iff₀ hε).mpr ht

lemma exists_scaledTruncation_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, ‖deriv (scaledTruncation ε) t‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_truncationProfile_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε t
  rw [deriv_scaledTruncation ε t hε.ne']
  exact hb _

lemma tendsto_scaledTruncation_zero (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => scaledTruncation (ε n) t) atTop (𝓝 0) := by
  by_cases ht : t = 0
  · subst t
    simpa only [scaledTruncation_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  · apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (abs_pos.mpr ht)))] with n hn
    exact (scaledTruncation_eq_zero (hε n) (by linarith)).symm

lemma tendsto_deriv_scaledTruncation (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => deriv (scaledTruncation (ε n)) t) atTop
      (𝓝 (if t = 0 then (1 : ℝ) else 0)) := by
  by_cases ht : t = 0
  · subst t
    have he (n : ℕ) : deriv (scaledTruncation (ε n)) 0 = 1 := by
      rw [deriv_scaledTruncation _ _ (hε n).ne', mul_zero, deriv_truncationProfile_zero]
    simp only [he, ite_true]
    exact tendsto_const_nhds
  · simp only [ht, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (abs_pos.mpr ht)))] with n hn
    exact (deriv_scaledTruncation_eq_zero (hε n) (by linarith)).symm

/-- Real truncation acting on a complex input through its actual real component. -/
def complexTruncation (ε : ℝ) (z : ℂ) : ℂ := (scaledTruncation ε z.re : ℂ)

lemma complexTruncation_contDiff (ε : ℝ) : ContDiff ℝ ∞ (complexTruncation ε) :=
  Complex.ofRealCLM.contDiff.comp ((scaledTruncation_contDiff ε).comp Complex.reCLM.contDiff)

@[simp] lemma complexTruncation_zero (ε : ℝ) : complexTruncation ε 0 = 0 := by
  simp [complexTruncation]

lemma fderiv_complexTruncation_apply (ε : ℝ) (z w : ℂ) :
    fderiv ℝ (complexTruncation ε) z w =
      ((deriv (scaledTruncation ε) z.re * w.re : ℝ) : ℂ) := by
  have hd := ((scaledTruncation_contDiff ε).differentiable (by simp) z.re).hasDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc.fderiv
  change fderiv ℝ (complexTruncation ε) z w =
    ((w.re * deriv (scaledTruncation ε) z.re : ℝ) : ℂ) at he
  simpa only [mul_comm] using he

lemma exists_complexTruncation_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ,
      ‖fderiv ℝ (complexTruncation ε) z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_scaledTruncation_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε z
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro w
  rw [fderiv_complexTruncation_apply, Complex.norm_real, norm_mul]
  exact mul_le_mul (hb ε hε z.re)
    (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm w) (norm_nonneg _) hC

end RealLineTestFunctions
