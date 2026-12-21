import ExcitationUpperBound.Analysis.HalfSpaceReflection
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded

/-! The genuine one-sided smooth boundary cutoff θ(t)=smoothTransition(t−1),
and its actual normal-coordinate rescaling. No trace or boundary integration
statement is assumed. The source's fixed mollifier is unchanged. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace Spatial.Analysis

def halfSpaceBoundaryProfile (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

lemma halfSpaceBoundaryProfile_contDiff : ContDiff ℝ ∞ halfSpaceBoundaryProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma halfSpaceBoundaryProfile_nonneg (t : ℝ) : 0 ≤ halfSpaceBoundaryProfile t :=
  Real.smoothTransition.nonneg _

lemma halfSpaceBoundaryProfile_le_one (t : ℝ) : halfSpaceBoundaryProfile t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma halfSpaceBoundaryProfile_eq_zero {t : ℝ} (ht : t ≤ 1) : halfSpaceBoundaryProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma halfSpaceBoundaryProfile_eq_one {t : ℝ} (ht : 2 ≤ t) : halfSpaceBoundaryProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma deriv_halfSpaceBoundaryProfile_eq_zero_left {t : ℝ} (ht : t < 1) :
    deriv halfSpaceBoundaryProfile t = 0 := by
  have he : halfSpaceBoundaryProfile =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact halfSpaceBoundaryProfile_eq_zero hs.le
  exact ((hasDerivAt_const t 0).congr_of_eventuallyEq he).deriv

lemma deriv_halfSpaceBoundaryProfile_eq_zero_right {t : ℝ} (ht : 2 < t) :
    deriv halfSpaceBoundaryProfile t = 0 := by
  have he : halfSpaceBoundaryProfile =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact halfSpaceBoundaryProfile_eq_one hs.le
  exact ((hasDerivAt_const t 1).congr_of_eventuallyEq he).deriv

lemma tsupport_deriv_halfSpaceBoundaryProfile :
    tsupport (deriv halfSpaceBoundaryProfile) ⊆ Icc (1 : ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hnot
  have hout : t < 1 ∨ 2 < t := by
    simpa only [mem_Icc, not_and_or, not_le] using hnot
  rcases hout with hl | hr
  · exact ht (deriv_halfSpaceBoundaryProfile_eq_zero_left hl)
  · exact ht (deriv_halfSpaceBoundaryProfile_eq_zero_right hr)

lemma exists_halfSpaceBoundaryProfile_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv halfSpaceBoundaryProfile t‖ ≤ C := by
  have hs : HasCompactSupport (deriv halfSpaceBoundaryProfile) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) tsupport_deriv_halfSpaceBoundaryProfile
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous
    (halfSpaceBoundaryProfile_contDiff.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- Actual boundary cutoff in the source's normal coordinate. -/
def halfSpaceBoundaryCutoff (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (x : Spatial.EuclideanSpace3) : ℝ := halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ)

lemma halfSpaceBoundaryCutoff_contDiff (n : Spatial.EuclideanSpace3) (ε : ℝ) :
    ContDiff ℝ ∞ (halfSpaceBoundaryCutoff n ε) :=
  halfSpaceBoundaryProfile_contDiff.comp (contDiff_const.mul (innerSL ℝ n).contDiff)

lemma halfSpaceBoundaryCutoff_nonneg (n x : Spatial.EuclideanSpace3) (ε : ℝ) :
    0 ≤ halfSpaceBoundaryCutoff n ε x := halfSpaceBoundaryProfile_nonneg _

lemma halfSpaceBoundaryCutoff_le_one (n x : Spatial.EuclideanSpace3) (ε : ℝ) :
    halfSpaceBoundaryCutoff n ε x ≤ 1 := halfSpaceBoundaryProfile_le_one _

lemma halfSpaceBoundaryCutoff_eq_zero (n x : Spatial.EuclideanSpace3)
    {ε : ℝ} (hε : 0 < ε) (hx : ⟪n, x⟫_ℝ ≤ ε) : halfSpaceBoundaryCutoff n ε x = 0 := by
  apply halfSpaceBoundaryProfile_eq_zero
  rw [inv_mul_eq_div]
  exact (div_le_one hε).mpr hx

lemma halfSpaceBoundaryCutoff_eq_one (n x : Spatial.EuclideanSpace3)
    {ε : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ ⟪n, x⟫_ℝ) : halfSpaceBoundaryCutoff n ε x = 1 := by
  apply halfSpaceBoundaryProfile_eq_one
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hε).mpr hx

/-- The actual Fréchet differential on any vector, before a coordinate specialization. -/
lemma fderiv_halfSpaceBoundaryCutoff_apply (n x v : Spatial.EuclideanSpace3) (ε : ℝ) :
    fderiv ℝ (halfSpaceBoundaryCutoff n ε) x v =
      deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) * ε⁻¹ * ⟪n, v⟫_ℝ := by
  let L : Spatial.EuclideanSpace3 →L[ℝ] ℝ := ε⁻¹ • innerSL ℝ n
  have hd := (halfSpaceBoundaryProfile_contDiff.differentiable (by simp) (L x)).hasDerivAt
  have hc := hd.hasFDerivAt.comp x L.hasFDerivAt
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℝ => T v) hc.fderiv
  change fderiv ℝ (halfSpaceBoundaryCutoff n ε) x v =
    (ε⁻¹ * ⟪n, v⟫_ℝ) * deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) at he
  rw [he]
  ring

lemma fderiv_halfSpaceBoundaryCutoff_axis (n x : Spatial.EuclideanSpace3)
    (ε : ℝ) (j : Fin 3) :
    fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (momentumAxis j) =
      deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) * ε⁻¹ * n j := by
  rw [fderiv_halfSpaceBoundaryCutoff_apply]
  simp only [momentumAxis, EuclideanSpace.inner_single_right, mul_one,
    one_mul, starRingEnd_apply, star_trivial]

/-- A single real constant bounds every positive-scale unit-normal differential. -/
theorem exists_halfSpaceBoundaryCutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Spatial.EuclideanSpace3, ‖n‖ = 1 →
      ∀ ε : ℝ, 0 < ε → ∀ x : Spatial.EuclideanSpace3,
        ‖fderiv ℝ (halfSpaceBoundaryCutoff n ε) x‖ ≤ C / ε := by
  obtain ⟨C, hC, hb⟩ := exists_halfSpaceBoundaryProfile_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro n hn ε hε x
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC hε.le)
  intro v
  rw [fderiv_halfSpaceBoundaryCutoff_apply, norm_mul, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le), div_eq_mul_inv]
  have hi : ‖⟪n, v⟫_ℝ‖ ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs, hn, one_mul] using abs_real_inner_le_norm n v
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (hb _) (inv_nonneg.mpr hε.le)) hi
      (norm_nonneg _) (mul_nonneg hC (inv_nonneg.mpr hε.le))

end Spatial.Analysis
