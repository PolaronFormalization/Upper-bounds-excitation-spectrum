import ExcitationUpperBound.Analysis.Potential.YukawaSmallBall
import ExcitationUpperBound.Analysis.TestFunctionScaling
import ExcitationUpperBound.Analysis.CompactSchwartzTests

/-! The actual cutoff error in the weak Yukawa derivative proof has norm
O(epsilon), with an explicitly constructed finite constant for each test. -/
noncomputable section
open MeasureTheory Set Metric Filter
namespace Spatial.Analysis

def yukawaCutoffError (μ ε : ℝ) (j : Fin 3) (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  (yukawaKernel μ x : ℂ) *
    (fderiv ℝ (spatialCutoff ε) x (momentumAxis j) : ℂ) * φ.val x

private lemma cutoffDerivative_zero_outside {ε : ℝ} (hε : 0 < ε)
    {x : Spatial.EuclideanSpace3} (hx : x ∉ ball 0 (3 * ε)) (j : Fin 3) :
    fderiv ℝ (spatialCutoff ε) x (momentumAxis j) = 0 := by
  have hn : x ∉ tsupport (spatialCutoff ε) := by
    intro hs
    have hb := spatialCutoff_support hε hs
    have hb' : ‖x‖ ≤ 2 * ε := by
      simpa only [mem_closedBall, dist_zero_right] using hb
    exact hx (mem_ball_zero_iff.mpr (lt_of_le_of_lt hb' (by linarith)))
  simp only [fderiv_of_notMem_tsupport ℝ hn, ContinuousLinearMap.zero_apply]

theorem exists_yukawaCutoffError_bound (φ : CompactSchwartzTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ∀ ε : ℝ, 0 < ε → ∀ j : Fin 3,
      Integrable (yukawaCutoffError μ ε j φ) volume ∧
        ‖∫ x, yukawaCutoffError μ ε j φ x‖ ≤ C * ε := by
  obtain ⟨D, hD, hcut⟩ := spatialCutoff_derivative_bound 1
  obtain ⟨B, hB, hball⟩ := exists_yukawaSmallBall_scaled_bound
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 φ.val
  have hφ (x : Spatial.EuclideanSpace3) : ‖φ.val x‖ ≤ M :=
    SchwartzMap.norm_le_seminorm ℝ φ.val x
  have hM : 0 ≤ M := (norm_nonneg (φ.val 0)).trans (hφ 0)
  refine ⟨D * M * B, mul_nonneg (mul_nonneg hD hM) hB, ?_⟩
  intro μ hμ ε hε j
  let F := yukawaCutoffError μ ε j φ
  have hd (x : Spatial.EuclideanSpace3) :
      ‖fderiv ℝ (spatialCutoff ε) x (momentumAxis j)‖ ≤ D * ε⁻¹ := by
    have ho : ‖fderiv ℝ (spatialCutoff ε) x‖ ≤ D * ε⁻¹ := by
      simpa only [norm_iteratedFDeriv_one, pow_one] using hcut ε hε x
    calc
      _ ≤ ‖fderiv ℝ (spatialCutoff ε) x‖ * ‖momentumAxis j‖ :=
        (fderiv ℝ (spatialCutoff ε) x).le_opNorm _
      _ = ‖fderiv ℝ (spatialCutoff ε) x‖ := by rw [momentumAxis_norm, mul_one]
      _ ≤ _ := ho
  have hdc : Continuous (fun x : Spatial.EuclideanSpace3 =>
      (fderiv ℝ (spatialCutoff ε) x (momentumAxis j) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp
      (((spatialCutoff_contDiff ε).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hi₁ : Integrable (fun x : Spatial.EuclideanSpace3 => (yukawaKernel μ x : ℂ) *
      (fderiv ℝ (spatialCutoff ε) x (momentumAxis j) : ℂ)) volume :=
    (yukawaKernel_integrable hμ).ofReal.mul_bdd hdc.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa only [Complex.norm_real] using hd x))
  have hi : Integrable F volume :=
    hi₁.mul_bdd φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hφ)
  have hnorm (x : Spatial.EuclideanSpace3) :
      ‖F x‖ ≤ yukawaKernel μ x * (D * ε⁻¹ * M) := by
    change ‖(yukawaKernel μ x : ℂ) *
      (fderiv ℝ (spatialCutoff ε) x (momentumAxis j) : ℂ) * φ.val x‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (yukawaKernel_nonneg μ x), Complex.norm_real]
    calc
      _ ≤ (yukawaKernel μ x * (D * ε⁻¹)) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hd x) (yukawaKernel_nonneg μ x))
          (hφ x) (norm_nonneg _) (mul_nonneg (yukawaKernel_nonneg μ x)
            (mul_nonneg hD (inv_nonneg.mpr hε.le)))
      _ = _ := by ring
  have hz (x : Spatial.EuclideanSpace3) (hx : x ∉ ball 0 (3 * ε)) : F x = 0 := by
    change (yukawaKernel μ x : ℂ) *
      (fderiv ℝ (spatialCutoff ε) x (momentumAxis j) : ℂ) * φ.val x = 0
    rw [cutoffDerivative_zero_outside hε hx j, Complex.ofReal_zero, mul_zero, zero_mul]
  have hrestrict : (∫ x, ‖F x‖) = ∫ x in ball 0 (3 * ε), ‖F x‖ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ ball (0 : Spatial.EuclideanSpace3) (3 * ε)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hz x hx, norm_zero]
  refine ⟨hi, ?_⟩
  calc
    ‖∫ x, F x‖ ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in ball 0 (3 * ε), ‖F x‖ := hrestrict
    _ ≤ ∫ x in ball 0 (3 * ε), yukawaKernel μ x * (D * ε⁻¹ * M) :=
      integral_mono_ae hi.norm.integrableOn
        ((yukawaKernel_integrable hμ).mul_const _).integrableOn
        (Eventually.of_forall hnorm)
    _ = (D * M) * (ε⁻¹ * ∫ x in ball 0 (3 * ε), yukawaKernel μ x) := by
      rw [integral_mul_const]
      ring
    _ ≤ (D * M) * (B * ε) :=
      mul_le_mul_of_nonneg_left (hball μ hμ ε hε) (mul_nonneg hD hM)
    _ = _ := by ring

end Spatial.Analysis
