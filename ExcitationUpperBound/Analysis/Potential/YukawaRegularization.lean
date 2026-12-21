import ExcitationUpperBound.Analysis.Potential.YukawaDerivative
import ExcitationUpperBound.Analysis.TestFunctionScaling
import ExcitationUpperBound.Analysis.CompactTestDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Smooth inner excision of the actual Yukawa kernel and ordinary L¹ integration
by parts. The epsilon-to-zero boundary-error limit is deliberately separate. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace Spatial.Analysis

/-- The actual inner-excised kernel; no new Sobolev or Lp carrier is used. -/
def yukawaRegularization (μ ε : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  yukawaKernel μ x * (1 - spatialCutoff ε x)

lemma yukawaExcision_nonneg (ε : ℝ) (x : Spatial.EuclideanSpace3) :
    0 ≤ 1 - spatialCutoff ε x := sub_nonneg.mpr (spatialCutoff_le_one ε x)

lemma yukawaExcision_le_one (ε : ℝ) (x : Spatial.EuclideanSpace3) :
    1 - spatialCutoff ε x ≤ 1 := by linarith [spatialCutoff_nonneg ε x]

lemma yukawaRegularization_eq_zero {ε : ℝ} (hε : 0 < ε) (μ : ℝ)
    {x : Spatial.EuclideanSpace3} (hx : ‖x‖ ≤ ε) : yukawaRegularization μ ε x = 0 := by
  rw [yukawaRegularization, spatialCutoff_eq_one hε hx, sub_self, mul_zero]

lemma measurable_yukawaRegularization (μ ε : ℝ) : Measurable (yukawaRegularization μ ε) := by
  have hη : Measurable (fun x : Spatial.EuclideanSpace3 => (1 : ℝ) - spatialCutoff ε x) := by
    simpa only [Pi.sub_def] using
      (measurable_const (a := (1 : ℝ))).sub (spatialCutoff_contDiff ε).continuous.measurable
  have hm := (measurable_yukawaKernel μ).mul hη
  change Measurable (fun x : Spatial.EuclideanSpace3 => yukawaKernel μ x * (1 - spatialCutoff ε x))
  simpa only [yukawaRegularization, Pi.mul_def, Pi.sub_def] using hm

private lemma hasFDerivAt_yukawaRegularization_zero {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    HasFDerivAt (yukawaRegularization μ ε)
      (0 : Spatial.EuclideanSpace3 →L[ℝ] ℝ) (0 : Spatial.EuclideanSpace3) := by
  apply (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Spatial.EuclideanSpace3)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : Spatial.EuclideanSpace3) hε] with x hx
  exact yukawaRegularization_eq_zero hε μ (mem_ball_zero_iff.mp hx).le

/-- The regularization is genuinely differentiable at the origin as well as elsewhere. -/
theorem differentiable_yukawaRegularization {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    Differentiable ℝ (yukawaRegularization μ ε) := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact (hasFDerivAt_yukawaRegularization_zero hε μ).differentiableAt
  · exact (hasFDerivAt_yukawaKernel hμ hx).differentiableAt.mul
      ((differentiableAt_const (𝕜 := ℝ) (x := x) (1 : ℝ)).sub
        ((spatialCutoff_contDiff ε).differentiable (by simp)).differentiableAt)

/-- Actual product derivative, including the excised origin. -/
theorem fderiv_yukawaRegularization {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (yukawaRegularization μ ε) x =
      (1 - spatialCutoff ε x) • fderiv ℝ (yukawaKernel μ) x -
        yukawaKernel μ x • fderiv ℝ (spatialCutoff ε) x := by
  by_cases hx : x = 0
  · subst x
    rw [(hasFDerivAt_yukawaRegularization_zero hε μ).fderiv,
      spatialCutoff_eq_one hε (by simpa using hε.le), sub_self, zero_smul,
      yukawaKernel_zero, zero_smul, sub_zero]
  · have hY := (hasFDerivAt_yukawaKernel hμ hx).differentiableAt.hasFDerivAt
    have hχ := (((spatialCutoff_contDiff ε).differentiable (by simp)).differentiableAt
      (x := x)).hasFDerivAt
    have hη := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hχ
    have hp := (hY.mul hη).fderiv
    simp only [zero_sub, Pi.sub_apply] at hp
    change fderiv ℝ (yukawaRegularization μ ε) x =
      yukawaKernel μ x • (-fderiv ℝ (spatialCutoff ε) x) +
        (1 - spatialCutoff ε x) • fderiv ℝ (yukawaKernel μ) x at hp
    rw [hp]
    simp only [smul_neg, sub_eq_add_neg]
    abel

lemma norm_yukawaRegularization_le (μ ε : ℝ) (x : Spatial.EuclideanSpace3) :
    ‖yukawaRegularization μ ε x‖ ≤ yukawaKernel μ x := by
  rw [yukawaRegularization, norm_mul, Real.norm_of_nonneg (yukawaKernel_nonneg μ x),
    Real.norm_of_nonneg (yukawaExcision_nonneg ε x)]
  exact (mul_le_mul_of_nonneg_left (yukawaExcision_le_one ε x) (yukawaKernel_nonneg μ x)).trans_eq
    (mul_one _)

theorem integrable_yukawaRegularization {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    Integrable (yukawaRegularization μ ε) volume :=
  (yukawaKernel_integrable hμ).mono' (measurable_yukawaRegularization μ ε).aestronglyMeasurable
    (Eventually.of_forall (norm_yukawaRegularization_le μ ε))

/-- The audited first-derivative cutoff bound in the ordinary Fréchet norm. -/
lemma exists_spatialCutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : Spatial.EuclideanSpace3,
      ‖fderiv ℝ (spatialCutoff ε) x‖ ≤ C * ε⁻¹ := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_derivative_bound 1
  refine ⟨C, hC, ?_⟩
  intro ε hε x
  simpa only [norm_iteratedFDeriv_one, pow_one] using hb ε hε x

/-- The full real derivative is an actual integrable CLM-valued function. -/
theorem integrable_fderiv_yukawaRegularization {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    Integrable (fderiv ℝ (yukawaRegularization μ ε)) volume := by
  obtain ⟨C, hC, hb⟩ := exists_spatialCutoff_fderiv_bound
  have hi := (integrable_yukawaGradientRadialDensity hμ).add
    ((yukawaKernel_integrable hμ).const_mul (C * ε⁻¹))
  apply hi.mono' (measurable_fderiv ℝ (yukawaRegularization μ ε)).aestronglyMeasurable
  have hne : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  change ‖fderiv ℝ (yukawaRegularization μ ε) x‖ ≤
    yukawaGradientRadialDensity μ x + (C * ε⁻¹) * yukawaKernel μ x
  rw [fderiv_yukawaRegularization hμ hε]
  calc
    _ ≤ ‖(1 - spatialCutoff ε x) • fderiv ℝ (yukawaKernel μ) x‖ +
        ‖yukawaKernel μ x • fderiv ℝ (spatialCutoff ε) x‖ := norm_sub_le _ _
    _ = (1 - spatialCutoff ε x) * yukawaGradientRadialDensity μ x +
        yukawaKernel μ x * ‖fderiv ℝ (spatialCutoff ε) x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (yukawaExcision_nonneg ε x),
        Real.norm_of_nonneg (yukawaKernel_nonneg μ x), norm_fderiv_yukawaKernel hμ hx]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_right (yukawaExcision_le_one ε x)
        (yukawaGradientRadialDensity_nonneg μ x)
      have h₂ := mul_le_mul_of_nonneg_left (hb ε hε x) (yukawaKernel_nonneg μ x)
      nlinarith

lemma integrable_yukawaRegularization_directional {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (v : Spatial.EuclideanSpace3) :
    Integrable (fun x => fderiv ℝ (yukawaRegularization μ ε) x v) volume := by
  apply ((integrable_fderiv_yukawaRegularization hμ hε).norm.mul_const ‖v‖).mono'
    (measurable_fderiv_apply_const ℝ (yukawaRegularization μ ε) v).aestronglyMeasurable
  exact Eventually.of_forall (fun x => (fderiv ℝ (yukawaRegularization μ ε) x).le_opNorm v)

/-- Ordinary L¹ integration by parts on actual compact tests, before the singular
limit. The real scalar kernel acts on the complex test by the standard real action. -/
theorem yukawaRegularization_integration_by_parts {μ ε : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (j : Fin 3) (φ : CompactSchwartzTest) :
    (∫ x, yukawaRegularization μ ε x • (CompactSchwartzTest.coordinateDerivative j φ).val x) =
      -∫ x, (fderiv ℝ (yukawaRegularization μ ε) x (momentumAxis j)) • φ.val x := by
  obtain ⟨C, hC⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  let ψ := CompactSchwartzTest.coordinateDerivative j φ
  obtain ⟨D, hD⟩ := ψ.property.exists_bound_of_continuous ψ.val.continuous
  have hi₁ : Integrable (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ (yukawaRegularization μ ε) x (momentumAxis j) • φ.val x)
      (volume : Measure Spatial.EuclideanSpace3) := by
    simpa only [Pi.smul_def'] using
      (integrable_yukawaRegularization_directional hμ hε (momentumAxis j)).smul_bdd C
        φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hi₂ : Integrable (fun x : Spatial.EuclideanSpace3 => yukawaRegularization μ ε x • ψ.val x)
      (volume : Measure Spatial.EuclideanSpace3) := by
    simpa only [Pi.smul_def'] using (integrable_yukawaRegularization hμ ε).smul_bdd D
      ψ.val.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have hi₃ : Integrable (fun x : Spatial.EuclideanSpace3 => yukawaRegularization μ ε x • φ.val x)
      (volume : Measure Spatial.EuclideanSpace3) := by
    simpa only [Pi.smul_def'] using (integrable_yukawaRegularization hμ ε).smul_bdd C
      φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (𝕜 := ℝ) (μ := (volume : Measure Spatial.EuclideanSpace3))
    (f := yukawaRegularization μ ε) (g := (φ.val : Spatial.EuclideanSpace3 → ℂ))
    (v := momentumAxis j) hi₁
    (by simpa only [ψ, CompactSchwartzTest.coordinateDerivative_apply] using hi₂) hi₃
    (fun x _ => differentiable_yukawaRegularization hμ hε x)
    (fun x _ => φ.val.differentiableAt (x := x))
  simpa only [CompactSchwartzTest.coordinateDerivative_apply] using he

end Spatial.Analysis
