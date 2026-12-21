import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFormNormIntegral
import StrongCoupling.Spatial.Interaction.GrossTransform.FormRepresentation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact passage of the averaged original-space interaction to the
singular bounded-form limit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The genuine original-carrier singular interaction form has the exact
averaged localization identity, obtained from finite cutoffs and bounded-form
convergence. -/
theorem electronLocalization_singularInteraction_integral
    (L : ℝ) (hL : 0 < L) (α : ℝ) (hα : 0 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) :
    (∫ y : Spatial.EuclideanSpace3,
      constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume) =
      constructionLimitForm α hα u u := by
  let B : ℝ → BoundedForm Spatial.Bosons.FreeFormDomain := fun R =>
    uvCutoffBoundedForm α (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property
  let Blim : BoundedForm Spatial.Bosons.FreeFormDomain := constructionLimitForm α hα
  let F : ℝ → Spatial.EuclideanSpace3 → ℂ := fun R y =>
    B R (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    Blim (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let d := constructionUniformData α hα
  let C : ℝ := d.relative + d.remainder
  have hBnorm (R : ℝ) : ‖B R‖ ≤ C := by
    change ‖uvCutoffBoundedForm α (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property‖ ≤ C
    rw [← constructionBoundedCutoff_source α hα (constructionRealCutoff R)]
    change ‖Spatial.Operators.operatorBoundedForm
      (Spatial.Operators.uniformFormOperator d (constructionRealCutoff R))‖ ≤ C
    rw [Spatial.Operators.operatorBoundedForm_norm]
    exact (Spatial.Operators.uniformFormOperator_spec d (constructionRealCutoff R)).2.2
  have hFmeas : ∀ᶠ R in atTop, AEStronglyMeasurable (F R) volume := by
    apply Eventually.of_forall
    intro R
    have hi := electronLocalization_uvCutoff_integral L hL α
      (constructionRealCutoff R).val hα (constructionRealCutoff R).property u
    exact hi.1.1
  have hbound : ∀ᶠ R in atTop, ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F R y‖ ≤ C * ‖electronLocalizationFormAt L y u‖ ^ 2 := by
    apply Eventually.of_forall
    intro R
    apply Eventually.of_forall
    intro y
    let uy := electronLocalizationFormAt L y u
    calc
      ‖F R y‖ = ‖B R uy uy‖ := rfl
      _ ≤ ‖B R‖ * ‖uy‖ * ‖uy‖ := form_bound (B R) uy uy
      _ ≤ C * ‖uy‖ ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hBnorm R) (norm_nonneg uy)) (norm_nonneg uy)
        simpa only [pow_two, mul_assoc] using hh
  have hboundI : Integrable
      (fun y : Spatial.EuclideanSpace3 =>
        C * ‖electronLocalizationFormAt L y u‖ ^ 2) volume :=
    (electronLocalization_form_norm_sq_integral L hL u).1.const_mul C
  have hlim : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      Tendsto (fun R => F R y) atTop (𝓝 (f y)) := by
    apply Eventually.of_forall
    intro y
    exact constructionReal_pairing_tendsto α hα
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun y : Spatial.EuclideanSpace3 =>
      C * ‖electronLocalizationFormAt L y u‖ ^ 2)
    hFmeas hbound hboundI hlim
  have hfinite (R : ℝ) :
      (∫ y : Spatial.EuclideanSpace3, F R y ∂volume) = B R u u := by
    exact (electronLocalization_uvCutoff_integral L hL α
      (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property u).2
  have hpair : Tendsto (fun R => B R u u) atTop (𝓝 (Blim u u)) :=
    constructionReal_pairing_tendsto α hα u u
  have hint : Tendsto (fun R => B R u u) atTop (𝓝 (∫ y, f y ∂volume)) := by
    convert hDCT using 1
    funext R
    exact (hfinite R).symm
  exact tendsto_nhds_unique hint hpair

/-- The singular interaction's localized diagonal is genuinely integrable
in the center variable. -/
theorem electronLocalization_singularInteraction_integrable
    (L : ℝ) (hL : 0 < L) (α : ℝ) (hα : 0 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)) volume := by
  let F : ℝ → Spatial.EuclideanSpace3 → ℂ := fun R y =>
    uvCutoffForm α (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    constructionLimitForm α hα (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u)
  have hFmeas (R : ℝ) : AEStronglyMeasurable (F R) volume :=
    (electronLocalization_uvCutoff_integral L hL α
      (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property u).1.1
  have hlim : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      Tendsto (fun R => F R y) atTop (𝓝 (f y)) := by
    apply Eventually.of_forall
    intro y
    exact constructionReal_pairing_tendsto α hα
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  have hmeas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hFmeas hlim
  have hbound : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖f y‖ ≤ ‖constructionLimitForm α hα‖ *
        ‖electronLocalizationFormAt L y u‖ ^ 2 := by
    apply Eventually.of_forall
    intro y
    have h := form_bound (constructionLimitForm α hα)
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
    simpa only [f, pow_two, mul_assoc] using h
  have hboundI := (electronLocalization_form_norm_sq_integral L hL u).1.const_mul
    ‖constructionLimitForm α hα‖
  exact hboundI.mono' hmeas hbound

end Spatial.Analysis
