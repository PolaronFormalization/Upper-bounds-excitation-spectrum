import ExcitationUpperBound.Fiber.ConfigurationFieldElectronLocalization
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFormNormIntegral
import StrongCoupling.Spatial.Energy.UltravioletCutoffNorms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded

/-! Passage of actual spatial-field localization through its verified
ultraviolet limit on the exact alpha form graph. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

local notation "q" => weightedFullAlphaAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "Q" => weightedFullAlphaCutoffOperator unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

private theorem alphaFullOriginalMap_graphMap (α : ℝ) (hα : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain) :
    alphaFullToFreeForm α hα (alphaFullFormGraphMap α (by linarith) u) = u :=
  (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u

/-- Averaging is exact at each finite spatial smearing and alpha. -/
theorem electronLocalization_alphaAnnihilation_integral
    (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      q α hα g (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u))) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      q α hα g (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u)) ∂volume) =
      q α hα g (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  have hp (v : Spatial.Bosons.FreeFormDomain) : q α hα g (T v) (T v) =
      ((α⁻¹ : ℝ) : ℂ) * ⟪v.val,
        configurationWeightedTranslatedAnnihilation unitConfigurationWeight
          unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation g (freeFormNumberMap v)⟫_ℂ := by
    rw [weightedFullAlphaAnnihilationForm_transport, alphaFullOriginalMap_graphMap,
      weightedFullAnnihilationForm_apply, freeFormDomainInclusion_apply]
  have hi := electronLocalization_unitTranslatedAnnihilation_integral L hL g u
  change Integrable _ volume ∧ _ = _
  constructor
  · exact (hi.1.const_mul ((α⁻¹ : ℝ) : ℂ)).congr
      (Eventually.of_forall fun y => (hp (electronLocalizationFormAt L y u)).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3, ((α⁻¹ : ℝ) : ℂ) *
          ⟪(electronLocalizationFormAt L y u).val,
            configurationWeightedTranslatedAnnihilation unitConfigurationWeight
              unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
              unitConfigurationWeight_bound unitConfigurationWeight_permutation g
              (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y => hp (electronLocalizationFormAt L y u))
      _ = _ := by rw [integral_const_mul, hi.2]; exact (hp u).symm

theorem electronLocalization_operator_limit_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Spatial.Bosons.FreeFormDomain →L[ℂ] E) (Qn : ℕ → E →L[ℂ] E) (Qlim : E →L[ℂ] E)
    (hop : Tendsto Qn atTop (𝓝 Qlim)) (L : ℝ) (hL : 0 < L) (u : Spatial.Bosons.FreeFormDomain)
    (hfinite : ∀ n, Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪T (electronLocalizationFormAt L y u),Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
      (∫ y : Spatial.EuclideanSpace3,
        ⟪T (electronLocalizationFormAt L y u),Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
        ⟪T u,Qn n (T u)⟫_ℂ) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪T (electronLocalizationFormAt L y u),Qlim (T (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ⟪T (electronLocalizationFormAt L y u),Qlim (T (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
      ⟪T u,Qlim (T u)⟫_ℂ := by
  let F : ℕ → Spatial.EuclideanSpace3 → ℂ := fun n y =>
    ⟪T (electronLocalizationFormAt L y u),Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    ⟪T (electronLocalizationFormAt L y u),Qlim (T (electronLocalizationFormAt L y u))⟫_ℂ
  obtain ⟨B,hB,hbound⟩ := (Metric.isBounded_range_of_tendsto Qn hop).exists_pos_norm_le
  have hBn (n : ℕ) : ‖Qn n‖ ≤ B := hbound _ ⟨n,rfl⟩
  have hpoint (v : Spatial.Bosons.FreeFormDomain) :
      Tendsto (fun n => ⟪T v,Qn n (T v)⟫_ℂ) atTop (𝓝 ⟪T v,Qlim (T v)⟫_ℂ) := by
    have hc : Continuous (fun A : E →L[ℂ] E => ⟪T v,A (T v)⟫_ℂ) :=
      continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ E (T v)).continuous
    exact (hc.tendsto Qlim).comp hop
  have hlim (y : Spatial.EuclideanSpace3) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) :=
    hpoint (electronLocalizationFormAt L y u)
  have hFi (n : ℕ) : Integrable (F n) volume := (hfinite n).1
  let D := B * ‖T‖^2
  have hdom (n : ℕ) (y : Spatial.EuclideanSpace3) :
      ‖F n y‖ ≤ D * ‖electronLocalizationFormAt L y u‖^2 := by
    let v := electronLocalizationFormAt L y u
    calc
      ‖F n y‖ ≤ ‖T v‖ * ‖Qn n (T v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖T v‖ * (B * ‖T v‖) := mul_le_mul_of_nonneg_left
        (((Qn n).le_opNorm (T v)).trans
          (mul_le_mul_of_nonneg_right (hBn n) (norm_nonneg _))) (norm_nonneg _)
      _ = B * ‖T v‖^2 := by ring
      _ ≤ B * (‖T‖ * ‖v‖)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2) hB.le
      _ = D * ‖v‖^2 := by dsimp [D]; ring
  have hDi := (electronLocalization_form_norm_sq_integral L hL u).1.const_mul D
  have hmeas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hFi n).1) (Eventually.of_forall hlim)
  have hfi : Integrable f volume := hDi.mono' hmeas (Eventually.of_forall fun y =>
    le_of_tendsto (hlim y).norm (Eventually.of_forall fun n => hdom n y))
  have hint := tendsto_integral_filter_of_dominated_convergence
    (fun y => D * ‖electronLocalizationFormAt L y u‖^2)
    (Eventually.of_forall fun n => (hFi n).1)
    (Eventually.of_forall fun n => Eventually.of_forall fun y => hdom n y)
    hDi (Eventually.of_forall hlim)
  exact ⟨hfi,tendsto_nhds_unique
    (hint.congr' (Eventually.of_forall fun n => (hfinite n).2)) (hpoint u)⟩

end Spatial.Analysis
