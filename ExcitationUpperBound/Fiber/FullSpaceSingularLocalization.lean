import ExcitationUpperBound.Fiber.ConfigurationFieldSingularLocalization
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

/-- Exact integrability and averaged identity for the actual singular
annihilation form, by the blueprint's finite-cutoff passage. -/
theorem electronLocalization_singularAnnihilation_integral
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : Spatial.Bosons.FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      S α hα c (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u))) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      S α hα c (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u)) ∂volume) =
      S α hα c (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  let Qn : ℕ → AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
    fun n => Q α hα c (positiveNatCutoff n)
  let Qlim : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
    weightedFullAlphaSingularAnnihilationOperator unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c
  have hop : Tendsto Qn atTop (𝓝 Qlim) :=
    weightedFullAlphaSingularAnnihilationOperator_nat_tendsto unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c
  have hfinite (n : ℕ) :
      Integrable (fun y : Spatial.EuclideanSpace3 =>
        ⟪T (electronLocalizationFormAt L y u),
          Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
      (∫ y : Spatial.EuclideanSpace3,
        ⟪T (electronLocalizationFormAt L y u),
          Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
        ⟪T u,Qn n (T u)⟫_ℂ := by
    have hi := electronLocalization_alphaAnnihilation_integral α hα L hL
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u
    simp only [weightedFullAlphaAnnihilationForm,operatorBoundedForm_apply] at hi
    exact hi
  simp only [weightedFullAlphaSingularAnnihilationForm,operatorBoundedForm_apply]
  have hpartial := electronLocalization_operator_limit_integral
    (E := AlphaFullFormDomain α) T Qn Qlim hop L hL u
  have hh := hpartial hfinite
  exact hh

end Spatial.Analysis
