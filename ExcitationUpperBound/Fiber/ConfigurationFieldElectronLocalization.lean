import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCutoffInteractionIntegral
import ExcitationUpperBound.Analysis.LpTranslations

/-! Electron localization of the actual unit-weight spatially translated
annihilator. The argument uses pointwise linearity and the existing integrated
pairing resolution; it does not identify spatial translation with phase
multiplication. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

local notation "A" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "a" => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

private theorem freeFormNumberMap_eq_grossFormRootMap (u : Spatial.Bosons.FreeFormDomain) :
    freeFormNumberMap u = grossFormRootMap u := by
  apply Subtype.ext
  rfl

private theorem unitTranslatedAnnihilation_ae (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    A g (freeFormNumberMap u) =ᵐ[volume]
      fun x => a (lpTranslation 2 x g) (fiberRootRepresentative (grossFormRootMap u) x) := by
  have h : A g (freeFormNumberMap u) =ᵐ[volume]
      fun x => a (lpTranslation 2 x g)
        ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3)
          Spatial.Bosons.Sector (1/2) (by norm_num)).symm (freeFormNumberMap u) x) := by
    unfold configurationWeightedTranslatedAnnihilation
    exact configurationWeightedFullAnnihilation_ae _ _ _ _ _ _ _ _ _
  simpa only [configurationWeightedTranslatedAnnihilation,
    freeFormNumberMap_eq_grossFormRootMap, fiberRootRepresentative,
    physicalNumberGraphBochnerUnitary] using h

/-- Every regular localized state has exactly the localized annihilation
output, for the spatial smearing used in the new singular forms. -/
theorem electronLocalization_unitTranslatedAnnihilation_action
    (L : ℝ) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    A g (freeFormNumberMap (⟨electronLocalization L y u.val,hy⟩ : Spatial.Bosons.FreeFormDomain)) =
      electronLocalization L y (A g (freeFormNumberMap u)) := by
  let uy : Spatial.Bosons.FreeFormDomain := ⟨electronLocalization L y u.val,hy⟩
  apply Lp.ext
  filter_upwards [unitTranslatedAnnihilation_ae g uy,
    unitTranslatedAnnihilation_ae g u,
    electronLocalization_form_rootRepresentative_ae L y u hy,
    electronLocalization_ae L y (A g (freeFormNumberMap u))]
    with x hloc hbase hroot he
  rw [hloc,he,hbase,hroot,map_smul]

/-- The actual finite-cutoff annihilation pairing is preserved upon averaging
all localization centers. No Fourier-side field identification is needed. -/
theorem electronLocalization_unitTranslatedAnnihilation_integral
    (L : ℝ) (hL : 0 < L) (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪(electronLocalizationFormAt L y u).val,
        A g (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ⟪(electronLocalizationFormAt L y u).val,
        A g (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
      ⟪u.val,A g (freeFormNumberMap u)⟫_ℂ := by
  let field := A g (freeFormNumberMap u)
  have hpoint : (fun y : Spatial.EuclideanSpace3 =>
      ⟪(electronLocalizationFormAt L y u).val,
        A g (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ) =ᵐ[volume]
      fun y => ⟪electronLocalization L y u.val,electronLocalization L y field⟫_ℂ := by
    filter_upwards [electronLocalization_form_domain_ae L hL u,
      electronLocalizationFormAt_ae L hL u] with y hy hat
    have hu : electronLocalizationFormAt L y u =
        (⟨electronLocalization L y u.val,hy⟩ : Spatial.Bosons.FreeFormDomain) := Subtype.ext hat
    rw [hu, electronLocalization_unitTranslatedAnnihilation_action L y g u hy]
  have hc := electronLocalizationCenterMass_ae L hL u.val
  have hf := electronLocalizationCenterMass_ae L hL field
  have hi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪electronLocalization L y u.val,electronLocalization L y field⟫_ℂ) volume := by
    apply (L2.integrable_inner (𝕜 := ℂ)
      (electronLocalizationCenterMass L hL u.val)
      (electronLocalizationCenterMass L hL field)).congr
    exact (hc.and hf).mono (fun y hy => by
      change ⟪electronLocalizationCenterMass L hL u.val y,
        electronLocalizationCenterMass L hL field y⟫_ℂ = _
      rw [hy.1,hy.2])
  exact ⟨hi.congr hpoint.symm,
    (integral_congr_ae hpoint).trans (electronLocalization_inner_resolution L hL u.val field)⟩

end Spatial.Analysis
