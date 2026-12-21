import ExcitationUpperBound.Fock.NumberWeightedElectronSobolevDomain
import ExcitationUpperBound.Fiber.ConfigurationFullFieldSlices
import ExcitationUpperBound.Fock.UnitConfigurationCreation
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-! The original full-space cutoff field as a bounded map on the
actual Bochner number-half graph, with exact pointwise representatives. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Spatial.Analysis

open MeasureTheory Bosons Operators
open scoped InnerProductSpace

local notation "NumberSections" => Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "NU" => numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1/2) (by norm_num)
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "ann" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "cre" => configurationWeightedTranslatedCreation unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

def translatedPhysicalField (h : Spatial.Bosons.OneBoson) : NumberSections →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  ((ann h)+(cre h)).comp (NU).toContinuousLinearEquiv.toContinuousLinearMap

theorem translatedPhysicalField_ae (h : Spatial.Bosons.OneBoson) (U : NumberSections) :
    translatedPhysicalField h U =ᵐ[volume] fun x => ordinaryFieldHalfMap (oneBosonTranslation x h) (U x) := by
  have hm : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => lpTranslation 2 x h) volume :=
    ((continuous_lpTranslation 2 (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume, ‖lpTranslation 2 x h‖ ≤ ‖h‖ :=
    Filter.Eventually.of_forall fun x => ((lpTranslation 2 x).norm_map h).le
  have ha := configurationWeightedTranslatedAnnihilation_ae unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation h (NU U)
  have hc := configurationWeightedFullCreation_ae unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (fun x => lpTranslation 2 x h) hm hb (NU U)
  change cre h (NU U) =ᵐ[volume] fun x => configurationWeightedCreationHalfMap
    unitConfigurationWeight unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (lpTranslation 2 x h) ((NU).symm (NU U) x) at hc
  simp only [LinearIsometryEquiv.symm_apply_apply] at ha hc
  filter_upwards [ha,hc,Lp.coeFn_add (ann h (NU U)) (cre h (NU U))] with x hx hy hz
  change (ann h (NU U)+cre h (NU U)) x = _
  rw [hz,Pi.add_apply,hx,hy,unitConfigurationAnnihilationHalfMap_eq,unitConfigurationCreationHalfMap_apply]
  rfl

theorem translatedPhysicalField_symmetric (h : Spatial.Bosons.OneBoson) (U V : NumberSections) :
    ⟪translatedPhysicalField h U,(emb).compLpL 2 volume V⟫_ℂ =
      ⟪(emb).compLpL 2 volume U,translatedPhysicalField h V⟫_ℂ := by
  rw [L2.inner_def (𝕜 := ℂ),L2.inner_def (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [translatedPhysicalField_ae h U,translatedPhysicalField_ae h V,
    (emb).coeFn_compLpL U,(emb).coeFn_compLpL V] with x hU hV heU heV
  rw [hU,hV,heU,heV]
  exact Spatial.Bosons.ordinaryField_symmetric (oneBosonTranslation x h)
    (ordinaryFieldHalfInput (oneBosonTranslation x h) (U x))
    (ordinaryFieldHalfInput (oneBosonTranslation x h) (V x))

theorem alphaFullNumberMap_numberWeightedSobolev (α : ℝ) (hα : 1 ≤ α)
    (G : WeightedSobolev) :
    alphaFullNumberMap α hα
      (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput G)) =
      NU (G.val (SobolevMultiIndex.zero 1)) := by
  apply Subtype.ext
  refine (alphaFullNumberMap_ambient α hα _).trans ?_
  exact (numberWeightedElectronSobolev_number_ambient G).symm

/-- The original full-space cutoff Hermitian form is the ordinary field
pairing on the left, including its physical coupling factor. -/
theorem physicalFullCutoffField_pairing (α : ℝ) (hα : 1 ≤ α)
    (c : ℝ) (ℓ : PositiveCutoff) (G K : WeightedSobolev) :
    weightedFullAlphaCutoffHermitianForm unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c ℓ
      (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput G))
      (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput K)) =
    ((α⁻¹:ℝ):ℂ)*⟪translatedPhysicalField (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
      (G.val (SobolevMultiIndex.zero 1)),numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ := by
  rw [weightedFullAlphaCutoffHermitianForm_apply,alphaFullNumberMap_numberWeightedSobolev]
  change ((α⁻¹:ℝ):ℂ)*⟪(emb).compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)),
    translatedPhysicalField (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
      (K.val (SobolevMultiIndex.zero 1))⟫_ℂ = _
  rw [← translatedPhysicalField_symmetric]
  rfl

end Spatial.Analysis
