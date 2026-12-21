import ExcitationUpperBound.Trial.Projection.CompactElectronProjectionPairing
import ExcitationUpperBound.Trial.Translation.RelativeElectronSobolevBounds
import ExcitationUpperBound.Fiber.PhysicalTranslatedField
import ExcitationUpperBound.Trial.Projection.FiberProjectionSingularInteraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removal of the original singular interaction cutoff in the compact
physical electron projection. Compact electron support supplies the
fixed integrable majorant; the cutoff converges in the original form norm. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis Operators Filter
open scoped InnerProductSpace Topology

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "zeroIndex" => SobolevMultiIndex.zero 1
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "cutoffForm" => weightedFullAlphaCutoffHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "singularForm" => weightedFullAlphaSingularHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

def electronFullCutoffInteractionKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (ℓ : PositiveCutoff)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  cutoffForm α hα c ℓ
    (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput F))
    (alphaFullFormGraphMap α (by linarith)
      (numberWeightedElectronSobolevFormInput (electronFiberNumberTranslate b bN P y G)))

def electronFullSingularInteractionKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  singularForm α hα c
    (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput F))
    (alphaFullFormGraphMap α (by linarith)
      (numberWeightedElectronSobolevFormInput (electronFiberNumberTranslate b bN P y G)))

theorem electronFullCutoffInteractionKernel_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (ℓ : PositiveCutoff)
    (y : Spatial.EuclideanSpace3) :
    electronFullCutoffInteractionKernel b bN α hα P c F G ℓ y =
      ((α⁻¹:ℝ):ℂ)*⟪translatedPhysicalField (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
        (F.val zeroIndex),numberWeightedElectronSobolevComponent zeroIndex
          (electronFiberNumberTranslate b bN P y G)⟫_ℂ :=
  physicalFullCutoffField_pairing α hα c ℓ F _

theorem electronFullCutoffInteractionKernel_slices (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (ℓ : PositiveCutoff)
    (y : Spatial.EuclideanSpace3) :
    electronFullCutoffInteractionKernel b bN α hα P c F G ℓ y =
      ((α⁻¹:ℝ):ℂ)*∫ x,⟪ordinaryFieldHalfMap
        (oneBosonTranslation x (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)) (F.val zeroIndex x),
        fiberTranslation b P y (emb (G.val zeroIndex (x+y)))⟫_ℂ := by
  rw [electronFullCutoffInteractionKernel_pairing,L2.inner_def (𝕜 := ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards [translatedPhysicalField_ae (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
      (F.val zeroIndex),
    (emb).coeFn_compLpL ((electronFiberNumberTranslate b bN P y G).val zeroIndex),
    electronFiberNumberTranslate_component_ae b bN P y G zeroIndex] with x hF hG hT
  change ⟪translatedPhysicalField _ (F.val zeroIndex) x,
    (emb).compLpL 2 volume ((electronFiberNumberTranslate b bN P y G).val zeroIndex) x⟫_ℂ = _
  rw [hF,hG,hT,fiberNumberTranslation_embedding]

theorem translatedPhysicalField_integrable (h : Spatial.Bosons.OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : Integrable U) : Integrable (translatedPhysicalField h U) := by
  apply (hU.norm.const_mul (2*‖h‖)).mono' (Lp.memLp (translatedPhysicalField h U)).aestronglyMeasurable
  filter_upwards [translatedPhysicalField_ae h U] with x hx
  rw [hx]
  have hn := ordinaryFieldHalfLinear_norm (oneBosonTranslation x h) (U x)
  change ‖ordinaryFieldHalfMap (oneBosonTranslation x h) (U x)‖ ≤
    2*‖oneBosonTranslation x h‖*‖U x‖ at hn
  simpa only [LinearIsometryEquiv.norm_map,mul_assoc] using hn

set_option maxHeartbeats 100000 in
theorem electronFullCutoffInteractionKernel_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (ℓ : PositiveCutoff)
    (hF : Integrable (F.val zeroIndex)) (hG : Integrable (G.val zeroIndex)) :
    Integrable (electronFullCutoffInteractionKernel b bN α hα P c F G ℓ) := by
  let h := physicalInverseNormCutoffSmearing c ℓ.val ℓ.property
  have hGi : Integrable (fun x => emb (G.val zeroIndex x)) := (emb).integrable_comp hG
  have hFi : Integrable (fun x => translatedPhysicalField h (F.val zeroIndex) x) :=
    translatedPhysicalField_integrable h (F.val zeroIndex) hF
  have hi := fiberTranslationIntegral_kernel_integrable b P
    (F := fun x => translatedPhysicalField h (F.val zeroIndex) x)
    (G := fun x => emb (G.val zeroIndex x)) hFi hGi
  have hc := hi.const_mul (((α⁻¹:ℝ):ℂ))
  apply hc.congr
  apply Eventually.of_forall
  intro y
  rw [electronFullCutoffInteractionKernel_slices]
  apply congrArg (fun z : ℂ => ((α⁻¹:ℝ):ℂ)*z)
  apply integral_congr_ae
  filter_upwards [translatedPhysicalField_ae h (F.val zeroIndex)] with x hx
  exact congrArg (fun z => ⟪z,fiberTranslation b P y (emb (G.val zeroIndex (x+y)))⟫_ℂ) hx

theorem electronFullCutoffInteractionKernel_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (ℓ : PositiveCutoff)
    (R : ℝ) (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0)
    (y : Spatial.EuclideanSpace3) (hy : 2*R<‖y‖) :
    electronFullCutoffInteractionKernel b bN α hα P c F G ℓ y = 0 := by
  rw [electronFullCutoffInteractionKernel_slices]
  suffices hh : (∫ x,⟪ordinaryFieldHalfMap
      (oneBosonTranslation x (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)) (F.val zeroIndex x),
      fiberTranslation b P y (emb (G.val zeroIndex (x+y)))⟫_ℂ)=0 by rw [hh,mul_zero]
  apply integral_eq_zero_of_ae
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [hF,hp.ae hG] with x hx hxy
  by_cases hxR : R<‖x‖
  · simp only [hx hxR,map_zero,inner_zero_left,Pi.zero_apply]
  · have hxyR : R<‖x+y‖ := by
      have hn : ‖y‖≤‖x+y‖+‖x‖ := by
        simpa only [add_sub_cancel_left] using norm_sub_le (x+y) x
      linarith
    simp only [hxy hxyR,map_zero,inner_zero_right,Pi.zero_apply]

/-- A fixed original form bound for all relative electron translations. -/
theorem electronFullFormKernel_bound (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (B : BoundedForm (AlphaFullFormDomain α))
    (M : ℝ) (hM : ‖B‖≤M) (y : Spatial.EuclideanSpace3) :
    ‖B (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput F))
      (alphaFullFormGraphMap α (by linarith)
        (numberWeightedElectronSobolevFormInput (electronFiberNumberTranslate b bN P y G)))‖ ≤
      M*(‖alphaFullFormGraphMap α (by linarith)‖*‖F‖)*
        (‖alphaFullFormGraphMap α (by linarith)‖*‖G‖) := by
  have hF' : ‖alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput F)‖ ≤
      ‖alphaFullFormGraphMap α (by linarith)‖*‖F‖ :=
    ((alphaFullFormGraphMap α (by linarith)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (numberWeightedElectronSobolevFormInput_norm F) (norm_nonneg _))
  have hG' : ‖alphaFullFormGraphMap α (by linarith)
      (numberWeightedElectronSobolevFormInput (electronFiberNumberTranslate b bN P y G))‖ ≤
      ‖alphaFullFormGraphMap α (by linarith)‖*‖G‖ := by
    refine ((alphaFullFormGraphMap α (by linarith)).le_opNorm _).trans ?_
    have h := numberWeightedElectronSobolevFormInput_norm (electronFiberNumberTranslate b bN P y G)
    rw [electronFiberNumberTranslate_norm] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  exact (form_bound B _ _).trans
    (mul_le_mul (mul_le_mul hM hF' (norm_nonneg _) (le_trans (norm_nonneg B) hM)) hG'
      (norm_nonneg _) (mul_nonneg (le_trans (norm_nonneg B) hM) (by positivity)))

end Spatial
