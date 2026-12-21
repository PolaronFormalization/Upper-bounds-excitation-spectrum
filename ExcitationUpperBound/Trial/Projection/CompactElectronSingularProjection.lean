import ExcitationUpperBound.Trial.Projection.CompactElectronProjectionInteractionLimit
import ExcitationUpperBound.Trial.CenteredEnergyLimit

/-! The compact electron projection preserves the original singular
interaction, with no auxiliary ultraviolet cutoff in the conclusion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis Operators Filter
open scoped InnerProductSpace Topology

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "zeroIndex" => SobolevMultiIndex.zero 1
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "cv" => dilationAmplitude (2*Real.pi)

theorem electronFullCutoffInteractionKernel_integral_eq_fiber
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bN : HilbertBasis I ℂ PhononNumberFormGraph)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev)
    (hF : Integrable (F.val zeroIndex)) (hG : Integrable (G.val zeroIndex))
    (u v : (jointMomentumNumber b).domain)
    (hu : u.val=fiberTrialProjection b P 0 (fun x => emb (F.val zeroIndex x)))
    (hv : v.val=fiberTrialProjection b P 0 (fun x => emb (G.val zeroIndex x)))
    (ℓ : PositiveCutoff) :
    (∫ y,electronFullCutoffInteractionKernel b bN α hα P (-cv) F G ℓ y)=
      weightedFiberCutoffHermitianForm unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation b α hα (-cv) ℓ
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) := by
  rw [weightedFiberCutoffHermitianForm_apply,
    unitConfigurationAnnihilationHalfMap_eq,unitConfigurationCreationHalfMap_apply,
    fiberPhysicalGraphLift_trialNumberProjection b α hα P 0 hG v hv,
    fiberPhysicalGraphLift_ambient,hu,
    ←fiberTrialNumberProjection_embedding b P 0 hF]
  have he (f : Spatial.Bosons.OneBoson) (z : PhononNumberFormGraph) :
      ordinaryAnnihilationHalfMap f z+ordinaryCreationHalfMap f z=ordinaryFieldHalfMap f z := rfl
  rw [he,fiberTrialNumberProjection_field_pairing_left b P 0 _ hF hG]
  simp only [conjugatedTrialFieldSection,fieldConjugationShift,inner_zero_left,inner_zero_right,
    zero_add,zero_smul,add_zero,relativeFiberTranslation_apply,Spatial.Bosons.weylUnitary_symm,neg_zero,
    weyl_zero_apply]
  simp_rw [electronFullCutoffInteractionKernel_slices]
  exact integral_const_mul _ _

/-- The full and fiber singular interactions agree after compact projection. -/
theorem electronFullSingularInteractionKernel_integral_eq_fiber
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bN : HilbertBasis I ℂ PhononNumberFormGraph)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0)
    (u v : (jointMomentumNumber b).domain)
    (hu : u.val=fiberTrialProjection b P 0 (fun x => emb (F.val zeroIndex x)))
    (hv : v.val=fiberTrialProjection b P 0 (fun x => emb (G.val zeroIndex x))) :
    (∫ y,electronFullSingularInteractionKernel b bN α hα P (-cv) F G y)=
      fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) := by
  have ht := electronFullCutoffInteractionKernel_integral_tendsto b bN α hα P (-cv) F G R hF hG
  have hf := (physicalCutoffInteraction_pairing_tendsto b α hα u v).comp positiveNatCutoff_tendsto
  have he (n : ℕ) := electronFullCutoffInteractionKernel_integral_eq_fiber b bN α hα P F G
    (compactNumberSobolevComponent_integrable F R zeroIndex hF)
    (compactNumberSobolevComponent_integrable G R zeroIndex hG) u v hu hv (positiveNatCutoff n)
  have ht' := ht.congr' (Eventually.of_forall he)
  exact tendsto_nhds_unique ht' hf

theorem electronWeylNumberSection_component_support (g : Spatial.Bosons.OneBoson)
    (G : WeightedSobolev) (R : ℝ) (β : SobolevMultiIndex 1)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) :
    ∀ᵐ x ∂volume,R<‖x‖→(electronWeylNumberSection g G).val β x=0 := by
  filter_upwards [hG,electronWeylNumberSection_component_ae g G β] with x hx hw
  intro hxR
  rw [hw,hx hxR,map_zero]

theorem compactElectronFiberFormInput_val_physical (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (G : WeightedSobolev) (R : ℝ)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    (compactElectronFiberFormInput b bN P g G R hG).val=
      fiberTrialProjection b P 0 (fun x => emb ((electronWeylNumberSection g G).val zeroIndex x)) := by
  rw [compactElectronFiberFormInput_val,←electronWeylComponentProjection_eq]
  simp only [fiberTrialProjection,fiberTrialIntegrand,weyl_zero_apply]

/-- Exact physical singular pairing of two compact trial projections. -/
theorem compactElectronFiberFormInput_interaction_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    fiberInteractionGraphForm b α hα
      (fiberPhysicalGraphLift b α hα (compactElectronFiberFormInput b bN P g F R hF))
      (fiberPhysicalGraphLift b α hα (compactElectronFiberFormInput b bN P g G R hG))=
      ∫ y,electronFullSingularInteractionKernel b bN α hα P (-cv)
        (electronWeylNumberSection g F) (electronWeylNumberSection g G) y :=
  (electronFullSingularInteractionKernel_integral_eq_fiber b bN α hα P _ _ R
    (electronWeylNumberSection_component_support g F R zeroIndex hF)
    (electronWeylNumberSection_component_support g G R zeroIndex hG) _ _
    (compactElectronFiberFormInput_val_physical b bN P g F R hF)
    (compactElectronFiberFormInput_val_physical b bN P g G R hG)).symm

end Spatial
