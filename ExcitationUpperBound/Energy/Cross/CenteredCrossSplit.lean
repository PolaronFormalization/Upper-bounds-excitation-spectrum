import ExcitationUpperBound.Energy.Cross.CrossFieldIdentity
import ExcitationUpperBound.Trial.PhysicalEnergyLimits
import ExcitationUpperBound.Trial.Gram.LeadingGramIdentity

/-! Exact splitting of the original finite-cutoff centered product--
correction pairing into its number, internal-field, translation-field,
and constant-dressing terms. -/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Analysis Bosons Operators
open scoped InnerProductSpace
variable {I J : Type*}
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

theorem pekarElectronProductL1_projection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P) (pekarElectronProductL1 [] u)=
      pekarLeadingFiberProjection b α P u := by
  rw [fiberTrialProjectionL1_apply,pekarLeadingFiberProjection]
  exact fiberTrialProjection_congr b P _ (pekarElectronProductL1_ae [] u)

theorem pekarElectronProductL1_tensor_projection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.BosonicFockSpace) :
    fiberTrialProjectionL1 b P g (pekarElectronProductL1 [] u)=
      fiberTrialProjection b P g (tensorEmbedding volume ψ u) := by
  rw [fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  filter_upwards [pekarElectronProductL1_ae [] u,tensorEmbedding_ae volume ψ u,
    pekarCenteredRepresentative_ae] with x hL ht hψ
  rw [hL,ht,hψ]
  rfl

theorem pekarElectronFieldL1_projection_split
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g f : Spatial.Bosons.OneBoson)
    (M : ℝ) (hM : 0<M) (Γ : PhononNumberFormGraph) :
    fiberTrialProjectionL1 b P g
      (pekarElectronFieldL1 (pekarInteractionCutoffSmearing M hM) f Γ)=
      fiberTrialProjection b P g (pekarCutoffElectronFieldProduct pekarComplexInternalProjection M hM Γ)+
      fiberTrialProjection b P g (pekarCutoffElectronFieldProduct pekarComplexTranslationProjection M hM Γ)+
      fiberTrialProjection b P g (tensorEmbedding volume ψ (ordinaryFieldHalfMap f Γ)) := by
  rw [pekarElectronFieldL1_add_const,map_add,pekarElectronProductL1_tensor_projection]
  congr 1
  rw [fiberTrialProjectionL1_apply,←fiberTrialProjection_add b P g
    (pekarCutoffElectronFieldProduct_integrable pekarComplexInternalProjection M hM Γ)
    (pekarCutoffElectronFieldProduct_integrable pekarComplexTranslationProjection M hM Γ)]
  apply fiberTrialProjection_congr
  filter_upwards [pekarElectronFieldL1_ae (pekarInteractionCutoffSmearing M hM) 0 Γ,
    pekarCutoffElectronFieldProduct_ae pekarComplexInternalProjection M hM Γ,
    pekarCutoffElectronFieldProduct_ae pekarComplexTranslationProjection M hM Γ]
      with x hF hI hT
  rw [hF,Pi.add_apply,hI,hT,add_zero]
  have he : oneBosonTranslation x (pekarInteractionCutoffSmearing M hM)=
      pekarComplexInternalProjection (oneBosonTranslation x (pekarInteractionCutoffSmearing M hM))+
      pekarComplexTranslationProjection (oneBosonTranslation x (pekarInteractionCutoffSmearing M hM)) := by
    rw [pekarComplexTranslationProjection_apply]
    abel
  conv_lhs => rw [he,ordinaryFieldHalfMap_add_smearing,smul_add]

/-- This is the literal finite-cutoff expression whose limit is the
original singular centered Hamiltonian pairing. Every term on the right
is the actual physical mixed kernel estimated in the three branches. -/
theorem pekarProductCenteredCutoffPairing_correction_split [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (ℓ : PositiveCutoff) :
    pekarProductCenteredCutoffPairing b α P Γ
      (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val ℓ=
      ((α⁻¹^2:ℝ):ℂ)*⟪pekarLeadingFiberProjection b α P (numberDomainNumber Γ),
        (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val⟫_ℂ+
      ((α⁻¹:ℝ):ℂ)*
        ((∫ y,pekarCrossFieldKernel b bF pekarComplexInternalProjection α P
            R hR L hL ℓ.val ℓ.property Γ y)+
         (∫ y,pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P
            R hR L hL ℓ.val ℓ.property Γ y)+
         (∫ y,pekarDressingCrossKernel b bF α P R hR L hL Γ y)) := by
  rw [pekarProductCenteredCutoffPairing,pekarElectronProductL1_projection]
  change _+((α⁻¹:ℝ):ℂ)*⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
    (pekarElectronFieldL1 (pekarInteractionCutoffSmearing ℓ.val ℓ.property)
      (momentumDressedPekarField α P) (numberGraphFormInclusion Γ)),_⟫_ℂ=_
  rw [pekarElectronFieldL1_projection_split,inner_add_left,inner_add_left,
    pekarCrossFieldKernel_integral_eq,pekarCrossFieldKernel_integral_eq,
    pekarDressingCrossKernel_integral_eq,numberGraphFormInclusion_apply]

end Spatial
