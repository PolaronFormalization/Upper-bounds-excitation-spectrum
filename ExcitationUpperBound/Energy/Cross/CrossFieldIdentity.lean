import ExcitationUpperBound.Energy.Cross.CrossFieldKernel
import ExcitationUpperBound.Energy.Cross.DressingCrossIdentity

/-! Absolute integrability and exact physical fiber projection identity
for every projected finite-cutoff mixed field kernel. -/
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

theorem pekarCutoffElectronFieldProduct_ae (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (M : ℝ) (hM : 0<M) (Γ : PhononNumberFormGraph) :
    pekarCutoffElectronFieldProduct A M hM Γ =ᵐ[volume] fun x : Spatial.EuclideanSpace3 =>
      pekarCenteredRepresentative x • ordinaryFieldHalfMap
        (A (oneBosonTranslation x (pekarInteractionCutoffSmearing M hM))) Γ := by
  filter_upwards [electronFieldProduct_ae A 0 (pekarInteractionCutoffSmearing M hM)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ,
    pekarCenteredRepresentative_ae] with x hfield hψ
  change pekarCutoffElectronFieldProduct A M hM Γ x=_ at hfield
  rw [hψ] at hfield
  simpa only [transformedTranslatedSmearing,add_zero,oneBosonTranslation_apply] using hfield

theorem pekarCutoffElectronFieldProduct_integrable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (M : ℝ) (hM : 0<M) (Γ : PhononNumberFormGraph) :
    Integrable (pekarCutoffElectronFieldProduct A M hM Γ) := by
  apply (pekarCenteredRepresentative_integrable.norm.const_mul
    (2*‖A‖*‖pekarInteractionCutoffSmearing M hM‖*‖Γ‖)).mono'
    (Lp.aestronglyMeasurable _)
  filter_upwards [pekarCutoffElectronFieldProduct_ae A M hM Γ] with x hx
  rw [hx,norm_smul]
  have hA : ‖A (oneBosonTranslation x (pekarInteractionCutoffSmearing M hM))‖≤
      ‖A‖*‖pekarInteractionCutoffSmearing M hM‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm
      (oneBosonTranslation x (pekarInteractionCutoffSmearing M hM))
  calc
    _ ≤ ‖pekarCenteredRepresentative x‖*(2*‖A (oneBosonTranslation x (pekarInteractionCutoffSmearing M hM))‖*‖Γ‖) :=
      mul_le_mul_of_nonneg_left (ordinaryFieldHalfLinear_norm _ Γ) (norm_nonneg _)
    _ ≤ ‖pekarCenteredRepresentative x‖*(2*(‖A‖*‖pekarInteractionCutoffSmearing M hM‖)*‖Γ‖) := by gcongr
    _ = _ := by ring

theorem pekarCrossFieldKernel_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph) :
    Integrable (pekarCrossFieldKernel b bF A α P R hR L hL M hM Γ) :=
  relativeElectronPairing_integrable b P (pekarCoherentDisplacement α P) _ _
    (pekarCutoffElectronFieldProduct_integrable A M hM _)
    (pekarCorrectionPhysicalSobolev_component_integrable bF R hR L hL Γ _)

theorem pekarCrossFieldKernel_integral_eq
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph) :
    (∫ y,pekarCrossFieldKernel b bF A α P R hR L hL M hM Γ y)=
      ⟪fiberTrialProjection b P (pekarCoherentDisplacement α P)
          (pekarCutoffElectronFieldProduct A M hM (numberGraphToFormGraph Γ)),
        (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val⟫_ℂ := by
  rw [pekarCorrectionFiberFormInput_physical_value]
  exact (relativeElectronPairing_integral b P (pekarCoherentDisplacement α P) _ _
    (pekarCutoffElectronFieldProduct_integrable A M hM _)
    (pekarCorrectionPhysicalSobolev_component_integrable bF R hR L hL Γ _)).symm

end Spatial
