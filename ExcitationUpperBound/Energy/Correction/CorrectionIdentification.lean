import ExcitationUpperBound.Energy.Correction.CorrectionFormInput
import ExcitationUpperBound.Trial.Electron.ElectronSobolevAmplificationNaturality

/-! The number-weighted correction represents precisely the ordinary
physical field section and the original unweighted reduced inverse. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons Analysis

variable {I : Type*}

/-- The literal ordinary-field section in the original physical L² space. -/
def pekarCorrectionPhysicalField (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  ((numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume).comp
    (pekarCorrectionFieldSection L hL)

theorem pekarCorrectionPhysicalField_ae (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    pekarCorrectionPhysicalField L hL Γ =ᵐ[volume] fun x =>
      pekarCenteredRepresentative x •
        ordinaryFieldHalfMap
          (transformedTranslatedSmearing pekarComplexInternalProjection 0
            (pekarInteractionCutoffSmearing L hL) x) (numberGraphFormInclusion Γ) := by
  have h := numberWeightedElectronField_ambient_ae pekarComplexInternalProjection 0
    (pekarInteractionCutoffSmearing L hL)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ
  filter_upwards [h, pekarCenteredRepresentative_ae] with x hx hψ
  change (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume
    (pekarCorrectionFieldSection L hL Γ) x = _
  unfold pekarCorrectionFieldSection
  rw [hx, hψ]
  rfl

/-- The same correction in the ordinary physical electron Sobolev graph. -/
def pekarCorrectionPhysicalSobolev (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →L[ℂ] ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace :=
  (electronSobolevAmplification bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)).comp
      (pekarCorrectionPhysicalField L hL)

/-- Every number-weighted coordinate has exactly the original ambient value. -/
theorem pekarCorrectionSobolevSection_component_ambient
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph)
    (β : SobolevMultiIndex 1) :
    (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume
      ((pekarCorrectionSobolevSection bF R hR L hL Γ).val β) =
        (pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val β :=
  electronSobolevAmplification_component_map (electronNumberGraphBasis bF) bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
    (numberDomainEmbedding (1 / 2) (by norm_num)) (pekarCorrectionFieldSection L hL Γ) β

/-- The packaged correction is the physical projection of its ordinary H¹ value. -/
theorem pekarCorrectionFiberFormInput_physical_value {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val =
      fiberTrialProjection b P (pekarCoherentDisplacement α P)
        ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val (SobolevMultiIndex.zero 1)) := by
  rw [pekarCorrectionFiberFormInput_val]
  apply fiberTrialProjection_congr
  have h := (numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL
    ((pekarCorrectionSobolevSection bF R hR L hL Γ).val (SobolevMultiIndex.zero 1))
  rw [pekarCorrectionSobolevSection_component_ambient] at h
  exact h.symm

end Spatial
