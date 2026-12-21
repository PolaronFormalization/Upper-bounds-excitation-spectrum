import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffMomentTails
import ExcitationUpperBound.Pekar.Electron.ElectronCutoffForm
import ExcitationUpperBound.Energy.Correction.CorrectionIdentification

/-! The literal cutoff field and its spatial localization error. The
constants are fixed by the physical Fourier normalization and the
already finite first position moment of the centered electron. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I : Type*}

def pekarCutoffFieldNormConstant : ℝ :=
  2*Real.sqrt (7*unitBallVolume)*|dilationAmplitude (2*Real.pi)|

theorem pekarCutoffFieldNormConstant_nonneg : 0≤pekarCutoffFieldNormConstant := by
  unfold pekarCutoffFieldNormConstant
  positivity

theorem pekarCorrectionPhysicalField_pointwise_bound (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) :
    ∀ᵐ x ∂volume, ‖pekarCorrectionPhysicalField L hL Γ x‖≤
      (pekarCutoffFieldNormConstant*Real.sqrt L*‖numberGraphToFormGraph Γ‖)*
        ‖pekarCenteredRepresentative x‖ := by
  filter_upwards [pekarCorrectionPhysicalField_ae L hL Γ,
    transformedTranslatedSmearing_bound pekarComplexInternalProjection 0
      (pekarInteractionCutoffSmearing L hL)] with x hx ht
  rw [hx,norm_smul]
  have htrans : ‖transformedTranslatedSmearing pekarComplexInternalProjection 0
      (pekarInteractionCutoffSmearing L hL) x‖≤
      Real.sqrt (7*unitBallVolume) * |dilationAmplitude (2*Real.pi)| * Real.sqrt L := by
    apply ht.trans
    have hg := physicalInverseNormCutoffSmearing_norm (-dilationAmplitude (2*Real.pi)) L hL
    simp only [abs_neg] at hg
    exact (mul_le_of_le_one_left (norm_nonneg _) pekarComplexInternalProjection_norm_le).trans hg
  have hfield := (ordinaryFieldHalfLinear_norm
    (transformedTranslatedSmearing pekarComplexInternalProjection 0
      (pekarInteractionCutoffSmearing L hL) x) (numberGraphToFormGraph Γ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htrans (by norm_num)) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hfield (norm_nonneg _)).trans_eq (by
    unfold pekarCutoffFieldNormConstant
    ring)

theorem pekarCorrectionPhysicalField_norm (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖pekarCorrectionPhysicalField L hL Γ‖≤
      pekarCutoffFieldNormConstant*Real.sqrt L*‖numberGraphToFormGraph Γ‖ :=
  pekarControlledElectron_norm _ (pekarCorrectionPhysicalField_pointwise_bound L hL Γ)

theorem pekarCorrectionPhysicalField_cutoff_tail
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖electronOperatorAmplification bF (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (pekarCorrectionPhysicalField L hL Γ)-pekarCorrectionPhysicalField L hL Γ‖≤
      (pekarCutoffFieldNormConstant*‖pekarPositionWeighted‖)*
        (Real.sqrt L/R)*‖numberGraphToFormGraph Γ‖ := by
  have h := pekarControlledElectron_amplified_cutoff_tail bF R hR
    (pekarCorrectionPhysicalField L hL Γ)
    (mul_nonneg (mul_nonneg pekarCutoffFieldNormConstant_nonneg (Real.sqrt_nonneg _)) (norm_nonneg _))
    (pekarCorrectionPhysicalField_pointwise_bound L hL Γ)
  exact h.trans_eq (by ring)

theorem pekarCorrectionPhysicalField_excitation_cutoff_tail
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖electronOperatorAmplification bF (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (electronOperatorAmplification bF (pekarElectronExcitationProjection pekarCenteredMinimizer)
          (pekarCorrectionPhysicalField L hL Γ))-
      electronOperatorAmplification bF (pekarElectronExcitationProjection pekarCenteredMinimizer)
        (pekarCorrectionPhysicalField L hL Γ)‖≤
      (2*pekarCutoffFieldNormConstant*‖pekarPositionWeighted‖)*
        (Real.sqrt L/R)*‖numberGraphToFormGraph Γ‖ := by
  have h := pekarControlledElectron_excitation_cutoff_tail bF R hR
    (pekarCorrectionPhysicalField L hL Γ)
    (mul_nonneg (mul_nonneg pekarCutoffFieldNormConstant_nonneg (Real.sqrt_nonneg _)) (norm_nonneg _))
    (pekarCorrectionPhysicalField_pointwise_bound L hL Γ)
  exact h.trans_eq (by ring)

/-- Dropping one electron cutoff in the cross coefficient costs only
√L/R, with the original field and original residual vector. -/
theorem pekarCorrectionPhysicalField_cutoff_pairing
    [Countable I] (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph)
    (G : Spatial.Bosons.ElectronPhononSpace) :
    ‖⟪pekarCorrectionPhysicalField L hL Γ,
        electronOperatorAmplification bF (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) G⟫_ℂ-
      ⟪pekarCorrectionPhysicalField L hL Γ,G⟫_ℂ‖≤
      (pekarCutoffFieldNormConstant*‖pekarPositionWeighted‖)*
        (Real.sqrt L/R)*‖numberGraphToFormGraph Γ‖*‖G‖ := by
  rw [← electronAmplifiedCutoff_symmetric,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (pekarCorrectionPhysicalField_cutoff_tail bF R hR L hL Γ)
      (norm_nonneg G))

end Spatial
