import ExcitationUpperBound.Energy.Correction.CorrectionIdentification
import ExcitationUpperBound.Fock.NumberDampedElectronField
import ExcitationUpperBound.Pekar.Field.FieldCorrectionParts

/-!
# Explicit damping preimages of the physical reduced-inverse correction

The preimage is formed from the original separate annihilation and
creation sections, then passed through the same centered reduced inverse
and spatial cutoff as the physical correction. Its Sobolev bound is
uniform in both cutoffs.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory

variable {I : Type*}

/-- The fixed constant already supplied by the actual singular sandwich. -/
def pekarCorrectionFieldBound : ℝ :=
  pekarFieldCorrectionSobolevConstant pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae 1
    (-dilationAmplitude (2 * Real.pi)) pekarComplexInternalProjection

theorem pekarCorrectionFieldBound_nonneg : 0 ≤ pekarCorrectionFieldBound := by
  unfold pekarCorrectionFieldBound pekarFieldCorrectionSobolevConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sobolevCutoffUniformConstant_nonneg 1)) (norm_nonneg
      (pekarReducedInverseSquareRootH1 pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
        pekarHessianRealProfile_pos pekarHessianRealProfile_ae)))
      (fieldSandwichUniformConstant_nonneg zero_le_one pekarComplexInternalProjection _ _ _)

/-- The explicit constant for the preimage after one field insertion. -/
def pekarCorrectionDampingBound (r : ℝ) : ℝ :=
  (r + r⁻¹) * pekarCorrectionFieldBound * numberDampingHalfConstant r

theorem pekarCorrectionDampingBound_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pekarCorrectionDampingBound r :=
  mul_nonneg (mul_nonneg (add_nonneg hr (inv_nonneg.mpr hr)) pekarCorrectionFieldBound_nonneg)
    (numberDampingHalfConstant_nonneg r)

/-- Literal localized correction preimage in the original physical H¹ graph. -/
def pekarCorrectionDampingPreimage (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (z : Spatial.Bosons.BosonicFockSpace) :
    ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace :=
  electronSobolevAmplification bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
    (numberDampedElectronFieldPreimage pekarComplexInternalProjection 0
      (pekarInteractionCutoffSmearing L hL)
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) r hr0 hr1 z)

theorem pekarCorrectionPhysicalField_eq_parts (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    pekarCorrectionPhysicalField L hL Γ =
      electronAnnihilationProduct pekarComplexInternalProjection 0
        (pekarInteractionCutoffSmearing L hL)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) (numberGraphFormInclusion Γ) +
      electronCreationProduct pekarComplexInternalProjection 0
        (pekarInteractionCutoffSmearing L hL)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) (numberGraphFormInclusion Γ) := by
  apply Lp.ext
  filter_upwards [pekarCorrectionPhysicalField_ae L hL Γ,
    electronFieldProduct_ae pekarComplexInternalProjection 0 (pekarInteractionCutoffSmearing L hL)
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) (numberGraphFormInclusion Γ),
    pekarCenteredRepresentative_ae] with x hF hparts hψ
  rw [hF, hparts, hψ]

/-- Number damping commutes through each electron derivative and gives
the original correction, not merely a vector with the same norm. -/
theorem pekarCorrectionDampingPreimage_component
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (z : Spatial.Bosons.BosonicFockSpace)
    (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z)
    (β : SobolevMultiIndex 1) :
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume
      ((pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z).val β) =
        (pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val β := by
  have hhalf : numberDomainEmbedding (1/2) (by norm_num) (numberGraphFormInclusion Γ) =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z := by
    rw [numberGraphFormInclusion_apply, numberGraphToFormGraph_embedding]
    exact hΓ
  rw [pekarCorrectionDampingPreimage, electronSobolevAmplification_component_map bF bF,
    numberDampedElectronFieldPreimage_identity _ _ _ _ r hr0 hr1 z _ hhalf,
    ← pekarCorrectionPhysicalField_eq_parts]
  rfl

theorem pekarCorrectionDampingPreimage_support
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (z : Spatial.Bosons.BosonicFockSpace) :
    ∀ᵐ x ∂volume, 2 * R < ‖x‖ →
      (pekarCorrectionDampingPreimage bF R hR L hL r hr0 hr1 z).val
        (SobolevMultiIndex.zero 1) x = 0 :=
  electronSobolevAmplification_cutoff_support bF R hR pekarReducedElectronInverseSobolev _

/-- The singular sandwich controls the actual preimage uniformly in L,R≥1. -/
theorem pekarCorrectionDampingPreimage_sobolev_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (hR1 : 1 ≤ R) (L : ℝ) (hL : 0 < L) (hL1 : 1 ≤ L)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarCorrectionDampingPreimage bF R hR L hL r hr0 hr1 z‖ ≤
      pekarCorrectionDampingBound r * ‖z‖ := by
  let X := numberDampingHalfMap r hr0 hr1 z
  let T := electronSobolevAmplification bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
  let a := electronAnnihilationProduct pekarComplexInternalProjection 0
    (pekarInteractionCutoffSmearing L hL)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) X
  let d := electronCreationProduct pekarComplexInternalProjection 0
    (pekarInteractionCutoffSmearing L hL)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) X
  have ha : ‖T a‖ ≤ pekarCorrectionFieldBound * ‖X‖ :=
    localizedPekarAnnihilationCorrection_sobolev_norm pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae bF unitConfigurationWeight
      unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
      unitConfigurationWeight_permutation pekarComplexInternalProjection 0 R hR hR1
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1 X
  have hd : ‖T d‖ ≤ pekarCorrectionFieldBound * ‖X‖ :=
    localizedPekarCreationCorrection_sobolev_norm pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae bF unitConfigurationWeight
      unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
      unitConfigurationWeight_permutation pekarComplexInternalProjection 0 R hR hR1
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1 X
  change ‖T ((r : ℂ) • a + ((r⁻¹ : ℝ) : ℂ) • d)‖ ≤ _
  rw [map_add, map_smul, map_smul]
  calc
    _ ≤ ‖(r : ℂ) • T a‖ + ‖((r⁻¹ : ℝ) : ℂ) • T d‖ := norm_add_le _ _
    _ = r * ‖T a‖ + r⁻¹ * ‖T d‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_nonneg (inv_nonneg.mpr hr0)]
    _ ≤ r * (pekarCorrectionFieldBound * ‖X‖) + r⁻¹ * (pekarCorrectionFieldBound * ‖X‖) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hr0) (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hr0))
    _ = ((r + r⁻¹) * pekarCorrectionFieldBound) * ‖X‖ := by ring
    _ ≤ ((r + r⁻¹) * pekarCorrectionFieldBound) * (numberDampingHalfConstant r * ‖z‖) :=
      mul_le_mul_of_nonneg_left (numberDampingHalfMap_norm r hr0 hr1 z)
        (mul_nonneg (add_nonneg hr0 (inv_nonneg.mpr hr0)) pekarCorrectionFieldBound_nonneg)
    _ = _ := by unfold pekarCorrectionDampingBound; ring

end Spatial
