import ExcitationUpperBound.Trial.CutoffCrossField
import ExcitationUpperBound.Trial.ImaginaryFieldCancellation
import ExcitationUpperBound.Fock.FieldSmearingTranslation

/-! Exact Bochner contraction of the physical finite-cutoff field. -/

noncomputable section
set_option maxHeartbeats 400000

namespace Spatial

open Analysis Bosons MeasureTheory Filter
open scoped InnerProductSpace Topology

theorem pekarElectronCrossWeight_integral (y : Spatial.EuclideanSpace3) :
    (∫ x,pekarElectronCrossWeight y x)=(pekarElectronAutocorrelation y).re := by
  have h : (∫ x,(⟪pekarCenteredRepresentative x,pekarCenteredRepresentative (x+y)⟫_ℂ).re)=
      (pekarElectronAutocorrelation y).re := by
    simpa only [RCLike.re_eq_complex_re,pekarElectronAutocorrelation] using
      integral_re (pekarElectronAutocorrelation_integrand_integrable y)
  rw [← h]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => congrArg Complex.re (pekarElectronCrossWeight_complex y x))

def pekarCutoffContractedField (L α : ℝ) (P y : Spatial.EuclideanSpace3) : OnePhonon :=
  (pekarElectronAutocorrelation y).re • momentumDressedPekarField α P-
    sharpFourierCutoff L (pekarElectronCrossField y)

def pekarDressedContractedField (α : ℝ) (P y : Spatial.EuclideanSpace3) : OnePhonon :=
  pekarContractedField y+Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)

theorem pekarDressedContractedField_eq (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    pekarDressedContractedField α P y =
      (pekarElectronAutocorrelation y).re • momentumDressedPekarField α P-pekarElectronCrossField y := by
  simp only [pekarDressedContractedField,pekarContractedField,momentumDressedPekarField,
    pekarImaginaryFieldCoefficient,map_smul]
  module

theorem pekarElectronWeightedSmearing_integrable (h f : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => pekarElectronCrossWeight y x • (oneBosonTranslation x h+f)) volume := by
  have hT : Continuous (fun x : Spatial.EuclideanSpace3 => oneBosonTranslation x h) :=
    continuous_lpTranslation_orbit 2 (by norm_num) h
  have hm : AEStronglyMeasurable (fun x => pekarElectronCrossWeight y x •
      (oneBosonTranslation x h+f)) volume :=
    ((pekarElectronCrossWeight_continuous y).smul (hT.add continuous_const)).aestronglyMeasurable
  apply ((pekarElectronCrossWeight_integrable y).norm.mul_const (‖h‖+‖f‖)).mono' hm
  filter_upwards [] with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])) (norm_nonneg _)

/-- Exact field-valued electron contraction at a finite physical cutoff. -/
theorem pekarElectronWeightedSmearing_integral (L : ℝ) (hL : 0<L)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (∫ x,pekarElectronCrossWeight y x •
      (oneBosonTranslation x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)+
        momentumDressedPekarField α P)) = pekarCutoffContractedField L α P y := by
  change (∫ x,pekarElectronCrossWeight y x •
      (lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)+
        momentumDressedPekarField α P)) = _
  simp_rw [smul_add]
  rw [integral_add (pekarElectronCutoffCrossField_integrable L hL y)
    ((pekarElectronCrossWeight_integrable y).smul_const _),integral_smul_const,
    pekarElectronCrossWeight_integral]
  change (∫ x,pekarElectronCrossWeight y x • lpTranslation 2 x
      (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)) + _ = _
  rw [pekarElectronCutoffCrossField_integral]
  unfold pekarCutoffContractedField
  abel

/-- Exact original Fock-field contraction, with real smearing linearity. -/
theorem pekarElectronWeightedField_integral (L : ℝ) (hL : 0<L)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (Γ : PhononNumberFormGraph) :
    (∫ x,pekarElectronCrossWeight y x • ordinaryFieldHalfMap
      (oneBosonTranslation x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)+
        momentumDressedPekarField α P) Γ) =
      ordinaryFieldHalfMap (pekarCutoffContractedField L α P y) Γ := by
  have h := (ordinaryFieldSmearingMap Γ).integral_comp_comm
    (pekarElectronWeightedSmearing_integrable
      (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)
      (momentumDressedPekarField α P) y)
  simpa only [map_smul,ordinaryFieldSmearingMap_apply,pekarElectronWeightedSmearing_integral] using h

theorem pekarCutoffContractedField_tendsto (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    Tendsto (fun n : ℕ => pekarCutoffContractedField ((n:ℝ)+1) α P y) atTop
      (𝓝 (pekarDressedContractedField α P y)) := by
  rw [pekarDressedContractedField_eq]
  have h := (tendsto_const_nhds (x := (pekarElectronAutocorrelation y).re • momentumDressedPekarField α P)).sub
    (pekarElectronCutoffCrossField_tendsto y)
  exact h

theorem pekarContractedFieldOperator_tendsto (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) :
    Tendsto (fun n : ℕ => ordinaryFieldHalfMap (pekarCutoffContractedField ((n:ℝ)+1) α P y) Γ) atTop
      (𝓝 (ordinaryFieldHalfMap (pekarDressedContractedField α P y) Γ)) := by
  have h := ((ordinaryFieldSmearingMap Γ).continuous.tendsto (pekarDressedContractedField α P y)).comp
    (pekarCutoffContractedField_tendsto α P y)
  simpa only [Function.comp_def,ordinaryFieldSmearingMap_apply] using h

end Spatial
