import ExcitationUpperBound.Energy.Product.ProductFormInput
import StrongCoupling.Spatial.Fock.WeylDerivative
import ExcitationUpperBound.Trial.CutoffScalarCompletion

/-! Integrable electron-weighted ordinary fields at finite cutoff. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Analysis Bosons

theorem pekarElectronField_integrable (h f : Spatial.Bosons.OneBoson) (Γ : PhononNumberFormGraph) :
    Integrable (fun x : Spatial.EuclideanSpace3 => pekarCenteredRepresentative x •
      ordinaryFieldHalfMap (oneBosonTranslation x h + f) Γ) := by
  have hT : Continuous (fun x : Spatial.EuclideanSpace3 => oneBosonTranslation x h) :=
    (continuous_lpTranslation 2 (by norm_num)).comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (fun x : Spatial.EuclideanSpace3 =>
      (oneBosonTranslation x h + f, Γ)) :=
    (hT.add continuous_const).prodMk continuous_const
  have hF := weylDerivative_fieldHalf_joint_continuous.comp hp
  dsimp only [Function.comp_def] at hF
  have hm : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 =>
      pekarCenteredRepresentative x •
        ordinaryFieldHalfMap (oneBosonTranslation x h + f) Γ) volume :=
    pekarCenteredRepresentative_contDiff.continuous.aestronglyMeasurable.smul
      hF.aestronglyMeasurable
  apply (pekarCenteredRepresentative_integrable.norm.const_mul
    (2 * (‖h‖ + ‖f‖) * ‖Γ‖)).mono' hm
  filter_upwards [] with x
  rw [norm_smul]
  have hn : ‖oneBosonTranslation x h + f‖ ≤ ‖h‖ + ‖f‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using norm_add_le (oneBosonTranslation x h) f
  calc
    _ ≤ ‖pekarCenteredRepresentative x‖ * (2 * ‖oneBosonTranslation x h + f‖ * ‖Γ‖) :=
      mul_le_mul_of_nonneg_left (ordinaryFieldHalfLinear_norm _ Γ) (norm_nonneg _)
    _ ≤ ‖pekarCenteredRepresentative x‖ * (2 * (‖h‖ + ‖f‖) * ‖Γ‖) := by gcongr
    _ = (2 * (‖h‖ + ‖f‖) * ‖Γ‖) * ‖pekarCenteredRepresentative x‖ := by ring

/-- The literal ψ(x) Φ(T_x h + f) Γ as a Bochner L¹ class. -/
def pekarElectronFieldL1 (h f : Spatial.Bosons.OneBoson) (Γ : PhononNumberFormGraph) :
    IntegrableElectronPhononSpace :=
  (memLp_one_iff_integrable.mpr (pekarElectronField_integrable h f Γ)).toLp
    (fun x => pekarCenteredRepresentative x •
      ordinaryFieldHalfMap (oneBosonTranslation x h + f) Γ)

theorem pekarElectronFieldL1_ae (h f : Spatial.Bosons.OneBoson) (Γ : PhononNumberFormGraph) :
    pekarElectronFieldL1 h f Γ =ᵐ[volume] fun x => pekarCenteredRepresentative x •
      ordinaryFieldHalfMap (oneBosonTranslation x h + f) Γ :=
  MemLp.coeFn_toLp _

theorem pekarElectronFieldL1_add_const (h f : Spatial.Bosons.OneBoson) (Γ : PhononNumberFormGraph) :
    pekarElectronFieldL1 h f Γ = pekarElectronFieldL1 h 0 Γ +
      pekarElectronProductL1 [] (ordinaryFieldHalfMap f Γ) := by
  apply Lp.ext
  filter_upwards [pekarElectronFieldL1_ae h f Γ, pekarElectronFieldL1_ae h 0 Γ,
    pekarElectronProductL1_ae [] (ordinaryFieldHalfMap f Γ),
    Lp.coeFn_add (pekarElectronFieldL1 h 0 Γ)
      (pekarElectronProductL1 [] (ordinaryFieldHalfMap f Γ))] with x hl h0 hf ha
  rw [hl, ha, Pi.add_apply, h0, hf, ordinaryFieldHalfMap_add_smearing, add_zero,
    smul_add]
  rfl

end Spatial
