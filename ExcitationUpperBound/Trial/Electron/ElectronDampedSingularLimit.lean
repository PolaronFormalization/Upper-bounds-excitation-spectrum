import ExcitationUpperBound.Trial.Electron.ElectronDampedSingularForm

/-! The Gaussian ultraviolet bound is an estimate on the unchanged
original singular Hamiltonian form, by its established norm convergence. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
open Bosons Operators
local notation "WS" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "ES" => ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace
local notation "singularForm" => weightedFullAlphaSingularHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "cutoffForm" => weightedFullAlphaCutoffHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation

theorem electronFieldPairing_original_cutoff (α : ℝ) (hα : 1≤α) (c : ℝ)
    (ℓ : PositiveCutoff) (G K : WS) :
    cutoffForm α hα c ℓ
      (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput G))
      (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput K))=
      ((α⁻¹:ℝ):ℂ)*electronFieldPairing (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) G K := by
  rw [weightedFullAlphaCutoffHermitianForm_apply,alphaFullPhysicalInclusion_graphInput,
    alphaFullNumberMap_graphInput,electronFieldPairing,transformedAnnihilationForm_apply,
    transformedCreationForm_apply,transformedTranslatedAnnihilation_identity_zero,
    transformedTranslatedCreation_identity_zero,inner_add_right]
  exact hα

theorem electronDamped_original_singular_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (t : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson) (G K : WS) (X Y : ES)
    (hG : ∀ β,numberWeightedElectronSobolevComponent β G=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (X.val β))
    (hK : ∀ β,numberWeightedElectronSobolevComponent β K=
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (Y.val β)))
    (α : ℝ) (hα : 1≤α) (c : ℝ) :
    ‖singularForm α hα c
      (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput G))
      (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput K))‖≤
      α⁻¹*electronSingularGaussianConstant r c*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let U := alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput G)
  let V := alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput K)
  have heval : Continuous (fun B : BoundedForm (AlphaFullFormDomain α) => B U V) :=
    ((ContinuousLinearMap.apply ℂ ℂ V).comp
      (ContinuousLinearMap.apply' (AlphaFullFormDomain α →L[ℂ] ℂ) (starRingEnd ℂ) U)).continuous
  have ht := (heval.tendsto _).comp (weightedFullAlphaSingularHermitianForm_tendsto
    unitConfigurationWeight unitConfigurationWeight_measurable zero_le_one
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c)
  apply le_of_tendsto ht.norm
  filter_upwards [eventually_ge_atTop (⟨1,zero_lt_one⟩ : PositiveCutoff)] with ℓ hℓ
  change ‖cutoffForm α hα c ℓ U V‖≤_
  change ‖cutoffForm α hα c ℓ
    (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput G))
    (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput K))‖≤_
  rw [electronFieldPairing_original_cutoff,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0≤α))]
  have hb := electronDamped_field_cutoff_uniform b r hr0 hr1
    (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 t f G K X Y hG hK c ℓ.val ℓ.property hℓ
  have hC : 0≤electronSingularGaussianConstant r c := electronSingularGaussianConstant_nonneg hr0.le c
  have hb' : ‖electronFieldPairing (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) G K‖≤
      electronSingularGaussianConstant r c*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
    apply hb.trans
    have hn := mul_le_of_le_one_right hC
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Spatial.Bosons.OneBoson))
    gcongr
  exact (mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr (by linarith : 0≤α))).trans_eq (by ring)

end Spatial.Analysis
