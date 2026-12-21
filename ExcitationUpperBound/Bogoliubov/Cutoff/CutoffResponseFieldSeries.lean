import ExcitationUpperBound.Trial.Electron.ElectronOrthogonalTensors
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeMomentum
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffFieldCoefficients
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffHalfTrace
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality

/-! Orthogonal electron tensor expansion of the actual cutoff field
response. The field parameters may vary while the genuine electron
response columns remain fixed, as required for phonon translations. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
set_option maxHeartbeats 1000000

def pekarCutoffResponseFieldCoordinate (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph)
    (i : PekarPositiveCutoffModeIndex L) : Spatial.Bosons.BosonicFockSpace :=
  ((Real.sqrt (pekarCutoffResponseWeight L i.val) : ℝ) : ℂ) • ordinaryFieldHalfMap (f i) u

theorem pekarCutoffResponseFieldCoordinate_norm_sq (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph)
    (i : PekarPositiveCutoffModeIndex L) :
    ‖pekarCutoffResponseFieldCoordinate L f u i‖^2 =
      pekarCutoffResponseWeight L i.val * ‖ordinaryFieldHalfMap (f i) u‖^2 := by
  rw [pekarCutoffResponseFieldCoordinate, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt i.property.le]

theorem pekarCutoffResponseFieldCoordinate_bound (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph)
    (i : PekarPositiveCutoffModeIndex L) :
    ‖pekarCutoffResponseFieldCoordinate L f u i‖^2 ≤
      4*(pekarCutoffResponseWeight L i.val * ‖f i‖^2)*‖u‖^2 := by
  rw [pekarCutoffResponseFieldCoordinate_norm_sq]
  have h := (sq_le_sq₀ (norm_nonneg (ordinaryFieldHalfMap (f i) u))
    (by positivity : 0 ≤ 2*‖f i‖*‖u‖)).mpr (ordinaryFieldHalfLinear_norm (f i) u)
  exact (mul_le_mul_of_nonneg_left h i.property.le).trans_eq (by ring)

theorem pekarCutoffResponseFieldCoordinate_summable (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (u : PhononNumberFormGraph) :
    Summable (fun i => ‖pekarCutoffResponseFieldCoordinate L f u i‖^2) :=
  Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (pekarCutoffResponseFieldCoordinate_bound L f u) ((hf.mul_left 4).mul_right (‖u‖^2))

/-- The convergent orthogonal response tensor series. Only strictly
positive response modes are indexed; all zero columns vanish identically. -/
def pekarCutoffResponseFieldSeries (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    Spatial.Bosons.ElectronPhononSpace :=
  ∑' i, tensorEmbedding volume (pekarCutoffResponseSingularVector L i)
    (pekarCutoffResponseFieldCoordinate L f u i)

theorem pekarCutoffResponseFieldSeries_hasSum (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (u : PhononNumberFormGraph) :
    HasSum (fun i => tensorEmbedding volume (pekarCutoffResponseSingularVector L i)
      (pekarCutoffResponseFieldCoordinate L f u i)) (pekarCutoffResponseFieldSeries L f u) :=
  (orthogonalElectronTensor_summable _ (pekarCutoffResponseSingularVector_orthonormal L) _
    (pekarCutoffResponseFieldCoordinate_summable L f hf u)).hasSum

theorem pekarCutoffResponseFieldSeries_norm_sq_le (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (u : PhononNumberFormGraph) :
    ‖pekarCutoffResponseFieldSeries L f u‖^2 ≤
      4*(∑' i, pekarCutoffResponseWeight L i.val * ‖f i‖^2)*‖u‖^2 := by
  have hnorm := orthogonalElectronTensor_norm_sq_hasSum _
    (pekarCutoffResponseSingularVector_orthonormal L) _
    (pekarCutoffResponseFieldCoordinate_summable L f hf u)
  change HasSum _ (‖pekarCutoffResponseFieldSeries L f u‖^2) at hnorm
  rw [← hnorm.tsum_eq]
  have h := (pekarCutoffResponseFieldCoordinate_summable L f hf u).tsum_le_tsum
    (pekarCutoffResponseFieldCoordinate_bound L f u) ((hf.mul_left 4).mul_right (‖u‖^2))
  simpa only [tsum_mul_right, tsum_mul_left] using h

theorem pekarCutoffResponseFieldSeries_norm_le (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (u : PhononNumberFormGraph) {B : ℝ} (hB : 0 ≤ B)
    (hbound : (∑' i, pekarCutoffResponseWeight L i.val * ‖f i‖^2) ≤ B) :
    ‖pekarCutoffResponseFieldSeries L f u‖ ≤ 2*Real.sqrt B*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt B*‖u‖)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hB]
  exact (pekarCutoffResponseFieldSeries_norm_sq_le L f hf u).trans
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg ‖u‖)).trans_eq
        (by norm_num))

theorem pekarCutoffResponseFieldSeries_sub_vector (L : ℝ)
    (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (u v : PhononNumberFormGraph) :
    pekarCutoffResponseFieldSeries L f (u-v) =
      pekarCutoffResponseFieldSeries L f u - pekarCutoffResponseFieldSeries L f v := by
  have hs := (pekarCutoffResponseFieldSeries_hasSum L f hf u).sub
    (pekarCutoffResponseFieldSeries_hasSum L f hf v)
  have ht := pekarCutoffResponseFieldSeries_hasSum L f hf (u-v)
  simp only [pekarCutoffResponseFieldCoordinate, map_sub, smul_sub] at ht
  exact ht.unique hs

theorem ordinaryFieldHalfMap_parameter_sub (f g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (f-g) u = ordinaryFieldHalfMap f u - ordinaryFieldHalfMap g u := by
  have h := ordinaryFieldHalfMap_parameter_add (f-g) g u
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem pekarCutoffResponseFieldSeries_sub_parameter (L : ℝ)
    (f g : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (hg : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖g i‖^2))
    (u : PhononNumberFormGraph) :
    pekarCutoffResponseFieldSeries L (fun i => f i-g i) u =
      pekarCutoffResponseFieldSeries L f u - pekarCutoffResponseFieldSeries L g u := by
  have hs := (pekarCutoffResponseFieldSeries_hasSum L f hf u).sub
    (pekarCutoffResponseFieldSeries_hasSum L g hg u)
  have ht : HasSum (fun i => tensorEmbedding volume (pekarCutoffResponseSingularVector L i)
      (pekarCutoffResponseFieldCoordinate L (fun i => f i-g i) u i))
      (pekarCutoffResponseFieldSeries L f u-pekarCutoffResponseFieldSeries L g u) := by
    simpa only [pekarCutoffResponseFieldCoordinate, ordinaryFieldHalfMap_parameter_sub,
      smul_sub, map_sub] using hs
  exact ht.tsum_eq

theorem pekarCutoffPositiveResponseWeight_summable (L : ℝ) :
    Summable (fun i : PekarPositiveCutoffModeIndex L => pekarCutoffResponseWeight L i.val) :=
  (pekarCutoffResponseWeight_trace_bound L).1.subtype _

theorem pekarCutoffPositiveResponseWeight_trace_le (L : ℝ) :
    (∑' i : PekarPositiveCutoffModeIndex L, pekarCutoffResponseWeight L i.val) ≤
      pekarResponseTraceBound :=
  ((pekarCutoffResponseWeight_trace_bound L).1.tsum_subtype_le
    _ {i | 0 < pekarCutoffResponseWeight L i} (pekarCutoffResponseWeight_nonneg L)).trans
      (pekarCutoffResponseWeight_trace_bound L).2

theorem pekarCutoffBasis_weighted_norm_summable (L : ℝ) :
    Summable (fun i : PekarPositiveCutoffModeIndex L =>
      pekarCutoffResponseWeight L i.val * ‖pekarCutoffComplexBasis L i.val‖^2) := by
  simpa only [(pekarCutoffComplexBasis L).orthonormal.norm_eq_one, one_pow, mul_one] using
    pekarCutoffPositiveResponseWeight_summable L

theorem pekarCutoffResponseFieldSeries_basis_coefficient (L : ℝ)
    (u : PhononNumberFormGraph) (v : Spatial.Bosons.BosonicFockSpace) :
    residualElectronBasisCoefficient v
      (pekarCutoffResponseFieldSeries L (fun i => pekarCutoffComplexBasis L i.val) u) =
        pekarCutoffResponseFactor L (realFieldCoefficientVector v u) := by
  let w := realFieldCoefficientVector v u
  have hall := ((pekarCutoffComplexBasis L).hasSum_repr w).mapL (pekarCutoffResponseFactor L)
  have hsupport : Function.support (fun i => pekarCutoffResponseFactor L
      ((pekarCutoffComplexBasis L).repr w i • pekarCutoffComplexBasis L i)) ⊆
      {i | 0 < pekarCutoffResponseWeight L i} := by
    intro i hi
    change pekarCutoffResponseFactor L
      ((pekarCutoffComplexBasis L).repr w i • pekarCutoffComplexBasis L i) ≠ 0 at hi
    change 0 < pekarCutoffResponseWeight L i
    by_contra hn
    have hd : pekarCutoffResponseWeight L i=0 :=
      le_antisymm (le_of_not_gt hn) (pekarCutoffResponseWeight_nonneg L i)
    have hz : pekarCutoffResponseFactor L (pekarCutoffComplexBasis L i)=0 := by
      have h := pekarCutoffResponseFactor_basis_norm_sq L i
      rw [hd] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    exact hi (by rw [map_smul,hz,smul_zero])
  have hpos := (hasSum_subtype_iff_of_support_subset hsupport).mpr hall
  have hs := (pekarCutoffResponseFieldSeries_hasSum L _ (pekarCutoffBasis_weighted_norm_summable L) u).mapL
    (residualElectronBasisCoefficient v)
  apply hs.unique
  refine hpos.congr_fun (fun i => ?_)
  dsimp only [Function.comp_def]
  rw [electronTensor_coefficient,pekarCutoffResponseFieldCoordinate,inner_smul_right,
    pekarCutoffResponseSingularVector,smul_smul,map_smul,HilbertBasis.repr_apply_apply]
  have hp := realFieldCoefficientVector_pairing v u (pekarCutoffRealBasis L i.val)
  rw [← pekarCutoffComplexBasis_apply] at hp
  change ⟪pekarCutoffComplexBasis L i.val,w⟫_ℂ = _ at hp
  rw [hp]
  congr 1
  have hn : (Real.sqrt (pekarCutoffResponseWeight L i.val) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr i.property).ne'
  field_simp

local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "ψ₀" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

/-- The series is exactly the actual square-root reduced-inverse cutoff
field, including its physical minus sign and factor one half. -/
theorem pekarCutoffField_response_series {I : Type*}
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberFormGraph) :
    electronOperatorAmplification b S
      (electronAnnihilationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u +
       electronCreationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u) =
      (-1/2 : ℂ) • pekarCutoffResponseFieldSeries L
        (fun i => pekarCutoffComplexBasis L i.val) u := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext j
  rw [pekarCutoffField_response_coefficient]
  rw [electronCoefficientUnitary_symm_coordinate, map_smul,
    pekarCutoffResponseFieldSeries_basis_coefficient]

end Spatial.Analysis
