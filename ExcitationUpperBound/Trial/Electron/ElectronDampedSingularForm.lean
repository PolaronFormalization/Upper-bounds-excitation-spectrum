import ExcitationUpperBound.Trial.Electron.ElectronDampedCutoffForms
import ExcitationUpperBound.Analysis.SingularFieldSandwichIdentification

/-! Gaussian localization for the original singular full-space field form.
The ultraviolet cutoff is removed using its existing norm limit, after
exact weak integration by parts on the number-weighted electron H¹ graph. -/
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology
namespace Spatial.Analysis
open Bosons Operators
local notation "WS" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "ES" => ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace
local notation "annForm" => transformedAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "creForm" => transformedCreationForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "singularForm" => weightedFullAlphaSingularHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "cutoffForm" => weightedFullAlphaCutoffHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation

def electronFieldPairing (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (G K : WS) : ℂ :=
  annForm A y g (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)+
  creForm A y g (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)

theorem electronFieldPairing_sub (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (g h : Spatial.Bosons.OneBoson) (G K : WS) :
    electronFieldPairing A y (g-h) G K=electronFieldPairing A y g G K-electronFieldPairing A y h G K := by
  simp only [electronFieldPairing,transformedAnnihilationForm_apply,transformedCreationForm_apply,
    transformedTranslatedAnnihilation_sub,transformedTranslatedCreation_sub,sub_apply,inner_sub_right]
  ring

def electronSingularGaussianConstant (r c : ℝ) : ℝ :=
  2*numberDampedFieldConstant r*(Real.sqrt (7*unitBallVolume)+6*Real.sqrt (14*unitBallVolume))*|c|

theorem electronSingularGaussianConstant_nonneg {r : ℝ} (hr : 0≤r) (c : ℝ) :
    0≤electronSingularGaussianConstant r c := by
  unfold electronSingularGaussianConstant
  positivity [numberDampedFieldConstant_nonneg hr]

section Damped
variable {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
  (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y t : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
  (G K : WS) (X Y : ES)
  (hG : ∀ β,numberWeightedElectronSobolevComponent β G=
    (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (X.val β))
  (hK : ∀ β,numberWeightedElectronSobolevComponent β K=
    ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
      ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (Y.val β)))

include hG hK

theorem electronDamped_field_pairing_bound (g : Spatial.Bosons.OneBoson) :
    ‖electronFieldPairing A y g G K‖≤2*numberDampedFieldConstant r*(‖A‖*‖g‖)*
      Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  have hc := electronDamped_creation_weyl_bound b r hr0 hr1 A y g f t
    (G.val (SobolevMultiIndex.zero 1)) (X.val (SobolevMultiIndex.zero 1))
      (Y.val (SobolevMultiIndex.zero 1)) (hG _)
  have ha := electronDamped_annihilation_weyl_bound b r hr0 hr1 A y g f t
    (G.val (SobolevMultiIndex.zero 1)) (X.val (SobolevMultiIndex.zero 1))
      (Y.val (SobolevMultiIndex.zero 1)) (hG _)
  rw [electronFieldPairing,electronAnnihilationForm_weightedSobolev,electronCreationForm_weightedSobolev,hK]
  apply (norm_add_le _ _).trans ((add_le_add hc ha).trans ?_)
  have hn : numberDampedFieldConstant r*(‖A‖*‖g‖)*
      Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X.val (SobolevMultiIndex.zero 1)‖*
        ‖Y.val (SobolevMultiIndex.zero 1)‖≤
      numberDampedFieldConstant r*(‖A‖*‖g‖)*
      Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
    have hC : 0≤numberDampedFieldConstant r*(‖A‖*‖g‖)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2)) := by
      positivity [numberDampedFieldConstant_nonneg hr0.le]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le X.val (SobolevMultiIndex.zero 1)) hC)
      (PiLp.norm_apply_le Y.val (SobolevMultiIndex.zero 1)) (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg X))
  exact (add_le_add hn hn).trans_eq (by ring)

theorem electronDamped_field_band_bound (c L M : ℝ) (hL : 0<L) (hLM : L≤M) :
    ‖electronFieldPairing A y (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-
      physicalInverseNormCutoffSmearing c L hL) G K‖≤
      12*numberDampedFieldConstant r*‖A‖*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  exact (norm_add_le _ _).trans ((add_le_add
    (electronDamped_annihilation_band_bound b r hr0 hr1 A y t f G K X Y hG hK c L M hL hLM)
    (electronDamped_creation_band_bound b r hr0 hr1 A y t f G K X Y hG hK c L M hL hLM)).trans_eq (by ring))

theorem electronDamped_field_cutoff_uniform (c M : ℝ) (hM : 0<M) (hM1 : 1≤M) :
    ‖electronFieldPairing A y (physicalInverseNormCutoffSmearing c M hM) G K‖≤
      electronSingularGaussianConstant r c*‖A‖*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let u := physicalInverseNormCutoffSmearing c M hM
  let v := physicalInverseNormCutoffSmearing c 1 zero_lt_one
  have hs : electronFieldPairing A y u G K=
      electronFieldPairing A y (u-v) G K+electronFieldPairing A y v G K := by
    rw [electronFieldPairing_sub]
    ring
  have hb := electronDamped_field_band_bound b r hr0 hr1 A y t f G K X Y hG hK c 1 M zero_lt_one hM1
  simp only [Real.sqrt_one,div_one] at hb
  have hl := electronDamped_field_pairing_bound b r hr0 hr1 A y t f G K X Y hG hK v
  have hv : ‖v‖≤Real.sqrt (7*unitBallVolume)*|c| := by
    simpa only [Real.sqrt_one,mul_one] using physicalInverseNormCutoffSmearing_norm c 1 zero_lt_one
  have hl' : ‖electronFieldPairing A y v G K‖≤2*numberDampedFieldConstant r*
      (‖A‖*(Real.sqrt (7*unitBallVolume)*|c|))*
      Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
    apply hl.trans
    gcongr
    positivity [numberDampedFieldConstant_nonneg hr0.le]
  change ‖electronFieldPairing A y u G K‖≤_
  rw [hs]
  exact (norm_add_le _ _).trans ((add_le_add hb hl').trans_eq (by
    unfold electronSingularGaussianConstant
    ring))

end Damped

end Spatial.Analysis
