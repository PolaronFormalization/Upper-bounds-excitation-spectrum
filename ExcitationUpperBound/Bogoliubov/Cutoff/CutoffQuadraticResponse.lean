import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffFieldCoefficients
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseParseval
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseTrace
import ExcitationUpperBound.Fock.WeightedFieldSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact quadratic response of the original cutoff field on the original
number-form domain. Scalar Fock Parseval and spectral Parseval commute by
an explicitly summable nonnegative double series. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
set_option maxHeartbeats 1000000
variable {I : Type*}

theorem pekarCutoffFieldCoefficient_norm_sq_sum
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (u : PhononNumberFormGraph) :
    (∑' j : I, ‖pekarCutoffResponseFactor L (realFieldCoefficientVector (b j) u)‖^2) =
      weightedFieldEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L) u := by
  let a (i : PekarCutoffFieldModeIndex L) (j : I) : ℝ :=
    pekarCutoffResponseWeight L i *
      ‖⟪b j, ordinaryFieldHalfMap (pekarCutoffComplexBasis L i) u⟫_ℂ‖^2
  have hcol (i : PekarCutoffFieldModeIndex L) : HasSum (a i)
      (pekarCutoffResponseWeight L i * ‖ordinaryFieldHalfMap (pekarCutoffComplexBasis L i) u‖^2) := by
    have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (b.repr (ordinaryFieldHalfMap (pekarCutoffComplexBasis L i) u))).mul_left
        (pekarCutoffResponseWeight L i)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply] using hs
  have hE := weightedFieldEnergy_hasSum (pekarCutoffComplexBasis L)
    (pekarCutoffResponseWeight L) (pekarCutoffResponseWeight_nonneg L)
    (pekarCutoffResponseWeight_trace_bound L).1 u
  have hprod : Summable (Function.uncurry a) := by
    apply (summable_prod_of_nonneg (fun p =>
      mul_nonneg (pekarCutoffResponseWeight_nonneg L p.1) (sq_nonneg _))).mpr
    refine ⟨fun i => (hcol i).summable, ?_⟩
    have hsum : (fun i => ∑' j, a i j) =
        (fun i => pekarCutoffResponseWeight L i *
          ‖ordinaryFieldHalfMap (pekarCutoffComplexBasis L i) u‖^2) :=
      funext (fun i => (hcol i).tsum_eq)
    rw [hsum]
    exact hE.summable
  calc
    _ = ∑' j : I, ∑' i : PekarCutoffFieldModeIndex L, a i j := by
      apply tsum_congr
      intro j
      exact (pekarCutoffResponseFactor_fieldCoefficient_hasSum L (b j) u).tsum_eq.symm
    _ = ∑' i : PekarCutoffFieldModeIndex L, ∑' j : I, a i j := hprod.tsum_comm
    _ = _ := by
      rw [← hE.tsum_eq]
      exact tsum_congr (fun i => (hcol i).tsum_eq)

local notation "cv" => dilationAmplitude (2 * Real.pi)
local notation "ψ₀" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

/-- The actual physical quadratic response is the cutoff diagonal field series.
The formula holds on the entire original number-half graph, with the factor
one quarter determined by the original Fourier normalization. -/
theorem pekarCutoffQuadraticResponse_norm_sq
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberFormGraph) :
    ‖electronOperatorAmplification b S
      (electronAnnihilationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u +
       electronCreationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u)‖^2 =
      (1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L) u := by
  let Y := electronOperatorAmplification b S
    (electronAnnihilationProduct pekarComplexInternalProjection 0
      (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u +
     electronCreationProduct pekarComplexInternalProjection 0
      (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u)
  have hY : HasSum (fun j : I => ‖(electronCoefficientUnitary b).symm Y j‖^2) (‖Y‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((electronCoefficientUnitary b).symm Y)
  have hc (j : I) : ‖(electronCoefficientUnitary b).symm Y j‖^2 =
      (1/4 : ℝ) * ‖pekarCutoffResponseFactor L (realFieldCoefficientVector (b j) u)‖^2 := by
    rw [show (electronCoefficientUnitary b).symm Y j =
      (-1/2 : ℂ) • pekarCutoffResponseFactor L (realFieldCoefficientVector (b j) u) from
        pekarCutoffField_response_coefficient b L hL u j, norm_smul, mul_pow]
    norm_num
  change ‖Y‖^2 = _
  rw [← hY.tsum_eq]
  simp_rw [hc]
  rw [tsum_mul_left, pekarCutoffFieldCoefficient_norm_sq_sum]

end Spatial.Analysis
