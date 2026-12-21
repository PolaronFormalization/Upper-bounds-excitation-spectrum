import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffEigenbasis
import ExcitationUpperBound.Analysis.RealFieldCoefficientRepresentation

/-! Spectral Parseval for the actual cutoff response, including its kernel. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem pekarCutoffResponseFactor_norm_sq_hasSum (L : ℝ) (w : Spatial.OnePhonon) :
    HasSum (fun i : PekarCutoffFieldModeIndex L => pekarCutoffResponseWeight L i *
      ‖⟪pekarCutoffComplexBasis L i, w⟫_ℂ‖^2) (‖pekarCutoffResponseFactor L w‖^2) := by
  have hs := (((pekarCutoffComplexBasis L).hasSum_repr w).mapL
    ((innerSL ℂ w).comp (pekarCutoffResponseOperator L))).mapL Complex.reCLM
  have hval : (⟪w, pekarCutoffResponseOperator L w⟫_ℂ).re =
      ‖pekarCutoffResponseFactor L w‖^2 := by
    change (⟪w, (pekarCutoffResponseFactor L).adjoint (pekarCutoffResponseFactor L w)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (pekarCutoffResponseFactor L w)).symm
  change HasSum (fun i => (⟪w, pekarCutoffResponseOperator L
      ((pekarCutoffComplexBasis L).repr w i • pekarCutoffComplexBasis L i)⟫_ℂ).re)
    (⟪w, pekarCutoffResponseOperator L w⟫_ℂ).re at hs
  rw [hval] at hs
  refine hs.congr_fun (fun i => ?_)
  rw [map_smul, pekarCutoffComplexBasis_eigenvector, smul_smul, inner_smul_right,
    HilbertBasis.repr_apply_apply, ← inner_conj_symm w (pekarCutoffComplexBasis L i)]
  have hz : ⟪pekarCutoffComplexBasis L i, w⟫_ℂ *
      ((pekarCutoffResponseWeight L i : ℂ) *
        (starRingEnd ℂ) ⟪pekarCutoffComplexBasis L i, w⟫_ℂ) =
      (pekarCutoffResponseWeight L i : ℂ) *
        (‖⟪pekarCutoffComplexBasis L i, w⟫_ℂ‖^2 : ℝ) := by
    calc
      _ = (pekarCutoffResponseWeight L i : ℂ) *
        (⟪pekarCutoffComplexBasis L i, w⟫_ℂ *
          (starRingEnd ℂ) ⟪pekarCutoffComplexBasis L i, w⟫_ℂ) := by ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change pekarCutoffResponseWeight L i * ‖⟪pekarCutoffComplexBasis L i, w⟫_ℂ‖^2 = _
  rw [mul_assoc, hz]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Applied to the real field coefficient representative, the response
spectral weights are exactly the original physical field matrix elements. -/
theorem pekarCutoffResponseFactor_fieldCoefficient_hasSum
    (L : ℝ) (v : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberFormGraph) :
    HasSum (fun i : PekarCutoffFieldModeIndex L => pekarCutoffResponseWeight L i *
      ‖⟪v, ordinaryFieldHalfMap (pekarCutoffComplexBasis L i) u⟫_ℂ‖^2)
      (‖pekarCutoffResponseFactor L (realFieldCoefficientVector v u)‖^2) := by
  have h := pekarCutoffResponseFactor_norm_sq_hasSum L (realFieldCoefficientVector v u)
  simpa only [pekarCutoffComplexBasis_apply, realFieldCoefficientVector_pairing] using h

end Spatial.Analysis
