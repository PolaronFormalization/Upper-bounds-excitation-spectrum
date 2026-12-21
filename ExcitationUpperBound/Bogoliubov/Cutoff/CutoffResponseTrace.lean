import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffEigenbasis
import ExcitationUpperBound.Analysis.Coherent.PositiveResponseCompressionTrace

/-! A cutoff-independent summable trace bound for the actual response spectrum.
It includes all multiplicities and permits a nontrivial cutoff kernel. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

theorem pekarRealInternalProjection_isSymmetric : pekarRealInternalProjection.IsSymmetric := by
  intro f g
  have h : ⟪pekarComplexInternalProjection (hessianRealFieldInclusion f),
      hessianRealFieldInclusion g⟫_ℂ =
    ⟪hessianRealFieldInclusion f,pekarComplexInternalProjection (hessianRealFieldInclusion g)⟫_ℂ :=
    pekarComplexInternalProjection_isPositive.isSymmetric _ _
  rw [← pekarRealInternalProjection_inclusion, ← pekarRealInternalProjection_inclusion,
    hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner] at h
  exact Complex.ofReal_injective h

theorem pekarRealInternalProjection_norm_le : ‖pekarRealInternalProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [one_mul, ← norm_hessianRealFieldInclusion (pekarRealInternalProjection f),
    pekarRealInternalProjection_inclusion]
  exact (pekarComplexInternalProjection.le_opNorm _).trans
    (by simpa only [norm_hessianRealFieldInclusion, one_mul] using
      (mul_le_mul_of_nonneg_right pekarComplexInternalProjection_norm_le
        (norm_nonneg (hessianRealFieldInclusion f))))

theorem sharpFourierCutoffReal_norm_le (L : ℝ) : ‖sharpFourierCutoffReal L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [one_mul, ← norm_hessianRealFieldInclusion (sharpFourierCutoffReal L f),
    sharpFourierCutoffReal_inclusion]
  exact ((sharpFourierCutoff L).le_opNorm _).trans
    (by simpa only [norm_hessianRealFieldInclusion, one_mul] using
      (mul_le_mul_of_nonneg_right (sharpFourierCutoff_norm_le L)
        (norm_nonneg (hessianRealFieldInclusion f))))

theorem pekarCutoffRealResponseOperator_quadratic (L : ℝ) (f : F) :
    ⟪f,pekarCutoffRealResponseOperator L f⟫_ℝ =
      ⟪sharpFourierCutoffReal L (pekarRealInternalProjection f),
        responseOperator (sharpFourierCutoffReal L (pekarRealInternalProjection f))⟫_ℝ := by
  change ⟪f,pekarRealInternalProjection (sharpFourierCutoffReal L
    (responseOperator (sharpFourierCutoffReal L (pekarRealInternalProjection f))))⟫_ℝ = _
  have hp : ⟪pekarRealInternalProjection f,sharpFourierCutoffReal L
      (responseOperator (sharpFourierCutoffReal L (pekarRealInternalProjection f)))⟫_ℝ =
    ⟪f,pekarRealInternalProjection (sharpFourierCutoffReal L
      (responseOperator (sharpFourierCutoffReal L (pekarRealInternalProjection f))))⟫_ℝ :=
    pekarRealInternalProjection_isSymmetric _ _
  rw [← hp]
  exact (sharpFourierCutoffReal_isSymmetric L _ _).symm

theorem responseEigenvalueWeight_nonneg (i : Fin 3 ⊕ ℕ) :
    0 ≤ responseEigenvalueWeight i := by
  rcases i with j|n
  · exact zero_le_one
  · exact (internalResponseEigenvalue_pos n).le

theorem responseEigenvalueWeight_summable : Summable responseEigenvalueWeight := by
  apply Summable.sum
  · exact (hasSum_fintype _).summable
  · exact internalResponseEigenvalue_summable

/-- Fixed full response trace used in all cutoff-uniform squeezing constants. -/
def pekarResponseTraceBound : ℝ := ∑' i, responseEigenvalueWeight i

theorem pekarResponseTraceBound_nonneg : 0 ≤ pekarResponseTraceBound :=
  tsum_nonneg responseEigenvalueWeight_nonneg

theorem pekarCutoffResponseWeight_trace_bound (L : ℝ) :
    Summable (pekarCutoffResponseWeight L) ∧
      (∑' i, pekarCutoffResponseWeight L i) ≤ pekarResponseTraceBound := by
  let B := (sharpFourierCutoffReal L).comp pekarRealInternalProjection
  have hB : ‖B‖ ≤ 1 := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [sharpFourierCutoffReal_norm_le L, pekarRealInternalProjection_norm_le,
        norm_nonneg (sharpFourierCutoffReal L), norm_nonneg pekarRealInternalProjection])
  apply responseCompression_eigenvalues_summable pekarHessianRealBasis responseOperator
    responseOperator_traceEstimate.2.1.isSymmetric responseEigenvalueWeight
    responseOperator_realBasis responseEigenvalueWeight_nonneg
    responseEigenvalueWeight_summable B hB (pekarCutoffRealBasis L)
    (pekarCutoffRealBasis L).orthonormal (pekarCutoffResponseWeight L)
    (pekarCutoffResponseWeight_nonneg L)
  intro i
  change ⟪sharpFourierCutoffReal L (pekarRealInternalProjection (pekarCutoffRealBasis L i)),
    responseOperator (sharpFourierCutoffReal L
      (pekarRealInternalProjection (pekarCutoffRealBasis L i)))⟫_ℝ = _
  rw [← pekarCutoffRealResponseOperator_quadratic, pekarCutoffRealBasis_eigenvector,
    inner_smul_right, real_inner_self_eq_norm_sq,
    (pekarCutoffRealBasis L).orthonormal.norm_eq_one]
  ring

theorem pekarCutoffInternalEigenvalue_summable (L : ℝ) :
    Summable (pekarCutoffInternalEigenvalue L) :=
  (pekarCutoffResponseWeight_trace_bound L).1.comp_injective Sum.inr_injective

theorem pekarCutoffResponseWeight_sum_le (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L)) :
    (∑ i ∈ s, pekarCutoffResponseWeight L i) ≤ pekarResponseTraceBound :=
  ((pekarCutoffResponseWeight_trace_bound L).1.sum_le_tsum s
    (fun i _ => pekarCutoffResponseWeight_nonneg L i)).trans
      (pekarCutoffResponseWeight_trace_bound L).2

end Spatial.Analysis
