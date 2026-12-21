import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffDiagonalComparison
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseParseval
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseTrace
import ExcitationUpperBound.Analysis.ResponseMomentumAdjointColumns

/-! The one-sided cutoff half-trace estimate. The scalar square-root
tangent inequality is averaged over the genuine cutoff eigenbasis and
summed using Bessel's inequality on the original internal modes. -/
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
set_option maxHeartbeats 1000000

theorem pekarCutoffResponseFactor_basis_norm_sq (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    ‖pekarCutoffResponseFactor L (pekarCutoffComplexBasis L i)‖^2 =
      pekarCutoffResponseWeight L i := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right]
  change (⟪pekarCutoffComplexBasis L i,
    pekarCutoffResponseOperator L (pekarCutoffComplexBasis L i)⟫_ℂ).re = _
  rw [pekarCutoffComplexBasis_eigenvector, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (pekarCutoffComplexBasis L).orthonormal.norm_eq_one]
  simp

theorem pekarCutoffResponseWeight_le_one (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    pekarCutoffResponseWeight L i ≤ 1 := by
  have h := (pekarCutoffResponseFactor L).le_opNorm (pekarCutoffComplexBasis L i)
  rw [(pekarCutoffComplexBasis L).orthonormal.norm_eq_one, mul_one] at h
  have hn := norm_nonneg (pekarCutoffResponseFactor L (pekarCutoffComplexBasis L i))
  have hsq := pekarCutoffResponseFactor_basis_norm_sq L i
  nlinarith [pekarCutoffResponseFactor_norm_le L]

theorem pekarCutoffFrequencyDefect_summable (L : ℝ) :
    Summable (fun i => 1-Real.sqrt (1-pekarCutoffResponseWeight L i)) :=
  Summable.of_nonneg_of_le
    (fun i => (squareRootDefect_nonneg_le (pekarCutoffResponseWeight_nonneg L i)
      (pekarCutoffResponseWeight_le_one L i)).1)
    (fun i => (squareRootDefect_nonneg_le (pekarCutoffResponseWeight_nonneg L i)
      (pekarCutoffResponseWeight_le_one L i)).2)
    (pekarCutoffResponseWeight_trace_bound L).1

theorem pekarCutoffFrequencyShift_summable (L : ℝ) :
    Summable (fun i => Real.sqrt (1-pekarCutoffResponseWeight L i)-1) := by
  simpa only [neg_sub] using (pekarCutoffFrequencyDefect_summable L).neg

/-- Half the cutoff internal square-root trace shift. Translation and
kernel modes have zero weight and contribute exactly zero. -/
def pekarCutoffBogoliubovCorrection (L : ℝ) : ℝ :=
  (1/2 : ℝ) * ∑' i, (Real.sqrt (1-pekarCutoffResponseWeight L i)-1)

private theorem cutoff_defect_diagonal_summable (L : ℝ) (n : ℕ) :
    Summable (fun i => (1-Real.sqrt (1-pekarCutoffResponseWeight L i)) *
      ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖^2) := by
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (squareRootDefect_nonneg_le (pekarCutoffResponseWeight_nonneg L i)
      (pekarCutoffResponseWeight_le_one L i)).1 (sq_nonneg _))
    (fun i => ?_)
    (hilbertBasis_hasSum_squared_inner (pekarCutoffComplexBasis L)
      (pekarHessianComplexBasis (Sum.inr n))).summable
  exact (mul_le_mul_of_nonneg_right
    (by linarith [Real.sqrt_nonneg (1-pekarCutoffResponseWeight L i)])
    (sq_nonneg _)).trans_eq (one_mul _)

private theorem cutoff_defect_diagonal_finite_sum (L : ℝ) (s : Finset ℕ) :
    (∑ n ∈ s, ∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i)) *
      ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖^2) ≤
        ∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i)) := by
  have hs := hasSum_sum (fun n (_ : n ∈ s) => (cutoff_defect_diagonal_summable L n).hasSum)
  apply hasSum_le _ hs (pekarCutoffFrequencyDefect_summable L).hasSum
  intro i
  rw [← Finset.mul_sum]
  have hb := (pekarHessianComplexBasis.orthonormal.comp Sum.inr Sum.inr_injective).sum_inner_products_le
    (pekarCutoffComplexBasis L i) (s := s)
  rw [(pekarCutoffComplexBasis L).orthonormal.norm_eq_one, one_pow] at hb
  have hinner (n : ℕ) :
      ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖ =
      ‖⟪pekarHessianComplexBasis (Sum.inr n),pekarCutoffComplexBasis L i⟫_ℂ‖ := norm_inner_symm _ _
  simp_rw [hinner]
  exact (mul_le_mul_of_nonneg_left hb
    (squareRootDefect_nonneg_le (pekarCutoffResponseWeight_nonneg L i)
      (pekarCutoffResponseWeight_le_one L i)).1).trans_eq (mul_one _)

private theorem cutoff_defect_internal_mode (L : ℝ) (n : ℕ) :
    1-pekarInternalModeFrequency n ≤
      (∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i)) *
        ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖^2) +
      |internalResponseEigenvalue n -
        ‖pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inr n))‖^2| /
          (2*internalHessianFrequency) := by
  have hgap := internalHessianFrequency_pos
  have hfrequency := pekarInternalModeFrequency_pos n
  have hp : HasSum (fun i =>
      ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖^2) 1 := by
    simpa only [pekarHessianComplexBasis.orthonormal.norm_eq_one, one_pow] using
      hilbertBasis_hasSum_squared_inner (pekarCutoffComplexBasis L)
        (pekarHessianComplexBasis (Sum.inr n))
  have h := squareRootDefect_average _ (pekarCutoffResponseWeight L)
    (fun i => sq_nonneg _) hp (pekarCutoffResponseWeight_nonneg L)
    (pekarCutoffResponseWeight_le_one L)
    (pekarCutoffResponseFactor_norm_sq_hasSum L (pekarHessianComplexBasis (Sum.inr n)))
    (pekarInternalModeFrequency_pos n) (pekarInternalModeFrequency_sq n)
  apply h.trans
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _)
      (by positivity : 0 < 2*internalHessianFrequency)
      (by linarith [pekarInternalModeFrequency_ge_gap n]))

/-- The full cutoff internal defect loses at most C/sqrt(L) from the
original internal defect. All constants come from the actual UV tail. -/
theorem pekarCutoffFrequencyDefect_trace_lower_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑' n, (1-pekarInternalModeFrequency n)) ≤
        (∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i))) + C/Real.sqrt L := by
  obtain ⟨C,hC,herror⟩ := pekarCutoffResponse_internal_diagonal_error
  have hgap := internalHessianFrequency_pos
  refine ⟨C/(2*internalHessianFrequency), by positivity, fun L hL => ?_⟩
  apply Real.tsum_le_of_sum_le (fun n => (pekarInternalModeFrequency_defect_bound n).1)
  intro s
  calc
    _ ≤ ∑ n ∈ s,
        ((∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i)) *
          ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖^2) +
        |internalResponseEigenvalue n -
          ‖pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inr n))‖^2| /
            (2*internalHessianFrequency)) :=
      Finset.sum_le_sum (fun n _ => cutoff_defect_internal_mode L n)
    _ = (∑ n ∈ s, ∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i)) *
        ‖⟪pekarCutoffComplexBasis L i,pekarHessianComplexBasis (Sum.inr n)⟫_ℂ‖^2) +
        (∑ n ∈ s, |internalResponseEigenvalue n -
          ‖pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inr n))‖^2|) /
            (2*internalHessianFrequency) := by rw [Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i))) +
        (C/Real.sqrt L)/(2*internalHessianFrequency) :=
      add_le_add (cutoff_defect_diagonal_finite_sum L s)
        (div_le_div_of_nonneg_right (herror L hL s) (by positivity))
    _ = _ := by ring

/-- The required one-sided quantitative half-trace comparison, retaining
the exact +3/2 contribution from removing the three translation modes. -/
theorem pekarCutoffBogoliubovCorrection_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      pekarCutoffBogoliubovCorrection L ≤
        pekarBogoliubovCorrection + 3/2 + C/Real.sqrt L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffFrequencyDefect_trace_lower_bound
  refine ⟨C/2, by positivity, fun L hL => ?_⟩
  have hb := h L hL
  have hcut : (∑' i, (Real.sqrt (1-pekarCutoffResponseWeight L i)-1)) =
      -(∑' i, (1-Real.sqrt (1-pekarCutoffResponseWeight L i))) := by
    simpa only [neg_sub] using (tsum_neg (f := fun i => 1-Real.sqrt (1-pekarCutoffResponseWeight L i)))
  have huncut : (∑' n, (pekarInternalModeFrequency n-1)) =
      -(∑' n, (1-pekarInternalModeFrequency n)) := by
    simpa only [neg_sub] using (tsum_neg (f := fun n => 1-pekarInternalModeFrequency n))
  rw [pekarCutoffBogoliubovCorrection, pekarBogoliubovCorrection_eq_series, hcut, huncut]
  have harith : (C/2)/Real.sqrt L = (C/Real.sqrt L)/2 := by ring
  rw [harith]
  linarith

end Spatial.Analysis
