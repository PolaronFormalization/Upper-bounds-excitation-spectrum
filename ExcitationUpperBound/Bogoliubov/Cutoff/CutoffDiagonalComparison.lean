import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseGap
import ExcitationUpperBound.Analysis.SquareRootDefectComparison

/-! The diagonal response loss on the original internal Pekar modes.
Its absolute sum is O(L^(-1/2)), directly from the actual ultraviolet
response columns. No trace-class perturbation estimate is assumed. -/
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
set_option maxHeartbeats 800000

theorem pekarComplexInternalProjection_internal_mode (n : ℕ) :
    pekarComplexInternalProjection (pekarHessianComplexBasis (Sum.inr n)) =
      pekarHessianComplexBasis (Sum.inr n) := by
  simp only [pekarComplexInternalProjection_basis, pekarInternalProjectionWeight,
    Sum.elim_inr, Complex.ofReal_one, one_smul]

theorem pekarInternalResponseFactor_basis_norm_sq (n : ℕ) :
    ‖pekarInternalResponseFactor (pekarHessianComplexBasis (Sum.inr n))‖^2 =
      internalResponseEigenvalue n := by
  change ‖pekarCenteredResponseFactor
    (pekarComplexInternalProjection (pekarHessianComplexBasis (Sum.inr n)))‖^2 = _
  rw [pekarComplexInternalProjection_internal_mode,
    ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
    pekarCenteredResponseFactor_adjoint_comp_self, complexResponseOperator_basis,
    inner_smul_right, inner_self_eq_norm_sq_to_K,
    pekarHessianComplexBasis.orthonormal.norm_eq_one]
  simp [responseEigenvalueWeight]

theorem pekarCutoffResponseFactor_internal_difference (L : ℝ) (n : ℕ) :
    ‖pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inr n)) -
      pekarInternalResponseFactor (pekarHessianComplexBasis (Sum.inr n))‖^2 =
      ‖pekarCenteredResponseFactor (pekarHessianComplexBasis (Sum.inr n) -
        sharpFourierCutoff L (pekarHessianComplexBasis (Sum.inr n)))‖^2 := by
  simp only [pekarCutoffResponseFactor, pekarInternalResponseFactor,
    ContinuousLinearMap.comp_apply, pekarComplexInternalProjection_internal_mode, map_sub]
  rw [norm_sub_rev]

/-- The precise scalar diagonal error needed in the one-sided half-trace
comparison, uniformly over every finite subset of uncut internal modes. -/
theorem pekarCutoffResponse_internal_diagonal_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ s : Finset ℕ,
      (∑ n ∈ s, |internalResponseEigenvalue n -
        ‖pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inr n))‖^2|) ≤
          C/Real.sqrt L := by
  obtain ⟨C,hC,hcolumns⟩ := pekarCenteredResponseFactor_ultraviolet_columns
  let T : ℝ := ∑' n, internalResponseEigenvalue n
  have hT : 0 ≤ T := tsum_nonneg (fun n => (internalResponseEigenvalue_pos n).le)
  refine ⟨T+2*C, by positivity, fun L hL s => ?_⟩
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLp
  have hs1 : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hs2 : (Real.sqrt L)^2 = L := Real.sq_sqrt hLp.le
  have hc := hcolumns L hLp (fun n => pekarHessianComplexBasis (Sum.inr n))
    (pekarHessianComplexBasis.orthonormal.comp Sum.inr Sum.inr_injective)
  have ht : (∑ n ∈ s, internalResponseEigenvalue n) ≤ T :=
    internalResponseEigenvalue_summable.sum_le_tsum s
      (fun n _ => (internalResponseEigenvalue_pos n).le)
  have he : (∑ n ∈ s, ‖pekarCenteredResponseFactor (pekarHessianComplexBasis (Sum.inr n) -
      sharpFourierCutoff L (pekarHessianComplexBasis (Sum.inr n)))‖^2) ≤ C/L :=
    (hc.1.sum_le_tsum s (fun n _ => sq_nonneg _)).trans hc.2
  calc
    _ ≤ ∑ n ∈ s, (internalResponseEigenvalue n/Real.sqrt L +
        (Real.sqrt L+1)*‖pekarCenteredResponseFactor (pekarHessianComplexBasis (Sum.inr n) -
          sharpFourierCutoff L (pekarHessianComplexBasis (Sum.inr n)))‖^2) := by
      apply Finset.sum_le_sum
      intro n hn
      have h := abs_norm_sq_sub_norm_sq_le
        (pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inr n)))
        (pekarInternalResponseFactor (pekarHessianComplexBasis (Sum.inr n))) hs
      rw [pekarInternalResponseFactor_basis_norm_sq,
        pekarCutoffResponseFactor_internal_difference, abs_sub_comm] at h
      exact h
    _ = (∑ n ∈ s, internalResponseEigenvalue n)/Real.sqrt L +
        (Real.sqrt L+1)*(∑ n ∈ s, ‖pekarCenteredResponseFactor
          (pekarHessianComplexBasis (Sum.inr n) -
            sharpFourierCutoff L (pekarHessianComplexBasis (Sum.inr n)))‖^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ ≤ T/Real.sqrt L + (Real.sqrt L+1)*(C/L) :=
      add_le_add (div_le_div_of_nonneg_right ht hs.le)
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ ≤ T/Real.sqrt L + (2*Real.sqrt L)*(C/L) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hC hLp.le))
    _ = (T+2*C)/Real.sqrt L := by
      field_simp
      nlinarith

end Spatial.Analysis
