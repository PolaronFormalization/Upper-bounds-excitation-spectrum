import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponse
import ExcitationUpperBound.Pekar.Hessian.HessianConsequences

/-! Quantitative convergence and a genuine uniform internal gap for the
actual cutoff response. All constants are obtained from the centered Pekar
operator and its established uncut spectral gap. -/

noncomputable section
open scoped InnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Spatial.Analysis

theorem pekarCenteredResponseFactor_norm_le : ‖pekarCenteredResponseFactor‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := pekarCenteredFieldHessian_isPositive.re_inner_nonneg_right x
  change 0 ≤ (inner ℂ x (x-pekarCenteredResponseOperator x)).re at h
  rw [inner_sub_right, Complex.sub_re] at h
  have hself : (inner ℂ x x).re=‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [hself] at h
  have he := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right pekarCenteredResponseFactor x
  change ‖pekarCenteredResponseFactor x‖^2 = (inner ℂ x (pekarCenteredResponseOperator x)).re at he
  rw [one_mul]
  nlinarith [norm_nonneg x, norm_nonneg (pekarCenteredResponseFactor x)]

theorem pekarCutoffResponseFactor_norm_le (L : ℝ) : ‖pekarCutoffResponseFactor L‖ ≤ 1 := by
  unfold pekarCutoffResponseFactor
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have hinner : ‖(sharpFourierCutoff L).comp pekarComplexInternalProjection‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [sharpFourierCutoff_norm_le L, pekarComplexInternalProjection_norm_le,
        norm_nonneg (sharpFourierCutoff L), norm_nonneg pekarComplexInternalProjection])
  nlinarith [pekarCenteredResponseFactor_norm_le, norm_nonneg pekarCenteredResponseFactor,
    norm_nonneg ((sharpFourierCutoff L).comp pekarComplexInternalProjection)]

theorem pekarInternalResponseFactor_norm_le : ‖pekarInternalResponseFactor‖ ≤ 1 := by
  unfold pekarInternalResponseFactor
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  nlinarith [pekarCenteredResponseFactor_norm_le, pekarComplexInternalProjection_norm_le,
    norm_nonneg pekarCenteredResponseFactor, norm_nonneg pekarComplexInternalProjection]

private theorem gramOperator_norm_difference_le
    (A B : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    ‖A.adjoint.comp A - B.adjoint.comp B‖ ≤ (‖A‖+‖B‖)*‖A-B‖ := by
  have he : A.adjoint.comp A - B.adjoint.comp B =
      A.adjoint.comp (A-B) + (A-B).adjoint.comp B := by
    rw [map_sub]
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖A.adjoint.comp (A-B)‖ + ‖(A-B).adjoint.comp B‖ := norm_add_le _ _
    _ ≤ ‖A.adjoint‖*‖A-B‖ + ‖(A-B).adjoint‖*‖B‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]; ring

/-- Actual cutoff response convergence in operator norm, with the stated rate. -/
theorem pekarCutoffResponseOperator_opNorm_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ‖pekarCutoffResponseOperator L-pekarInternalResponseOperator‖ ≤ C/Real.sqrt L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffResponseFactor_opNorm_difference
  refine ⟨2*C, by positivity, fun L hL => ?_⟩
  calc
    _ ≤ (‖pekarCutoffResponseFactor L‖+‖pekarInternalResponseFactor‖)*
        ‖pekarCutoffResponseFactor L-pekarInternalResponseFactor‖ :=
      gramOperator_norm_difference_le _ _
    _ ≤ 2*(C/Real.sqrt L) := mul_le_mul
      (by linarith [pekarCutoffResponseFactor_norm_le L, pekarInternalResponseFactor_norm_le])
      (h L hL) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem pekarComplexInternalProjection_orthogonal_translation
    (x : Spatial.OnePhonon) (hx : pekarComplexInternalProjection x=x) (j : Fin 3) :
    inner ℂ (hessianRealFieldInclusion (pekarFieldTranslationMode j)) x = 0 := by
  have hb : pekarComplexInternalProjection (pekarHessianComplexBasis (Sum.inl j)) = 0 := by
    simp only [pekarComplexInternalProjection_basis, pekarInternalProjectionWeight,
      Sum.elim_inl, Complex.ofReal_zero, zero_smul]
  have h := pekarComplexInternalProjection_isPositive.isSymmetric
    (pekarHessianComplexBasis (Sum.inl j)) x
  change inner ℂ (pekarComplexInternalProjection (pekarHessianComplexBasis (Sum.inl j))) x =
    inner ℂ (pekarHessianComplexBasis (Sum.inl j)) (pekarComplexInternalProjection x) at h
  rw [hb, hx, inner_zero_left] at h
  simpa only [pekarHessianComplexBasis_apply, pekarHessianComplexFamily,
    pekarHessianRealFamily, Sum.elim_inl] using h.symm

theorem pekarInternalResponseOperator_quadratic_gap
    (x : Spatial.OnePhonon) (hx : pekarComplexInternalProjection x=x) :
    internalHessianFrequency^2*‖x‖^2 ≤
      ‖x‖^2 - (inner ℂ x (pekarInternalResponseOperator x)).re := by
  have h := complexResponseOperator_frequency_gap x
    (pekarComplexInternalProjection_orthogonal_translation x hx)
  have hp : (inner ℂ x (pekarInternalResponseOperator x)).re =
      (inner ℂ x (complexResponseOperator x)).re := by
    have h₁ := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right pekarInternalResponseFactor x
    have h₂ := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right pekarCenteredResponseFactor x
    change ‖pekarCenteredResponseFactor (pekarComplexInternalProjection x)‖^2 =
      (inner ℂ x (pekarInternalResponseOperator x)).re at h₁
    rw [hx] at h₁
    rw [pekarCenteredResponseFactor_adjoint_comp_self] at h₂
    exact h₁.symm.trans h₂
  rw [hp]
  exact h

/-- Half the positive uncut internal gap is valid for every sufficiently
large ultraviolet cutoff, with no supplied cutoff-gap hypothesis. -/
theorem pekarCutoffResponseOperator_uniform_internal_gap :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ x : Spatial.OnePhonon,
      pekarComplexInternalProjection x=x →
      (internalHessianFrequency^2/2)*‖x‖^2 ≤
        ‖x‖^2 - (inner ℂ x (pekarCutoffResponseOperator L x)).re := by
  obtain ⟨C,hC,hconv⟩ := pekarCutoffResponseOperator_opNorm_difference
  let β := internalHessianFrequency^2
  have hβ : 0 < β := sq_pos_of_pos internalHessianFrequency_pos
  refine ⟨(2*C/β)^2+1, by positivity, fun L hL x hx => ?_⟩
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hs : 2*C/β ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (div_nonneg (by positivity) hβ.le)]
    apply Real.sqrt_le_sqrt
    linarith
  have herr : C/Real.sqrt L ≤ β/2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hLp)).2
    have hm := (div_le_iff₀ hβ).1 hs
    nlinarith
  have hop : ‖pekarCutoffResponseOperator L-pekarInternalResponseOperator‖ ≤ β/2 :=
    (hconv L hLp).trans herr
  have hinner : (inner ℂ x ((pekarCutoffResponseOperator L-pekarInternalResponseOperator) x)).re ≤
      (β/2)*‖x‖^2 := by
    calc
      _ ≤ ‖inner ℂ x ((pekarCutoffResponseOperator L-pekarInternalResponseOperator) x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖*‖(pekarCutoffResponseOperator L-pekarInternalResponseOperator) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖*(‖pekarCutoffResponseOperator L-pekarInternalResponseOperator‖*‖x‖) :=
        mul_le_mul_of_nonneg_left ((pekarCutoffResponseOperator L-pekarInternalResponseOperator).le_opNorm x) (norm_nonneg _)
      _ ≤ ‖x‖*((β/2)*‖x‖) := by gcongr
      _ = _ := by ring
  simp only [sub_apply, inner_sub_right, Complex.sub_re] at hinner
  have hg := pekarInternalResponseOperator_quadratic_gap x hx
  change β*‖x‖^2 ≤ _ at hg
  change (β/2)*‖x‖^2 ≤ _
  linarith

end Spatial.Analysis
