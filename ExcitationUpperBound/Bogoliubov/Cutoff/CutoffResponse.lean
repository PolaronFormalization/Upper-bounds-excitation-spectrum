import ExcitationUpperBound.Pekar.Hessian.ResponseCutoffColumns
import ExcitationUpperBound.Pekar.Hessian.ResponseHessianIdentification

/-!
# The centered Pekar response with a physical ultraviolet cutoff

All operators in this file act on the existing complex field L² space.
The internal projection removes exactly the three translation derivatives.
The quantitative column estimates have no remaining regularity hypotheses:
they are discharged using the actual centered Pekar minimizer.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis

def pekarInternalProjectionWeight : Fin 3 ⊕ ℕ → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def pekarInternalProjectionWeights : lp (fun _ : Fin 3 ⊕ ℕ => ℂ) ∞ :=
  ⟨fun i => (pekarInternalProjectionWeight i : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    rcases i with j | n <;> norm_num [pekarInternalProjectionWeight]⟩⟩

/-- The complex orthogonal projection onto the complement of translations. -/
def pekarComplexInternalProjection : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarHessianComplexBasis.diagonalMultiplier pekarInternalProjectionWeights

theorem pekarComplexInternalProjection_basis (i : Fin 3 ⊕ ℕ) :
    pekarComplexInternalProjection (pekarHessianComplexBasis i) =
      (pekarInternalProjectionWeight i : ℂ) • pekarHessianComplexBasis i :=
  pekarHessianComplexBasis.diagonalMultiplier_basis pekarInternalProjectionWeights i

theorem pekarComplexInternalProjection_isPositive : pekarComplexInternalProjection.IsPositive :=
  pekarHessianComplexBasis.diagonalMultiplier_positive pekarInternalProjectionWeights
    pekarInternalProjectionWeight (fun _ => rfl)
    (fun i => by rcases i with j | n <;> norm_num [pekarInternalProjectionWeight])

theorem pekarComplexInternalProjection_norm_le : ‖pekarComplexInternalProjection‖ ≤ 1 := by
  apply (pekarHessianComplexBasis.diagonalMultiplier_norm_le _).trans
  apply lp.norm_le_of_forall_le (by norm_num)
  intro i
  rcases i with j | n <;>
    change ‖(pekarInternalProjectionWeight _ : ℂ)‖ ≤ 1 <;>
    norm_num [pekarInternalProjectionWeight]

theorem pekarComplexInternalProjection_idempotent :
    pekarComplexInternalProjection.comp pekarComplexInternalProjection =
      pekarComplexInternalProjection := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  simp only [ContinuousLinearMap.comp_apply, pekarComplexInternalProjection_basis,
    map_smul, smul_smul]
  rcases i with j | n <;> simp [pekarInternalProjectionWeight]

/-- The diagonal internal projection is literally I minus the complexified
three-translation projection already established in the source. -/
theorem pekarComplexInternalProjection_eq_sub_translation :
    pekarComplexInternalProjection = ContinuousLinearMap.id ℂ Spatial.OnePhonon -
      realFieldOperatorComplexification pekarFieldTranslationProjection := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  rw [pekarComplexInternalProjection_basis]
  simp only [sub_apply, ContinuousLinearMap.id_apply, pekarHessianComplexBasis_apply,
    pekarHessianComplexFamily, realFieldOperatorComplexification_inclusion]
  rcases i with j | n
  · simp [pekarHessianRealFamily, pekarInternalProjectionWeight,
      pekarFieldTranslationProjection_mode]
  · have hzero : pekarFieldTranslationProjection (internalModeBasis n).val = 0 := by
      change (internalModeBasis n).val ∈ pekarFieldTranslationProjection.ker
      rw [pekarFieldTranslationProjection_kernel]
      exact (internalModeBasis n).property
    simp [pekarHessianRealFamily, pekarInternalProjectionWeight, hzero]

/-- The actual complex internal field space, as the range of Π₁. -/
def pekarComplexInternalFieldSpace : Submodule ℂ Spatial.OnePhonon :=
  pekarComplexInternalProjection.range

/-- A_L = A C_L Π₁, retaining the order of the generally noncommuting projections. -/
def pekarCutoffResponseFactor (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarCenteredResponseFactor.comp ((sharpFourierCutoff L).comp pekarComplexInternalProjection)

/-- A∞ = A Π₁ on the actual field space. -/
def pekarInternalResponseFactor : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarCenteredResponseFactor.comp pekarComplexInternalProjection

/-- The positive cutoff response D_L=A_L* A_L, zero on translations. -/
def pekarCutoffResponseOperator (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (pekarCutoffResponseFactor L).adjoint.comp (pekarCutoffResponseFactor L)

/-- The uncut internal response A∞* A∞ on the full field space. -/
def pekarInternalResponseOperator : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarInternalResponseFactor.adjoint.comp pekarInternalResponseFactor

/-- Extend the internal cutoff response by the identity on translations.
This gives K_L = Π₀ + A_L* A_L on the full one-particle space. -/
def cutoffFullResponse (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (ContinuousLinearMap.id ℂ Spatial.OnePhonon - pekarComplexInternalProjection) +
    pekarCutoffResponseOperator L

/-- The cutoff field Hessian H_L = 1 − K_L. -/
def pekarCutoffFieldHessian (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  ContinuousLinearMap.id ℂ Spatial.OnePhonon - cutoffFullResponse L

/-- The projected formula used by the trial-state estimates. -/
theorem cutoffFieldHessian_eq_projected (L : ℝ) :
    pekarCutoffFieldHessian L = pekarComplexInternalProjection - pekarCutoffResponseOperator L := by
  rw [pekarCutoffFieldHessian, cutoffFullResponse, ← sub_sub, sub_sub_cancel]

theorem pekarCutoffResponseOperator_isPositive (L : ℝ) :
    (pekarCutoffResponseOperator L).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (pekarCutoffResponseFactor L)

theorem pekarCutoffResponseFactor_isCompact (L : ℝ) :
    IsCompactOperator (pekarCutoffResponseFactor L) :=
  pekarCenteredResponseFactor_isCompact.comp_clm
    ((sharpFourierCutoff L).comp pekarComplexInternalProjection)

set_option maxHeartbeats 800000 in
theorem pekarCutoffResponseOperator_isCompact (L : ℝ) :
    IsCompactOperator (pekarCutoffResponseOperator L) :=
  (pekarCutoffResponseFactor_isCompact L).clm_comp (pekarCutoffResponseFactor L).adjoint

theorem pekarCutoffResponseFactor_translation (L : ℝ) (j : Fin 3) :
    pekarCutoffResponseFactor L (pekarHessianComplexBasis (Sum.inl j)) = 0 := by
  simp only [pekarCutoffResponseFactor, ContinuousLinearMap.comp_apply,
    pekarComplexInternalProjection_basis, pekarInternalProjectionWeight,
    Sum.elim_inl, Complex.ofReal_zero, zero_smul, map_zero]

theorem pekarCutoffResponseOperator_translation (L : ℝ) (j : Fin 3) :
    pekarCutoffResponseOperator L (pekarHessianComplexBasis (Sum.inl j)) = 0 := by
  change (pekarCutoffResponseFactor L).adjoint (pekarCutoffResponseFactor L _) = 0
  rw [pekarCutoffResponseFactor_translation, map_zero]

/-- The ultraviolet cutoff leaves the three zero modes of 1 − K_L unchanged. -/
theorem cutoffFieldHessian_translation (L : ℝ) (j : Fin 3) :
    pekarCutoffFieldHessian L (pekarHessianComplexBasis (Sum.inl j)) = 0 := by
  rw [cutoffFieldHessian_eq_projected, ContinuousLinearMap.sub_apply,
    pekarCutoffResponseOperator_translation, pekarComplexInternalProjection_basis]
  simp [pekarInternalProjectionWeight]

theorem pekarCenteredRepresentative_fourierSobolev_integrable :
    Integrable (electronFourierSobolevDensity
      (pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative)) volume := by
  have he : pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative =
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) := by
    apply Lp.ext
    exact pekarCenteredRepresentative_memLp_two.coeFn_toLp.trans pekarCenteredRepresentative_ae.symm
  rw [he]
  exact electronFourierSobolevDensity_integrable pekarCenteredMinimizer

/-- Quantitative ultraviolet columns for the fixed, genuine centered response. -/
theorem pekarCenteredResponseFactor_ultraviolet_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ∀ e : ℕ → Spatial.OnePhonon, Orthonormal ℂ e →
        Summable (fun j => ‖pekarCenteredResponseFactor
          (e j - sharpFourierCutoff L (e j))‖ ^ 2) ∧
        (∑' j, ‖pekarCenteredResponseFactor
          (e j - sharpFourierCutoff L (e j))‖ ^ 2) ≤ C / L :=
  pekarResponseFactor_ultraviolet_columns pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_integrable pekarCenteredRepresentative_memLp_two
    pekarCenteredRepresentative_memLp_three pekarCenteredRepresentative_fourierSobolev_integrable

/-- Quantitative momentum columns for the fixed, genuine centered response. -/
theorem pekarCenteredResponseFactor_momentum_cutoff_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ∀ e : ℕ → Spatial.OnePhonon, Orthonormal ℂ e →
        Summable (fun j => ‖pekarCenteredResponseFactor
          (sharpFourierMomentumModulus L (e j))‖ ^ 2) ∧
        (∑' j, ‖pekarCenteredResponseFactor
          (sharpFourierMomentumModulus L (e j))‖ ^ 2) ≤ C * L :=
  pekarResponseFactor_momentum_cutoff_columns pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_integrable pekarCenteredRepresentative_memLp_two
    pekarCenteredRepresentative_memLp_three pekarCenteredRepresentative_fourierSobolev_integrable

/-- The actual ultraviolet tail also converges in operator norm at L^(-1/2). -/
theorem pekarCenteredResponseFactor_ultraviolet_opNorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ‖pekarCenteredResponseFactor.comp
        (ContinuousLinearMap.id ℂ Spatial.OnePhonon - sharpFourierCutoff L)‖ ≤
          C / Real.sqrt L := by
  obtain ⟨C, hC, h⟩ := pekarCenteredResponseFactor_ultraviolet_columns
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun L hL => ?_⟩
  let T := pekarCenteredResponseFactor.comp
    (ContinuousLinearMap.id ℂ Spatial.OnePhonon - sharpFourierCutoff L)
  have hcol := h L hL rationalComplexHilbertBasis rationalComplexHilbertBasis.orthonormal
  have hn : ‖T‖ ≤ Real.sqrt (C / L) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have hx := rationalComplexHilbertBasis.norm_apply_sq_le_tsum_columns T hcol.1 x
    have hh := hx.trans (mul_le_mul_of_nonneg_left hcol.2 (sq_nonneg ‖x‖))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (div_nonneg hC hL.le)]
    nlinarith only [hh]
  simpa only [Real.sqrt_div hC] using hn

/-- The internal cutoff factor converges in operator norm at L^(-1/2). -/
theorem pekarCutoffResponseFactor_opNorm_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ‖pekarCutoffResponseFactor L - pekarInternalResponseFactor‖ ≤ C / Real.sqrt L := by
  obtain ⟨C, hC, h⟩ := pekarCenteredResponseFactor_ultraviolet_opNorm
  refine ⟨C, hC, fun L hL => ?_⟩
  have he : pekarCutoffResponseFactor L - pekarInternalResponseFactor =
      -(pekarCenteredResponseFactor.comp
        (ContinuousLinearMap.id ℂ Spatial.OnePhonon - sharpFourierCutoff L)).comp
          pekarComplexInternalProjection := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [pekarCutoffResponseFactor, pekarInternalResponseFactor,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      neg_apply, map_sub]
    abel
  rw [he, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left pekarComplexInternalProjection_norm_le (norm_nonneg _)).trans
      (by simpa only [mul_one] using h L hL))

end Spatial.Analysis
