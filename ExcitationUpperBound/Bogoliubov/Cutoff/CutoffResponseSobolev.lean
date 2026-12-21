import ExcitationUpperBound.Analysis.ResponseMomentumAdjointColumns
import ExcitationUpperBound.Analysis.SharpFourierCutoffSobolev
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseTrace
import ExcitationUpperBound.Trial.FieldDerivativeSobolev

/-! The adjoint cutoff response has a genuine H¹ range. The fixed three
translation derivatives are removed by their actual finite-rank Sobolev
lift. Its squared columns grow only linearly with the ultraviolet radius. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
set_option maxHeartbeats 1000000

def pekarFieldTranslationSobolev (j : Fin 3) : SobolevWeakSpace 1 :=
  (Real.sqrt pekarFieldTranslationGramConstant)⁻¹ • Spatial.pekarFieldWordSobolev [j]

theorem pekarFieldTranslationSobolev_zeroth (j : Fin 3) :
    (pekarFieldTranslationSobolev j).val (SobolevMultiIndex.zero 1) =
      hessianRealFieldInclusion (pekarFieldTranslationMode j) := by
  change (Real.sqrt pekarFieldTranslationGramConstant)⁻¹ •
      (Spatial.pekarFieldWordSobolev [j]).val (SobolevMultiIndex.zero 1) = _
  rw [Spatial.pekarFieldWordSobolev_zero, Spatial.pekarFieldDerivative_translationGenerator]
  exact (pekarFieldTranslationMode_weakDerivative j).symm

theorem pekarFieldTranslationSobolev_zeroth_basis (j : Fin 3) :
    (pekarFieldTranslationSobolev j).val (SobolevMultiIndex.zero 1) =
      pekarHessianComplexBasis (Sum.inl j) := by
  simpa only [pekarHessianComplexBasis_apply, pekarHessianComplexFamily,
    pekarHessianRealFamily, Sum.elim_inl] using pekarFieldTranslationSobolev_zeroth j

/-- The original translation projection with its three genuine weak
derivatives, as a bounded map from L² into H¹. -/
def pekarTranslationProjectionSobolev : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  ∑ j : Fin 3, (innerSL ℂ (pekarHessianComplexBasis (Sum.inl j))).smulRight
    (pekarFieldTranslationSobolev j)

theorem pekarTranslationProjectionSobolev_zeroth (f : Spatial.OnePhonon) :
    (pekarTranslationProjectionSobolev f).val (SobolevMultiIndex.zero 1) =
      ∑ j : Fin 3, ⟪pekarHessianComplexBasis (Sum.inl j),f⟫_ℂ •
        pekarHessianComplexBasis (Sum.inl j) := by
  change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
    (pekarTranslationProjectionSobolev f) = _
  simp only [pekarTranslationProjectionSobolev, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum, map_smul,
    sobolevCoordinateCLM_apply, pekarFieldTranslationSobolev_zeroth_basis]

theorem pekarTranslationProjectionSobolev_value :
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp pekarTranslationProjectionSobolev =
      ContinuousLinearMap.id ℂ Spatial.OnePhonon - pekarComplexInternalProjection := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  change (pekarTranslationProjectionSobolev (pekarHessianComplexBasis i)).val
      (SobolevMultiIndex.zero 1) =
    pekarHessianComplexBasis i - pekarComplexInternalProjection (pekarHessianComplexBasis i)
  rw [pekarTranslationProjectionSobolev_zeroth, pekarComplexInternalProjection_basis]
  simp only [orthonormal_iff_ite.mp pekarHessianComplexBasis.orthonormal]
  rcases i with j|n
  · simp [pekarInternalProjectionWeight, ite_smul]
  · simp [pekarInternalProjectionWeight]

/-- The actual adjoint response A_L*=Π₁ C_L A*, lifted into the original
H¹ graph. The finite-rank subtraction is explicitly retained. -/
def pekarCutoffAdjointResponseSobolev (L : ℝ) : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  ((sharpFourierCutoffSobolev L) - pekarTranslationProjectionSobolev.comp (sharpFourierCutoff L)).comp
    pekarCenteredResponseFactor.adjoint

theorem pekarCutoffResponseFactor_adjoint_apply (L : ℝ) (f : Spatial.OnePhonon) :
    (pekarCutoffResponseFactor L).adjoint f =
      pekarComplexInternalProjection (sharpFourierCutoff L (pekarCenteredResponseFactor.adjoint f)) := by
  simp only [pekarCutoffResponseFactor, ContinuousLinearMap.adjoint_comp,
    sharpFourierCutoff_adjoint, pekarComplexInternalProjection_adjoint,
    ContinuousLinearMap.comp_apply]

theorem pekarCutoffAdjointResponseSobolev_zeroth (L : ℝ) (f : Spatial.OnePhonon) :
    (pekarCutoffAdjointResponseSobolev L f).val (SobolevMultiIndex.zero 1) =
      (pekarCutoffResponseFactor L).adjoint f := by
  change (sharpFourierCutoffSobolev L (pekarCenteredResponseFactor.adjoint f)).val
      (SobolevMultiIndex.zero 1) -
    (pekarTranslationProjectionSobolev (sharpFourierCutoff L (pekarCenteredResponseFactor.adjoint f))).val
      (SobolevMultiIndex.zero 1) = _
  rw [sharpFourierCutoffSobolev_zeroth, pekarCutoffResponseFactor_adjoint_apply]
  have hp := DFunLike.congr_fun pekarTranslationProjectionSobolev_value
    (sharpFourierCutoff L (pekarCenteredResponseFactor.adjoint f))
  change (pekarTranslationProjectionSobolev (sharpFourierCutoff L (pekarCenteredResponseFactor.adjoint f))).val
      (SobolevMultiIndex.zero 1) =
    sharpFourierCutoff L (pekarCenteredResponseFactor.adjoint f) -
      pekarComplexInternalProjection (sharpFourierCutoff L (pekarCenteredResponseFactor.adjoint f)) at hp
  rw [hp]
  abel

theorem pekarCenteredResponseFactor_basis_norm_sq (i : Fin 3 ⊕ ℕ) :
    ‖pekarCenteredResponseFactor (pekarHessianComplexBasis i)‖^2 = responseEigenvalueWeight i := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
    pekarCenteredResponseFactor_adjoint_comp_self, complexResponseOperator_basis,
    inner_smul_right, inner_self_eq_norm_sq_to_K, pekarHessianComplexBasis.orthonormal.norm_eq_one]
  simp

theorem pekarCenteredResponseFactor_adjoint_columns {J : Type*}
    (e : J → Spatial.OnePhonon) (he : Orthonormal ℂ e) :
    Summable (fun j => ‖pekarCenteredResponseFactor.adjoint (e j)‖^2) ∧
      (∑' j, ‖pekarCenteredResponseFactor.adjoint (e j)‖^2) ≤ pekarResponseTraceBound := by
  have hb : Summable (fun i => ‖pekarCenteredResponseFactor (pekarHessianComplexBasis i)‖^2) := by
    simpa only [pekarCenteredResponseFactor_basis_norm_sq] using responseEigenvalueWeight_summable
  simpa only [pekarCenteredResponseFactor_basis_norm_sq, pekarResponseTraceBound] using
    adjoint_orthonormal_columns pekarCenteredResponseFactor pekarHessianComplexBasis hb e he

theorem pekarCutoffAdjointResponseSobolev_norm_sq_bound (L : ℝ) (f : Spatial.OnePhonon) :
    ‖pekarCutoffAdjointResponseSobolev L f‖^2 ≤
      (2 + 2 * ‖pekarTranslationProjectionSobolev‖^2) * ‖pekarCenteredResponseFactor.adjoint f‖^2 +
        2 * ‖sharpFourierMomentumModulus L (pekarCenteredResponseFactor.adjoint f)‖^2 := by
  let z := pekarCenteredResponseFactor.adjoint f
  let v := sharpFourierCutoffSobolev L z
  let w := pekarTranslationProjectionSobolev (sharpFourierCutoff L z)
  have hc : ‖sharpFourierCutoff L z‖ ≤ ‖z‖ :=
    ((sharpFourierCutoff L).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) (sharpFourierCutoff_norm_le L))
  have hw : ‖w‖ ≤ ‖pekarTranslationProjectionSobolev‖ * ‖z‖ :=
    (pekarTranslationProjectionSobolev.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hc (norm_nonneg pekarTranslationProjectionSobolev))
  have hwsq := (sq_le_sq₀ (norm_nonneg w)
    (mul_nonneg (norm_nonneg pekarTranslationProjectionSobolev) (norm_nonneg z))).mpr hw
  have hcsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg z)).mpr hc
  have hv : ‖v‖^2 = ‖sharpFourierCutoff L z‖^2 + ‖sharpFourierMomentumModulus L z‖^2 :=
    sharpFourierCutoffSobolev_norm_sq L z
  have hn : ‖v-w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
    have htri := norm_sub_le v w
    nlinarith [norm_nonneg (v-w), norm_nonneg v, norm_nonneg w, sq_nonneg (‖v‖-‖w‖)]
  change ‖v-w‖^2 ≤ (2+2*‖pekarTranslationProjectionSobolev‖^2)*‖z‖^2 +
    2*‖sharpFourierMomentumModulus L z‖^2
  rw [mul_pow] at hwsq
  nlinarith

theorem pekarCutoffAdjointResponseSobolev_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (J : Type)
      (e : J → Spatial.OnePhonon), Orthonormal ℂ e →
      Summable (fun j => ‖pekarCutoffAdjointResponseSobolev L (e j)‖^2) ∧
        (∑' j, ‖pekarCutoffAdjointResponseSobolev L (e j)‖^2) ≤ C*L := by
  obtain ⟨C,hC,hM⟩ := pekarCenteredResponseFactor_adjoint_momentum_columns
  let B : ℝ := 2+2*‖pekarTranslationProjectionSobolev‖^2
  have hB : 0 ≤ B := by positivity
  refine ⟨B*pekarResponseTraceBound+2*C,
    add_nonneg (mul_nonneg hB pekarResponseTraceBound_nonneg) (by positivity), ?_⟩
  intro L hL J e he
  have h0 := pekarCenteredResponseFactor_adjoint_columns e he
  have h1 := hM L (lt_of_lt_of_le zero_lt_one hL) J e he
  have hmajor := (h0.1.mul_left B).add (h1.1.mul_left 2)
  have hpoint (j : J) := pekarCutoffAdjointResponseSobolev_norm_sq_bound L (e j)
  have hs := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hpoint hmajor
  refine ⟨hs, (hs.tsum_le_tsum hpoint hmajor).trans ?_⟩
  rw [(h0.1.mul_left B).tsum_add (h1.1.mul_left 2), tsum_mul_left, tsum_mul_left]
  calc
    _ ≤ B*pekarResponseTraceBound + 2*(C*L) :=
      add_le_add (mul_le_mul_of_nonneg_left h0.2 hB)
        (mul_le_mul_of_nonneg_left h1.2 (by norm_num))
    _ ≤ _ := by nlinarith [mul_nonneg hB pekarResponseTraceBound_nonneg,
      mul_le_mul_of_nonneg_left hL (mul_nonneg hB pekarResponseTraceBound_nonneg)]

end Spatial.Analysis
