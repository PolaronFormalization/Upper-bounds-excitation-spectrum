import ExcitationUpperBound.Pekar.Hessian.HessianExplicitKernelBound
import ExcitationUpperBound.Pekar.Field.FieldWeakDerivatives

/-! The exact source column constant, with c_a chosen from the proved
original electron form equivalence, and the closed internal spectral contract. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- A fixed actual electron coercivity constant from the verified gap. -/
def pekarHessianColumnCoercivity : ℝ :=
  Classical.choose (exists_pekarElectronForm_h1_equivalence
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae)

private lemma columnCoercivity_spec :
    ∃ C : ℝ, 0 < pekarHessianColumnCoercivity ∧ 0 < C ∧
      ∀ h : SobolevWeakSpace 1,
        ⟪h.val (SobolevMultiIndex.zero 1),pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 →
        pekarHessianColumnCoercivity * ‖h‖ ^ 2 ≤ pekarElectronForm pekarCenteredMinimizer h ∧
        pekarElectronForm pekarCenteredMinimizer h ≤ C * ‖h‖ ^ 2 :=
  Classical.choose_spec (exists_pekarElectronForm_h1_equivalence
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae)

lemma pekarHessianColumnCoercivity_pos : 0 < pekarHessianColumnCoercivity := by
  obtain ⟨C,hc,_⟩ := columnCoercivity_spec
  exact hc

/-- Exactly C_col=(4/c_a)(2π)^(-3)(4π+2π^(3/2))||ψ||². -/
def pekarHessianColumnConstant : ℝ :=
  (4/pekarHessianColumnCoercivity) * ((2*Real.pi)^3)⁻¹ *
    (4*Real.pi+2*Real.pi^(3/2 : ℝ)) *
    ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2

lemma pekarHessianColumnConstant_nonneg : 0 ≤ pekarHessianColumnConstant := by
  have hc := pekarHessianColumnCoercivity_pos
  unfold pekarHessianColumnConstant
  positivity

/-- The same numerical constant bounds the original positive trace supremum. -/
theorem responseOperator_trace_explicit_bound :
    responsePositiveTrace responseOperator ≤ ENNReal.ofReal pekarHessianColumnConstant := by
  obtain ⟨C,hc,hC,hco⟩ := columnCoercivity_spec
  have hco' (h : SobolevWeakSpace 1) (hh : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer) :
      pekarHessianColumnCoercivity * ‖h‖ ^ 2 ≤ pekarElectronForm pekarCenteredMinimizer h :=
    (hco h ((mem_pekarElectronOrthogonal pekarCenteredMinimizer h).mp hh)).1
  have hψ : pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative =
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) := by
    apply Lp.ext
    exact pekarCenteredRepresentative_memLp_two.coeFn_toLp.trans pekarCenteredRepresentative_ae.symm
  have hA : dilationAmplitude (2*Real.pi) ^ 2 = ((2*Real.pi)^3)⁻¹ := by
    have hh := dilationAmplitude_sq (2*Real.pi) (by positivity)
    have hn : (2*Real.pi)^3 ≠ 0 := by positivity
    apply mul_right_cancel₀ hn
    rw [hh,inv_mul_cancel₀ hn]
  have hk := hessianMomentumKernelClass_norm_explicit
    (pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative)
  rw [hψ,hA] at hk
  change (⨆ n : ℕ, ⨆ e : Fin n → F, ⨆ _he : Orthonormal ℝ e,
    ENNReal.ofReal (∑ j, ⟪e j,responseOperator (e j)⟫_ℝ)) ≤ _
  refine iSup_le fun n => iSup_le fun e => iSup_le fun he => ?_
  apply ENNReal.ofReal_le_ofReal
  have hb := hessianElectronResponse_real_finiteFamily_bound
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_integrable pekarCenteredRepresentative_memLp_two
    pekarCenteredRepresentative_memLp_three pekarHessianColumnCoercivity hc hco' e he
  simp_rw [responseOperator_diagonal,electronResponse_apply]
  calc
    _ ≤ (4/pekarHessianColumnCoercivity) *
        ‖hessianMomentumKernelClass (pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative)‖ ^ 2 := hb
    _ ≤ (4/pekarHessianColumnCoercivity) *
        (((2*Real.pi)^3)⁻¹ * hessianColumnIntegralConstant *
          ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2) := by
      rw [hψ]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    _ = pekarHessianColumnConstant := by
      unfold pekarHessianColumnConstant hessianColumnIntegralConstant
      ring

/-- The original source bound includes all three literal translation modes. -/
theorem internalResponseOperator_column_bound :
    3+∑' j,internalResponseEigenvalue j ≤ pekarHessianColumnConstant := by
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top responseOperator_trace_explicit_bound
  rw [ENNReal.toReal_ofReal pekarHessianColumnConstant_nonneg] at ht
  exact internalResponseOperator_trace_with_translation_modes.trans ht

lemma pekarHessianColumnCoercivity_lower (h : SobolevWeakSpace 1)
    (hh : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer) :
    pekarHessianColumnCoercivity * ‖h‖ ^ 2 ≤ pekarElectronForm pekarCenteredMinimizer h := by
  obtain ⟨C,hc,hC,hco⟩ := columnCoercivity_spec
  exact (hco h ((mem_pekarElectronOrthogonal pekarCenteredMinimizer h).mp hh)).1

/-- The complete actual internal sequence, literal modes, source column
constant and positive frequency gap, with no additional analytic premise. -/
theorem internalResponseEigenvalues_spec :
    Orthonormal ℝ (Sum.elim pekarFieldTranslationMode
      (fun n => (internalModeBasis n).val)) ∧
    pekarFieldTranslationProjection.ker = pekarInternalFieldSpace ∧
    pekarFieldTranslationProjection.range = hessianTranslationSpace ∧
    Antitone internalResponseEigenvalue ∧
    (∀ n, 0 < internalResponseEigenvalue n ∧ internalResponseEigenvalue n < 1) ∧
    Tendsto internalResponseEigenvalue atTop (nhds 0) ∧
    (∀ n, responseOperator (internalModeBasis n).val =
      internalResponseEigenvalue n • (internalModeBasis n).val) ∧
    3 + ∑' n,internalResponseEigenvalue n ≤ pekarHessianColumnConstant ∧
    0 < internalHessianFrequency ∧
    (∀ x : pekarInternalFieldSpace, internalHessianFrequency ^ 2 * ‖x‖ ^ 2 ≤
      ‖x‖ ^ 2 - ⟪x.val,responseOperator x.val⟫_ℝ) ∧
    (∀ x : F, (∀ j, ⟪pekarFieldTranslationMode j,x⟫_ℝ = 0) →
      (∀ n, ⟪(internalModeBasis n).val,x⟫_ℝ = 0) → x = 0) := by
  exact ⟨pekarHessian_translation_internal_orthonormal,
    pekarFieldTranslationProjection_kernel,pekarFieldTranslationProjection_range,
    internalResponseEigenvalue_antitone,
    fun n => ⟨internalResponseEigenvalue_pos n,internalResponseEigenvalue_lt_one n⟩,
    internalResponseEigenvalue_tendsto_zero,internalModeBasis_eigenvector,
    internalResponseOperator_column_bound,internalHessianFrequency_pos,
    internalResponseOperator_frequency_gap,pekarHessian_translation_internal_total⟩

end Spatial.Analysis
