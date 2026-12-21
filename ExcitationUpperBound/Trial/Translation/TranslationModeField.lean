import ExcitationUpperBound.Energy.Cross.CrossFieldKernel
import ExcitationUpperBound.Trial.VacuumFieldMatrixElements
import ExcitationUpperBound.Analysis.CutoffRieszFieldCoefficients
import ExcitationUpperBound.Analysis.CutoffFieldReality

/-! The three actual translation-mode coefficients of the cutoff field.
The Riesz multiplier gives a uniform L² bound before the reduced inverse;
no ultraviolet-dependent pointwise estimate is introduced. -/

noncomputable section
set_option maxHeartbeats 700000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace BigOperators
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
local notation "e" => fun j : Fin 3 => pekarHessianComplexBasis (Sum.inl j)
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)

theorem pekarTranslationMode_projection (j : Fin 3) :
    pekarComplexTranslationProjection (e j)=e j := by
  rw [pekarComplexTranslationProjection_basis]
  simp [pekarInternalProjectionWeight]

theorem pekarTranslationMode_norm (j : Fin 3) : ‖e j‖=1 :=
  pekarHessianComplexBasis.orthonormal.1 (Sum.inl j)

theorem pekarTranslationMode_cutoff_inner_comm (M : ℝ) (hM : 0<M)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    ⟪e j,lpTranslation 2 x (pekarInteractionCutoffSmearing M hM)⟫_ℂ=
      ⟪lpTranslation 2 x (pekarInteractionCutoffSmearing M hM),e j⟫_ℂ := by
  have hr : sobolevL2Conjugation (lpTranslation 2 x (pekarInteractionCutoffSmearing M hM))=
      lpTranslation 2 x (pekarInteractionCutoffSmearing M hM) :=
    lpTranslation_conjugation_of_real _
      (physicalInverseNormCutoffSmearing_conjugation (-dilationAmplitude (2*Real.pi)) M hM) x
  dsimp only
  rw [←realFieldInclusion_realPart_of_conjugation _ hr,
    pekarHessianComplexBasis_apply,pekarHessianComplexFamily,
    hessianRealFieldInclusion_inner,hessianRealFieldInclusion_inner,real_inner_comm]

/-- Literal scalar electron coefficient of the translation-mode field. -/
def pekarTranslationModeCutoffCoefficient (M : ℝ) (j : Fin 3) : OnePhonon :=
  -hessianRieszProduct ψ (sobolev_memLp_three pekarCenteredMinimizer)
    (sharpFourierCutoff M (e j))

theorem pekarTranslationModeCutoffCoefficient_ae (M : ℝ) (hM : 0<M) (j : Fin 3) :
    pekarTranslationModeCutoffCoefficient M j =ᵐ[volume] fun x =>
      ψ x * ⟪e j,lpTranslation 2 x (pekarInteractionCutoffSmearing M hM)⟫_ℂ := by
  filter_upwards [Lp.coeFn_neg (hessianRieszProduct ψ (sobolev_memLp_three pekarCenteredMinimizer)
      (sharpFourierCutoff M (e j))),
    hessianRieszProduct_ae ψ (sobolev_memLp_three pekarCenteredMinimizer)
      (sharpFourierCutoff M (e j)),
    rieszSobolevOperator_sharpCutoff_ae M hM (e j)] with x hn hp hr
  change (-hessianRieszProduct ψ (sobolev_memLp_three pekarCenteredMinimizer)
    (sharpFourierCutoff M (e j))) x=_
  rw [hn,Pi.neg_apply,hp,hr,pekarTranslationMode_cutoff_inner_comm]
  dsimp only
  change -(ψ x*cutoffPacketPotential M hM (physicalFourierUnitary (e j)) x)=
    ψ x*⟪lpTranslation 2 x (physicalInverseNormCutoffSmearing
      (-dilationAmplitude (2*Real.pi)) M hM),e j⟫_ℂ
  rw [negativeCutoffSmearing_inner]
  ring

def pekarTranslationModeCoefficientBound : ℝ :=
  ‖hessianRieszProduct ψ (sobolev_memLp_three pekarCenteredMinimizer)‖

theorem pekarTranslationModeCoefficientBound_nonneg : 0≤pekarTranslationModeCoefficientBound :=
  norm_nonneg _

theorem pekarTranslationModeCutoffCoefficient_norm (M : ℝ) (j : Fin 3) :
    ‖pekarTranslationModeCutoffCoefficient M j‖≤pekarTranslationModeCoefficientBound := by
  unfold pekarTranslationModeCutoffCoefficient
  rw [norm_neg]
  have hcut : ‖sharpFourierCutoff M (e j)‖≤1 :=
    ((sharpFourierCutoff M).le_opNorm (e j)).trans (by
      rw [pekarTranslationMode_norm,mul_one]
      exact sharpFourierCutoff_norm_le M)
  exact ((hessianRieszProduct ψ (sobolev_memLp_three pekarCenteredMinimizer)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hcut
      (norm_nonneg (hessianRieszProduct ψ (sobolev_memLp_three pekarCenteredMinimizer)))).trans_eq
        (mul_one _))

theorem pekarTranslationVacuum_field_sum (Γ : PhononNumberFormGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f) Γ=0)
    (f : Spatial.Bosons.OneBoson) :
    ordinaryFieldHalfMap (pekarComplexTranslationProjection f) Γ=
      ∑ j : Fin 3,⟪e j,f⟫_ℂ • ordinaryFieldHalfMap (e j) Γ := by
  have he (j : Fin 3) : ordinaryAnnihilationHalfMap (e j) Γ=0 := by
    have h:=hΓ (e j)
    rw [pekarTranslationMode_projection] at h
    exact h
  simp only [ordinaryFieldHalfMap_eq_sum,hΓ,he,zero_add]
  change ordinaryCreationParameterMap Γ (pekarComplexTranslationProjection f)=_
  rw [pekarComplexTranslationProjection_sum,map_sum]
  simp only [map_smul,ordinaryCreationParameterMap_apply]

/-- Exact three-term expansion on the original electron–Fock carrier. -/
theorem pekarCutoffElectronFieldProduct_translation_sum (M : ℝ) (hM : 0<M)
    (Γ : PhononNumberFormGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f) Γ=0) :
    pekarCutoffElectronFieldProduct pekarComplexTranslationProjection M hM Γ=
      ∑ j : Fin 3,tensorEmbedding volume (pekarTranslationModeCutoffCoefficient M j)
        (ordinaryFieldHalfMap (e j) Γ) := by
  have hc : ∀ᵐ x ∂volume,∀ j : Fin 3,pekarTranslationModeCutoffCoefficient M j x=
      ψ x*⟪e j,lpTranslation 2 x (pekarInteractionCutoffSmearing M hM)⟫_ℂ :=
    Filter.eventually_all.mpr (fun j => pekarTranslationModeCutoffCoefficient_ae M hM j)
  have ht : ∀ᵐ x ∂volume,∀ j : Fin 3,
      tensorEmbedding volume (pekarTranslationModeCutoffCoefficient M j)
        (ordinaryFieldHalfMap (e j) Γ) x=
      (pekarTranslationModeCutoffCoefficient M j x) • ordinaryFieldHalfMap (e j) Γ :=
    Filter.eventually_all.mpr (fun j => tensorEmbedding_ae volume _ _)
  apply Lp.ext
  filter_upwards [electronFieldProduct_ae pekarComplexTranslationProjection 0
      (pekarInteractionCutoffSmearing M hM) ψ Γ,
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin 3=>tensorEmbedding volume
      (pekarTranslationModeCutoffCoefficient M j) (ordinaryFieldHalfMap (e j) Γ)),hc,ht]
      with x hf hs hc ht
  change (electronAnnihilationProduct pekarComplexTranslationProjection 0
      (pekarInteractionCutoffSmearing M hM) ψ Γ+
    electronCreationProduct pekarComplexTranslationProjection 0
      (pekarInteractionCutoffSmearing M hM) ψ Γ) x=_
  rw [hf,hs]
  simp only [transformedTranslatedSmearing,add_zero,Finset.sum_apply,ht,hc,
    pekarTranslationVacuum_field_sum Γ hΓ,Finset.smul_sum,mul_smul]

theorem pekarLocalizedSquareRootField_translation_sum {I : Type*}
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (y : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M) (Γ : PhononNumberFormGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f) Γ=0) :
    pekarLocalizedSquareRootField bF pekarComplexTranslationProjection R hR y 0 M hM Γ=
      ∑ j : Fin 3,tensorEmbedding volume
        (pekarLocalizedSquareRootOperator R hR y (pekarTranslationModeCutoffCoefficient M j))
        (ordinaryFieldHalfMap (e j) Γ) := by
  change electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
    (pekarCutoffElectronFieldProduct pekarComplexTranslationProjection M hM Γ)=_
  rw [pekarCutoffElectronFieldProduct_translation_sum M hM Γ hΓ,map_sum]
  simp only [electronOperatorAmplification_tensor]

end Spatial
