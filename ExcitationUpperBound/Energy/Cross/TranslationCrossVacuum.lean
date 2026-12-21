import ExcitationUpperBound.Energy.Cross.TranslationCrossGaussian
import ExcitationUpperBound.Trial.Electron.ElectronVacuumFieldPairing
import ExcitationUpperBound.Energy.Cross.CrossFieldFreezing

/-! Exact translation-mode contraction in the frozen mixed kernel and
its Gaussian replacement. Every coefficient is an actual scalar
electron matrix element of the original correction. -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace BigOperators ComplexConjugate
variable {I : Type*} [Countable I]
local notation "e" => fun j : Fin 3 => pekarHessianComplexBasis (Sum.inl j)
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

def pekarTranslationCrossWeylCoefficient (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (M : ℝ) (Γ : PhononNumberGraph) (j : Fin 3) (y : Spatial.EuclideanSpace3) : ℂ :=
  electronUnitaryPairing (Spatial.Bosons.weylUnitary (-((α:ℂ) • pekarRelativeField α P (-y))))
    (tensorEmbedding volume
      (pekarLocalizedSquareRootOperator R hR (-y) (pekarTranslationModeCutoffCoefficient M j))
      (numberDomainEmbedding 1 zero_le_one Γ)) (pekarSquareRootResponse bF L hL Γ)

theorem pekarFrozenCrossFieldKernel_translation_sum
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f)
      (numberGraphToFormGraph Γ)=0) (y : Spatial.EuclideanSpace3) :
    pekarFrozenCrossFieldKernel bF pekarComplexTranslationProjection α P R hR L hL M hM Γ y=
      ∑ j : Fin 3,⟪e j,-((α:ℂ) • pekarRelativeField α P (-y))⟫_ℂ*
        pekarTranslationCrossWeylCoefficient bF α P R hR L hL M Γ j y := by
  rw [pekarFrozenCrossFieldKernel,electronUnitaryPairing_symm_conj,
    weylUnitary_symm_eq_negative,
    pekarLocalizedSquareRootField_translation_sum bF R hR (-y) M hM _ hΓ]
  change ⟪∑ j : Fin 3,_,_⟫_ℂ=_
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  have hj : ordinaryAnnihilationHalfMap (e j) (numberGraphToFormGraph Γ)=0 := by
    have h:=hΓ (e j)
    rw [pekarTranslationMode_projection] at h
    exact h
  have hP0 : pekarComplexInternalProjection (e j)=0 := by
    have h:=pekarComplexInternalProjection_translation_direction (1:ℂ) (e j)
    simpa only [one_smul,pekarTranslationMode_projection] using h
  have hU := pekarSquareRootResponseSection_vacuum_ae bF L hL (e j) hP0 Γ hj
  have h := electronVacuumField_left_pairing (e j)
    (-((α:ℂ) • pekarRelativeField α P (-y)))
    (pekarLocalizedSquareRootOperator R hR (-y) (pekarTranslationModeCutoffCoefficient M j))
    (numberGraphToFormGraph Γ) (pekarSquareRootResponseSection bF L hL Γ) hj hU
  rw [pekarSquareRootResponseSection_ambient,numberGraphToFormGraph_embedding] at h
  exact h

def pekarTranslationCrossVacuumBound : ℝ :=
  Real.sqrt pekarResponseTraceBound*‖S‖*pekarTranslationModeCoefficientBound

theorem pekarTranslationCrossVacuumBound_nonneg : 0≤pekarTranslationCrossVacuumBound := by
  unfold pekarTranslationCrossVacuumBound
  positivity [pekarTranslationModeCoefficientBound_nonneg]

theorem pekarTranslationCrossWeylCoefficient_gaussian_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    {α : ℝ} (hα : 0<α) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (Γ : PhononNumberGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f)
      (numberGraphToFormGraph Γ)=0)
    (j : Fin 3) (y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖pekarTranslationCrossWeylCoefficient bF α P R hR L hL M Γ j y-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y‖≤
      pekarTranslationCrossVacuumBound*pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖numberGraphToFormGraph Γ‖^2 := by
  let q:=pekarLocalizedSquareRootOperator R hR (-y) (pekarTranslationModeCutoffCoefficient M j)
  let f:=(α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P (-y))
  let U:=pekarSquareRootResponseSection bF L hL Γ
  let V:=tensorEmbedding volume q (numberGraphToFormGraph Γ)
  have hf : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0 := by
    have h:=hΓ ((α:ℂ) • pekarRelativeField α P (-y))
    rwa [map_smul] at h
  have hU : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (U x)=0 :=
    pekarSquareRootResponseSection_vacuum_ae bF L hL f
      (pekarComplexInternalProjection_translation_direction _ _) Γ hf
  have hV : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (V x)=0 :=
    tensorEmbedding_vacuum_ae q f _ hf
  have h:=pekarElectronInverseWeyl_local_gaussian_error U V hα P (-y) hP
    (by simpa only [norm_neg] using hy) hU hV
  have hEU : (emb).compLpL 2 volume U=pekarSquareRootResponse bF L hL Γ :=
    pekarSquareRootResponseSection_ambient bF L hL Γ
  have hEV : (emb).compLpL 2 volume V=
      tensorEmbedding volume q (numberDomainEmbedding 1 zero_le_one Γ) := by
    rw [tensorEmbedding_number_ambient,numberGraphToFormGraph_embedding]
  have hUbound : ‖(emb).compLpL 2 volume U‖≤
      Real.sqrt pekarResponseTraceBound*‖numberGraphToFormGraph Γ‖ := by
    rw [hEU]
    exact pekarCorrectionSquareRootField_norm bF L hL Γ
  have hVbound : ‖V‖≤(‖S‖*pekarTranslationModeCoefficientBound)*‖numberGraphToFormGraph Γ‖ := by
    dsimp only [V]
    rw [tensorEmbedding_apply,simpleTensor_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (pekarLocalizedSquareRootOperator_apply_norm R hR (-y) _).trans
      (mul_le_mul_of_nonneg_left (pekarTranslationModeCutoffCoefficient_norm M j) (norm_nonneg S))
  rw [hEU,hEV] at h
  have hcoeff : ⟪tensorEmbedding volume q (numberDomainEmbedding 1 zero_le_one Γ),
      pekarSquareRootResponse bF L hL Γ⟫_ℂ=
      pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y :=
    (pekarTranslationModeCrossCoefficient_squareRoot bF R hR L hL M Γ j y).symm
  rw [hcoeff] at h
  change ‖pekarTranslationCrossWeylCoefficient bF α P R hR L hL M Γ j y-
    (Real.exp (-pekarGaussianCoefficient*α^2*‖-y‖^2):ℂ)*
      pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y‖≤_ at h
  have hQ : pekarLocalWeylErrorPolynomial α (-y)=pekarLocalWeylErrorPolynomial α y := by
    simp only [pekarLocalWeylErrorPolynomial,norm_neg]
  rw [hQ,norm_neg] at h
  rw [hEU] at hUbound
  exact h.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hUbound
      (mul_nonneg (pekarLocalWeylErrorPolynomial_nonneg hα.le y) (Real.exp_pos _).le))
    hVbound (norm_nonneg V) (by positivity [pekarLocalWeylErrorPolynomial_nonneg hα.le y])).trans_eq
      (by unfold pekarTranslationCrossVacuumBound;ring))

end Spatial
