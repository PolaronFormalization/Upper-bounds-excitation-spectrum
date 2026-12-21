import ExcitationUpperBound.Trial.Translation.TranslationModeCrossCoefficient
import ExcitationUpperBound.Trial.EnergyCoefficientBounds
import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments

/-! The odd Gaussian reference for the translation-mode cross energy.
Its cancellation is a complex identity and needs no reality assumption
on the reduced-inverse matrix coefficient. -/

noncomputable section
set_option maxHeartbeats 600000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace BigOperators
variable {I : Type*} [Countable I]
local notation "e" => fun j : Fin 3 => pekarHessianComplexBasis (Sum.inl j)

theorem pekarFieldDirectionalDerivative_neg (y : Spatial.EuclideanSpace3) :
    pekarFieldDirectionalDerivative (-y)=-pekarFieldDirectionalDerivative y := by
  simp only [pekarFieldDirectionalDerivative,PiLp.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem pekarRelativeField_physical_first_remainder {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖pekarRelativeField α P y-pekarFieldDirectionalDerivative y‖≤
      pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*α⁻¹*‖y‖ := by
  rw [pekarRelativeField_real_imaginary]
  have he : hessianRealFieldInclusion (pekarRealTranslationDifference y)-
      Complex.I • hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y)-
      pekarFieldDirectionalDerivative y=
    hessianRealFieldInclusion (pekarRealTranslationDifference y-
      ∑ j : Fin 3,y j • pekarFieldOrdinaryWordL2 [j])-
      Complex.I • hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y) := by
    simp only [pekarFieldDirectionalDerivative,pekarDerivativeField,map_sub,map_sum,map_smul]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_hessianRealFieldInclusion,norm_smul,Complex.norm_I,one_mul,
    norm_hessianRealFieldInclusion]
  exact (add_le_add (pekarRealTranslationDifference_first_remainder y)
    (pekarMomentumTranslationDifference_physical_norm hα P y hP)).trans_eq
      (by rw [div_eq_mul_inv];ring)

def pekarTranslationCrossGaussianReference (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) : ℂ :=
  (α:ℂ)*(Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
    ∑ j : Fin 3,⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ*
      pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j 0

theorem pekarTranslationCrossGaussianReference_odd
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    pekarTranslationCrossGaussianReference bF α R hR L hL M Γ (-y)=
      -pekarTranslationCrossGaussianReference bF α R hR L hL M Γ y := by
  simp only [pekarTranslationCrossGaussianReference,norm_neg,pekarFieldDirectionalDerivative_neg,
    inner_neg_right,neg_mul,Finset.sum_neg_distrib,mul_neg]

theorem pekarTranslationCrossGaussianReference_integral
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) :
    (∫ y,pekarTranslationCrossGaussianReference bF α R hR L hL M Γ y)=0 := by
  have h := integral_neg_eq_self
    (pekarTranslationCrossGaussianReference bF α R hR L hL M Γ) volume
  simp_rw [pekarTranslationCrossGaussianReference_odd] at h
  rw [integral_neg] at h
  apply Complex.ext
  · have hr:=congrArg Complex.re h
    simp only [Complex.neg_re] at hr
    change _=0
    linarith
  · have hi:=congrArg Complex.im h
    simp only [Complex.neg_im] at hi
    change _=0
    linarith

def pekarTranslationCrossGaussianBound : ℝ :=
  3*pekarDerivativeNormSum 1 []*pekarTranslationCrossCoefficientBound

theorem pekarTranslationCrossGaussianBound_nonneg : 0≤pekarTranslationCrossGaussianBound := by
  unfold pekarTranslationCrossGaussianBound
  positivity [pekarDerivativeNormSum_nonneg 1 [],pekarTranslationCrossCoefficientBound_nonneg]

theorem pekarTranslationCrossGaussianReference_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    {α : ℝ} (hα : 0≤α) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslationCrossGaussianReference bF α R hR L hL M Γ y‖≤
      pekarTranslationCrossGaussianBound*α*‖y‖*
        Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*‖numberGraphToFormGraph Γ‖^2 := by
  have hmode (j : Fin 3) : ‖⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ‖≤
      pekarDerivativeNormSum 1 []*‖y‖ := by
    exact (norm_inner_le_norm _ _).trans (by
      rw [pekarTranslationMode_norm,one_mul]
      exact pekarFieldDirectionalDerivative_norm y)
  have hs : ‖∑ j : Fin 3,⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ*
      pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j 0‖≤
      3*(pekarDerivativeNormSum 1 []*‖y‖)*
        (pekarTranslationCrossCoefficientBound*‖numberGraphToFormGraph Γ‖^2) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : Fin 3,(pekarDerivativeNormSum 1 []*‖y‖)*
          (pekarTranslationCrossCoefficientBound*‖numberGraphToFormGraph Γ‖^2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hmode j)
          (pekarTranslationModeCrossCoefficient_norm bF R hR hR1 L hL M Γ j 0)
          (norm_nonneg _) (by positivity [pekarDerivativeNormSum_nonneg 1 []])
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [pekarTranslationCrossGaussianReference,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hα,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hα (Real.exp_pos _).le)).trans_eq
    (by unfold pekarTranslationCrossGaussianBound;ring)

theorem pekarTranslationCrossGaussianReference_continuous
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ) (Γ : PhononNumberGraph) :
    Continuous (pekarTranslationCrossGaussianReference bF α R hR L hL M Γ) := by
  unfold pekarTranslationCrossGaussianReference pekarFieldDirectionalDerivative
  fun_prop

theorem pekarTranslationCrossGaussianReference_integrable
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    {α : ℝ} (hα : 0<α) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (Γ : PhononNumberGraph) :
    Integrable (pekarTranslationCrossGaussianReference bF α R hR L hL M Γ) := by
  apply (gaussian_dominated_integrable_and_integral_bound
    (pekarTranslationCrossGaussianReference bF α R hR L hL M Γ)
    (pekarTranslationCrossGaussianReference_continuous bF α R hR L hL M Γ).aestronglyMeasurable
    1 pekarGaussianCoefficient_pos hα (C:=pekarTranslationCrossGaussianBound*α*
      ‖numberGraphToFormGraph Γ‖^2) ?_).1
  exact Filter.Eventually.of_forall (fun y =>
    (pekarTranslationCrossGaussianReference_norm bF hα.le R hR hR1 L hL M Γ y).trans_eq
      (by rw [pow_one];ring))

end Spatial
