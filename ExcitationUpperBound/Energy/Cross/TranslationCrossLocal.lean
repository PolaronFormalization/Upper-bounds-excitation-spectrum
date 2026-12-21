import ExcitationUpperBound.Energy.Cross.TranslationCrossVacuum
import ExcitationUpperBound.Trial.FrozenEnergyScale

/-! The translation-mode mixed kernel differs locally from its odd
Gaussian reference by a uniform O(α⁻¹) rescaled Gaussian density. -/

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace BigOperators
variable {I : Type*} [Countable I]
local notation "e" => fun j : Fin 3 => pekarHessianComplexBasis (Sum.inl j)

theorem pekarTranslationCross_displacement_norm {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (j : Fin 3) :
    ‖⟪e j,-((α:ℂ) • pekarRelativeField α P (-y))⟫_ℂ‖≤
      α*pekarRelativeFieldLocalConstant*‖y‖ := by
  have hα0 : 0≤α := le_trans zero_le_one hα
  apply (norm_inner_le_norm _ _).trans
  rw [pekarTranslationMode_norm,one_mul,norm_neg,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg hα0]
  exact (mul_le_mul_of_nonneg_left (pekarRelativeField_physical_norm hα P (-y) hP) hα0).trans_eq
    (by rw [norm_neg];ring)

theorem pekarTranslationCross_displacement_remainder {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (j : Fin 3) :
    ‖⟪e j,-((α:ℂ) • pekarRelativeField α P (-y))⟫_ℂ-
      (α:ℂ)*⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ‖≤
      α*pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*‖y‖ := by
  rw [←inner_smul_right,←inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  rw [pekarTranslationMode_norm,one_mul]
  have he : -((α:ℂ) • pekarRelativeField α P (-y))-
      (α:ℂ) • pekarFieldDirectionalDerivative y=
      -((α:ℂ) • (pekarRelativeField α P (-y)-pekarFieldDirectionalDerivative (-y))) := by
    rw [pekarFieldDirectionalDerivative_neg]
    module
  rw [he,norm_neg,norm_smul,Complex.norm_real,Real.norm_of_nonneg hα.le]
  exact (mul_le_mul_of_nonneg_left
    (pekarRelativeField_physical_first_remainder hα P (-y) hP) hα.le).trans_eq
      (by rw [norm_neg];field_simp <;>ring)

theorem pekarTranslationCross_linear_norm {α : ℝ} (hα : 0≤α)
    (y : Spatial.EuclideanSpace3) (j : Fin 3) :
    ‖(α:ℂ)*⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ‖≤
      α*pekarDerivativeNormSum 1 []*‖y‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hα]
  have hi : ‖⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ‖≤pekarDerivativeNormSum 1 []*‖y‖ :=
    (norm_inner_le_norm _ _).trans (by
      rw [pekarTranslationMode_norm,one_mul]
      exact pekarFieldDirectionalDerivative_norm y)
  exact (mul_le_mul_of_nonneg_left hi hα).trans_eq (by ring)

def pekarTranslationCrossErrorPolynomial (α : ℝ) (y : Spatial.EuclideanSpace3) : ℝ :=
  3*(α*pekarRelativeFieldLocalConstant*‖y‖*pekarTranslationCrossVacuumBound*
      pekarLocalWeylErrorPolynomial α y+
    (α*pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*‖y‖)*
      pekarTranslationCrossCoefficientBound+
    α*pekarDerivativeNormSum 1 []*‖y‖*(3*pekarTranslationCrossCoefficientBound*‖y‖))

theorem pekarTranslationCrossErrorPolynomial_nonneg {α : ℝ} (hα : 0≤α) (y : Spatial.EuclideanSpace3) :
    0≤pekarTranslationCrossErrorPolynomial α y := by
  unfold pekarTranslationCrossErrorPolynomial
  positivity [pekarRelativeFieldLocalConstant_nonneg,pekarTranslationCrossVacuumBound_nonneg,
    pekarLocalWeylErrorPolynomial_nonneg hα y,pekarDerivativeNormSum_nonneg 2 [],
    pekarDerivativeNormSum_nonneg 1 [],pekarMomentumTranslationNormConstant_nonneg,
    pekarTranslationCrossCoefficientBound_nonneg]

theorem pekarTranslationCross_mode_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    {α : ℝ} (hα : 1≤α) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (Γ : PhononNumberGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f)
      (numberGraphToFormGraph Γ)=0)
    (j : Fin 3) (y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖⟪e j,-((α:ℂ) • pekarRelativeField α P (-y))⟫_ℂ*
        pekarTranslationCrossWeylCoefficient bF α P R hR L hL M Γ j y-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ((α:ℂ)*⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ)*
          pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j 0‖≤
      (pekarTranslationCrossErrorPolynomial α y/3)*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖numberGraphToFormGraph Γ‖^2 := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let c:=⟪e j,-((α:ℂ) • pekarRelativeField α P (-y))⟫_ℂ
  let d:=(α:ℂ)*⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ
  let W:=pekarTranslationCrossWeylCoefficient bF α P R hR L hL M Γ j y
  let B:=pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y
  let B0:=pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j 0
  let G:=Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)
  let E:=Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)
  let N:=‖numberGraphToFormGraph Γ‖^2
  have hG : 0≤G := (Real.exp_pos _).le
  have hE : 0≤E := (Real.exp_pos _).le
  have hGE : G≤E := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg pekarGaussianCoefficient_pos.le (sq_nonneg α))
      (sq_nonneg ‖y‖)]
  have hc : ‖c‖≤α*pekarRelativeFieldLocalConstant*‖y‖ :=
    pekarTranslationCross_displacement_norm hα P y hP j
  have hcd : ‖c-d‖≤α*pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*‖y‖ :=
    pekarTranslationCross_displacement_remainder hα0 P y hP j
  have hd : ‖d‖≤α*pekarDerivativeNormSum 1 []*‖y‖ := pekarTranslationCross_linear_norm hα0.le y j
  have hW : ‖W-(G:ℂ)*B‖≤pekarTranslationCrossVacuumBound*pekarLocalWeylErrorPolynomial α y*E*N :=
    pekarTranslationCrossWeylCoefficient_gaussian_error bF hα0 P R hR L hL M Γ hΓ j y hP hy
  have hB : ‖B‖≤pekarTranslationCrossCoefficientBound*N :=
    pekarTranslationModeCrossCoefficient_norm bF R hR hR1 L hL M Γ j y
  have hBdiff : ‖B-B0‖≤3*pekarTranslationCrossCoefficientBound*‖y‖*N :=
    pekarTranslationModeCrossCoefficient_sub_zero bF R hR hR1 L hL M Γ j y
  have h1 : ‖c*(W-(G:ℂ)*B)‖≤
      (α*pekarRelativeFieldLocalConstant*‖y‖*pekarTranslationCrossVacuumBound*
        pekarLocalWeylErrorPolynomial α y)*E*N := by
    rw [norm_mul]
    exact (mul_le_mul hc hW (norm_nonneg _) (by positivity [pekarRelativeFieldLocalConstant_nonneg])).trans_eq
      (by ring)
  have h2 : ‖(c-d)*(G:ℂ)*B‖≤
      ((α*pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*‖y‖)*
        pekarTranslationCrossCoefficientBound)*E*N := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hG]
    have hg:=mul_le_mul hcd hGE hG (by positivity [pekarDerivativeNormSum_nonneg 2 [],
      pekarMomentumTranslationNormConstant_nonneg])
    exact (mul_le_mul hg hB (norm_nonneg _) (by positivity [pekarDerivativeNormSum_nonneg 2 [],
      pekarMomentumTranslationNormConstant_nonneg])).trans_eq (by ring)
  have h3 : ‖d*(G:ℂ)*(B-B0)‖≤
      (α*pekarDerivativeNormSum 1 []*‖y‖*(3*pekarTranslationCrossCoefficientBound*‖y‖))*E*N := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hG]
    have hg:=mul_le_mul hd hGE hG (by positivity [pekarDerivativeNormSum_nonneg 1 []])
    exact (mul_le_mul hg hBdiff (norm_nonneg _) (by positivity [pekarDerivativeNormSum_nonneg 1 []])).trans_eq
      (by ring)
  change ‖c*W-(G:ℂ)*d*B0‖≤_
  have he : c*W-(G:ℂ)*d*B0=c*(W-(G:ℂ)*B)+(c-d)*(G:ℂ)*B+d*(G:ℂ)*(B-B0) := by ring
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq
      (by dsimp only [pekarTranslationCrossErrorPolynomial,E,N];ring))

theorem pekarFrozenCrossFieldKernel_translation_local_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    {α : ℝ} (hα : 1≤α) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph)
    (hΓ : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f)
      (numberGraphToFormGraph Γ)=0)
    (y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖pekarFrozenCrossFieldKernel bF pekarComplexTranslationProjection α P R hR L hL M hM Γ y-
      pekarTranslationCrossGaussianReference bF α R hR L hL M Γ y‖≤
      pekarTranslationCrossErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖numberGraphToFormGraph Γ‖^2 := by
  have href : pekarTranslationCrossGaussianReference bF α R hR L hL M Γ y=
      ∑ j : Fin 3,(Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ((α:ℂ)*⟪e j,pekarFieldDirectionalDerivative y⟫_ℂ)*
          pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j 0 := by
    unfold pekarTranslationCrossGaussianReference
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pekarFrozenCrossFieldKernel_translation_sum bF α P R hR L hL M hM Γ hΓ,href,
    ←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    pekarTranslationCross_mode_error bF hα P R hR hR1 L hL M Γ hΓ j y hP hy)
  exact hs.trans_eq (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)

def pekarTranslationCrossScaleConstant : ℝ :=
  3*(pekarRelativeFieldLocalConstant*pekarTranslationCrossVacuumBound*pekarLocalWeylScaleConstant+
    (pekarDerivativeNormSum 2 []+pekarMomentumTranslationNormConstant+
      3*pekarDerivativeNormSum 1 [])*pekarTranslationCrossCoefficientBound)

theorem pekarTranslationCrossScaleConstant_nonneg : 0≤pekarTranslationCrossScaleConstant := by
  unfold pekarTranslationCrossScaleConstant
  positivity [pekarRelativeFieldLocalConstant_nonneg,pekarTranslationCrossVacuumBound_nonneg,
    pekarLocalWeylScaleConstant_nonneg,pekarDerivativeNormSum_nonneg 2 [],
    pekarDerivativeNormSum_nonneg 1 [],pekarMomentumTranslationNormConstant_nonneg,
    pekarTranslationCrossCoefficientBound_nonneg]

theorem pekarTranslationCrossErrorPolynomial_scale {α : ℝ} (hα : 1≤α) (y : Spatial.EuclideanSpace3) :
    pekarTranslationCrossErrorPolynomial α y≤pekarTranslationCrossScaleConstant*α⁻¹*(1+α*‖y‖)^5 := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let x:=α*‖y‖
  let X:=1+x
  let s:=α⁻¹
  have hx : 0≤x := mul_nonneg hα0.le (norm_nonneg y)
  have hs : 0≤s := inv_nonneg.mpr hα0.le
  have hx1 : x≤X^5 := by simpa only [pow_one] using radial_power_le_shifted_power hx (show 1≤5 by omega)
  have hx2 : x^2≤X^5 := radial_power_le_shifted_power hx (show 2≤5 by omega)
  have hxX : x*X^4≤X^5 := by
    calc
      _ ≤ X*X^4 := mul_le_mul_of_nonneg_right (by dsimp only [X];linarith) (pow_nonneg (by dsimp only [X];linarith) 4)
      _ = _ := by ring
  have hQ:=pekarLocalWeylErrorPolynomial_scale hα y
  have h1 : α*pekarRelativeFieldLocalConstant*‖y‖*pekarTranslationCrossVacuumBound*
      pekarLocalWeylErrorPolynomial α y≤
      (pekarRelativeFieldLocalConstant*pekarTranslationCrossVacuumBound*pekarLocalWeylScaleConstant)*s*X^5 := by
    have hq:=mul_le_mul_of_nonneg_left hQ (show 0≤α*pekarRelativeFieldLocalConstant*‖y‖*
      pekarTranslationCrossVacuumBound by positivity [pekarRelativeFieldLocalConstant_nonneg,
        pekarTranslationCrossVacuumBound_nonneg])
    have ht:=mul_le_mul_of_nonneg_left hxX (show 0≤pekarRelativeFieldLocalConstant*
      pekarTranslationCrossVacuumBound*pekarLocalWeylScaleConstant*s by positivity
        [pekarRelativeFieldLocalConstant_nonneg,pekarTranslationCrossVacuumBound_nonneg,
          pekarLocalWeylScaleConstant_nonneg])
    change _≤pekarRelativeFieldLocalConstant*pekarTranslationCrossVacuumBound*
      pekarLocalWeylScaleConstant*s*X^5
    dsimp only [x,X,s] at hq ht ⊢
    nlinarith only [hq,ht]
  have h2 : (α*pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*‖y‖)*
      pekarTranslationCrossCoefficientBound≤
      ((pekarDerivativeNormSum 2 []+pekarMomentumTranslationNormConstant)*
        pekarTranslationCrossCoefficientBound)*s*X^5 := by
    have ha:=mul_le_mul_of_nonneg_left hx2 (show 0≤pekarDerivativeNormSum 2 []*
      pekarTranslationCrossCoefficientBound*s by positivity [pekarDerivativeNormSum_nonneg 2 [],
        pekarTranslationCrossCoefficientBound_nonneg])
    have hb:=mul_le_mul_of_nonneg_left hx1 (show 0≤pekarMomentumTranslationNormConstant*
      pekarTranslationCrossCoefficientBound*s by positivity [pekarMomentumTranslationNormConstant_nonneg,
        pekarTranslationCrossCoefficientBound_nonneg])
    have he : (α*pekarDerivativeNormSum 2 []*‖y‖^2+pekarMomentumTranslationNormConstant*‖y‖)*
        pekarTranslationCrossCoefficientBound=
      pekarDerivativeNormSum 2 []*pekarTranslationCrossCoefficientBound*s*x^2+
        pekarMomentumTranslationNormConstant*pekarTranslationCrossCoefficientBound*s*x := by
      dsimp only [s,x];field_simp <;>ring
    rw [he]
    nlinarith only [ha,hb]
  have h3 : α*pekarDerivativeNormSum 1 []*‖y‖*(3*pekarTranslationCrossCoefficientBound*‖y‖)≤
      (3*pekarDerivativeNormSum 1 []*pekarTranslationCrossCoefficientBound)*s*X^5 := by
    have ht:=mul_le_mul_of_nonneg_left hx2 (show 0≤3*pekarDerivativeNormSum 1 []*
      pekarTranslationCrossCoefficientBound*s by positivity [pekarDerivativeNormSum_nonneg 1 [],
        pekarTranslationCrossCoefficientBound_nonneg])
    convert! ht using 1 <;> dsimp only [s,x] <;>field_simp <;>ring
  change _≤pekarTranslationCrossScaleConstant*s*X^5
  unfold pekarTranslationCrossErrorPolynomial pekarTranslationCrossScaleConstant
  nlinarith only [h1,h2,h3]

def pekarSelectedTranslationCrossLocalConstant (n : ℕ) : ℝ :=
  pekarTranslationCrossScaleConstant*(pekarSelectedNumberHalfConstant n)^2

theorem pekarSelectedTranslationCrossLocalConstant_nonneg (n : ℕ) :
    0≤pekarSelectedTranslationCrossLocalConstant n :=
  mul_nonneg pekarTranslationCrossScaleConstant_nonneg (sq_nonneg _)

/-- Actual selected squeezed family: the remaining zero-mode kernel has
an additional full inverse power of α after its odd Gaussian is removed. -/
theorem pekarSelectedTranslationCross_local_bound
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (n : ℕ) {α : ℝ} (hα : 1≤α)
    (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1)→ℂ)
    (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (M : ℝ) (hM : 0<M) (y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖pekarFrozenCrossFieldKernel bF pekarComplexTranslationProjection α P R hR
        α (lt_of_lt_of_le zero_lt_one hα) M hM (a.numberTrialMap v) y-
      pekarTranslationCrossGaussianReference bF α R hR
        α (lt_of_lt_of_le zero_lt_one hα) M (a.numberTrialMap v) y‖≤
      pekarSelectedTranslationCrossLocalConstant n*α⁻¹*
        scaledGaussianEnvelope 5 (pekarGaussianCoefficient/2) α y*‖a.physicalVector v‖^2 := by
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hvac : ∀ f : Spatial.Bosons.OneBoson,ordinaryAnnihilationHalfMap (pekarComplexTranslationProjection f)
      (numberGraphToFormGraph (a.numberTrialMap v))=0 := by
    intro f
    rw [hform]
    exact (a.trialMap_vacuum v).annihilation_eq_zero_of_orthogonal a.basis (a.trialMap v) _
      (fun i => pekarComplexTranslationProjection_orthogonal_of_derivatives _ _
        (a.basis_derivative_orthogonal i))
  have h:=pekarFrozenCrossFieldKernel_translation_local_error bF hα P R hR hR1
    α (lt_of_lt_of_le zero_lt_one hα) M hM (a.numberTrialMap v) hvac y hP hy
  rw [hform] at h
  have hn : ‖a.trialMap v‖^2≤(pekarSelectedNumberHalfConstant n)^2*‖a.physicalVector v‖^2 := by
    have ht:=pow_le_pow_left₀ (norm_nonneg _) (a.trialMap_numberHalf_norm_le v) 2
    simpa only [mul_pow,pekarSelectedNumberHalfConstant] using ht
  exact h.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (pekarTranslationCrossErrorPolynomial_scale hα y) (Real.exp_pos _).le)
    hn (sq_nonneg _) (by positivity [pekarTranslationCrossScaleConstant_nonneg])).trans_eq
      (by unfold pekarSelectedTranslationCrossLocalConstant scaledGaussianEnvelope;ring))

end Spatial
