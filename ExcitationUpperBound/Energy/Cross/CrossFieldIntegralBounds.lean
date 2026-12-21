import ExcitationUpperBound.Energy.Cross.CrossInternalExterior
import ExcitationUpperBound.Energy.Cross.CrossTranslationEstimates
import ExcitationUpperBound.Energy.Cross.CrossFieldIdentity
import ExcitationUpperBound.Analysis.HolderExponentChoice

/-! Integrating the physical mixed field kernels. The internal term gives
exactly one quarter of the cutoff response form; the translation term
has no leading contribution by its proved odd Gaussian identity. -/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

theorem pekarSelectedCrossInternal_integral_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),α≤M → ∀ P : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖(∫ y,pekarCrossFieldKernel b bF pekarComplexInternalProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y)-
        ((pekarGaussianNormalization/α^3:ℝ):ℂ)*
          (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v):ℝ):ℂ)‖≤
        C*α^(-3-((1-(1:ℝ)/(r:ℝ))*q)/2)*‖a.physicalVector v‖^2 := by
  obtain ⟨d,hd,C,hC,hlocal⟩ := pekarSelectedCrossInternal_local_bound (I:=I) b n r hr hq hq1
  obtain ⟨e,he,T,hT,hTint,hexterior⟩ := pekarSelectedCrossInternal_exterior_bound (I:=I) b n
  have ht1 : (1-(1:ℝ)/(r:ℝ))*q≤1 :=
    (mul_le_mul (sub_le_self 1 (by positivity)) hq1.le hq zero_le_one).trans_eq (one_mul _)
  obtain ⟨K,hK,hbound⟩ := gaussian_local_exterior_integral_bound 6 (ρ:=pekarTranslationVacuumRadius)
    hd he hC (ht1.trans (by norm_num)) T hT hTint
  refine ⟨K,hK,?_⟩
  intro bF α hα ε η a v M hM hαM P hP
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have h := hbound α hα (‖a.physicalVector v‖^2) (sq_nonneg _) (fun y =>
    pekarCrossFieldKernel b bF pekarComplexInternalProjection α P α hα0 α hα0 M hM (a.numberTrialMap v) y-
      pekarCrossInternalGaussianReference α α (a.numberTrialMap v) y)
    (fun y hy => hlocal bF α hα ε η a v M hM hαM P y hP hy)
    (fun y hy => hexterior bF α hα ε η a v M hM (hα.trans hαM) P y hy)
  rw [integral_sub (pekarCrossFieldKernel_integrable b bF pekarComplexInternalProjection
    α P α hα0 α hα0 M hM _) (pekarCrossInternalGaussianReference_integrable hα0 α _),
    pekarCrossInternalGaussianReference_integral hα0] at h
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  simpa only [hform] using h

theorem pekarSelectedCrossTranslation_integral_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),1≤M → ∀ P : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖∫ y,pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y‖≤
        C*α^(-3-((1-(1:ℝ)/(r:ℝ))*q)/2)*‖a.physicalVector v‖^2 := by
  obtain ⟨d,hd,C,hC,hlocal⟩ := pekarSelectedCrossTranslation_local_bound (I:=I) b n r hr hq hq1
  obtain ⟨e,he,T,hT,hTint,hexterior⟩ := pekarSelectedCrossTranslation_exterior_bound (I:=I) b n
  have ht1 : (1-(1:ℝ)/(r:ℝ))*q≤1 :=
    (mul_le_mul (sub_le_self 1 (by positivity)) hq1.le hq zero_le_one).trans_eq (one_mul _)
  obtain ⟨K,hK,hbound⟩ := gaussian_local_exterior_integral_bound 6 (ρ:=pekarTranslationVacuumRadius)
    hd he hC (ht1.trans (by norm_num)) T hT hTint
  refine ⟨K,hK,?_⟩
  intro bF α hα ε η a v M hM hM1 P hP
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have h := hbound α hα (‖a.physicalVector v‖^2) (sq_nonneg _) (fun y =>
    pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P α hα0 α hα0 M hM (a.numberTrialMap v) y-
      pekarTranslationCrossGaussianReference bF α α hα0 α hα0 M (a.numberTrialMap v) y)
    (fun y hy => hlocal bF α hα ε η a v M hM hM1 P y hP hy)
    (fun y hy => hexterior bF α hα ε η a v M hM hM1 P y hy)
  rw [integral_sub (pekarCrossFieldKernel_integrable b bF pekarComplexTranslationProjection
    α P α hα0 α hα0 M hM _) (pekarTranslationCrossGaussianReference_integrable bF hα0 α hα0 hα α hα0 M _),
    pekarTranslationCrossGaussianReference_integral,sub_zero] at h
  exact h

/-- Both projected field branches have been integrated for the actual
physical kernel, uniformly in the auxiliary cutoff M≥α. -/
theorem pekarSelectedProjectedCrossField_integral_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),α≤M → ∀ P : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖(∫ y,pekarCrossFieldKernel b bF pekarComplexInternalProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y)+
        (∫ y,pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y)-
        ((pekarGaussianNormalization/α^3:ℝ):ℂ)*
          (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v):ℝ):ℂ)‖≤
        C*α^(-7/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨r,hr,q,hq,hq1,hgain⟩ := exists_integer_gaussian_interpolation_exponent hσ
  obtain ⟨C,hC,hint⟩ := pekarSelectedCrossInternal_integral_bound (I:=I) b n r hr hq hq1
  obtain ⟨D,hD,hzero⟩ := pekarSelectedCrossTranslation_integral_bound (I:=I) b n r hr hq hq1
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro bF α hα ε η a v M hM hαM P hP
  have h1 := hint bF α hα ε η a v M hM hαM P hP
  have h2 := hzero bF α hα ε η a v M hM (hα.trans hαM) P hP
  have hpower : α^(-3-((1-(1:ℝ)/(r:ℝ))*q)/2)≤α^(-7/2+σ) :=
    Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  rw [show ∀ x y z : ℂ,x+y-z=(x-z)+y by intros;ring]
  apply ((norm_add_le _ _).trans (add_le_add h1 h2)).trans
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (add_nonneg hC hD))
    (sq_nonneg ‖a.physicalVector v‖)
  convert h using 1 <;> ring

end Spatial
