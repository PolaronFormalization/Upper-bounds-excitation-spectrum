import ExcitationUpperBound.Energy.Correction.CorrectionEnergyLocal
import ExcitationUpperBound.Energy.Correction.CorrectionEnergyExterior
import ExcitationUpperBound.Analysis.HolderExponentChoice

/-! Integration of the entire original correction energy, including its
singular interaction, with the required matched-cutoff error exponent. -/
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

theorem pekarCorrectionResponseGaussian_complex (α L : ℝ) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) :
    (pekarCorrectionResponseGaussian α L Γ y:ℂ)=pekarCrossInternalGaussianReference α L Γ y := by
  simp only [pekarCorrectionResponseGaussian,pekarCrossInternalGaussianReference,Complex.ofReal_mul]

/-- The correction term is the actual cutoff response energy, up to the
complete physical error. Its exterior α⁻² trial coefficient is included. -/
theorem pekarCorrectionCenteredEnergy_matched_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1) → ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let u := pekarCorrectionFiberFormInput b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v)
      |α⁻¹^2*(SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
          (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2)-
        (pekarGaussianNormalization/α^3)*α⁻¹^2*
          ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v))|≤
        C*α^(-5-((1-(1:ℝ)/(r:ℝ))*q)/2)*‖a.physicalVector v‖^2 := by
  obtain ⟨d,hd,C,hC,hlocal⟩ := pekarCorrectionCenteredKernel_local_bound (I := I) b n r hr hq hq1
  obtain ⟨e,he,T,hT,hTint,hexterior⟩ := pekarCorrectionCenteredKernel_exterior_bound (I := I) b n
  let t := (1-(1:ℝ)/(r:ℝ))*q
  have ht1 : t≤1 := (mul_le_mul (sub_le_self 1 (by positivity)) hq1.le hq zero_le_one).trans_eq (one_mul _)
  obtain ⟨K,hK,hint⟩ := gaussian_local_exterior_integral_bound 6 hd he hC
    (ht1.trans (by norm_num)) T hT hTint (ρ := pekarTranslationVacuumRadius)
  refine ⟨K,hK,?_⟩
  intro bF α hα ε η a v P hP
  dsimp only
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    pekarCorrectionCenteredKernel b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y-
      pekarCrossInternalGaussianReference α α (a.numberTrialMap v) y
  have hbound := hint α hα (‖a.physicalVector v‖^2) (sq_nonneg _) f
    (fun y hy => by
      simpa only [pekarCorrectionResponseGaussian_complex] using hlocal bF α hα ε η a v P y hP hy)
    (fun y hy => by
      simpa only [pekarCorrectionResponseGaussian_complex] using hexterior bF α hα ε η a v P y hP hy)
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  let u := pekarCorrectionFiberFormInput b bF α P α hα0 α hα0 (a.numberTrialMap v)
  have hfi : (∫ y,f y).re=
      SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
        (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2-
      (pekarGaussianNormalization/α^3)*((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
        (pekarCutoffResponseWeight α) (a.trialMap v)) := by
    have hk := pekarCorrectionCenteredKernel_integrable b bF α hα0 α hα0 (a.numberTrialMap v) α hα P
    have hG := pekarCrossInternalGaussianReference_integrable hα0 α (a.numberTrialMap v)
    change (∫ y,pekarCorrectionCenteredKernel b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y-
      pekarCrossInternalGaussianReference α α (a.numberTrialMap v) y).re=_
    rw [integral_sub hk hG,Complex.sub_re,pekarCrossInternalGaussianReference_integral hα0]
    have hkre : (∫ y,pekarCorrectionCenteredKernel b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y).re=
        ∫ y,(pekarCorrectionCenteredKernel b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y).re := by
      simpa only [RCLike.re_eq_complex_re] using (integral_re hk).symm
    rw [hkre,←pekarCorrectionCenteredEnergy_integral b bF α hα0 α hα0 (a.numberTrialMap v) α hα P,hform]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  have hreal := (Complex.abs_re_le_norm (∫ y,f y)).trans hbound
  rw [hfi] at hreal
  have hweighted := mul_le_mul_of_nonneg_left hreal (sq_nonneg α⁻¹)
  have hpower : α⁻¹^2*α^(-3-t/2)=α^(-5-t/2) := by
    rw [inverse_square_mul_rpow hα0]
    congr 1
    ring
  have habs (x y : ℝ) : α⁻¹^2*|x-y|=|α⁻¹^2*x-α⁻¹^2*y| := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg α⁻¹)]
  rw [habs] at hweighted
  convert hweighted using 1
  · congr 1
    dsimp only [u]
    ring
  · rw [show α⁻¹^2*(K*α^(-3-t/2)*‖a.physicalVector v‖^2)=
        K*(α⁻¹^2*α^(-3-t/2))*‖a.physicalVector v‖^2 by ring,hpower]

theorem correctionEnergy_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1) → ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let u := pekarCorrectionFiberFormInput b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v)
      |α⁻¹^2*(SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
          (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2)-
        (pekarGaussianNormalization/α^3)*α⁻¹^2*
          ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v))|≤
        C*α^(-11/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨r,hr,q,hq,hq1,hgain⟩ := exists_integer_gaussian_interpolation_exponent hσ
  obtain ⟨C,hC,h⟩ := pekarCorrectionCenteredEnergy_matched_bound (I := I) b n r hr hq hq1
  refine ⟨C,hC,?_⟩
  intro bF α hα ε η a v P hP
  exact (h bF α hα ε η a v P hP).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hα (by linarith :
        -5-((1-(1:ℝ)/(r:ℝ))*q)/2≤-11/2+σ)) hC) (sq_nonneg _))

end Spatial
