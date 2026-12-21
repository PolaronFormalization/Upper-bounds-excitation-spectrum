import ExcitationUpperBound.Trial.FrozenEnergyScale
import ExcitationUpperBound.Trial.EnergyFreezingScale

/-! A complete local bound for the literal physical product-energy kernel
on the actual selected squeezed trial spaces, at cutoff L=α. -/

noncomputable section
set_option maxHeartbeats 800000
namespace Spatial
open Analysis Bosons
open scoped InnerProductSpace

private theorem weighted_three_errors {α A B C : ℝ} (hα : 0≤α)
    (H x y z : ℂ) (hH : ‖H‖≤1) (hx : ‖x‖≤A) (hy : ‖y‖≤B) (hz : ‖z‖≤C) :
    ‖((α⁻¹^2:ℝ):ℂ)*H*x+((α⁻¹:ℝ):ℂ)*(y+z)‖≤α⁻¹^2*A+α⁻¹*(B+C) := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg α⁻¹),
    Real.norm_of_nonneg (inv_nonneg.mpr hα)]
  have h1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hH (norm_nonneg x)).trans (by simpa using hx)) (sq_nonneg α⁻¹)
  have h2 := mul_le_mul_of_nonneg_left ((norm_add_le y z).trans (add_le_add hy hz))
    (inv_nonneg.mpr hα)
  convert! add_le_add h1 h2 using 1 <;> ring

theorem pekarProductEnergyKernel_freezing_bound {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    {n : ℕ} {L ε η α A B C : ℝ} (a : PekarCutoffTrialSelection n L ε η)
    (v : Fin (n+1)→ℂ) (hα : 0≤α) (P y : Spatial.EuclideanSpace3)
    (hN : ‖pekarPhysicalWeylPairing b α P y (numberDomainNumber (a.numberTrialMap v)) (a.physicalVector v)-
      ⟪numberDomainNumber (a.numberTrialMap v),Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤A)
    (hL : ‖pekarPhysicalWeylPairing b α P y (ordinaryFieldHalfMap (pekarContractedField y) (a.trialMap v)) (a.physicalVector v)-
      ⟪ordinaryFieldHalfMap (pekarContractedField y) (a.trialMap v),
        Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤B)
    (hI : ‖pekarPhysicalWeylPairing b α P y (ordinaryFieldHalfMap
        (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (a.trialMap v)) (a.physicalVector v)-
      ⟪ordinaryFieldHalfMap (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (a.trialMap v),
        Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤C) :
    ‖pekarProductEnergyKernel b α P (a.numberTrialMap v) y-
      pekarProductFrozenEnergyKernel α P (a.numberTrialMap v) y‖≤α⁻¹^2*A+α⁻¹*(B+C) := by
  have h := weighted_three_errors hα (pekarElectronAutocorrelation y) _ _ _
    (pekarElectronAutocorrelation_norm_le y) hN hL hI
  convert! h using 1
  congr 1
  have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hadd (f g : Spatial.Bosons.OneBoson) : ordinaryFieldHalfMap (f+g) (a.trialMap v)=
      ordinaryFieldHalfMap f (a.trialMap v)+ordinaryFieldHalfMap g (a.trialMap v) := by
    simpa only [ordinaryFieldSmearingMap_apply] using (ordinaryFieldSmearingMap (a.trialMap v)).map_add f g
  unfold pekarProductEnergyKernel pekarProductFrozenEnergyKernel pekarDressedContractedField
  rw [hform,a.numberTrialMap_embedding,hadd]
  simp only [pekarPhysicalWeylPairing,inner_add_left]
  ring

/-- The exact physical product kernel has a Gaussian error density with
any translation exponent obtained from the already proved number moments. -/
theorem pekarProductEnergyKernel_local_bound {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (n r : ℕ) (hr : 0<r) {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ d : ℝ,0<d ∧ ∃ C : ℝ,0≤C ∧ ∀ (α : ℝ),1≤α →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1)→ℂ)
        (P y : Spatial.EuclideanSpace3), ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
        ‖y‖≤pekarTranslationVacuumRadius →
        |(pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re-
          pekarProductEnergyGaussian α (a.numberTrialMap v) y|≤
        C*α^(-2-((1-(1:ℝ)/(r:ℝ))*q)/2)*scaledGaussianEnvelope 6 d α y*‖a.physicalVector v‖^2 := by
  obtain ⟨cN,hcN,CN,hCN,hN⟩ := pekarSelectedNumberPairing_freezing b n r hr hq hq1.le
  obtain ⟨cL,hcL,CL,hCL,hL⟩ := pekarSelectedContractedFieldPairing_freezing b n r hr hq hq1.le
  obtain ⟨cI,hcI,CI,hCI,hI⟩ := pekarSelectedImaginaryFieldPairing_freezing b n r hr hq hq1.le
  obtain ⟨cF,hcF,hF⟩ := pekarProductFrozenEnergy_local_error b n
  let d := min cF (min (cN*(1-q)) (min (cL*(1-q)) (cI*(1-q))))
  have hd : 0<d := lt_min hcF (lt_min (mul_pos hcN (sub_pos.mpr hq1))
    (lt_min (mul_pos hcL (sub_pos.mpr hq1)) (mul_pos hcI (sub_pos.mpr hq1))))
  let DN := 4*numberDampingHalfConstant (pekarTrialNumberDamping n)
  let DI := 4*numberDampedFieldConstant (pekarTrialNumberDamping n)
  let DL := DI*pekarContractedFieldLocalConstant
  have hDN : 0≤DN := by dsimp only [DN]; positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n)]
  have hDI : 0≤DI := by dsimp only [DI]; positivity [numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le]
  have hDL : 0≤DL := mul_nonneg hDI pekarContractedFieldLocalConstant_nonneg
  let BN := pekarWeylFreezingCoefficient CN DN q
  let BL := pekarWeylFreezingCoefficient CL DL q
  let BI := pekarWeylFreezingCoefficient CI DI q
  let BF := pekarFrozenEnergyScaleConstant n
  have hBN : 0≤BN := pekarWeylFreezingCoefficient_nonneg hCN hDN q
  have hBL : 0≤BL := pekarWeylFreezingCoefficient_nonneg hCL hDL q
  have hBI : 0≤BI := pekarWeylFreezingCoefficient_nonneg hCI hDI q
  have hBF : 0≤BF := pekarFrozenEnergyScaleConstant_nonneg n
  refine ⟨d,hd,BN+BL+BI+BF,by positivity,?_⟩
  intro α hα ε η a v P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hy1 := hy.trans pekarTranslationVacuumRadius_le_one
  let pN := 1-(1:ℝ)/(r:ℝ)
  let pH := 1-(1/2:ℝ)/(r:ℝ)
  let t := pN*q
  have hpN : 0≤pN := (trialTranslationExponent_nonneg r hr).1
  have hpH : 0≤pH := (trialTranslationExponent_nonneg r hr).2
  have hpN1 : pN≤1 := sub_le_self _ (by positivity)
  have hpH1 : pH≤1 := sub_le_self _ (by positivity)
  have hpNH : pN≤pH := by
    dsimp only [pN,pH]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num : (1/2:ℝ)≤1) (by positivity)) 1
  have htH : t≤pH*q := mul_le_mul_of_nonneg_right hpNH hq
  have ht1 : t≤1 := (mul_le_mul hpN1 hq1.le hq zero_le_one).trans_eq (one_mul _)
  have hdF : d≤cF := min_le_left _ _
  have hdN : d≤cN*(1-q) := (min_le_right _ _).trans (min_le_left _ _)
  have hdL : d≤cL*(1-q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdI : d≤cI*(1-q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let Z := α^(-2-t/2)*scaledGaussianEnvelope 6 d α y
  let N := ‖a.physicalVector v‖^2
  have hnorm := pekarProductEnergyKernel_freezing_bound b a v hα0.le P y
    (hN α hα ε η a v α hα0 P y) (hL α hα ε η a v α hα0 P y hy1)
      (hI α hα ε η a v α hα0 P y hP hy1)
  have hSN := pekarWeylFreezingBound_density_scale hcN.le hCN hDN hpN hpN1 hq hq1.le
    (le_refl t) hα hdN 0 (by omega) P y hP hy1
  have hSL := pekarWeylFreezingBound_density_scale hcL.le hCL hDL hpH hpH1 hq hq1.le
    htH hα hdL 1 (by omega) P y hP hy1
  have hSI := pekarWeylFreezingBound_density_scale hcI.le hCI hDI hpH hpH1 hq hq1.le
    htH hα hdI 0 (by omega) P y hP hy1
  simp only [pow_zero,mul_one] at hSN hSI
  have hSL' : α⁻¹*‖y‖*pekarWeylFreezingBound cL CL DL pH q α α P y≤BL*Z := by
    rw [pow_one,show α⁻¹^2*(α*‖y‖)=α⁻¹*‖y‖ by field_simp] at hSL
    exact hSL.trans_eq (by dsimp only [BL,Z]; ring)
  have hfrozen := hF α ε η a v α hα P y hP hy
  have hFscale := pekarFrozenEnergyErrorPolynomial_scale n hα y
  have hSF : pekarFrozenEnergyErrorPolynomial n α y*Real.exp (-cF*α^2*‖y‖^2)≤BF*Z := by
    have h := mul_le_mul hFscale (gaussian_rate_mono (α:=α) (r:=‖y‖) hdF)
      (Real.exp_pos _).le (by positivity)
    have hpow := mul_le_mul_of_nonneg_left (inverse_cube_le_rpow hα (ht1.trans (by norm_num)))
      (show 0≤BF*scaledGaussianEnvelope 6 d α y by
        positivity [scaledGaussianEnvelope_nonneg 6 d hα0.le y])
    apply h.trans
    convert! hpow using 1 <;> dsimp only [BF,Z,scaledGaussianEnvelope] <;> ring
  have hfreeze : ‖pekarProductEnergyKernel b α P (a.numberTrialMap v) y-
      pekarProductFrozenEnergyKernel α P (a.numberTrialMap v) y‖≤(BN+BL+BI)*Z*N := by
    apply hnorm.trans
    have h1 := mul_le_mul_of_nonneg_right hSN (sq_nonneg ‖a.physicalVector v‖)
    have h2 := mul_le_mul_of_nonneg_right hSL' (sq_nonneg ‖a.physicalVector v‖)
    have h3 := mul_le_mul_of_nonneg_right hSI (sq_nonneg ‖a.physicalVector v‖)
    change _≤_*_*N
    dsimp only [BN,BI,Z,N] at h1 h3 ⊢
    dsimp only [Z,N] at h2
    nlinarith only [h1,h2,h3]
  have hscalar := (Complex.abs_re_le_norm (pekarProductEnergyKernel b α P (a.numberTrialMap v) y-
      pekarProductFrozenEnergyKernel α P (a.numberTrialMap v) y)).trans hfreeze
  have hfull := (abs_sub_le (pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re
    (pekarProductFrozenEnergyKernel α P (a.numberTrialMap v) y).re
    (pekarProductEnergyGaussian α (a.numberTrialMap v) y)).trans
    (add_le_add hscalar (hfrozen.trans (mul_le_mul_of_nonneg_right hSF (sq_nonneg _))))
  exact hfull.trans_eq (by dsimp only [Z,N,t,pN]; ring)

end Spatial
