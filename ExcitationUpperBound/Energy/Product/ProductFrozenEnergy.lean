import ExcitationUpperBound.Energy.Product.ProductEnergyKernel
import ExcitationUpperBound.Trial.SelectedFrozenCoefficients
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedFieldLocalization
import ExcitationUpperBound.Analysis.ScaledGaussianEnvelopes

/-! Quantitative Gaussian comparison of the literal frozen product-energy kernel. -/

noncomputable section
set_option maxHeartbeats 600000

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

def pekarSelectedNumberHalfConstant (n : ℕ) : ℝ :=
  finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)

theorem pekarSelectedNumberHalfConstant_nonneg (n : ℕ) :
    0≤pekarSelectedNumberHalfConstant n := by
  unfold pekarSelectedNumberHalfConstant finiteSqueezedTrialNumberHalfConstant
  positivity

def pekarFrozenEnergyErrorPolynomial (n : ℕ) (α : ℝ) (y : Spatial.EuclideanSpace3) : ℝ :=
  α⁻¹^2*(2*numberDampingHalfConstant (pekarTrialNumberDamping n))*
    pekarSelectedNumberHalfConstant n*pekarLocalWeylErrorPolynomial α y+
  α⁻¹^2*pekarElectronTranslationConstant*‖y‖*(pekarSelectedNumberHalfConstant n)^2+
  α⁻¹*(4*numberDampedFieldConstant (pekarTrialNumberDamping n))*
    pekarContractedFieldTaylorConstant*‖y‖^2+
  (pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
    α⁻¹*pekarRelativeFieldLocalConstant*‖y‖)*pekarSelectedNumberHalfConstant n*
      pekarLocalWeylErrorPolynomial α y+
  pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
  pekarMomentumTranslationNormConstant^2/(2*α^2)*‖y‖^2

theorem pekarFrozenEnergyErrorPolynomial_nonneg (n : ℕ) {α : ℝ} (hα : 0≤α)
    (y : Spatial.EuclideanSpace3) : 0≤pekarFrozenEnergyErrorPolynomial n α y := by
  unfold pekarFrozenEnergyErrorPolynomial
  positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n),
    numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le,
    pekarSelectedNumberHalfConstant_nonneg n,pekarLocalWeylErrorPolynomial_nonneg hα y,
    pekarElectronTranslationConstant_nonneg,pekarContractedFieldTaylorConstant_nonneg,
    pekarContractedFieldLocalConstant_nonneg,pekarRelativeFieldLocalConstant_nonneg,
    pekarTranslationVacuumEnergyCubicConstant_nonneg]

private theorem weighted_complex_pairing_error (H K Z : ℂ) {B E : ℝ}
    (hH : ‖H‖≤1) (hE : ‖H-1‖≤E) (hK : ‖K-Z‖≤B) :
    ‖H*K-Z‖≤B+E*‖Z‖ := by
  rw [show H*K-Z=H*(K-Z)+(H-1)*Z by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right hH (norm_nonneg _)).trans
    (by simpa using hK)) (mul_le_mul_of_nonneg_right hE (norm_nonneg _))

theorem pekarSelectedInternalField_gaussian_bound {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (L ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1)→ℂ) (α : ℝ) (P y : Spatial.EuclideanSpace3),
      ‖⟪ordinaryFieldHalfMap (pekarComplexInternalProjection (pekarContractedField y)) (a.trialMap v),
        Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤
      (4*numberDampedFieldConstant (pekarTrialNumberDamping n))*pekarContractedFieldTaylorConstant*
        ‖y‖^2*Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,h⟩ := finiteSqueezedTrial_field_gaussian_bound b₀
    pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg (pekarTrialParticleBound n)
  refine ⟨c,hc,?_⟩
  intro L ε η a v α P y
  have hb := h a.squeezedModes.card (n+1) a.Complement a.basis a.weight a.weight_lt_one
    a.weight_nonneg a.weight_gap a.weight_trace a.occupation a.occupation_number v v α P y 0
    (pekarComplexInternalProjection (pekarContractedField y))
  rw [fockTranslation_zero] at hb
  apply hb.trans
  have hm := mul_le_mul_of_nonneg_left (pekarContractedField_internal_norm y)
    (show 0≤4*numberDampedFieldConstant (pekarTrialNumberDamping n)*
      Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 by
      positivity [numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le])
  convert! hm using 1 <;> simp only [pekarTrialNumberDamping,
    PekarCutoffTrialSelection.physicalVector,PekarCutoffTrialSelection.trialMap] <;> ring

/-- The internal field is quadratically small; the remaining frozen field
is exactly the translation-vacuum scalar already identified with −λ|y|². -/
theorem pekarProductFrozenEnergy_local_error {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (L ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1)→ℂ) (α : ℝ),1≤α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      |(pekarProductFrozenEnergyKernel α P (a.numberTrialMap v) y).re-
        pekarProductEnergyGaussian α (a.numberTrialMap v) y|≤
      pekarFrozenEnergyErrorPolynomial n α y*Real.exp (-c*α^2*‖y‖^2)*‖a.physicalVector v‖^2 := by
  obtain ⟨d,hd,hfield⟩ := pekarSelectedInternalField_gaussian_bound b₀ n
  let c := min d (pekarGaussianCoefficient/2)
  refine ⟨c,lt_min hd (half_pos pekarGaussianCoefficient_pos),?_⟩
  intro L ε η a v α hα P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let N := ‖a.physicalVector v‖^2
  let B := pekarSelectedNumberHalfConstant n
  let g := Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)
  let E := Real.exp (-c*α^2*‖y‖^2)
  let Q := pekarLocalWeylErrorPolynomial α y
  let en := ‖numberHalfMap (a.trialMap v)‖^2
  let K := ⟪numberDomainNumber (a.numberTrialMap v),
    Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ
  let I := ⟪ordinaryFieldHalfMap (pekarComplexInternalProjection (pekarContractedField y)) (a.trialMap v),
    Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ
  let V := ⟪ordinaryFieldHalfMap (pekarComplexTranslationProjection (pekarContractedField y)+
      Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (a.trialMap v),
    Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ
  have hEhalf := gaussian_rate_mono (α:=α) (r:=‖y‖) (min_le_right d (pekarGaussianCoefficient/2))
  have hEg : g≤E := gaussian_rate_mono ((min_le_right d (pekarGaussianCoefficient/2)).trans
    (by linarith [pekarGaussianCoefficient_pos]))
  have hQ : 0≤Q := pekarLocalWeylErrorPolynomial_nonneg hα0.le y
  have hB : 0≤B := pekarSelectedNumberHalfConstant_nonneg n
  have hN : 0≤N := sq_nonneg _
  have hen : en≤B^2*N := by
    have h := pow_le_pow_left₀ (norm_nonneg (numberHalfMap (a.trialMap v)))
      ((numberHalfMap_norm (a.trialMap v)).trans (a.trialMap_numberHalf_norm_le v)) 2
    exact h.trans_eq (by dsimp only [B,N,en,pekarSelectedNumberHalfConstant]; ring)
  have hn := a.numberAction_local_gaussian_error v hα0 P y hP hy
  have hn' : ‖K-(g:ℂ)*(en:ℂ)‖≤
      (2*numberDampingHalfConstant (pekarTrialNumberDamping n))*B*Q*E*N := by
    apply hn.trans
    change (2*numberDampingHalfConstant (pekarTrialNumberDamping n))*B*Q*
      Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*N≤_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEhalf
      (by positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n)])) hN
  have hw := weighted_complex_pairing_error (pekarElectronAutocorrelation y) K ((g:ℂ)*(en:ℂ))
    (pekarElectronAutocorrelation_norm_le y) (pekarElectronAutocorrelation_sub_one y) hn'
  have hz : ‖(g:ℂ)*(en:ℂ)‖=g*en := by
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (sq_nonneg _)]
  rw [hz] at hw
  have hw' : |(pekarElectronAutocorrelation y*K-(g:ℂ)*(en:ℂ)).re|≤
      ((2*numberDampingHalfConstant (pekarTrialNumberDamping n))*B*Q+
        pekarElectronTranslationConstant*‖y‖*B^2)*E*N := by
    apply (Complex.abs_re_le_norm _).trans (hw.trans _)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul hEg hen (sq_nonneg _) (Real.exp_pos _).le)
      (show 0≤pekarElectronTranslationConstant*‖y‖ by positivity [pekarElectronTranslationConstant_nonneg])
    exact (add_le_add (le_refl _) hh).trans_eq (by ring)
  have hI : |I.re|≤(4*numberDampedFieldConstant (pekarTrialNumberDamping n))*
      pekarContractedFieldTaylorConstant*‖y‖^2*E*N := by
    have h := hfield L ε η a v α P y
    have hmin : min (‖y‖^2) 1=‖y‖^2 := min_eq_left (by
      have h1 := hy.trans pekarTranslationVacuumRadius_le_one
      nlinarith [norm_nonneg y])
    rw [hmin] at h
    apply (Complex.abs_re_le_norm I).trans (h.trans _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gaussian_rate_mono (min_le_left d (pekarGaussianCoefficient/2)))
      (by positivity [numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le,
        pekarContractedFieldTaylorConstant_nonneg])) hN
  have hV := a.vacuumField_local_gaussian_error v hα P y hP hy
  have hV' : |α⁻¹*V.re+pekarGaussianCoefficient*‖y‖^2*g*N|≤
      ((pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
        α⁻¹*pekarRelativeFieldLocalConstant*‖y‖)*B*Q+
        pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
        pekarMomentumTranslationNormConstant^2/(2*α^2)*‖y‖^2)*E*N := by
    apply hV.trans
    have h1 := mul_le_mul_of_nonneg_left hEhalf (show 0≤
      (pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
        α⁻¹*pekarRelativeFieldLocalConstant*‖y‖)*B*Q by
      positivity [pekarContractedFieldLocalConstant_nonneg,pekarRelativeFieldLocalConstant_nonneg])
    have h2 := mul_le_mul_of_nonneg_left hEg (show 0≤
      pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
        pekarMomentumTranslationNormConstant^2/(2*α^2)*‖y‖^2 by
      positivity [pekarTranslationVacuumEnergyCubicConstant_nonneg])
    exact (mul_le_mul_of_nonneg_right (add_le_add h1 h2) hN).trans_eq (by ring)
  have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hsmear : pekarDressedContractedField α P y=
      pekarComplexInternalProjection (pekarContractedField y)+
        (pekarComplexTranslationProjection (pekarContractedField y)+
          Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) := by
    unfold pekarDressedContractedField
    rw [pekarComplexTranslationProjection_apply]
    module
  have hadd (f g : Spatial.Bosons.OneBoson) : ordinaryFieldHalfMap (f+g) (a.trialMap v)=
      ordinaryFieldHalfMap f (a.trialMap v)+ordinaryFieldHalfMap g (a.trialMap v) := by
    simpa only [ordinaryFieldSmearingMap_apply] using (ordinaryFieldSmearingMap (a.trialMap v)).map_add f g
  have he : (pekarProductFrozenEnergyKernel α P (a.numberTrialMap v) y).re-
      pekarProductEnergyGaussian α (a.numberTrialMap v) y=
      α⁻¹^2*(pekarElectronAutocorrelation y*K-(g:ℂ)*(en:ℂ)).re+
        α⁻¹*I.re+(α⁻¹*V.re+pekarGaussianCoefficient*‖y‖^2*g*N) := by
    unfold pekarProductFrozenEnergyKernel pekarProductEnergyGaussian
    rw [hform,a.numberTrialMap_embedding,hsmear,hadd,inner_add_left]
    change (((α⁻¹^2:ℝ):ℂ)*pekarElectronAutocorrelation y*K+((α⁻¹:ℝ):ℂ)*(I+V)).re-
      g*(α⁻¹^2*en-pekarGaussianCoefficient*‖y‖^2*N)=_
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    ring
  rw [he]
  have h1 : |α⁻¹^2*(pekarElectronAutocorrelation y*K-(g:ℂ)*(en:ℂ)).re|≤
      α⁻¹^2*(((2*numberDampingHalfConstant (pekarTrialNumberDamping n))*B*Q+
        pekarElectronTranslationConstant*‖y‖*B^2)*E*N) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hw' (sq_nonneg _)
  have h2 : |α⁻¹*I.re|≤α⁻¹*((4*numberDampedFieldConstant (pekarTrialNumberDamping n))*
      pekarContractedFieldTaylorConstant*‖y‖^2*E*N) := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hα0)]
    exact mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hα0.le)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) hV')).trans_eq (by
    dsimp only [pekarFrozenEnergyErrorPolynomial,B,Q,E,N]
    ring)

end Spatial
