import ExcitationUpperBound.Energy.Product.ProductFrozenEnergy
import ExcitationUpperBound.Trial.ContractedFieldDecay

/-! An integrable exterior envelope for the literal physical product energy.
The singular contracted field is controlled by its proved exponential decay. -/

noncomputable section
set_option maxHeartbeats 700000
namespace Spatial
open Analysis Bosons MeasureTheory
open scoped InnerProductSpace

theorem pekarDressedContractedField_physical_norm {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖pekarDressedContractedField α P y‖≤‖pekarContractedField y‖+‖pekarElectronAutocorrelation y‖ := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hη : ‖pekarMomentumCorrection α P‖≤1 :=
    (pekarMomentumCorrection_physical_norm hα0 P hP).trans ((inv_le_one₀ hα0).mpr hα)
  unfold pekarDressedContractedField
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_smul,Complex.norm_I,one_mul,norm_hessianRealFieldInclusion,
    pekarImaginaryFieldCoefficient,norm_smul,Real.norm_eq_abs,abs_neg]
  exact (mul_le_mul (Complex.abs_re_le_norm _) hη (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

def pekarProductEnergyExteriorCoefficient (n : ℕ) (y : Spatial.EuclideanSpace3) : ℝ :=
  (4*numberDampingHalfConstant (pekarTrialNumberDamping n)+
    4*numberDampedFieldConstant (pekarTrialNumberDamping n))*‖pekarElectronAutocorrelation y‖+
  (4*numberDampedFieldConstant (pekarTrialNumberDamping n))*‖pekarContractedField y‖

theorem pekarProductEnergyExteriorCoefficient_nonneg (n : ℕ) (y : Spatial.EuclideanSpace3) :
    0≤pekarProductEnergyExteriorCoefficient n y := by
  unfold pekarProductEnergyExteriorCoefficient
  positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n),
    numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le]

theorem pekarProductEnergyExteriorCoefficient_integrable (n : ℕ) :
    Integrable (pekarProductEnergyExteriorCoefficient n) :=
  (pekarElectronAutocorrelation_integrable.norm.const_mul _).add
    (pekarContractedField_integrable.norm.const_mul _)

theorem pekarProductEnergyKernel_gaussian_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (L ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1)→ℂ) (α : ℝ),1≤α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖pekarProductEnergyKernel b α P (a.numberTrialMap v) y‖≤
      pekarProductEnergyExteriorCoefficient n y*Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  obtain ⟨cN,hcN,hN⟩ := pekarSelectedTrial_number_gaussian_bound b n
  obtain ⟨cF,hcF,hF⟩ := finiteSqueezedTrial_field_gaussian_bound b
    pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg (pekarTrialParticleBound n)
  let c := min cN cF
  refine ⟨c,lt_min hcN hcF,?_⟩
  intro L ε η a v α hα P y hP
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hi : α⁻¹≤1 := (inv_le_one₀ hα0).mpr hα
  have hi2 : α⁻¹^2≤1 := by nlinarith [sq_nonneg (α⁻¹-1),inv_nonneg.mpr hα0.le]
  let E := Real.exp (-c*α^2*min (‖y‖^2) 1)
  let N := ‖a.physicalVector v‖^2
  let DN := 4*numberDampingHalfConstant (pekarTrialNumberDamping n)
  let DF := 4*numberDampedFieldConstant (pekarTrialNumberDamping n)
  have hDN : 0≤DN := by dsimp only [DN]; positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n)]
  have hDF : 0≤DF := by dsimp only [DF]; positivity [numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le]
  have hrate (d : ℝ) (hd : c≤d) : Real.exp (-d*α^2*min (‖y‖^2) 1)≤E := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (sq_nonneg α)) (le_min (sq_nonneg ‖y‖) zero_le_one)]
  have hn : ‖pekarPhysicalWeylPairing b α P y (numberDomainNumber (a.numberTrialMap v)) (a.physicalVector v)‖≤DN*E*N := by
    rw [pekarPhysicalWeylPairing_norm]
    apply (hN L ε η a v v α P y (-y)).trans
    have h := mul_le_mul_of_nonneg_left (hrate cN (min_le_left _ _)) (show 0≤DN*N by positivity)
    convert! h using 1 <;> dsimp only [DN,N] <;> ring
  have hf : ‖pekarPhysicalWeylPairing b α P y
      (ordinaryFieldHalfMap (pekarDressedContractedField α P y) (a.trialMap v)) (a.physicalVector v)‖≤
      DF*(‖pekarContractedField y‖+‖pekarElectronAutocorrelation y‖)*E*N := by
    rw [pekarPhysicalWeylPairing_norm]
    have h := hF a.squeezedModes.card (n+1) a.Complement a.basis a.weight a.weight_lt_one
      a.weight_nonneg a.weight_gap a.weight_trace a.occupation a.occupation_number v v α P y (-y)
      (pekarDressedContractedField α P y)
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul (pekarDressedContractedField_physical_norm hα P y hP) (hrate cF (min_le_right _ _))
        (Real.exp_pos _).le (by positivity)) (show 0≤DF*N by positivity)
    convert! hh using 1 <;> simp only [DF,N,pekarTrialNumberDamping,
      PekarCutoffTrialSelection.physicalVector,PekarCutoffTrialSelection.trialMap] <;> ring
  have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  unfold pekarProductEnergyKernel
  rw [hform,a.numberTrialMap_embedding]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg α⁻¹),
    Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
  have h1 := mul_le_mul_of_nonneg_left hn (norm_nonneg (pekarElectronAutocorrelation y))
  have h2 := mul_le_mul_of_nonneg_right hi2 (show 0≤‖pekarElectronAutocorrelation y‖*
    ‖pekarPhysicalWeylPairing b α P y (numberDomainNumber (a.numberTrialMap v)) (a.physicalVector v)‖ by positivity)
  have h3 := mul_le_mul_of_nonneg_right hi (norm_nonneg (pekarPhysicalWeylPairing b α P y
    (ordinaryFieldHalfMap (pekarDressedContractedField α P y) (a.trialMap v)) (a.physicalVector v)))
  dsimp only [pekarProductEnergyExteriorCoefficient]
  change _≤((DN+DF)*‖pekarElectronAutocorrelation y‖+DF*‖pekarContractedField y‖)*E*N
  nlinarith only [h1,h2,h3,hf]

def pekarProductEnergyTailEnvelope (n : ℕ) (y : Spatial.EuclideanSpace3) : ℝ :=
  pekarProductEnergyExteriorCoefficient n y+
    ((pekarSelectedNumberHalfConstant n)^2+pekarGaussianCoefficient*‖y‖^2)*
      Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)

theorem pekarProductEnergyTailEnvelope_nonneg (n : ℕ) (y : Spatial.EuclideanSpace3) :
    0≤pekarProductEnergyTailEnvelope n y := by
  unfold pekarProductEnergyTailEnvelope
  positivity [pekarProductEnergyExteriorCoefficient_nonneg n y,pekarGaussianCoefficient_pos]

theorem pekarProductEnergyTailEnvelope_integrable (n : ℕ) :
    Integrable (pekarProductEnergyTailEnvelope n) := by
  have hz := gaussian_norm_integrable (V:=Spatial.EuclideanSpace3) (half_pos pekarGaussianCoefficient_pos)
  have h2 := gaussian_moment_integrable (V:=Spatial.EuclideanSpace3) 2 (half_pos pekarGaussianCoefficient_pos)
  convert! (pekarProductEnergyExteriorCoefficient_integrable n).add
    ((hz.const_mul ((pekarSelectedNumberHalfConstant n)^2)).add (h2.const_mul pekarGaussianCoefficient)) using 1
  ext y
  dsimp only [Pi.add_apply]
  unfold pekarProductEnergyTailEnvelope
  ring

theorem pekarProductEnergyKernel_exterior_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ e : ℝ,0<e ∧ ∀ (L ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1)→ℂ) (α : ℝ),1≤α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → pekarTranslationVacuumRadius≤‖y‖ →
      |(pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re-
        pekarProductEnergyGaussian α (a.numberTrialMap v) y|≤
      Real.exp (-e*α^2)*pekarProductEnergyTailEnvelope n y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,hK⟩ := pekarProductEnergyKernel_gaussian_bound b n
  refine ⟨pekarGramExteriorRate c,pekarGramExteriorRate_pos hc,?_⟩
  intro L ε η a v α hα P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let e := pekarGramExteriorRate c
  let E := Real.exp (-e*α^2)
  let g := Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)
  let G := Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)
  let N := ‖a.physicalVector v‖^2
  let B := pekarSelectedNumberHalfConstant n
  have hr := pekarTranslationVacuumRadius_pos
  have hr1 := pekarTranslationVacuumRadius_le_one
  have hsq : pekarTranslationVacuumRadius^2≤‖y‖^2 := by nlinarith only [hy,hr]
  have hmin : pekarTranslationVacuumRadius^2≤min (‖y‖^2) 1 :=
    le_min hsq (by nlinarith only [hr.le,hr1])
  have hec : e≤c*min (‖y‖^2) 1 :=
    (mul_le_mul_of_nonneg_right (min_le_left c (pekarGaussianCoefficient/2)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hmin hc.le)
  have hehalf : e≤(pekarGaussianCoefficient/2)*‖y‖^2 :=
    (mul_le_mul_of_nonneg_right (min_le_right c (pekarGaussianCoefficient/2)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (half_pos pekarGaussianCoefficient_pos).le)
  have hE : Real.exp (-c*α^2*min (‖y‖^2) 1)≤E := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hec (sq_nonneg α)]
  have hG : g≤E*G := by
    rw [show E*G=Real.exp (-e*α^2+-(pekarGaussianCoefficient/2)*‖y‖^2) by
      dsimp only [E,G]; rw [Real.exp_add]]
    apply Real.exp_le_exp.mpr
    have ha2 : 1≤α^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left ha2
      (show 0≤(pekarGaussianCoefficient/2)*‖y‖^2 by positivity [pekarGaussianCoefficient_pos])
    nlinarith only [hh,mul_le_mul_of_nonneg_right hehalf (sq_nonneg α)]
  have hk : |(pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re|≤
      pekarProductEnergyExteriorCoefficient n y*E*N := by
    apply (Complex.abs_re_le_norm _).trans ((hK L ε η a v α hα P y hP).trans _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE
      (pekarProductEnergyExteriorCoefficient_nonneg n y)) (sq_nonneg _)
  have hnumber : ‖numberHalfMap (a.trialMap v)‖^2≤B^2*N := by
    have h := pow_le_pow_left₀ (norm_nonneg (numberHalfMap (a.trialMap v)))
      ((numberHalfMap_norm (a.trialMap v)).trans (a.trialMap_numberHalf_norm_le v)) 2
    exact h.trans_eq (by dsimp only [B,N,pekarSelectedNumberHalfConstant]; ring)
  have hinv : α⁻¹^2≤1 := by
    have hi := (inv_le_one₀ hα0).mpr hα
    nlinarith [inv_nonneg.mpr hα0.le]
  have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hg : |pekarProductEnergyGaussian α (a.numberTrialMap v) y|≤
      E*G*(B^2+pekarGaussianCoefficient*‖y‖^2)*N := by
    unfold pekarProductEnergyGaussian
    rw [hform,a.numberTrialMap_embedding,abs_mul,abs_of_pos (Real.exp_pos _)]
    have he : |α⁻¹^2*‖numberHalfMap (a.trialMap v)‖^2-pekarGaussianCoefficient*‖y‖^2*N|≤
        (B^2+pekarGaussianCoefficient*‖y‖^2)*N := by
      have h := abs_sub_le (α⁻¹^2*‖numberHalfMap (a.trialMap v)‖^2) 0
        (pekarGaussianCoefficient*‖y‖^2*N)
      rw [sub_zero,zero_sub,abs_neg,
        abs_of_nonneg (show 0≤α⁻¹^2*‖numberHalfMap (a.trialMap v)‖^2 by positivity),
        abs_of_nonneg (show 0≤pekarGaussianCoefficient*‖y‖^2*N by
          dsimp only [N]; positivity [pekarGaussianCoefficient_pos])] at h
      have hn := (mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖numberHalfMap (a.trialMap v)‖)).trans
        (by simpa using hnumber)
      nlinarith only [h,hn]
    exact (mul_le_mul hG he (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht := abs_sub_le (pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re 0
    (pekarProductEnergyGaussian α (a.numberTrialMap v) y)
  rw [sub_zero,zero_sub,abs_neg] at ht
  exact (ht.trans (add_le_add hk hg)).trans_eq (by
    dsimp only [E,G,N,B,e,pekarProductEnergyTailEnvelope]
    ring)

end Spatial
