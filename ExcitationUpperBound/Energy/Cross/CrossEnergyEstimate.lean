import ExcitationUpperBound.Energy.Cross.CrossFieldIntegralBounds
import ExcitationUpperBound.Energy.Cross.CrossNumberPowerBound
import ExcitationUpperBound.Energy.Cross.DressingCrossEstimate
import ExcitationUpperBound.Energy.Cross.CenteredCrossSplit

/-! The actual product--correction centered energy estimate for the
original singular fiber Hamiltonian. Auxiliary interaction cutoffs are
removed by the already established convergence of its physical form. -/
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial
open Analysis Bosons Operators
variable {I J : Type*} [Countable I]

private theorem three_weighted_cross_errors
    {s x y z w CN CF CD N : ℝ} (hCN : 0≤CN) (hCF : 0≤CF) (hCD : 0≤CD) (hN : 0≤N)
    (hx : s^2*x≤w) (hy : s*y≤w) (hz : s*z≤w) :
    s^2*(CN*x*N)+s*(CF*y*N)+s*(CD*z*N)≤(CN+CF+CD)*w*N := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hCN) hN
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hCF) hN
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hCD) hN
  nlinarith only [h1,h2,h3]

theorem pekarProductCenteredCutoffPairing_selected_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ∀ ℓ : PositiveCutoff,α≤ℓ.val →
      ‖pekarProductCenteredCutoffPairing b α P (a.numberTrialMap v)
          (pekarCorrectionFiberFormInput b bF α P α (lt_of_lt_of_le zero_lt_one hα)
            α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v)).val ℓ-
        (((pekarGaussianNormalization/α^3)*α⁻¹*
          ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v)):ℝ):ℂ)‖≤
        C*α^(-9/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨CN,hCN,hnumber⟩ := pekarSelectedCrossNumber_matched_bound (I:=I) b n
  obtain ⟨CF,hCF,hfield⟩ := pekarSelectedProjectedCrossField_integral_bound (I:=I) b n hσ
  obtain ⟨CD,hCD,hdressing⟩ := pekarSelectedDressingCross_integral_bound (I:=I) b n
  refine ⟨CN+CF+CD,by positivity,?_⟩
  intro bF α hα ε η a v P hP ℓ hαℓ
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let N := ‖a.physicalVector v‖^2
  let Z : ℂ := ((pekarGaussianNormalization/α^3:ℝ):ℂ)*
    (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
      (pekarCutoffResponseWeight α) (a.trialMap v):ℝ):ℂ)
  let Q := ⟪pekarLeadingFiberProjection b α P (numberDomainNumber (a.numberTrialMap v)),
    (pekarCorrectionFiberFormInput b bF α P α hα0 α hα0 (a.numberTrialMap v)).val⟫_ℂ
  let F := (∫ y,pekarCrossFieldKernel b bF pekarComplexInternalProjection α P
      α hα0 α hα0 ℓ.val ℓ.property (a.numberTrialMap v) y)+
    (∫ y,pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P
      α hα0 α hα0 ℓ.val ℓ.property (a.numberTrialMap v) y)
  let D := ∫ y,pekarDressingCrossKernel b bF α P α hα0 α hα0 (a.numberTrialMap v) y
  have hN : ‖Q‖≤CN*α^(-3:ℝ)*N := hnumber bF α hα ε η a v P
  have hF : ‖F-Z‖≤CF*α^(-7/2+σ)*N := hfield bF α hα ε η a v ℓ.val ℓ.property hαℓ P hP
  have hD : ‖D‖≤CD*α^(-4:ℝ)*N := hdressing bF α hα ε η a v P hP
  have heq : pekarProductCenteredCutoffPairing b α P (a.numberTrialMap v)
      (pekarCorrectionFiberFormInput b bF α P α hα0 α hα0 (a.numberTrialMap v)).val ℓ-
      (((pekarGaussianNormalization/α^3)*α⁻¹*
        ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
          (pekarCutoffResponseWeight α) (a.trialMap v)):ℝ):ℂ)=
      ((α⁻¹^2:ℝ):ℂ)*Q+((α⁻¹:ℝ):ℂ)*(F-Z)+((α⁻¹:ℝ):ℂ)*D := by
    rw [pekarProductCenteredCutoffPairing_correction_split]
    dsimp only [Q,F,D,Z]
    simp only [Complex.ofReal_mul]
    ring
  rw [heq]
  have hnorm : ‖((α⁻¹^2:ℝ):ℂ)*Q+((α⁻¹:ℝ):ℂ)*(F-Z)+((α⁻¹:ℝ):ℂ)*D‖≤
      α⁻¹^2*(CN*α^(-3:ℝ)*N)+α⁻¹*(CF*α^(-7/2+σ)*N)+α⁻¹*(CD*α^(-4:ℝ)*N) := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg α⁻¹),
        Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
      exact add_le_add (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hα0.le))
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
      exact mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hα0.le)
  apply hnorm.trans
  have hpowN : α⁻¹^2*α^(-3:ℝ)=α^(-5:ℝ) := by
    rw [inverse_square_mul_rpow hα0]
    norm_num
  have hpowF : α⁻¹*α^(-7/2+σ)=α^(-9/2+σ) := by
    rw [← Real.rpow_neg_one α,← Real.rpow_add hα0]
    congr 1
    ring
  have hpowD : α⁻¹*α^(-4:ℝ)=α^(-5:ℝ) := by
    rw [← Real.rpow_neg_one α,← Real.rpow_add hα0]
    norm_num
  have hpower : α^(-5:ℝ)≤α^(-9/2+σ) := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  exact three_weighted_cross_errors hCN hCF hCD (sq_nonneg ‖a.physicalVector v‖)
    (hpowN.le.trans hpower) hpowF.le (hpowD.le.trans hpower)

/-- Complex estimate before taking real parts; the Hamiltonian is the
original singular form and every trial is the actual selected state. -/
theorem pekarProductCorrectionCenteredCross_complex_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let u := pekarProductFiberFormInput b α P (a.trialMap v)
      let w := pekarCorrectionFiberFormInput b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v)
      ‖fiberHamiltonianForm b α hα P u w-
        ((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass):ℝ):ℂ)*⟪u.val,w.val⟫_ℂ-
        (((pekarGaussianNormalization/α^3)*α⁻¹*
          ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v)):ℝ):ℂ)‖≤
        C*α^(-9/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨C,hC,hcutoff⟩ := pekarProductCenteredCutoffPairing_selected_bound (I:=I) b n hσ
  refine ⟨C,hC,?_⟩
  intro bF α hα ε η a v P hP
  dsimp only
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have ht := pekarProductCenteredCutoffPairing_correction_tendsto b bF α hα P
    α hα0 α hα0 (a.numberTrialMap v) (a.numberTrialMap v)
  have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  dsimp only at ht
  rw [hform] at ht
  have hl := (ht.sub (tendsto_const_nhds (x :=
    (((pekarGaussianNormalization/α^3)*α⁻¹*
      ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
        (pekarCutoffResponseWeight α) (a.trialMap v)):ℝ):ℂ)))).norm
  apply le_of_tendsto hl
  obtain ⟨N,hN⟩ := exists_nat_ge α
  filter_upwards [eventually_ge_atTop N] with k hk
  apply hcutoff bF α hα ε η a v P hP (positiveNatCutoff k)
  have hNk : (N:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  change α≤(k:ℝ)+1
  linarith

/-- The complete actual mixed centered energy, with the coefficient used
in the final E−2α⁻¹G+α⁻²K expansion. -/
theorem crossEnergy_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let u := pekarProductFiberFormInput b α P (a.trialMap v)
      let w := pekarCorrectionFiberFormInput b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v)
      |(fiberHamiltonianForm b α hα P u w).re-
        (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*(⟪u.val,w.val⟫_ℂ).re-
        (pekarGaussianNormalization/α^3)*α⁻¹*
          ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
            (pekarCutoffResponseWeight α) (a.trialMap v))|≤
        C*α^(-9/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨C,hC,h⟩ := pekarProductCorrectionCenteredCross_complex_bound (I:=I) b n hσ
  refine ⟨C,hC,?_⟩
  intro bF α hα ε η a v P hP
  dsimp only
  have hh := (Complex.abs_re_le_norm _).trans (h bF α hα ε η a v P hP)
  simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using hh

end Spatial
