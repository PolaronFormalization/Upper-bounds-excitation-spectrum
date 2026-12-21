import ExcitationUpperBound.Energy.Product.ProductEnergyLocal
import ExcitationUpperBound.Energy.Product.ProductEnergyExterior
import ExcitationUpperBound.Energy.Product.ProductEnergyIdentity
import ExcitationUpperBound.Trial.ZeroPointGaussian
import ExcitationUpperBound.Variational.GramPowerBounds
import ExcitationUpperBound.Analysis.HolderExponentChoice

/-! Integration of the complete physical product-energy error. The result
is stated for the original singular fiber Hamiltonian and its actual trial. -/

noncomputable section
set_option maxHeartbeats 700000
namespace Spatial
open Analysis Bosons MeasureTheory
open scoped InnerProductSpace

theorem pekarProductEnergyGaussian_integrable {α : ℝ} (hα : 0<α) (Γ : PhononNumberGraph) :
    Integrable (pekarProductEnergyGaussian α Γ) := by
  have hz : Integrable (fun y : Spatial.EuclideanSpace3 => Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) := by
    simpa only [neg_mul] using gaussian_norm_integrable (V:=Spatial.EuclideanSpace3)
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))
  have h2 : Integrable (fun y : Spatial.EuclideanSpace3 => ‖y‖^2*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) := by
    simpa only [neg_mul] using gaussian_moment_integrable (V:=Spatial.EuclideanSpace3) 2
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))
  convert! (hz.const_mul (α⁻¹^2*‖numberHalfMap (numberGraphFormInclusion Γ)‖^2)).sub
    (h2.const_mul (pekarGaussianCoefficient*‖numberDomainEmbedding 1 zero_le_one Γ‖^2)) using 1
  ext y
  dsimp only [Pi.sub_apply,pekarProductEnergyGaussian]
  ring

theorem pekarProductEnergyGaussian_integral {α : ℝ} (hα : 0<α) (Γ : PhononNumberGraph) :
    (∫ y,pekarProductEnergyGaussian α Γ y)=
      (pekarGaussianNormalization/α^3)*α⁻¹^2*
        (‖numberHalfMap (numberGraphFormInclusion Γ)‖^2-(3/2:ℝ)*‖numberDomainEmbedding 1 zero_le_one Γ‖^2) := by
  have hz : Integrable (fun y : Spatial.EuclideanSpace3 => Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) := by
    simpa only [neg_mul] using gaussian_norm_integrable (V:=Spatial.EuclideanSpace3)
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))
  have h2 : Integrable (fun y : Spatial.EuclideanSpace3 =>
      (-pekarGaussianCoefficient*‖y‖^2)*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) := by
    convert! (gaussian_moment_integrable (V:=Spatial.EuclideanSpace3) 2
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))).const_mul (-pekarGaussianCoefficient) using 1
    ext y
    ring
  have he : pekarProductEnergyGaussian α Γ=fun y : Spatial.EuclideanSpace3 =>
      (α⁻¹^2*‖numberHalfMap (numberGraphFormInclusion Γ)‖^2)*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)+
      ‖numberDomainEmbedding 1 zero_le_one Γ‖^2*
        ((-pekarGaussianCoefficient*‖y‖^2)*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) := by
    funext y
    unfold pekarProductEnergyGaussian
    ring
  rw [he,integral_add (hz.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul,
    pekarGaussian_integral α hα,pekarTranslationVacuumGaussian_integral hα]
  field_simp
  <;> ring

theorem pekarProductCenteredEnergy_integral {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) :
    let u := pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
      (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2=
      ∫ y,(pekarProductEnergyKernel b α P Γ y).re := by
  dsimp only
  have h := congrArg Complex.re (pekarProductEnergyKernel_integral_eq b α hα P Γ)
  have hu : (⟪(pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val,
      (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val⟫_ℂ).re=
      ‖(pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜:=ℂ)
      (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val)
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hu] at h
  change _=(∫ y,pekarProductEnergyKernel b α P Γ y).re at h
  have hi : (∫ y,pekarProductEnergyKernel b α P Γ y).re=
      ∫ y,(pekarProductEnergyKernel b α P Γ y).re := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re
      (pekarProductEnergyKernel_integrable b α P Γ)).symm
  exact h.trans hi

/-- All Gaussian and exterior estimates are integrated, uniformly over the
actual selected squeezed spaces. The exponent tends to −11/2. -/
theorem pekarProductCenteredEnergy_matched_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r) {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ C : ℝ,0≤C ∧ ∀ (α : ℝ) (hα : 1≤α) (ε η : ℝ)
      (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let u := pekarProductFiberFormInput b α P (a.trialMap v)
      |SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
        (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2-
        (pekarGaussianNormalization/α^3)*α⁻¹^2*
          (‖numberHalfMap (a.trialMap v)‖^2-(3/2:ℝ)*‖a.physicalVector v‖^2)|≤
      C*α^(-5-((1-(1:ℝ)/(r:ℝ))*q)/2)*‖a.physicalVector v‖^2 := by
  obtain ⟨d,hd,C,hC,hlocal⟩ := pekarProductEnergyKernel_local_bound b n r hr hq hq1
  obtain ⟨e,he,hexterior⟩ := pekarProductEnergyKernel_exterior_bound b n
  obtain ⟨D,hD,htail⟩ := exists_gaussian_inverse_power_bound 6 he
  let M := (2:ℝ)^6*(gaussianMoment (V:=Spatial.EuclideanSpace3) 0 d+gaussianMoment (V:=Spatial.EuclideanSpace3) 6 d)
  let T := ∫ y,pekarProductEnergyTailEnvelope n y
  have hM : 0≤M := by dsimp only [M]; positivity [gaussianMoment_nonneg (V:=Spatial.EuclideanSpace3) 0 d,gaussianMoment_nonneg (V:=Spatial.EuclideanSpace3) 6 d]
  have hT : 0≤T := integral_nonneg (pekarProductEnergyTailEnvelope_nonneg n)
  refine ⟨C*M+D*T,by positivity,?_⟩
  intro α hα ε η a v P hP
  dsimp only
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let t := (1-(1:ℝ)/(r:ℝ))*q
  let N := ‖a.physicalVector v‖^2
  let f : Spatial.EuclideanSpace3→ℝ := fun y => (pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re-
    pekarProductEnergyGaussian α (a.numberTrialMap v) y
  let g : Spatial.EuclideanSpace3→ℝ := fun y =>
    (C*α^(-2-t/2)*scaledGaussianEnvelope 6 d α y+Real.exp (-e*α^2)*pekarProductEnergyTailEnvelope n y)*N
  have hp := scaledGaussianEnvelope_integrable_and_integral_bound (V:=Spatial.EuclideanSpace3) 6 hd hα0
  have hpoly : Integrable (fun y : Spatial.EuclideanSpace3 => C*α^(-2-t/2)*scaledGaussianEnvelope 6 d α y) := hp.1.const_mul _
  have htailint := (pekarProductEnergyTailEnvelope_integrable n).const_mul (Real.exp (-e*α^2))
  have hg : Integrable g := (hpoly.add htailint).mul_const N
  have hpoint (y : Spatial.EuclideanSpace3) : ‖f y‖≤g y := by
    rw [Real.norm_eq_abs]
    by_cases hy : ‖y‖≤pekarTranslationVacuumRadius
    · exact (hlocal α hα ε η a v P y hP hy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (mul_nonneg (Real.exp_pos _).le (pekarProductEnergyTailEnvelope_nonneg n y))) (sq_nonneg _))
    · exact (hexterior α ε η a v α hα P y hP (le_of_not_ge hy)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
          (show 0≤C*α^(-2-t/2)*scaledGaussianEnvelope 6 d α y by
            positivity [scaledGaussianEnvelope_nonneg 6 d hα0.le y])) (sq_nonneg _))
  have hb := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpoint)
  have hfi : (∫ y,f y)=SpatialVariational.energy (fiberHamiltonianForm b α hα P)
      (pekarProductFiberFormInput b α P (a.trialMap v))-
      (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*
        ‖(pekarProductFiberFormInput b α P (a.trialMap v)).val‖^2-
      (pekarGaussianNormalization/α^3)*α⁻¹^2*
        (‖numberHalfMap (a.trialMap v)‖^2-(3/2:ℝ)*‖a.physicalVector v‖^2) := by
    have hk := (pekarProductEnergyKernel_integrable b α P (a.numberTrialMap v)).re
    change Integrable (fun y => (pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re) at hk
    change (∫ y,(pekarProductEnergyKernel b α P (a.numberTrialMap v) y).re-
      pekarProductEnergyGaussian α (a.numberTrialMap v) y)=_
    rw [integral_sub hk (pekarProductEnergyGaussian_integrable hα0 _),
      ← pekarProductCenteredEnergy_integral b α hα P (a.numberTrialMap v),
      pekarProductEnergyGaussian_integral hα0]
    have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
      finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
    rw [hform,a.numberTrialMap_embedding]
  rw [hfi,Real.norm_eq_abs] at hb
  apply hb.trans
  rw [show g=fun y : Spatial.EuclideanSpace3 =>
    (C*α^(-2-t/2)*scaledGaussianEnvelope 6 d α y+Real.exp (-e*α^2)*pekarProductEnergyTailEnvelope n y)*N from rfl,
    integral_mul_const,integral_add hpoly htailint,integral_const_mul,integral_const_mul]
  have hmoment : (∫ y : Spatial.EuclideanSpace3,scaledGaussianEnvelope 6 d α y)≤M*(α^3)⁻¹ := by
    simpa only [Spatial.EuclideanSpace3,finrank_euclideanSpace_fin] using hp.2
  have hp1 : t≤1 := (mul_le_mul (sub_le_self 1 (by positivity : (0:ℝ)≤1/(r:ℝ))) hq1.le hq zero_le_one).trans_eq (one_mul _)
  have hpower : α^(-6:ℝ)≤α^(-5-t/2) := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hmoment (show 0≤C*α^(-2-t/2) by positivity)
  have h2 := mul_le_mul_of_nonneg_right ((htail α hα0).trans
    (mul_le_mul_of_nonneg_left hpower hD)) hT
  have hmuleq : α^(-2-t/2)*(α^3)⁻¹=α^(-5-t/2) := by
    rw [rpow_mul_inverse_nat_power α (-2-t/2) hα0 3]
    congr 1
    norm_num
    <;> ring
  have hmain : C*α^(-2-t/2)*(∫ y : Spatial.EuclideanSpace3,scaledGaussianEnvelope 6 d α y)≤C*M*α^(-5-t/2) := by
    apply h1.trans_eq
    calc
      _ = C*M*(α^(-2-t/2)*(α^3)⁻¹) := by ring
      _ = _ := by rw [hmuleq]
  exact (mul_le_mul_of_nonneg_right (add_le_add hmain h2) (sq_nonneg _)).trans_eq (by dsimp only [N,t]; ring)

/-- The uncorrected part of the actual Hamiltonian energy has the required
−3/2 translation-vacuum term and an arbitrarily small exponent loss. -/
theorem productEnergy_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (α : ℝ) (hα : 1≤α) (ε η : ℝ)
      (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let u := pekarProductFiberFormInput b α P (a.trialMap v)
      |SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
        (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2-
        (pekarGaussianNormalization/α^3)*α⁻¹^2*
          (‖numberHalfMap (a.trialMap v)‖^2-(3/2:ℝ)*‖a.physicalVector v‖^2)|≤
      C*α^(-11/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨r,hr,q,hq,hq1,hgain⟩ := exists_integer_gaussian_interpolation_exponent hσ
  obtain ⟨C,hC,h⟩ := pekarProductCenteredEnergy_matched_bound b n r hr hq hq1
  refine ⟨C,hC,?_⟩
  intro α hα ε η a v P hP
  exact (h α hα ε η a v P hP).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hα (by linarith :
        -5-((1-(1:ℝ)/(r:ℝ))*q)/2≤-11/2+σ)) hC) (sq_nonneg _))

end Spatial
