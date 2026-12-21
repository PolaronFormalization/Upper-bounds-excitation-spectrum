import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedCorrectedGram
import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Matched-cutoff power bounds for the concrete physical Gram error.
These bounds keep every analytic constant fixed before the coupling and
allow the translation exponent to approach one. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace BigOperators Classical Topology
set_option maxRecDepth 4000
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
namespace Spatial
open Analysis Bosons

theorem inverse_nat_power_eq_rpow (α : ℝ) (hα : 0<α) (m : ℕ) :
    (α^m)⁻¹=α^(-(m:ℝ)) := by
  rw [Real.rpow_neg hα.le,Real.rpow_natCast]

theorem rpow_mul_inverse_nat_power (α a : ℝ) (hα : 0<α) (m : ℕ) :
    α^a*(α^m)⁻¹=α^(a-(m:ℝ)) := by
  rw [inverse_nat_power_eq_rpow α hα m,← Real.rpow_add hα]
  rfl

/-- Gaussian tails admit fixed bounds by every inverse natural power. -/
theorem exists_gaussian_inverse_power_bound (m : ℕ) {b : ℝ} (hb : 0<b) :
    ∃ C : ℝ, 0≤C ∧ ∀ α : ℝ, 0<α → Real.exp (-b*α^2)≤C*α^(-(m:ℝ)) := by
  obtain ⟨C,hC,h⟩ := exists_gaussian_polynomial_bound m hb
  refine ⟨C,hC,fun α hα => ?_⟩
  have he : Real.exp (-(b/2)*α^2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg α])
  have hh := (h α hα.le).trans ((mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one C))
  have hd : Real.exp (-b*α^2)≤C/(α^m) :=
    (le_div_iff₀ (pow_pos hα m)).mpr (by simpa only [mul_comm] using hh)
  simpa only [div_eq_mul_inv,inverse_nat_power_eq_rpow α hα m] using hd

theorem pekarGramTranslationCoefficient_matched {A α : ℝ} (hA : 0≤A) (hα : 0<α) (p : ℝ) :
    pekarGramTranslationCoefficient (A*Real.sqrt α) p α=
      (8:ℝ)^(1-p)*A^p*α^(-p/2) := by
  unfold pekarGramTranslationCoefficient
  rw [Real.mul_rpow hA (Real.sqrt_nonneg α),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hα.le]
  calc
    _ = ((8:ℝ)^(1-p)*A^p)*(α^((1/2:ℝ)*p)*α^(-p)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hα]
      congr 2
      ring

def pekarMatchedGramCoefficients (C A p : ℝ) : Fin 5 → ℝ :=
  ![(8:ℝ)^(1-p)*A^p,
    (8:ℝ)^(1-p)*A^p+2*C*pekarMomentumTranslationNormConstant+pekarElectronTranslationConstant,
    C*(2*pekarDerivativeNormSum 2 []+pekarMomentumTranslationNormConstant^2/2),
    4*pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass),
    C*pekarSqueezedQuarticConstant]

theorem pekarMatchedGramCoefficients_nonneg {C A : ℝ} (hC : 0≤C) (hA : 0≤A)
    (p : ℝ) (k : Fin 5) : 0≤pekarMatchedGramCoefficients C A p k := by
  fin_cases k <;> dsimp [pekarMatchedGramCoefficients] <;>
    positivity [pekarMomentumTranslationNormConstant_nonneg,pekarElectronTranslationConstant_nonneg,
      pekarDerivativeNormSum_nonneg 2 [],pekarPhaseCubicConstant_nonneg,pekarSqueezedQuarticConstant_nonneg]

theorem pekarLeadingGramErrorCoefficients_matched_bound {C A α p : ℝ}
    (hC : 0≤C) (hA : 0≤A) (hα : 1≤α) (hp : 0≤p) (hp1 : p≤1) (k : Fin 5) :
    pekarLeadingGramErrorCoefficients C (A*Real.sqrt α) p α k≤
      pekarMatchedGramCoefficients C A p k*α^((k.val:ℝ)-p/2) := by
  have hαpos : 0<α := zero_lt_one.trans_le hα
  have hα0 := hαpos.le
  have hS : 0≤(8:ℝ)^(1-p)*A^p := by positivity
  have hM := pekarMomentumTranslationNormConstant_nonneg
  have hE := pekarElectronTranslationConstant_nonneg
  have hD := pekarDerivativeNormSum_nonneg 2 []
  have hF := pekarPhaseCubicConstant_nonneg
  have hQ := pekarSqueezedQuarticConstant_nonneg
  fin_cases k
  · change pekarGramTranslationCoefficient (A*Real.sqrt α) p α≤
      ((8:ℝ)^(1-p)*A^p)*α^((0:ℝ)-p/2)
    rw [zero_sub,← neg_div,pekarGramTranslationCoefficient_matched hA hαpos p]
  · change pekarGramTranslationCoefficient (A*Real.sqrt α) p α*α+
        2*C*pekarMomentumTranslationNormConstant+pekarElectronTranslationConstant≤
      ((8:ℝ)^(1-p)*A^p+2*C*pekarMomentumTranslationNormConstant+pekarElectronTranslationConstant)*α^(1-p/2)
    rw [pekarGramTranslationCoefficient_matched hA hαpos p]
    have hpow : α^(-p/2)*α=α^(1-p/2) := by
      calc
        _ = α^(-p/2)*α^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hαpos]; congr 1; ring
    have hone : 1≤α^(1-p/2) := Real.one_le_rpow hα (by linarith)
    have hc : 0≤2*C*pekarMomentumTranslationNormConstant+pekarElectronTranslationConstant := by positivity
    have hh := mul_le_mul_of_nonneg_left hone hc
    rw [mul_one] at hh
    rw [mul_assoc ((8:ℝ)^(1-p)*A^p),hpow]
    nlinarith only [hh]
  · change C*(2*pekarDerivativeNormSum 2 []*α+pekarMomentumTranslationNormConstant^2/2)≤
      (C*(2*pekarDerivativeNormSum 2 []+pekarMomentumTranslationNormConstant^2/2))*α^(2-p/2)
    have ha : α≤α^(2-p/2) := by
      exact (Real.rpow_one α).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hα (by linarith : (1:ℝ)≤2-p/2))
    have h1 : 1≤α^(2-p/2) := Real.one_le_rpow hα (by linarith)
    have hmul1 := mul_le_mul_of_nonneg_left ha (show 0≤2*pekarDerivativeNormSum 2 [] by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left h1 (show 0≤pekarMomentumTranslationNormConstant^2/2 by positivity)
    have hinner : 2*pekarDerivativeNormSum 2 []*α+pekarMomentumTranslationNormConstant^2/2≤
      (2*pekarDerivativeNormSum 2 []+pekarMomentumTranslationNormConstant^2/2)*α^(2-p/2) := by nlinarith
    exact (mul_le_mul_of_nonneg_left hinner hC).trans_eq (by ring)
  · change (4*pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass))*α≤
      (4*pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass))*α^(3-p/2)
    have ha : α≤α^(3-p/2) := by
      exact (Real.rpow_one α).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hα (by linarith : (1:ℝ)≤3-p/2))
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  · change C*α^2*pekarSqueezedQuarticConstant≤
      (C*pekarSqueezedQuarticConstant)*α^(4-p/2)
    have ha : α^2≤α^(4-p/2) := by
      exact (Real.rpow_two α).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hα (by linarith : (2:ℝ)≤4-p/2))
    calc
      _ = (C*pekarSqueezedQuarticConstant)*α^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (mul_nonneg hC hQ)

theorem pekarLeadingGramErrorBound_nonneg (c p : ℝ) {C A α : ℝ}
    (hC : 0≤C) (hA : 0≤A) (hα : 0≤α) : 0≤pekarLeadingGramErrorBound c C A p α := by
  unfold pekarLeadingGramErrorBound
  apply add_nonneg
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg
      (mul_nonneg (pekarLeadingGramErrorCoefficients_nonneg hC hA hα p k)
        (inv_nonneg.mpr (pow_nonneg hα _))) (gaussianMoment_nonneg _ _))
  · exact mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _)))
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hα _)) (gaussianMoment_nonneg _ _)))

/-- The actual leading Gram error has the expected matched-cutoff power. -/
theorem pekarLeadingGramErrorBound_matched_bound {c C A p : ℝ}
    (hc : 0<c) (hC : 0≤C) (hA : 0≤A) (hp : 0≤p) (hp1 : p≤1) :
    ∃ D : ℝ, 0≤D ∧ ∀ α : ℝ, 1≤α →
      pekarLeadingGramErrorBound c C (A*Real.sqrt α) p α≤D*α^(-3-p/2) := by
  let K := ∑ k : Fin 5, pekarMatchedGramCoefficients C A p k*
    gaussianMoment (V := Spatial.EuclideanSpace3) k.val (pekarGramGaussianDecay c p)
  have hK : 0≤K := Finset.sum_nonneg (fun k _ => mul_nonneg
    (pekarMatchedGramCoefficients_nonneg hC hA p k) (gaussianMoment_nonneg _ _))
  let T := 4*(∫ y : Spatial.EuclideanSpace3, ‖pekarElectronAutocorrelation y‖)+
    gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient/2)
  have hT : 0≤T := add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _)))
    (gaussianMoment_nonneg _ _)
  obtain ⟨G,hG,hgauss⟩ := exists_gaussian_inverse_power_bound 4 (pekarGramExteriorRate_pos hc)
  refine ⟨K+G*T,add_nonneg hK (mul_nonneg hG hT),fun α hα => ?_⟩
  have hαpos : 0<α := zero_lt_one.trans_le hα
  have hfinite :
      (∑ k : Fin 5, pekarLeadingGramErrorCoefficients C (A*Real.sqrt α) p α k*
        (α^(3+k.val))⁻¹*gaussianMoment (V := Spatial.EuclideanSpace3) k.val (pekarGramGaussianDecay c p))≤
      K*α^(-3-p/2) := by
    change _≤(∑ k : Fin 5, pekarMatchedGramCoefficients C A p k*
      gaussianMoment (V := Spatial.EuclideanSpace3) k.val (pekarGramGaussianDecay c p))*α^(-3-p/2)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    have hpw := rpow_mul_inverse_nat_power α ((k.val:ℝ)-p/2) hαpos (3+k.val)
    have hexp : (k.val:ℝ)-p/2-((3+k.val:ℕ):ℝ)=-3-p/2 := by push_cast; ring
    rw [hexp] at hpw
    calc
      _ ≤ (pekarMatchedGramCoefficients C A p k*α^((k.val:ℝ)-p/2))*
          (α^(3+k.val))⁻¹*gaussianMoment (V := Spatial.EuclideanSpace3) k.val (pekarGramGaussianDecay c p) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pekarLeadingGramErrorCoefficients_matched_bound hC hA hα hp hp1 k)
            (inv_nonneg.mpr (pow_nonneg hαpos.le _))) (gaussianMoment_nonneg _ _)
      _ = _ := by
        calc
          _ = (pekarMatchedGramCoefficients C A p k*
            gaussianMoment (V := Spatial.EuclideanSpace3) k.val (pekarGramGaussianDecay c p))*
            (α^((k.val:ℝ)-p/2)*(α^(3+k.val))⁻¹) := by ring
          _ = _ := by rw [hpw]
  have hinv : (α^3)⁻¹≤1 := by
    rw [inverse_nat_power_eq_rpow α hαpos 3]
    exact Real.rpow_le_one_of_one_le_of_nonpos hα (by norm_num)
  have htail : Real.exp (-pekarGramExteriorRate c*α^2)*
      (4*(∫ y : Spatial.EuclideanSpace3, ‖pekarElectronAutocorrelation y‖)+
        (α^3)⁻¹*gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient/2))≤
      (G*T)*α^(-3-p/2) := by
    have hinner := add_le_add_left
      (mul_le_mul_of_nonneg_right hinv
        (gaussianMoment_nonneg (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient/2)))
      (4*(∫ y : Spatial.EuclideanSpace3, ‖pekarElectronAutocorrelation y‖))
    rw [one_mul] at hinner
    have hg : Real.exp (-pekarGramExteriorRate c*α^2)≤G*α^(-3-p/2) :=
      (hgauss α hαpos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hα (by norm_num; linarith)) hG)
    have hi0 : 0≤4*(∫ y : Spatial.EuclideanSpace3, ‖pekarElectronAutocorrelation y‖)+
        (α^3)⁻¹*gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient/2) :=
      add_nonneg (mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _)))
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hαpos.le _)) (gaussianMoment_nonneg _ _))
    have hinner' : 4*(∫ y : Spatial.EuclideanSpace3, ‖pekarElectronAutocorrelation y‖)+
        (α^3)⁻¹*gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient/2)≤T := by
      dsimp [T]
      linarith only [hinner]
    exact (mul_le_mul hg hinner' hi0 (mul_nonneg hG (Real.rpow_nonneg hαpos.le _))).trans_eq
      (by dsimp [T] <;> ring)
  exact (add_le_add hfinite htail).trans_eq (by ring)

/-- The actual physical correction norm retains the Gaussian α⁻³ scale
when its electron cutoff is chosen equal to α. -/
theorem pekarCorrectionGramBound_matched_bound {c : ℝ} (hc : 0<c) (r : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ α : ℝ, 1≤α → pekarCorrectionGramBound c r α α≤D*α^(-3:ℝ) := by
  obtain ⟨G,hG,hgauss⟩ := exists_gaussian_inverse_power_bound 6 hc
  let D := pekarCorrectionDampingBound r^2*
    (gaussianMoment (V := Spatial.EuclideanSpace3) 0 c+(32/3*Real.pi)*G)
  have hD : 0≤D := mul_nonneg (sq_nonneg _)
    (add_nonneg (gaussianMoment_nonneg _ _) (by positivity))
  refine ⟨D,hD,fun α hα => ?_⟩
  have hαpos : 0<α := zero_lt_one.trans_le hα
  have hpw : α^3*α^(-6:ℝ)=α^(-3:ℝ) := by
    calc
      _ = α^(3:ℝ)*α^(-6:ℝ) :=
        congrArg (fun x : ℝ => x*α^(-6:ℝ)) (Real.rpow_natCast α 3).symm
      _ = _ := by rw [← Real.rpow_add hαpos]; norm_num
  have htail : α^3*Real.exp (-c*α^2)≤G*α^(-3:ℝ) :=
    (mul_le_mul_of_nonneg_left (hgauss α hαpos) (pow_nonneg hαpos.le 3)).trans_eq (by
      change α^3*(G*α^(-6:ℝ))=G*α^(-3:ℝ)
      rw [mul_left_comm,hpw])
  unfold pekarCorrectionGramBound
  rw [inverse_nat_power_eq_rpow α hαpos 3]
  have hinner := add_le_add_left
    (mul_le_mul_of_nonneg_left htail (show 0≤(32/3:ℝ)*Real.pi by positivity))
    (α^(-3:ℝ)*gaussianMoment (V := Spatial.EuclideanSpace3) 0 c)
  have hh := mul_le_mul_of_nonneg_left hinner (sq_nonneg (pekarCorrectionDampingBound r))
  exact (by convert hh using 1 <;> dsimp [D] <;> ring)


/-- At the matched cutoff, the full corrected physical Gram error has
one fixed power, uniformly in every finite squeezing approximation. -/
theorem pekarCorrectedGramErrorBound_matched_bound {c₀ c₁ C A p : ℝ}
    (hc₀ : 0<c₀) (hc₁ : 0<c₁) (hC : 0≤C) (hA : 0≤A)
    (hp : 0≤p) (hp1 : p≤1) (r : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ α : ℝ, 1≤α →
      pekarCorrectedGramErrorBound c₀ c₁ C (A*Real.sqrt α) p r α α≤
        D*α^(-3-p/2) := by
  obtain ⟨D₀,hD₀,hEbound⟩ := pekarLeadingGramErrorBound_matched_bound hc₀ hC hA hp hp1
  obtain ⟨D₁,hD₁,hBbound⟩ := pekarCorrectionGramBound_matched_bound hc₁ r
  let S := Real.sqrt (pekarGaussianNormalization+D₀)*Real.sqrt (4*D₁)
  have hS : 0≤S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨D₀+2*S+4*D₁,by positivity,fun α hα => ?_⟩
  have hαpos : 0<α := zero_lt_one.trans_le hα
  let E := pekarLeadingGramErrorBound c₀ C (A*Real.sqrt α) p α
  let B := pekarCorrectionGramBound c₁ r α α
  let z := α^(-3:ℝ)
  let t := α^(-p/2)
  have hz : 0≤z := Real.rpow_nonneg hαpos.le _
  have ht : 0≤t := Real.rpow_nonneg hαpos.le _
  have ht1 : t≤1 := Real.rpow_le_one_of_one_le_of_nonpos hα (by linarith)
  have hzt : z*t=α^(-3-p/2) := by
    dsimp [z,t]
    rw [← Real.rpow_add hαpos]
    congr 1
    ring
  have hE0 : 0≤E := pekarLeadingGramErrorBound_nonneg c₀ p hC
    (mul_nonneg hA (Real.sqrt_nonneg α)) hαpos.le
  have hB0 : 0≤B := pekarCorrectionGramBound_nonneg c₁ r hαpos.le hαpos.le
  have hE : E≤D₀*z*t := (hEbound α hα).trans_eq (by rw [mul_assoc,hzt])
  have hE' : E≤D₀*z := hE.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht1 (mul_nonneg hD₀ hz)])
  have hB : B≤D₁*z := hBbound α hα
  have hN : |pekarGaussianNormalization/α^3|=pekarGaussianNormalization*z := by
    rw [abs_of_nonneg (div_nonneg pekarGaussianNormalization_pos.le (pow_nonneg hαpos.le 3)),
      div_eq_mul_inv,inverse_nat_power_eq_rpow α hαpos 3]
    norm_num [z]
  have hs₀ : Real.sqrt (pekarGaussianNormalization*z+E)≤
      Real.sqrt (pekarGaussianNormalization+D₀)*Real.sqrt z :=
    (Real.sqrt_le_sqrt (show pekarGaussianNormalization*z+E≤
      (pekarGaussianNormalization+D₀)*z by nlinarith only [hE'])).trans_eq
      (Real.sqrt_mul (add_nonneg pekarGaussianNormalization_pos.le hD₀) z)
  have hs₁ : Real.sqrt (4*B)≤Real.sqrt (4*D₁)*Real.sqrt z :=
    (Real.sqrt_le_sqrt (show 4*B≤(4*D₁)*z by nlinarith only [hB])).trans_eq
      (Real.sqrt_mul (by positivity) z)
  have hprod : Real.sqrt (pekarGaussianNormalization*z+E)*Real.sqrt (4*B)≤S*z := by
    calc
      _ ≤ (Real.sqrt (pekarGaussianNormalization+D₀)*Real.sqrt z)*
          (Real.sqrt (4*D₁)*Real.sqrt z) :=
        mul_le_mul hs₀ hs₁ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = S*z := by
        calc
          _ = S*(Real.sqrt z)^2 := by dsimp [S]; ring
          _ = _ := by rw [Real.sq_sqrt hz]
  have hinv : α⁻¹≤t := by
    calc
      _ = α^(-1:ℝ) := (Real.rpow_neg_one α).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have hinv2 : α⁻¹^2≤t := by
    calc
      _ = (α^2)⁻¹ := inv_pow α 2
      _ = α^(-2:ℝ) := inverse_nat_power_eq_rpow α hαpos 2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have hcross : 2*α⁻¹*Real.sqrt (pekarGaussianNormalization*z+E)*Real.sqrt (4*B)≤
      (2*S)*z*t := by
    have hfirst := mul_le_mul_of_nonneg_left hprod (show 0≤2*α⁻¹ by positivity)
    have hsecond := mul_le_mul_of_nonneg_right hinv (show 0≤2*S*z by positivity)
    nlinarith only [hfirst,hsecond]
  have hlast : α⁻¹^2*(4*B)≤(4*D₁)*z*t := by
    have hfirst := mul_le_mul_of_nonneg_left hB (show 0≤α⁻¹^2*4 by positivity)
    have hsecond := mul_le_mul_of_nonneg_right hinv2 (show 0≤4*D₁*z by positivity)
    nlinarith only [hfirst,hsecond]
  change |E|+2*α⁻¹*Real.sqrt (|pekarGaussianNormalization/α^3|+|E|)*Real.sqrt (4*B)+
    α⁻¹^2*(4*B)≤(D₀+2*S+4*D₁)*α^(-3-p/2)
  rw [abs_of_nonneg hE0,hN,← hzt]
  nlinarith only [hE,hcross,hlast]

end Spatial
