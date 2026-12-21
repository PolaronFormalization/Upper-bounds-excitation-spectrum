import ExcitationUpperBound.Energy.Correction.CorrectionCenteredKernel
import ExcitationUpperBound.Energy.Cross.CrossFieldScale

/-! The complete original correction kernel at the matched electron and
ultraviolet cutoffs has a uniform polynomial Gaussian error density. -/
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

private theorem correction_kernel_error {a n v g : ℂ} {s A N V : ℝ}
    (hs : 0≤s) (ha : ‖a-g‖≤A) (hn : ‖n‖≤N) (hv : ‖v‖≤V) :
    ‖a+(s:ℂ)*n+v-g‖≤A+s*N+V := by
  have hsn : ‖(s:ℂ)*n‖≤s*N := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hn hs
  have h := (norm_add_le ((a-g)+(s:ℂ)*n) v).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hsn)) hv)
  convert h using 1 <;> congr 1 <;> ring

/-- Every term in the literal centered correction energy has been bounded,
including the original singular interaction after cutoff removal. -/
theorem pekarCorrectionCenteredKernel_local_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ d : ℝ,0<d ∧ ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1) → ℂ) (P y : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      ‖pekarCorrectionCenteredKernel b bF α (lt_of_lt_of_le zero_lt_one hα)
          α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v) α hα P y-
        (pekarCorrectionResponseGaussian α α (a.numberTrialMap v) y:ℂ)‖≤
        C*α^(-((1-(1:ℝ)/(r:ℝ))*q)/2)*scaledGaussianEnvelope 6 d α y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,ha⟩ := pekarSelectedCorrectionElectron_response_error (I := I) b n r hr hq hq1.le
  obtain ⟨cN,hcN,hN⟩ := pekarSelectedCorrectionNumber_gaussian_bound (I := I) b n
  obtain ⟨cV,hcV,hV⟩ := pekarSelectedCorrectionField_gaussian_bound (I := I) b n
  let d := min (c*(1-q)) (min (pekarGaussianCoefficient/2) (min cN cV))
  have hd : 0<d := lt_min (mul_pos hc (sub_pos.mpr hq1))
    (lt_min (half_pos pekarGaussianCoefficient_pos) (lt_min hcN hcV))
  let D := pekarSelectedCorrectionGaussianConstant n
  let A := pekarCenteredElectronFormBound*pekarWeylFreezingCoefficient C D q
  let W := pekarCorrectionLocalGaussianConstant n*pekarLocalWeylScaleConstant
  let B := 2*pekarCorrectionResponseCoefficientBound n
  let N := pekarSelectedCorrectionNumberConstant n
  let V := pekarSelectedCorrectionFieldConstant n
  have hD : 0≤D := pekarSelectedCorrectionGaussianConstant_nonneg n
  have hA : 0≤A := mul_nonneg pekarCenteredElectronFormBound_nonneg
    (pekarWeylFreezingCoefficient_nonneg hC hD q)
  have hW : 0≤W := mul_nonneg (pekarCorrectionLocalGaussianConstant_nonneg n)
    pekarLocalWeylScaleConstant_nonneg
  have hB : 0≤B := by dsimp only [B];positivity [pekarCorrectionResponseCoefficientBound_nonneg n]
  have hN0 : 0≤N := pekarSelectedCorrectionNumberConstant_nonneg n
  have hV0 : 0≤V := pekarSelectedCorrectionFieldConstant_nonneg n
  refine ⟨d,hd,A+W+B+N+V,by positivity,?_⟩
  intro bF α hα ε η a v P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hy1 := hy.trans pekarTranslationVacuumRadius_le_one
  have hmin : min (‖y‖^2) 1=‖y‖^2 := min_eq_left (by nlinarith [norm_nonneg y])
  let t := (1-(1:ℝ)/(r:ℝ))*q
  have ht1 : t≤1 := (mul_le_mul (sub_le_self 1 (by positivity)) hq1.le hq zero_le_one).trans_eq (one_mul _)
  let Z := α^(-t/2)*scaledGaussianEnvelope 6 d α y
  let Q := ‖a.physicalVector v‖^2
  have hdF : d≤c*(1-q) := min_le_left _ _
  have hdW : d≤pekarGaussianCoefficient/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdB : d≤pekarGaussianCoefficient := hdW.trans (by linarith [pekarGaussianCoefficient_pos])
  have hdN : d≤cN := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdV : d≤cV := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfreeze := pekarWeylFreezingBound_matched_scale hc.le hC hD
    (trialTranslationExponent_nonneg r hr).2 (sub_le_self 1 (by positivity)) hq hq1.le
    (mul_le_mul_of_nonneg_right (crossTranslationExponent_le_halfExponent r) hq) hα P y hP hy1
  have hscaleF : pekarCenteredElectronFormBound*
      pekarWeylFreezingBound c C D (1-(1/2:ℝ)/(r:ℝ)) q α α P y≤A*Z := by
    have henv := mul_le_mul_of_nonneg_left
      (scaledGaussianEnvelope_mono (show 3≤6 by omega) hdF hα0.le y)
      (show 0≤pekarWeylFreezingCoefficient C D q*α^(-t/2) by positivity [pekarWeylFreezingCoefficient_nonneg hC hD q])
    have hh : pekarWeylFreezingBound c C D (1-(1/2:ℝ)/(r:ℝ)) q α α P y≤
        pekarWeylFreezingCoefficient C D q*Z := by
      apply hfreeze.trans
      convert henv using 1 <;> dsimp only [Z,scaledGaussianEnvelope,t] <;> ring
    exact (mul_le_mul_of_nonneg_left hh pekarCenteredElectronFormBound_nonneg).trans_eq
      (by dsimp only [A];ring)
  have hscaleW : pekarCorrectionLocalGaussianConstant n*pekarLocalWeylErrorPolynomial α y*
      Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)≤W*Z := by
    convert (mul_le_mul_of_nonneg_left (crossLocalWeyl_matched_scale hα (ht1.trans (by norm_num)) hdW y)
      (pekarCorrectionLocalGaussianConstant_nonneg n)) using 1 <;> (try dsimp only [W,Z]) <;> ring
  have hscaleB : pekarCorrectionResponseCoefficientBound n*Real.sqrt α*(α⁻¹+‖y‖)*
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)≤B*Z := by
    have hpos : 0≤1/Real.sqrt α := by positivity
    have h := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hpos)
      (Real.exp_pos (-pekarGaussianCoefficient*α^2*‖y‖^2)).le).trans
        (crossCoefficientGaussian_matched_scale hα ht1 hdB y)
    convert (mul_le_mul_of_nonneg_left h (pekarCorrectionResponseCoefficientBound_nonneg n)) using 1 <;>
      (try dsimp only [B,Z]) <;> ring
  have hs : 0≤α⁻¹ := inv_nonneg.mpr hα0.le
  have hs1 : α⁻¹≤1 := (inv_le_one₀ hα0).mpr hα
  have hs2 : α⁻¹^2≤α^(-t/2) := (show α⁻¹^2≤α⁻¹ by nlinarith).trans
    (inverse_le_rpow_half hα (ht1.trans (by norm_num)))
  have henv (k : ℝ) (hdk : d≤k) :
      Real.exp (-k*α^2*‖y‖^2)≤scaledGaussianEnvelope 6 d α y := by
    have h := scaledGaussianEnvelope_mono (show 0≤6 by omega) hdk hα0.le y
    simpa only [scaledGaussianEnvelope,pow_zero,one_mul] using h
  have hscaleN : α⁻¹^2*N*Real.exp (-cN*α^2*‖y‖^2)≤N*Z := by
    have h := mul_le_mul hs2 (henv cN hdN) (Real.exp_pos _).le (Real.rpow_nonneg hα0.le _)
    convert (mul_le_mul_of_nonneg_left h hN0) using 1 <;> (try dsimp only [Z]) <;> ring
  have hscaleV : α⁻¹*V*Real.exp (-cV*α^2*‖y‖^2)≤V*Z := by
    have h := mul_le_mul (inverse_le_rpow_half hα (ht1.trans (by norm_num)))
      (henv cV hdV) (Real.exp_pos _).le (Real.rpow_nonneg hα0.le _)
    convert (mul_le_mul_of_nonneg_left h hV0) using 1 <;> (try dsimp only [Z]) <;> ring
  have hae := ha bF α hα0 hα ε η a v α hα0 hα α hα0 P y hP hy
  have hne := hN bF α hα0 hα ε η a v α hα0 hα α P y
  have hve := hV bF α hα0 hα ε η a v α hα0 hα α hα P y hP
  rw [hmin] at hne hve
  have hfull := correction_kernel_error (sq_nonneg α⁻¹) hae hne hve
  change ‖pekarCorrectionCenteredKernel b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y-
    (pekarCorrectionResponseGaussian α α (a.numberTrialMap v) y:ℂ)‖≤_ at hfull
  apply hfull.trans
  have h1 := mul_le_mul_of_nonneg_right hscaleF (sq_nonneg ‖a.physicalVector v‖)
  have h2 := mul_le_mul_of_nonneg_right hscaleW (sq_nonneg ‖a.physicalVector v‖)
  have h3 := mul_le_mul_of_nonneg_right hscaleB (sq_nonneg ‖a.physicalVector v‖)
  have h4 := mul_le_mul_of_nonneg_right hscaleN (sq_nonneg ‖a.physicalVector v‖)
  have h5 := mul_le_mul_of_nonneg_right hscaleV (sq_nonneg ‖a.physicalVector v‖)
  dsimp only [Q,D,N,V,Z,t] at h1 h2 h3 h4 h5 ⊢
  nlinarith only [h1,h2,h3,h4,h5]

end Spatial
