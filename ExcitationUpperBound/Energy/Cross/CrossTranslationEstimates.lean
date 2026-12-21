import ExcitationUpperBound.Energy.Cross.CrossInternalLocal
import ExcitationUpperBound.Energy.Cross.CrossFieldExterior
import ExcitationUpperBound.Energy.Cross.TranslationCrossLocal
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalExteriorIntegral

/-! The physical translation-mode cross term is an odd Gaussian plus a
uniformly integrable small remainder. -/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

theorem pekarSelectedCrossTranslation_local_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ d : ℝ,0<d ∧ ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),1≤M → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      ‖pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y-
        pekarTranslationCrossGaussianReference bF α α (lt_of_lt_of_le zero_lt_one hα)
          α (lt_of_lt_of_le zero_lt_one hα) M (a.numberTrialMap v) y‖≤
        C*α^(-((1-(1:ℝ)/(r:ℝ))*q)/2)*scaledGaussianEnvelope 6 d α y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,hfreeze⟩ := pekarSelectedCrossField_matched_freezing (I := I)
    b n r hr pekarComplexTranslationProjection hq hq1
  let d := min c (pekarGaussianCoefficient/2)
  let D := pekarSelectedTranslationCrossLocalConstant n
  have hD : 0≤D := pekarSelectedTranslationCrossLocalConstant_nonneg n
  refine ⟨d,lt_min hc (half_pos pekarGaussianCoefficient_pos),C+D,add_nonneg hC hD,?_⟩
  intro bF α hα ε η a v M hM hM1 P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let t := (1-(1:ℝ)/(r:ℝ))*q
  have ht1 : t≤1 := (mul_le_mul (sub_le_self 1 (by positivity)) hq1.le hq zero_le_one).trans_eq (one_mul _)
  let Z := α^(-t/2)*scaledGaussianEnvelope 6 d α y
  let N := ‖a.physicalVector v‖^2
  have h1 := (hfreeze bF α hα ε η a v M hM hM1 P y hP hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (scaledGaussianEnvelope_mono (show 6≤6 by omega) (min_le_left c (pekarGaussianCoefficient/2)) hα0.le y)
      (show 0≤C*α^(-t/2) by positivity)) (sq_nonneg ‖a.physicalVector v‖))
  have hscale : D*α⁻¹*scaledGaussianEnvelope 5 (pekarGaussianCoefficient/2) α y≤D*Z := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (inverse_le_rpow_half hα (ht1.trans (by norm_num))) hD)
      (scaledGaussianEnvelope_mono (show 5≤6 by omega) (min_le_right c (pekarGaussianCoefficient/2)) hα0.le y)
      (scaledGaussianEnvelope_nonneg 5 (pekarGaussianCoefficient/2) hα0.le y) (by positivity)
    exact h.trans_eq (by dsimp only [Z,d];ring)
  have h2 := (pekarSelectedTranslationCross_local_bound bF n hα ε η a v P α hα0 hα M hM y hP hy).trans
    (mul_le_mul_of_nonneg_right hscale (sq_nonneg ‖a.physicalVector v‖))
  exact ((norm_sub_le_norm_sub_add_norm_sub _
    (pekarFrozenCrossFieldKernel bF pekarComplexTranslationProjection α P α hα0 α hα0 M hM (a.numberTrialMap v) y) _).trans
    (add_le_add h1 h2)).trans_eq (by dsimp only [D,Z,N,t,d];ring)

theorem pekarSelectedCrossTranslation_exterior_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ e : ℝ,0<e ∧ ∃ T : Spatial.EuclideanSpace3 → ℝ,(∀ y,0≤T y) ∧ Integrable T ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),1≤M → ∀ P y : Spatial.EuclideanSpace3,
      pekarTranslationVacuumRadius≤‖y‖ →
      ‖pekarCrossFieldKernel b bF pekarComplexTranslationProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y-
        pekarTranslationCrossGaussianReference bF α α (lt_of_lt_of_le zero_lt_one hα)
          α (lt_of_lt_of_le zero_lt_one hα) M (a.numberTrialMap v) y‖≤
        Real.exp (-e*α^2)*T y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,hkernel⟩ := pekarSelectedCrossField_exterior_bound (I:=I)
    b n pekarComplexTranslationProjection
  let d := pekarGaussianCoefficient*pekarTranslationVacuumRadius^2/2
  have hd : 0<d := by dsimp only [d];positivity [pekarGaussianCoefficient_pos,pekarTranslationVacuumRadius_pos]
  obtain ⟨D,hD,hpoly⟩ := exists_gaussian_polynomial_bound 1 hd
  let e := min c (d/2)
  have he : 0<e := lt_min hc (half_pos hd)
  let B := pekarTranslationCrossGaussianBound*(pekarSelectedNumberHalfConstant n)^2
  have hB : 0≤B := by dsimp only [B];positivity [pekarTranslationCrossGaussianBound_nonneg]
  let T := fun y : Spatial.EuclideanSpace3 => C*Real.exp (-(pekarElectronDecayRate/2)*‖y‖)+
    (B*D)*(‖y‖*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2))
  have hT : ∀ y,0≤T y := fun y => by dsimp only [T];positivity
  have hTint : Integrable T := by
    have hg : Integrable (fun y : Spatial.EuclideanSpace3 => ‖y‖*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)) := by
      simpa only [neg_mul,pow_one] using gaussian_moment_integrable (V:=Spatial.EuclideanSpace3) 1 (half_pos pekarGaussianCoefficient_pos)
    exact ((integrable_spatial_exp_neg_norm (half_pos pekarElectronDecayRate_pos)).const_mul C).add (hg.const_mul (B*D))
  refine ⟨e,he,T,hT,hTint,?_⟩
  intro bF α hα ε η a v M hM hM1 P y hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hrate : Real.exp (-c*α^2)≤Real.exp (-e*α^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c (d/2)) (sq_nonneg α)]
  have hrate2 : Real.exp (-(d/2)*α^2)≤Real.exp (-e*α^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c (d/2)) (sq_nonneg α)]
  have hp : α*Real.exp (-d*α^2)≤D*Real.exp (-e*α^2) := by
    simpa only [pow_one] using (hpoly α hα0.le).trans
      (mul_le_mul_of_nonneg_left hrate2 hD)
  have hG : α*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)≤
      D*Real.exp (-e*α^2)*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2) := by
    have hs := mul_le_mul_of_nonneg_left (gaussian_exterior_split pekarGaussianCoefficient_pos.le hα
      pekarTranslationVacuumRadius_pos.le y hy) hα0.le
    apply hs.trans
    have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(pekarGaussianCoefficient/2)*‖y‖^2)).le
    convert hh using 1 <;> dsimp only [d] <;> ring
  have hk := (hkernel bF α hα ε η a v M hM hM1 P y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hC)
      (Real.exp_pos (-(pekarElectronDecayRate/2)*‖y‖)).le) (sq_nonneg _))
  have href := pekarTranslationCrossGaussianReference_norm bF hα0.le α hα0 hα α hα0 M (a.numberTrialMap v) y
  have hg : ‖pekarTranslationCrossGaussianReference bF α α hα0 α hα0 M (a.numberTrialMap v) y‖≤
      (B*D)*(‖y‖*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2))*Real.exp (-e*α^2)*‖a.physicalVector v‖^2 := by
    have hh := mul_le_mul_of_nonneg_left (pekarSelectedStrongToHalf_norm_sq a v)
      (show 0≤pekarTranslationCrossGaussianBound*α*‖y‖*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2) by
        positivity [pekarTranslationCrossGaussianBound_nonneg])
    apply (href.trans hh).trans
    have h := mul_le_mul_of_nonneg_left hG (show 0≤B*‖y‖*‖a.physicalVector v‖^2 by positivity)
    convert h using 1 <;> dsimp only [B] <;> ring
  exact ((norm_sub_le _ _).trans (add_le_add hk hg)).trans_eq (by dsimp only [T];ring)

end Spatial
