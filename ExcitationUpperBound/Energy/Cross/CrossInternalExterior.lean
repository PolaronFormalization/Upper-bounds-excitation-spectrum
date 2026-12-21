import ExcitationUpperBound.Energy.Cross.CrossInternalLocal
import ExcitationUpperBound.Energy.Cross.CrossFieldExterior
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalExteriorIntegral

/-! Uniform integrable exterior error for the actual internal cross energy. -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*}

theorem pekarCrossInternalGaussianReference_integrable {α : ℝ} (hα : 0<α)
    (L : ℝ) (Γ : PhononNumberGraph) : Integrable (pekarCrossInternalGaussianReference α L Γ) := by
  have hg : Integrable (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) := by
    simpa only [neg_mul] using gaussian_norm_integrable (V:=Spatial.EuclideanSpace3)
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))
  exact (Complex.ofRealCLM.integrable_comp hg).mul_const _

theorem pekarCrossInternalGaussianReference_integral {α : ℝ} (hα : 0<α)
    (L : ℝ) (Γ : PhononNumberGraph) :
    (∫ y,pekarCrossInternalGaussianReference α L Γ y)=
      ((pekarGaussianNormalization/α^3:ℝ):ℂ)*
        (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
          (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ):ℝ):ℂ) := by
  unfold pekarCrossInternalGaussianReference
  rw [integral_mul_const,integral_complex_ofReal,pekarGaussian_integral α hα]

theorem pekarSelectedCrossInternal_exterior_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ e : ℝ,0<e ∧ ∃ T : Spatial.EuclideanSpace3 → ℝ,(∀ y,0≤T y) ∧ Integrable T ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),1≤M → ∀ P y : Spatial.EuclideanSpace3,
      pekarTranslationVacuumRadius≤‖y‖ →
      ‖pekarCrossFieldKernel b bF pekarComplexInternalProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y-
        pekarCrossInternalGaussianReference α α (a.numberTrialMap v) y‖≤
        Real.exp (-e*α^2)*T y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,hkernel⟩ := pekarSelectedCrossField_exterior_bound (I:=I)
    b n pekarComplexInternalProjection
  let e := min c (pekarGaussianCoefficient*pekarTranslationVacuumRadius^2/2)
  have he : 0<e := lt_min hc (by positivity [pekarGaussianCoefficient_pos,pekarTranslationVacuumRadius_pos])
  let D := pekarResponseTraceBound*(pekarSelectedNumberHalfConstant n)^2
  have hD : 0≤D := by dsimp only [D];positivity [pekarResponseTraceBound_nonneg]
  let T := fun y : Spatial.EuclideanSpace3 => C*Real.exp (-(pekarElectronDecayRate/2)*‖y‖)+
    D*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)
  have hT : ∀ y,0≤T y := fun y => by dsimp only [T];positivity
  have hTint : Integrable T := by
    have hg : Integrable (fun y : Spatial.EuclideanSpace3 => Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)) := by
      simpa only [neg_mul] using gaussian_norm_integrable (V:=Spatial.EuclideanSpace3) (half_pos pekarGaussianCoefficient_pos)
    exact ((integrable_spatial_exp_neg_norm (half_pos pekarElectronDecayRate_pos)).const_mul C).add (hg.const_mul D)
  refine ⟨e,he,T,hT,hTint,?_⟩
  intro bF α hα ε η a v M hM hM1 P y hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hrate : Real.exp (-c*α^2)≤Real.exp (-e*α^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c (pekarGaussianCoefficient*pekarTranslationVacuumRadius^2/2)) (sq_nonneg α)]
  have hG : Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)≤
      Real.exp (-e*α^2)*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2) := by
    apply (gaussian_exterior_split pekarGaussianCoefficient_pos.le hα
      pekarTranslationVacuumRadius_pos.le y hy).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c (pekarGaussianCoefficient*pekarTranslationVacuumRadius^2/2)) (sq_nonneg α)]
  have hk := (hkernel bF α hα ε η a v M hM hM1 P y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hC)
      (Real.exp_pos (-(pekarElectronDecayRate/2)*‖y‖)).le) (sq_nonneg _))
  have hg := (pekarCrossInternalGaussianReference_norm bF n α hα0 ε η a v α y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hD) (sq_nonneg _))
  exact ((norm_sub_le _ _).trans (add_le_add hk hg)).trans_eq (by dsimp only [T,D];ring)

end Spatial
