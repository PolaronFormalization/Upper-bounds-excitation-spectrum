import ExcitationUpperBound.Energy.Cross.DressingCrossKernel
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalExteriorIntegral

/-! Local cancellation and global decay for the actual dressing cross
kernel. The scalar reduced-inverse cancellation contributes one full
power of α⁻¹ on the Gaussian scale. -/

noncomputable section
set_option maxHeartbeats 600000
namespace Spatial
open MeasureTheory Analysis Bosons
variable {I J : Type*}

def pekarDressingCrossLocalConstant (n : ℕ) : ℝ :=
  pekarDressingCrossDampingConstant n*pekarDressingCrossScalarBound

theorem pekarDressingCrossLocalConstant_nonneg (n : ℕ) :
    0≤pekarDressingCrossLocalConstant n :=
  mul_nonneg (pekarDressingCrossDampingConstant_nonneg n) pekarDressingCrossScalarBound_nonneg

theorem pekarSelectedDressingCross_local_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P y : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      ‖pekarDressingCrossKernel b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v) y‖≤
        pekarDressingCrossLocalConstant n*α⁻¹*scaledGaussianEnvelope 1 c α y*
          ‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,h⟩ := pekarSelectedDressingCross_damping_bound (I:=I) b n
  refine ⟨c,hc,fun bF α hα ε η a v P y hP hy => ?_⟩
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hmin : min (‖y‖^2) 1=‖y‖^2 := min_eq_left (by
    have hy1:=hy.trans pekarTranslationVacuumRadius_le_one
    nlinarith [norm_nonneg y])
  have hh:=h bF α hα0 hα ε η a v α hα0 α hα P y hP
  rw [hmin] at hh
  apply hh.trans
  have hs:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pekarDressingCrossScalar_norm α hα0 y)
    (mul_nonneg (pekarDressingCrossDampingConstant_nonneg n) (Real.exp_pos (-c*α^2*‖y‖^2)).le))
    (sq_nonneg ‖a.physicalVector v‖)
  apply hs.trans_eq
  have hi : ‖y‖+α⁻¹=α⁻¹*(1+α*‖y‖) := by field_simp [ne_of_gt hα0];ring
  rw [hi]
  unfold pekarDressingCrossLocalConstant scaledGaussianEnvelope
  simp only [pow_one]
  ring

theorem pekarSelectedDressingCross_exterior_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ e : ℝ,0<e ∧ ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P y : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → pekarTranslationVacuumRadius≤‖y‖ →
      ‖pekarDressingCrossKernel b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v) y‖≤
        C*Real.exp (-e*α^2)*Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*
          ‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,h⟩ := pekarSelectedDressingCross_damping_bound (I:=I) b n
  obtain ⟨D,hD,hq⟩ := pekarDressingCrossScalar_exponential_envelope
  let d:=c*pekarTranslationVacuumRadius^2
  have hd : 0<d := mul_pos hc (sq_pos_of_pos pekarTranslationVacuumRadius_pos)
  let C:=pekarDressingCrossDampingConstant n*D*Real.exp (pekarElectronDecayRate^2/(2*d))
  have hC : 0≤C := by dsimp only[C];positivity [pekarDressingCrossDampingConstant_nonneg n]
  refine ⟨d/2,half_pos hd,C,hC,fun bF α hα ε η a v P y hP hy => ?_⟩
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hsq : pekarTranslationVacuumRadius^2≤min (‖y‖^2) 1 := by
    apply le_min
    · nlinarith [pekarTranslationVacuumRadius_pos]
    · nlinarith [pekarTranslationVacuumRadius_pos,pekarTranslationVacuumRadius_le_one]
  have hrate : Real.exp (-c*α^2*min (‖y‖^2) 1)*Real.exp (pekarElectronDecayRate*α)≤
      Real.exp (pekarElectronDecayRate^2/(2*d))*Real.exp (-(d/2)*α^2) := by
    rw [←Real.exp_add]
    apply le_trans _ (exponential_linear_quadratic_bound pekarElectronDecayRate α hd)
    apply Real.exp_le_exp.mpr
    dsimp only[d]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le (sq_nonneg α))]
  apply (h bF α hα0 hα ε η a v α hα0 α hα P y hP).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq α hα0 hα y)
    (mul_nonneg (pekarDressingCrossDampingConstant_nonneg n) (Real.exp_pos _).le))
      (sq_nonneg ‖a.physicalVector v‖)).trans
  have hs:=mul_le_mul_of_nonneg_right hrate (show
    0≤pekarDressingCrossDampingConstant n*D*
      Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*‖a.physicalVector v‖^2 by
        positivity [pekarDressingCrossDampingConstant_nonneg n])
  convert hs using 1 <;> (try dsimp only[C]) <;> ring

end Spatial
