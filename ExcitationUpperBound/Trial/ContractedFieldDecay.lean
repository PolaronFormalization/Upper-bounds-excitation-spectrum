import ExcitationUpperBound.Energy.Cross.CrossFieldIdentification

/-!
# Integrable exterior envelope for the actual contracted field

The exponential electron bound controls the literal cross density in
L^(6/5). The existing bounded Riesz map then supplies exponential L²
field decay, which is integrable over the translation parameter.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory Filter
open scoped InnerProductSpace ENNReal NNReal

private local instance : Fact (1 ≤ (6/5 : ℝ≥0∞)) := ⟨by
  have hc : ((6/5 : ℝ≥0) : ℝ≥0∞) = (6/5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0)]
    norm_num
  rw [← hc]
  exact_mod_cast (show (1:ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1:ℝ) ≤ 6/5 by norm_num))⟩

private theorem spatial_exponential_memLp_sixFifths {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : Spatial.EuclideanSpace3 => Real.exp (-a*‖x‖)) (6/5) volume := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num : (6/5 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num) : (6/5 : ℝ≥0∞) ≠ ⊤)).mp
  have hi := integrable_spatial_exp_neg_norm (show 0 < (6/5 : ℝ)*a by positivity)
  apply hi.congr
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  congr 1
  ring

/-- The actual product of the two electron translates has an integrable
separated exponential envelope. -/
theorem pekarElectronCross_exponential_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Spatial.EuclideanSpace3,
      ‖pekarCenteredRepresentative x‖*‖pekarCenteredRepresentative (x+y)‖ ≤
        C * Real.exp (-(pekarElectronDecayRate/2)*‖y‖) *
          Real.exp (-(pekarElectronDecayRate/2)*‖x‖) := by
  obtain ⟨A,hA,h⟩ := pekarElectronWord_exponential_bound []
  have hb (x : Spatial.EuclideanSpace3) : ‖pekarCenteredRepresentative x‖ ≤
      A*Real.exp (-pekarElectronDecayRate*‖x‖) := by
    simpa only [coordinateWordDerivative, List.map_nil, ContDiff.directionWordDerivative] using h x
  refine ⟨A^2, sq_nonneg _, ?_⟩
  intro x y
  have hy : ‖y‖ ≤ ‖x‖+‖x+y‖ := by
    have hn := norm_sub_le (x+y) x
    simpa only [add_sub_cancel_left, add_comm] using hn
  have he : -pekarElectronDecayRate*‖x‖-pekarElectronDecayRate*‖x+y‖ ≤
      -(pekarElectronDecayRate/2)*‖y‖-(pekarElectronDecayRate/2)*‖x‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hy pekarElectronDecayRate_pos.le,
      mul_nonneg pekarElectronDecayRate_pos.le (norm_nonneg (x+y))]
  calc
    _ ≤ (A*Real.exp (-pekarElectronDecayRate*‖x‖)) *
        (A*Real.exp (-pekarElectronDecayRate*‖x+y‖)) :=
      mul_le_mul (hb x) (hb (x+y)) (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
    _ = A^2*Real.exp (-pekarElectronDecayRate*‖x‖-pekarElectronDecayRate*‖x+y‖) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ A^2*Real.exp (-(pekarElectronDecayRate/2)*‖y‖-(pekarElectronDecayRate/2)*‖x‖) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (sq_nonneg _)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- Exponential decay of the literal Riesz cross field, uniform in all
translation directions. The coefficient is a finite established Lp norm. -/
theorem pekarElectronCrossField_exponential_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Spatial.EuclideanSpace3,
      ‖pekarElectronCrossField y‖ ≤ C*Real.exp (-(pekarElectronDecayRate/2)*‖y‖) := by
  obtain ⟨A,hA,hcross⟩ := pekarElectronCross_exponential_bound
  let a := pekarElectronDecayRate/2
  have ha : 0 < a := half_pos pekarElectronDecayRate_pos
  let he := spatial_exponential_memLp_sixFifths ha
  let e := he.toLp (fun x : Spatial.EuclideanSpace3 => Real.exp (-a*‖x‖))
  refine ⟨(4/Real.sqrt 3)*A*‖e‖, mul_nonneg (mul_nonneg (by positivity) hA) (norm_nonneg _), ?_⟩
  intro y
  let v := sobolevTranslation 1 (-y) pekarCenteredMinimizer
  let hg := (sobolevCrossDensity_memLp_sixFifths pekarCenteredMinimizer v).ofReal (K := ℂ)
  let g := hg.toLp (fun x => (sobolevCrossDensity pekarCenteredMinimizer v x : ℂ))
  have hgfun : ∀ᵐ x ∂volume, ‖g x‖ ≤
      A*Real.exp (-a*‖y‖)*Real.exp (-a*‖x‖) := by
    filter_upwards [hg.coeFn_toLp, pekarElectronAutocorrelation_integrand_ae y] with x hx hinner
    change g x = (sobolevCrossDensity pekarCenteredMinimizer v x : ℂ) at hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs]
    have hc : sobolevCrossDensity pekarCenteredMinimizer v x =
        (⟪pekarCenteredRepresentative x,pekarCenteredRepresentative (x+y)⟫_ℂ).re := by
      change (star (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) x) *
        (lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))) x).re = _
      simpa only [RCLike.inner_apply', starRingEnd_apply] using congrArg Complex.re hinner
    rw [hc]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (hcross x y))
  have hn : ‖g‖ ≤ ‖(A*Real.exp (-a*‖y‖)) • e‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hgfun, he.coeFn_toLp, Lp.coeFn_smul (A*Real.exp (-a*‖y‖)) e]
      with x hx hex hs
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg
      (mul_nonneg hA (Real.exp_pos _).le)]
    change e x = Real.exp (-a*‖x‖) at hex
    rw [hex, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hx
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hA (Real.exp_pos _).le)] at hn
  change ‖rieszDualSobolevOperator g‖ ≤ _
  exact (rieszDualSobolevOperator_norm_le g).trans
    ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by dsimp only [a]; ring))

theorem pekarElectronCrossField_continuous : Continuous pekarElectronCrossField := by
  have h := (hessianRieszProduct pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three).adjoint.continuous.comp
      ((continuous_lpTranslation_orbit 2 (by norm_num)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))).comp continuous_neg)
  exact h.congr pekarElectronCrossField_adjoint

/-- The full physical field coefficient is integrable in the relative coordinate. -/
theorem pekarElectronCrossField_integrable : Integrable pekarElectronCrossField volume := by
  obtain ⟨C,_,hC⟩ := pekarElectronCrossField_exponential_bound
  exact ((integrable_spatial_exp_neg_norm (half_pos pekarElectronDecayRate_pos)).const_mul C).mono'
    pekarElectronCrossField_continuous.aestronglyMeasurable (Eventually.of_forall hC)

theorem pekarContractedField_integrable : Integrable pekarContractedField volume := by
  have hH : Integrable (fun y => (pekarElectronAutocorrelation y).re) volume :=
    pekarElectronAutocorrelation_integrable.re
  exact (hH.smul_const pekarChosenField).sub pekarElectronCrossField_integrable

end Spatial
