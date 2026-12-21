import ExcitationUpperBound.Pekar.FarDensityExponential
noncomputable section
namespace Spatial.Analysis

theorem pekarFarDensity_word_radius_majorant :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
        ‖coordinateWordDerivative w (pekarFarDensity R) x‖ ≤
          B*Real.exp (-a*R)*Real.exp (-a*‖x‖) := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_uniform_exponential
  refine ⟨a/2,half_pos ha,?_⟩
  intro w
  obtain ⟨B,hB,hbound⟩ := hall w
  refine ⟨B,hB,?_⟩
  intro R hR x
  by_cases hx : ‖x‖ < R
  · rw [pekarFarDensity_word_zero_inside R (lt_of_lt_of_le zero_lt_one hR) w x hx,norm_zero]
    positivity
  · have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hx) ha.le
    have he : Real.exp (-a*‖x‖) ≤ Real.exp (-(a/2)*R)*Real.exp (-(a/2)*‖x‖) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hm]
    exact (hbound R hR x).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (by ring))

end Spatial.Analysis
