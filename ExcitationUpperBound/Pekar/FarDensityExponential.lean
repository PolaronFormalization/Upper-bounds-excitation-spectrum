import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffDensities
noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

/-- Constants are chosen BEFORE the cutoff radius, using the actual fixed
spatial cutoff and the original density. -/
theorem pekarFarDensity_word_uniform_exponential :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
        ‖coordinateWordDerivative w (pekarFarDensity R) x‖ ≤ B*Real.exp (-a*‖x‖) := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  let f (R : Ici (1:ℝ)) (x : Spatial.EuclideanSpace3) : ℝ := 1-spatialCutoff R.val x
  have hf (R : Ici (1:ℝ)) : ContDiff ℝ ∞ (f R) := contDiff_const.sub (spatialCutoff_contDiff R.val)
  have hfb : ∀ v : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Ici (1:ℝ), ∀ x,
      ‖coordinateWordDerivative v (f R) x‖ ≤ C := by
    intro v
    obtain ⟨C,hC,hbound⟩ := spatialCutoff_complement_word_uniform_ge_one v
    exact ⟨C,hC,fun R x => hbound R.val R.property x⟩
  refine ⟨a,ha,?_⟩
  intro w
  obtain ⟨B,hB,hbound⟩ := exists_coordinateWord_real_family_product_exponential_bound f
    pekarSmoothDensity hf pekarSmoothDensity_contDiff hfb a w.length (fun v _ => hall v) w le_rfl
  refine ⟨B,hB,?_⟩
  intro R hR x
  exact hbound ⟨R,hR⟩ x

end Spatial.Analysis
