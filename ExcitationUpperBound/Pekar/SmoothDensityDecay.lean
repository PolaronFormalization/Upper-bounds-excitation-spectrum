import ExcitationUpperBound.Pekar.SmoothDensity
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordProductDecay
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarSmoothDensity_word_exponential {a : ℝ} (ha : 0 < a)
    (haμ : a < Real.sqrt (-3*pekarMassEnergy 1)) :
    ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖) := by
  have hU := pekarCenteredRepresentative_contDiff
  have hUb := (pekarCenteredRepresentative_exponential_decay ha haμ).1
  have hUbounded : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖coordinateWordDerivative w pekarCenteredRepresentative x‖ ≤ B := by
    intro w
    obtain ⟨B,hB,hBw⟩ := hUb w
    refine ⟨B,hB,?_⟩
    intro x
    have he : Real.exp (-a*‖x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg x))
    exact (hBw x).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_one _))
  intro w
  obtain ⟨B,hB,hBw⟩ := exists_coordinateWord_product_exponential_bound
    pekarCenteredRepresentative pekarCenteredRepresentative hU hU hUbounded a w.length
    (fun v _ => hUb v) w le_rfl
  refine ⟨B,hB,?_⟩
  have he : pekarSmoothDensity=fun x => Complex.reCLM
      (pekarCenteredRepresentative x*pekarCenteredRepresentative x) :=
    funext pekarSmoothDensity_complexSquare
  intro x
  rw [he,coordinateWordDerivative_clm Complex.reCLM _ (hU.mul hU) w]
  calc
    ‖Complex.reCLM (coordinateWordDerivative w
        (fun y => pekarCenteredRepresentative y*pekarCenteredRepresentative y) x)‖ ≤
      ‖coordinateWordDerivative w (fun y => pekarCenteredRepresentative y*pekarCenteredRepresentative y) x‖ := by
        change |(coordinateWordDerivative w
          (fun y => pekarCenteredRepresentative y*pekarCenteredRepresentative y) x).re| ≤ _
        exact Complex.abs_re_le_norm _
    _ ≤ _ := hBw x

theorem exists_pekarSmoothDensity_word_exp_bounds :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖) := by
  have hμ : 0 < Real.sqrt (-3*pekarMassEnergy 1) :=
    Real.sqrt_pos.mpr (by have hn := pekarMassEnergy_one_neg; linarith)
  exact ⟨Real.sqrt (-3*pekarMassEnergy 1)/2,half_pos hμ,
    pekarSmoothDensity_word_exponential (half_pos hμ) (half_lt_self hμ)⟩

theorem pekarSmoothDensity_word_bounded (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,hbound⟩ := hall w
  refine ⟨B,hB,?_⟩
  intro x
  have he : Real.exp (-a*‖x‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg x))
  exact (hbound x).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_one _))

theorem integrable_pekarSmoothDensity_word (w : List (Fin 3)) :
    Integrable (coordinateWordDerivative w pekarSmoothDensity) volume := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,hbound⟩ := hall w
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => B*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (integrable_spatial_norm_pow_mul_exp 0 ha).const_mul B
  exact hi.mono' (coordinateWordDerivative_contDiff_infty pekarSmoothDensity pekarSmoothDensity_contDiff w).continuous.aestronglyMeasurable
    (Eventually.of_forall hbound)

end Spatial.Analysis
