import ExcitationUpperBound.Analysis.CutoffDerivativeBounds
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordRealFamilyProductDecay
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordAlgebra
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem spatialCutoff_word_uniform_ge_one (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
      ‖coordinateWordDerivative w (spatialCutoff R) x‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := spatialCutoff_complex_word_bound w.length
  refine ⟨C,hC,?_⟩
  intro R hR x
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hb := hbound R hpos w rfl x
  rw [coordinateWordDerivative_ofReal_norm (spatialCutoff R) (spatialCutoff_contDiff R) w x] at hb
  have hp : (R⁻¹)^w.length ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hpos.le) ((inv_le_one₀ hpos).mpr hR)
  exact hb.trans ((mul_le_mul_of_nonneg_left hp hC).trans_eq (mul_one _))

theorem spatialCutoff_complement_word_uniform_ge_one (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
      ‖coordinateWordDerivative w (fun y => 1-spatialCutoff R y) x‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := spatialCutoff_word_uniform_ge_one w
  refine ⟨1+C,by linarith,?_⟩
  intro R hR x
  rw [coordinateWordDerivative_sub (fun _ : Spatial.EuclideanSpace3 => (1:ℝ))
    (spatialCutoff R) contDiff_const (spatialCutoff_contDiff R) w]
  have hc : ‖coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => (1:ℝ)) x‖ ≤ 1 := by
    simpa only [norm_one] using coordinateWordDerivative_const_norm_le (1:ℝ) w x
  exact (norm_sub_le _ _).trans (add_le_add hc (hbound R hR x))

end Spatial.Analysis
