import ExcitationUpperBound.Pekar.Field.FieldWordCutoffSplit
import ExcitationUpperBound.Pekar.NearDensityWordBound
import ExcitationUpperBound.Pekar.FarDensityConvolutionBound
noncomputable section
namespace Spatial.Analysis

theorem pekarField_word_large_radius :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      ∀ y : Spatial.EuclideanSpace3, 4 ≤ ‖y‖ →
        |coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤
          P/‖y‖^(2+w.length)+Q*Real.exp (-a*‖y‖) := by
  obtain ⟨b,hb,hfar⟩ := pekarFarDensity_word_convolution_bound
  refine ⟨b/4,by positivity,?_⟩
  intro w
  obtain ⟨P,hP,hnear⟩ := pekarNearDensity_word_bound w
  obtain ⟨Q,hQ,hQb⟩ := hfar w
  refine ⟨P,Q,hP,hQ,?_⟩
  intro y hy
  have hR : 1 ≤ ‖y‖/4 := by linarith only [hy]
  have hsep : 4*(‖y‖/4) ≤ ‖y‖ := by linarith
  rw [pekarField_word_cutoff_split (‖y‖/4) hR y hsep w]
  have hn := hnear (‖y‖/4) (lt_of_lt_of_le zero_lt_one hR) y hsep
  have hf := hQb (‖y‖/4) hR y
  have he : -b*(‖y‖/4)=-(b/4)*‖y‖ := by ring
  rw [he] at hf
  exact (abs_add_le _ _).trans (add_le_add hn hf)

end Spatial.Analysis
