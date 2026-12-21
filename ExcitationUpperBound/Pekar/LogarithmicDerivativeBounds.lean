import ExcitationUpperBound.Analysis.LogarithmicDerivativeRatioForm
import ExcitationUpperBound.Pekar.Field.FieldRelativeWords
import ExcitationUpperBound.Analysis.UniformAbsBoundAlgebra
noncomputable section
namespace Spatial.Analysis

theorem pekarLogarithmicDerivative_bounded (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i y| ≤ C :=
  pekarField_word_quotient_bounded [i]

theorem pekarLogarithmicDerivative_first_bounded (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |coordinateWordDerivative [j] (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ C := by
  let r (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :=
    coordinateWordDerivative w pekarFieldConvolutionRepresentative y/pekarFieldConvolutionRepresentative y
  have hr (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |r w y| ≤ C :=
    pekarField_word_quotient_bounded w
  obtain ⟨C,hC,hb⟩ := exists_uniform_abs_bound_sub (r [j,i]) (fun y => r [i] y*r [j] y)
    (hr [j,i]) (exists_uniform_abs_bound_mul _ _ (hr [i]) (hr [j]))
  refine ⟨C,hC,?_⟩
  intro y
  rw [coordinateLogarithmicDerivative_first_ratio _ pekarFieldConvolutionRepresentative_contDiff
    (fun x => ne_of_gt (pekarFieldConvolutionRepresentative_pos x)) i j y]
  convert hb y using 1 <;> rfl

theorem pekarLogarithmicDerivative_second_bounded (i j k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |coordinateWordDerivative [k,j] (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ C := by
  let r (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :=
    coordinateWordDerivative w pekarFieldConvolutionRepresentative y/pekarFieldConvolutionRepresentative y
  have hr (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |r w y| ≤ C :=
    pekarField_word_quotient_bounded w
  have hm (v w : List (Fin 3)) := exists_uniform_abs_bound_mul (r v) (r w) (hr v) (hr w)
  let p1 := fun y => r [k,j,i] y-r [j,i] y*r [k] y
  let p2 := fun y => p1 y-r [k,i] y*r [j] y
  let p3 := fun y => p2 y-r [i] y*r [k,j] y
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |p1 y| ≤ C :=
    exists_uniform_abs_bound_sub _ _ (hr [k,j,i]) (hm [j,i] [k])
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |p2 y| ≤ C :=
    exists_uniform_abs_bound_sub _ _ h1 (hm [k,i] [j])
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |p3 y| ≤ C :=
    exists_uniform_abs_bound_sub _ _ h2 (hm [i] [k,j])
  have h4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |2*r [i] y*r [j] y*r [k] y| ≤ C :=
    exists_uniform_abs_bound_mul _ _
      (exists_uniform_abs_bound_mul _ _
        (exists_uniform_abs_bound_mul _ _ (exists_uniform_abs_bound_const 2) (hr [i])) (hr [j])) (hr [k])
  obtain ⟨C,hC,hb⟩ := exists_uniform_abs_bound_add _ _ h3 h4
  refine ⟨C,hC,?_⟩
  intro y
  rw [coordinateLogarithmicDerivative_second_ratio _ pekarFieldConvolutionRepresentative_contDiff
    (fun x => ne_of_gt (pekarFieldConvolutionRepresentative_pos x)) i j k y]
  convert hb y using 1 <;> rfl

end Spatial.Analysis
