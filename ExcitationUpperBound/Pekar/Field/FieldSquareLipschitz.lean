import ExcitationUpperBound.Pekar.Field.FieldConvolutionSmoothness
import ExcitationUpperBound.Analysis.Translation.SpatialAxisOperatorNorm
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
open scoped NNReal BigOperators ContDiff
namespace Spatial.Analysis

def pekarFieldSquareValue (y : Spatial.EuclideanSpace3) : ℝ := (pekarFieldConvolutionRepresentative y)^2

theorem pekarFieldConvolutionRepresentative_fderiv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ pekarFieldConvolutionRepresentative y‖ ≤ C := by
  have hall (j : Fin 3) := pekarFieldConvolutionRepresentative_word_bounded [j]
  choose B hB hb using hall
  refine ⟨∑ j : Fin 3, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro y
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ pekarFieldConvolutionRepresentative y)).trans
  apply Finset.sum_le_sum
  intro j _
  convert hb j y using 1 <;> simp only [Real.norm_eq_abs] <;> rfl

theorem exists_pekarFieldConvolutionRepresentative_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L pekarFieldConvolutionRepresentative := by
  obtain ⟨C,hC,hbound⟩ := pekarFieldConvolutionRepresentative_fderiv_bounded
  refine ⟨⟨C,hC⟩,lipschitzWith_of_nnNorm_fderiv_le
    (pekarFieldConvolutionRepresentative_contDiff.differentiable (by simp)) ?_⟩
  intro y
  exact_mod_cast hbound y

theorem pekarFieldSquareValue_bounded_lipschitz :
    ∃ A L : ℝ≥0, (∀ y, |pekarFieldSquareValue y| ≤ A) ∧ LipschitzWith L pekarFieldSquareValue := by
  obtain ⟨B,hB,hbound⟩ := pekarFieldConvolutionRepresentative_bounded
  obtain ⟨L,hL⟩ := exists_pekarFieldConvolutionRepresentative_lipschitz
  refine ⟨⟨B^2,sq_nonneg _⟩,⟨2*B*(L:ℝ),by positivity⟩,?_,?_⟩
  · intro y
    change |(pekarFieldConvolutionRepresentative y)^2| ≤ B^2
    rw [abs_pow]
    exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hbound y)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change |pekarFieldSquareValue x-pekarFieldSquareValue y| ≤ (2*B*(L:ℝ))*dist x y
    have he : pekarFieldSquareValue x-pekarFieldSquareValue y =
        (pekarFieldConvolutionRepresentative x-pekarFieldConvolutionRepresentative y)*
          (pekarFieldConvolutionRepresentative x+pekarFieldConvolutionRepresentative y) := by
      unfold pekarFieldSquareValue
      ring
    rw [he,abs_mul]
    have hsum : |pekarFieldConvolutionRepresentative x+pekarFieldConvolutionRepresentative y| ≤ 2*B :=
      (abs_add_le _ _).trans (by linarith only [hbound x,hbound y])
    have hdiff : |pekarFieldConvolutionRepresentative x-pekarFieldConvolutionRepresentative y| ≤ (L:ℝ)*dist x y := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    calc
      _ ≤ ((L:ℝ)*dist x y)*(2*B) := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
      _ = _ := by ring

end Spatial.Analysis
