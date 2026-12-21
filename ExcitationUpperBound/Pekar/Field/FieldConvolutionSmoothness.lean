import ExcitationUpperBound.Pekar.Density.DensityWordDifferentiation
import ExcitationUpperBound.Analysis.Translation.SpatialAxisDualExpansion
noncomputable section
open scoped ContDiff BigOperators
namespace Spatial.Analysis

theorem pekarDensityWordConvolution_fderiv_expansion (w : List (Fin 3)) :
    fderiv ℝ (pekarDensityWordConvolution w)=fun x =>
      ∑ j : Fin 3, pekarDensityWordConvolution (j::w) x • spatialAxisCovector j := by
  funext x
  rw [pekarDensityWordConvolution_fderiv]
  calc
    _ = ∑ j : Fin 3, pekarDensityWordDerivativeMap w x (momentumAxis j) • spatialAxisCovector j :=
      spatialAxis_real_clm_expansion _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pekarDensityWordDerivativeMap_axis]

theorem pekarDensityWordConvolution_contDiff (w : List (Fin 3)) :
    ContDiff ℝ ∞ (pekarDensityWordConvolution w) := by
  have hall : ∀ n : ℕ, ∀ v : List (Fin 3), ContDiff ℝ n (pekarDensityWordConvolution v) := by
    intro n
    induction n with
    | zero =>
      intro v
      exact contDiff_zero.mpr (continuous_pekarDensityWordConvolution v)
    | succ n ih =>
      intro v
      rw [Nat.cast_add,Nat.cast_one]
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun x => (pekarDensityWordDifferentiation v x).2.differentiableAt,by simp,?_⟩
      rw [pekarDensityWordConvolution_fderiv_expansion]
      exact ContDiff.sum (fun j _ => (ih (j::v)).smul contDiff_const)
  exact contDiff_infty.mpr (fun n => hall n w)

theorem pekarFieldConvolutionRepresentative_contDiff : ContDiff ℝ ∞ pekarFieldConvolutionRepresentative := by
  simpa only [pekarDensityWordConvolution_nil] using pekarDensityWordConvolution_contDiff []

theorem pekarFieldConvolutionRepresentative_word (w : List (Fin 3)) :
    coordinateWordDerivative w pekarFieldConvolutionRepresentative=pekarDensityWordConvolution w := by
  induction w with
  | nil => exact pekarDensityWordConvolution_nil.symm
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w pekarFieldConvolutionRepresentative) x (momentumAxis j))=_
    rw [ih]
    funext x
    rw [pekarDensityWordConvolution_fderiv,pekarDensityWordDerivativeMap_axis]

theorem pekarFieldConvolutionRepresentative_word_bounded (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤ C := by
  rw [pekarFieldConvolutionRepresentative_word]
  exact pekarDensityWordConvolution_bounded w

end Spatial.Analysis
