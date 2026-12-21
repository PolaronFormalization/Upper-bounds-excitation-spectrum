import ExcitationUpperBound.Pekar.Field.FieldConvolutionContinuity
import ExcitationUpperBound.Pekar.Density.DensityFderivExponential
import ExcitationUpperBound.Analysis.Riesz.RieszExponentialDifferentiation
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def pekarDensityWordDerivativeMap (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 →L[ℝ] ℝ :=
  ∫ z, rieszKernelOne z • fderiv ℝ (coordinateWordDerivative w pekarSmoothDensity) (x-z)

theorem pekarDensityWordDifferentiation (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    Integrable (fun z => rieszKernelOne z • fderiv ℝ (coordinateWordDerivative w pekarSmoothDensity) (x-z)) volume ∧
      HasFDerivAt (pekarDensityWordConvolution w) (pekarDensityWordDerivativeMap w x) x := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,h0⟩ := hall w
  obtain ⟨C,hC,h1⟩ := pekarSmoothDensity_word_fderiv_bound a hall w
  apply rieszConvolution_fderiv_data_of_exp (coordinateWordDerivative w pekarSmoothDensity)
    (coordinateWordDerivative_contDiff_infty pekarSmoothDensity pekarSmoothDensity_contDiff w) ha hB hC
  · intro y
    simpa only [Real.norm_eq_abs] using h0 y
  · exact h1

theorem pekarDensityWordConvolution_fderiv (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (pekarDensityWordConvolution w) x=pekarDensityWordDerivativeMap w x :=
  (pekarDensityWordDifferentiation w x).2.fderiv

theorem pekarDensityWordDerivativeMap_axis (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    pekarDensityWordDerivativeMap w x (momentumAxis j)=pekarDensityWordConvolution (j::w) x := by
  unfold pekarDensityWordDerivativeMap
  rw [ContinuousLinearMap.integral_apply (pekarDensityWordDifferentiation w x).1]
  rfl

end Spatial.Analysis
