import ExcitationUpperBound.Pekar.Field.FieldWordL2
import ExcitationUpperBound.Pekar.Hessian.HessianRealFieldCoordinates
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def pekarFieldOrdinaryWordL2 (w : List (Fin 3)) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_pekarFieldConvolutionRepresentative_word w).toLp
    (coordinateWordDerivative w pekarFieldConvolutionRepresentative)

theorem pekarFieldOrdinaryWordL2_ae (w : List (Fin 3)) :
    pekarFieldOrdinaryWordL2 w =ᵐ[volume] coordinateWordDerivative w pekarFieldConvolutionRepresentative :=
  (memLp_pekarFieldConvolutionRepresentative_word w).coeFn_toLp

theorem pekarField_complex_coordinate_derivative (j : Fin 3) :
    (fun x => fderiv ℝ (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) x (momentumAxis j)) =
      fun x => ((coordinateWordDerivative [j] pekarFieldConvolutionRepresentative x:ℝ):ℂ) := by
  convert coordinateWordDerivative_clm Complex.ofRealCLM pekarFieldConvolutionRepresentative
    pekarFieldConvolutionRepresentative_contDiff [j] using 1 <;> rfl

theorem memLp_pekarField_complex_coordinate_derivative (j : Fin 3) :
    MemLp (fun x => fderiv ℝ (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) x (momentumAxis j)) 2 volume := by
  rw [pekarField_complex_coordinate_derivative]
  exact (memLp_pekarFieldConvolutionRepresentative_word [j]).ofReal

theorem pekarFieldOrdinaryWordL2_inclusion (w : List (Fin 3)) :
    hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w) =
      ((memLp_pekarFieldConvolutionRepresentative_word w).ofReal (K := ℂ)).toLp
        (fun x => ((coordinateWordDerivative w pekarFieldConvolutionRepresentative x:ℝ):ℂ)) := by
  apply Lp.ext
  filter_upwards [hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 w),
    pekarFieldOrdinaryWordL2_ae w,
    ((memLp_pekarFieldConvolutionRepresentative_word w).ofReal (K := ℂ)).coeFn_toLp] with x hi hr hc
  rw [hi,hr]
  convert hc.symm using 1 <;> rfl

end Spatial.Analysis
