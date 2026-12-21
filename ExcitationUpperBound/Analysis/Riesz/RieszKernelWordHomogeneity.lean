import ExcitationUpperBound.Analysis.PuncturedHomogeneousWord
noncomputable section
namespace Spatial.Analysis

theorem rieszKernelOne_homogeneous (r : ℝ) (hr : 0 < r)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) : r^2*rieszKernelOne (r • x)=rieszKernelOne x := by
  rw [rieszKernelOne,rieszKernelOne,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
  field_simp [hr.ne',norm_ne_zero_iff.mpr hx,Real.pi_ne_zero] <;> ring

theorem rieszKernelOne_word_homogeneous (w : List (Fin 3)) (r : ℝ) (hr : 0 < r)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    r^(2+w.length)*coordinateWordDerivative w rieszKernelOne (r • x)=coordinateWordDerivative w rieszKernelOne x :=
  coordinateWordDerivative_homogeneous_punctured rieszKernelOne rieszKernelOne_contDiffOn_punctured
    2 rieszKernelOne_homogeneous w r hr x hx

end Spatial.Analysis
