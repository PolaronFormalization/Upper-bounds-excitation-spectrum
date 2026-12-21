import ExcitationUpperBound.Analysis.CompactWordIntegrationByParts
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordAffineReflection
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem compact_convolution_word_transfer (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f)
    (y : Spatial.EuclideanSpace3) (w : List (Fin 3)) :
    (∫ x, g (y-x)*coordinateWordDerivative w f x)=
      ∫ x, coordinateWordDerivative w.reverse g (y-x)*f x := by
  have he := compact_word_ibp_real f (fun x => g (y-x)) hf
    (hg.comp (contDiff_const.sub contDiff_id)) hcf w
  rw [coordinateWordDerivative_sub_left g hg y w.reverse,List.length_reverse] at he
  have hI : (∫ x, ((-1:ℝ)^w.length*coordinateWordDerivative w.reverse g (y-x))*f x)=
      (-1:ℝ)^w.length*(∫ x, coordinateWordDerivative w.reverse g (y-x)*f x) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have hs : (-1:ℝ)^w.length*(-1:ℝ)^w.length=1 := by rw [←mul_pow]; norm_num
  rw [hI,←mul_assoc,hs,one_mul] at he
  exact he

end Spatial.Analysis
