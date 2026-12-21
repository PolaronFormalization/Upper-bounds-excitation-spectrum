import ExcitationUpperBound.Analysis.Riesz.RieszRegularizedKernel
import ExcitationUpperBound.Analysis.CompactConvolutionWordTransfer
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- Move derivatives off a compact density whose support stays away from the
kernel pole. The regularization is removed by exact equality on actual support. -/
theorem riesz_compact_word_transfer (δ : ℝ) (hδ : 0 < δ)
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (y : Spatial.EuclideanSpace3)
    (hsep : ∀ x ∈ tsupport f, 2*δ < ‖y-x‖) (w : List (Fin 3)) :
    Integrable (fun x => rieszKernelOne (y-x)*coordinateWordDerivative w f x) volume ∧
    Integrable (fun x => coordinateWordDerivative w.reverse rieszKernelOne (y-x)*f x) volume ∧
    (∫ x, rieszKernelOne (y-x)*coordinateWordDerivative w f x)=
      ∫ x, coordinateWordDerivative w.reverse rieszKernelOne (y-x)*f x := by
  let g := rieszRegularizedKernel δ
  have hg : ContDiff ℝ ∞ g := rieszRegularizedKernel_contDiff δ hδ
  have hL : (fun x => rieszKernelOne (y-x)*coordinateWordDerivative w f x)=
      (fun x => g (y-x)*coordinateWordDerivative w f x) := by
    funext x
    by_cases hx : coordinateWordDerivative w f x=0
    · rw [hx,mul_zero,mul_zero]
    · have hxs : x ∈ tsupport f := (coordinateWordDerivative_tsupport_subset f w) (subset_tsupport _ hx)
      have he := (rieszRegularizedKernel_eventually_eq δ hδ (y-x) (hsep x hxs)).self_of_nhds
      change rieszKernelOne (y-x)*coordinateWordDerivative w f x=
        rieszRegularizedKernel δ (y-x)*coordinateWordDerivative w f x
      rw [he]
  have hR : (fun x => coordinateWordDerivative w.reverse rieszKernelOne (y-x)*f x)=
      (fun x => coordinateWordDerivative w.reverse g (y-x)*f x) := by
    funext x
    by_cases hx : f x=0
    · rw [hx,mul_zero,mul_zero]
    · have hxs : x ∈ tsupport f := subset_tsupport _ hx
      change coordinateWordDerivative w.reverse rieszKernelOne (y-x)*f x=
        coordinateWordDerivative w.reverse (rieszRegularizedKernel δ) (y-x)*f x
      rw [rieszRegularizedKernel_word_eq δ hδ w.reverse (y-x) (hsep x hxs)]
  have hLi : Integrable (fun x => g (y-x)*coordinateWordDerivative w f x) volume :=
    ((hg.continuous.comp (continuous_const.sub continuous_id)).mul
      (coordinateWordDerivative_contDiff_infty f hf w).continuous).integrable_of_hasCompactSupport
        (coordinateWordDerivative_hasCompactSupport f hcf w).mul_left
  have hRi : Integrable (fun x => coordinateWordDerivative w.reverse g (y-x)*f x) volume :=
    (((coordinateWordDerivative_contDiff_infty g hg w.reverse).continuous.comp
      (continuous_const.sub continuous_id)).mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  refine ⟨?_,?_,?_⟩
  · rw [hL]
    exact hLi
  · rw [hR]
    exact hRi
  · rw [hL,hR]
    exact compact_convolution_word_transfer f g hf hg hcf y w

end Spatial.Analysis
