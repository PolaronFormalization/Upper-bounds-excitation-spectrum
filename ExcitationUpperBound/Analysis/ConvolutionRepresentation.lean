module
public import ExcitationUpperBound.Analysis.Translation.TranslationConvolution
public import Mathlib.Analysis.Convolution
public import ExcitationUpperBound.Analysis.ConvolutionProductIntegrability
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Spatial.Analysis

/-- The vector integral and ordinary convolution have the same integrals on finite sets. -/
theorem translationConvolution_setIntegral_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3))
    (s : Set Spatial.EuclideanSpace3) [IsFiniteMeasure (volume.restrict s)] :
    (∫ x in s, translationConvolution p k u x) =
      ∫ x in s, ordinaryConvolution p k u x := by
  let L := Lp.finiteSetIntegralCLM (volume : Measure Spatial.EuclideanSpace3) p hp s
  calc
    (∫ x in s, translationConvolution p k u x) = L (translationConvolution p k u) :=
      (Lp.finiteSetIntegralCLM_apply volume p hp s _).symm
    _ = ∫ a, L (k a • lpTranslation p a u) :=
      (L.integral_comp_comm (integrable_translationConvolution p hp k u)).symm
    _ = ∫ a, ∫ x in s, k a * u (x - a) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun a => by
        dsimp only [L]
        rw [Lp.finiteSetIntegralCLM_apply]
        exact integral_congr_ae (ae_restrict_of_ae (translationConvolution_slice_ae p k u a)))
    _ = ∫ x in s, ordinaryConvolution p k u x := by
      exact integral_integral_swap (integrable_convolutionIntegrand_restrict p k u hp s)

/-- The ordinary integral is a representative of the `Lᵖ` vector integral. -/
theorem translationConvolution_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    translationConvolution p k u =ᵐ[volume] ordinaryConvolution p k u := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hfinite
    letI : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact Lp.integrableOn_of_finiteRestriction volume p hp s _
  · intro s hs hfinite
    letI : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact integrableOn_ordinaryConvolution p k u hp s
  · intro s hs hfinite
    letI : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact translationConvolution_setIntegral_eq p hp k u s

/-- The scalar defining integral exists for almost every spatial point. -/
theorem ordinaryConvolution_integrable_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    ∀ᵐ x ∂volume, Integrable (fun a => k a * u (x - a)) volume := by
  apply ae_of_forall_measure_lt_top_ae_restrict
  intro s hs hfinite
  letI : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  exact ordinaryConvolution_integrable_slice_ae p k u hp s

/-- Arbitrary a.e.-equal representatives give the same totalized ordinary convolution. -/
theorem ordinaryConvolution_eq_of_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3))
    {k' u' : Spatial.EuclideanSpace3 → ℂ}
    (hk : k =ᵐ[volume] k') (hu : u =ᵐ[volume] u') :
    ordinaryConvolution p k u = fun x => ∫ a, k' a * u' (x - a) := by
  exact MeasureTheory.convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) hk hu

end Spatial.Analysis
