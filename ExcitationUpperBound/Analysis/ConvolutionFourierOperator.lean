import ExcitationUpperBound.Analysis.ConvolutionOperator
import ExcitationUpperBound.Analysis.HeatConvolutionFourier
import StrongCoupling.Spatial.Analysis.FourierIntegralCompatibility

/-! Fourier transformation of the actual L¹--L² convolution operator. Density
extends the ordinary L¹ convolution identity to arbitrary canonical L² classes. -/
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform Convolution ENNReal
namespace Spatial.Analysis

def convolutionFourierSymbol
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (p : Spatial.EuclideanSpace3) : ℂ :=
  𝓕 (k : Spatial.EuclideanSpace3 → ℂ) ((2 * Real.pi)⁻¹ • p)

lemma continuous_convolutionFourierSymbol
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (convolutionFourierSymbol k) := by
  have hs : Continuous (fun p : Spatial.EuclideanSpace3 =>
      ((2 * Real.pi)⁻¹ : ℝ) • p) :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Spatial.EuclideanSpace3) ((2 * Real.pi)⁻¹ : ℝ)).continuous
  change Continuous (fun p : Spatial.EuclideanSpace3 =>
    Real.Lp.fourierTransform k (((2 * Real.pi)⁻¹ : ℝ) • p))
  exact (Real.Lp.fourierTransform k).continuous.comp hs

lemma norm_convolutionFourierSymbol_le
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) (p : Spatial.EuclideanSpace3) :
    ‖convolutionFourierSymbol k p‖ ≤ ‖k‖ := by
  exact (Real.norm_fourier_le_integral_norm _ _).trans
    (L1.norm_eq_integral_norm k).symm.le

def convolutionFourierMultiplier
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (convolutionFourierSymbol k)
    (continuous_convolutionFourierSymbol k).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le k))

lemma physicalFourierIntegral_convolution {f g : Spatial.EuclideanSpace3 → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (p : Spatial.EuclideanSpace3) :
    physicalFourierIntegral (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) p =
      𝓕 f ((2 * Real.pi)⁻¹ • p) * physicalFourierIntegral g p := by
  rw [physicalFourierIntegral_eq_amplitude_mul_fourier, Real.fourier_mul_convolution_eq hf hg,
    physicalFourierIntegral_eq_amplitude_mul_fourier]
  ring

/-- No pointwise Fourier transform of an arbitrary L² representative is asserted. -/
theorem physicalFourier_translationConvolution
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) (u : Spatial.OnePhonon) :
    physicalFourierUnitary (translationConvolution 2 k u) =
      convolutionFourierMultiplier k (physicalFourierUnitary u) := by
  have hd := CompactSchwartzTest.denseRange_toLp 2 (by norm_num)
  refine hd.induction_on u (isClosed_eq
    (physicalFourierUnitary.continuous.comp
      (translationConvolutionCLM 2 (by norm_num) k).continuous)
    ((convolutionFourierMultiplier k).continuous.comp physicalFourierUnitary.continuous)) ?_
  intro φ
  let v := CompactSchwartzTest.toLp 2 φ
  let c := (k : Spatial.EuclideanSpace3 → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
    (φ.val : Spatial.EuclideanSpace3 → ℂ)
  have he := ordinaryConvolution_eq_of_ae_eq 2 k v
    (EventuallyEq.rfl : (k : Spatial.EuclideanSpace3 → ℂ) =ᵐ[volume] k)
    (CompactSchwartzTest.toLp_ae 2 φ)
  have hae : translationConvolution 2 k v =ᵐ[volume] c :=
    (translationConvolution_ae 2 (by norm_num) k v).trans
      (Eventually.of_forall (fun x => congrFun he x))
  have hc₂ : MemLp c 2 (volume : Measure Spatial.EuclideanSpace3) :=
    (Lp.memLp (translationConvolution 2 k v)).ae_eq hae
  have hclass : hc₂.toLp c = translationConvolution 2 k v := by
    apply Lp.ext
    exact hc₂.coeFn_toLp.trans (EventuallyEq.symm hae)
  have hc₁ : Integrable c volume :=
    Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn k) φ.val.integrable
  have hfourier := physicalFourierIntegral_compat c hc₁ hc₂
  rw [hclass] at hfourier
  have hm := boundedMultiplier_ae (convolutionFourierSymbol k)
    (continuous_convolutionFourierSymbol k).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le k))
    (physicalFourierUnitary v)
  have hφ := physicalFourier_schwartz_ae φ.val
  apply Lp.ext
  filter_upwards [hfourier, hm, hφ] with p hp hm hφ
  change physicalFourierUnitary (translationConvolution 2 k v) p =
    convolutionFourierMultiplier k (physicalFourierUnitary v) p
  rw [← hp]
  change physicalFourierIntegral c p = _
  rw [physicalFourierIntegral_convolution (L1.integrable_coeFn k) φ.val.integrable]
  change convolutionFourierSymbol k p * physicalFourierIntegral φ.val p = _
  rw [← hφ]
  exact hm

end Spatial.Analysis
