import ExcitationUpperBound.Analysis.Riesz.RieszHeatKernels
import ExcitationUpperBound.Analysis.TruncatedRieszHeatKernel
import ExcitationUpperBound.Analysis.Riesz.RieszHeatMultiplier
import ExcitationUpperBound.Analysis.ConvolutionFourierOperator

/-! Actual finite heat-kernel convolutions and their Fourier classes, together
with absolute existence of the singular Riesz convolution on compact tests.
The singular spatial cutoff limit and its L² identification are separate. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Convolution FourierTransform
namespace Spatial.Analysis

/-- The actual L¹ class of the finite-time heat kernel, with no alternative carrier. -/
def truncatedRieszHeatKernelLp (ε R : ℝ) (hε : 0 < ε) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_one_iff_integrable.mpr (integrable_truncatedRieszHeatKernel (R := R) hε).ofReal).toLp
    (fun x => (truncatedRieszHeatKernel ε R x : ℂ))

lemma truncatedRieszHeatKernelLp_ae (ε R : ℝ) (hε : 0 < ε) :
    truncatedRieszHeatKernelLp ε R hε =ᵐ[volume]
      (fun x => (truncatedRieszHeatKernel ε R x : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma rieszPhysicalAmplitude_ne_zero : (dilationAmplitude (2 * Real.pi) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.rpow_pos_of_pos physicalFourierScale_pos _).ne'

/-- The exact symbol of the actual L¹ cutoff kernel, with the physical amplitude canceled. -/
lemma convolutionFourierSymbol_truncatedRieszHeatKernelLp {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (p : Spatial.EuclideanSpace3) :
    convolutionFourierSymbol (truncatedRieszHeatKernelLp ε R hε) p =
      (rieszHeatCutoffMultiplier ε R ‖p‖ : ℂ) := by
  change 𝓕 (truncatedRieszHeatKernelLp ε R hε : Spatial.EuclideanSpace3 → ℂ)
    ((2 * Real.pi)⁻¹ • p) = _
  rw [Real.fourier_congr_ae (truncatedRieszHeatKernelLp_ae ε R hε)]
  apply mul_left_cancel₀ rieszPhysicalAmplitude_ne_zero
  rw [← physicalFourierIntegral_eq_amplitude_mul_fourier,
    physicalFourierIntegral_truncatedRieszHeatKernel hε hεR]
  simp only [rieszHeatCutoffMultiplier, rieszHeatScalarIntegrand, Complex.ofReal_mul]
  push_cast
  ring

/-- The finite convolution is an actual global L² class. -/
def truncatedRieszTestConvolutionLp (ε R : ℝ) (hε : 0 < ε) (φ : CompactSchwartzTest) :
    Spatial.OnePhonon :=
  translationConvolution 2 (truncatedRieszHeatKernelLp ε R hε) (CompactSchwartzTest.toLp 2 φ)

lemma integrable_truncatedRieszTestConvolution_integrand (ε R : ℝ) (hε : 0 < ε)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    Integrable (fun a => (truncatedRieszHeatKernel ε R a : ℂ) * φ.val (x - a)) volume := by
  have hi : Integrable (fun a : Spatial.EuclideanSpace3 => (truncatedRieszHeatKernel ε R a : ℂ)) volume :=
    (integrable_truncatedRieszHeatKernel (R := R) hε).ofReal
  exact hi.mul_bdd (φ.val.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (fun a => SchwartzMap.norm_le_seminorm ℝ φ.val (x - a)))

/-- Its spatial representative is the literal ordinary convolution of the actual cutoff kernel. -/
lemma truncatedRieszTestConvolutionLp_ae (ε R : ℝ) (hε : 0 < ε) (φ : CompactSchwartzTest) :
    truncatedRieszTestConvolutionLp ε R hε φ =ᵐ[volume]
      (fun x => ∫ a, (truncatedRieszHeatKernel ε R a : ℂ) * φ.val (x - a)) := by
  have he := ordinaryConvolution_eq_of_ae_eq 2 (truncatedRieszHeatKernelLp ε R hε)
    (CompactSchwartzTest.toLp 2 φ) (truncatedRieszHeatKernelLp_ae ε R hε)
    (CompactSchwartzTest.toLp_ae 2 φ)
  exact (translationConvolution_ae 2 (by norm_num) _ _).trans
    (Eventually.of_forall (fun x => congrFun he x))

/-- The finite actual L² convolution has exactly the finite scalar multiplier
on the Fourier integral of the given test. -/
theorem physicalFourier_truncatedRieszTestConvolutionLp_ae {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (φ : CompactSchwartzTest) :
    physicalFourierUnitary (truncatedRieszTestConvolutionLp ε R hε φ) =ᵐ[volume]
      (fun p => rieszHeatCutoffMultiplier ε R ‖p‖ • physicalFourierIntegral φ.val p) := by
  unfold truncatedRieszTestConvolutionLp
  rw [physicalFourier_translationConvolution]
  let k := truncatedRieszHeatKernelLp ε R hε
  have hm := boundedMultiplier_ae (convolutionFourierSymbol k)
    (continuous_convolutionFourierSymbol k).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le k))
    (physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ))
  filter_upwards [hm, physicalFourier_schwartz_ae φ.val] with p hm hp
  change convolutionFourierMultiplier k (physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ)) p = _
  unfold convolutionFourierMultiplier
  rw [← hm]
  change convolutionFourierSymbol (truncatedRieszHeatKernelLp ε R hε) p •
    physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) p = _
  rw [convolutionFourierSymbol_truncatedRieszHeatKernelLp hε hεR]
  have hp' : physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) p = physicalFourierIntegral φ.val p := hp
  rw [hp']
  simp only [smul_eq_mul, Complex.real_smul]

/-- The singular convolution uses Mathlib's existing actual bilinear convolution. -/
def rieszTestConvolution (φ : CompactSchwartzTest) : Spatial.EuclideanSpace3 → ℂ :=
  rieszKernelOne ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ.val : Spatial.EuclideanSpace3 → ℂ)

/-- Compact support and the proved local integrability of v give absolute
existence at every spatial point, including the point at the singularity. -/
theorem integrable_rieszTestConvolution_integrand (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun a => rieszKernelOne a • φ.val (x - a)) volume := by
  exact φ.property.convolutionExists_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_rieszKernelOne φ.val.continuous x

lemma rieszTestConvolution_apply (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    rieszTestConvolution φ x = ∫ a, rieszKernelOne a • φ.val (x - a) := rfl

/-- The singular convolution is already an actual continuous ordinary function;
its Fourier/L² limit identification is a further step. -/
theorem continuous_rieszTestConvolution (φ : CompactSchwartzTest) :
    Continuous (rieszTestConvolution φ) :=
  φ.property.continuous_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_rieszKernelOne φ.val.continuous

end Spatial.Analysis
