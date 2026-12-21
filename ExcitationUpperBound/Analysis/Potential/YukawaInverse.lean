import ExcitationUpperBound.Analysis.ConvolutionFourierOperator
import ExcitationUpperBound.Analysis.WeakEllipticFourierCharacterization
import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionContinuity

/-! The actual Yukawa convolution is the unique weak L² elliptic inverse and
belongs to the existing H² graph. Its ordinary all-point integral is the
continuous representative proved in `YukawaConvolutionContinuity`. -/
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform Convolution
namespace Spatial.Analysis

def yukawaKernelL1 (μ : ℝ) (hμ : 0 < μ) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_one_iff_integrable.mpr (yukawaKernel_integrable hμ).ofReal).toLp
    (fun x => (yukawaKernel μ x : ℂ))

lemma yukawaKernelL1_ae (μ : ℝ) (hμ : 0 < μ) :
    yukawaKernelL1 μ hμ =ᵐ[volume] fun x => (yukawaKernel μ x : ℂ) :=
  MemLp.coeFn_toLp _

/-- The already constructed convolution operator, with the genuine Yukawa kernel. -/
def yukawaInverse (μ : ℝ) (hμ : 0 < μ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  translationConvolutionCLM 2 (by norm_num) (yukawaKernelL1 μ hμ)

lemma convolutionFourierSymbol_yukawa (μ : ℝ) (hμ : 0 < μ)
    (k : Spatial.EuclideanSpace3) :
    convolutionFourierSymbol (yukawaKernelL1 μ hμ) k =
      (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  unfold convolutionFourierSymbol
  rw [Real.fourier_congr_ae (yukawaKernelL1_ae μ hμ)]
  exact fourier_yukawaKernel_scaled hμ k

theorem yukawaInverse_fourier_ae (μ : ℝ) (hμ : 0 < μ) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (yukawaInverse μ hμ f) =ᵐ[volume]
      fun k => (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) * physicalFourierUnitary f k := by
  change physicalFourierUnitary (translationConvolution 2 (yukawaKernelL1 μ hμ) f) =ᵐ[volume] _
  rw [physicalFourier_translationConvolution]
  have hm := boundedMultiplier_ae (convolutionFourierSymbol (yukawaKernelL1 μ hμ))
    (continuous_convolutionFourierSymbol _).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le _)) (physicalFourierUnitary f)
  filter_upwards [hm] with k hk
  change convolutionFourierSymbol (yukawaKernelL1 μ hμ) k • physicalFourierUnitary f k =
    convolutionFourierMultiplier (yukawaKernelL1 μ hμ) (physicalFourierUnitary f) k at hk
  rw [← hk]
  simp only [smul_eq_mul, convolutionFourierSymbol_yukawa]

lemma yukawaInverse_fourier_equation (μ : ℝ) (hμ : 0 < μ) (f : Spatial.OnePhonon) :
    (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) *
      physicalFourierUnitary (yukawaInverse μ hμ f) k) =ᵐ[volume] physicalFourierUnitary f := by
  filter_upwards [yukawaInverse_fourier_ae μ hμ f] with k hk
  rw [hk, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hμ)),
    Complex.ofReal_one, one_mul]

theorem yukawaInverse_weakLaplacianEquation (μ : ℝ) (hμ : 0 < μ) (f : Spatial.OnePhonon) :
    WeakLaplacianEquation μ (yukawaInverse μ hμ f) f :=
  weakLaplacianEquation_of_fourier_ae μ _ _ (yukawaInverse_fourier_equation μ hμ f)

theorem yukawaInverse_unique (μ : ℝ) (hμ : 0 < μ) (f u : Spatial.OnePhonon)
    (hu : WeakLaplacianEquation μ u f) : u = yukawaInverse μ hμ f :=
  weakLaplacianEquation_unique hμ hu (yukawaInverse_weakLaplacianEquation μ hμ f)

theorem yukawaInverse_mem_sobolev (μ : ℝ) (hμ : 0 < μ) (f : Spatial.OnePhonon) :
    ∃ g : SobolevWeakSpace 2, g.val (SobolevMultiIndex.zero 2) = yukawaInverse μ hμ f := by
  have hf₀ : ∃ g : SobolevWeakSpace 0, g.val (SobolevMultiIndex.zero 0) = f := by
    apply (exists_sobolevWeakSpace_iff_weightedFourier 0 f).mpr
    simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]
      using Lp.memLp (physicalFourierUnitary f)
  obtain ⟨f₀, hf₀⟩ := hf₀
  have he : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) *
      physicalFourierUnitary (yukawaInverse μ hμ f) k) =ᵐ[volume]
        physicalFourierUnitary (f₀.val (SobolevMultiIndex.zero 0)) := by
    rw [hf₀]
    exact yukawaInverse_fourier_equation μ hμ f
  obtain ⟨g, hg, _⟩ := exists_sobolevWeakSpace_of_fourier_resolvent μ hμ
    (yukawaInverse μ hμ f) f₀ he
  exact ⟨g, hg⟩

theorem yukawaInverse_ae_integral (μ : ℝ) (hμ : 0 < μ) (f : Spatial.OnePhonon) :
    yukawaInverse μ hμ f =ᵐ[volume] yukawaConvolution μ f := by
  have he := ordinaryConvolution_eq_of_ae_eq 2 (yukawaKernelL1 μ hμ) f
    (yukawaKernelL1_ae μ hμ) (EventuallyEq.rfl : (f : Spatial.EuclideanSpace3 → ℂ) =ᵐ[volume] f)
  change translationConvolution 2 (yukawaKernelL1 μ hμ) f =ᵐ[volume] _
  refine (translationConvolution_ae 2 (by norm_num) (yukawaKernelL1 μ hμ) f).trans ?_
  apply Eventually.of_forall
  intro x
  rw [he]
  change ((fun y => (yukawaKernel μ y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
    (f : Spatial.EuclideanSpace3 → ℂ)) x = yukawaConvolution μ f x
  exact convolution_eq_swap (L := ContinuousLinearMap.mul ℂ ℂ)
    (μ := (volume : Measure Spatial.EuclideanSpace3))
    (f := fun y => (yukawaKernel μ y : ℂ))
    (g := (f : Spatial.EuclideanSpace3 → ℂ)) (x := x)

end Spatial.Analysis
