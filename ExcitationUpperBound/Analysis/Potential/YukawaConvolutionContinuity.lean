import ExcitationUpperBound.Analysis.Potential.YukawaFourierTransform
import ExcitationUpperBound.Analysis.LpTranslations

/-! The all-point integral representative of Yukawa convolution. Actual L²
translations and Hilbert pairing prove integrability and continuity at every
point, rather than only almost everywhere. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

def yukawaConvolution (μ : ℝ) (f : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  ∫ y, (yukawaKernel μ (x - y) : ℂ) * f y

private lemma translated_yukawaClass_ae {μ : ℝ} (hμ : 0 < μ)
    (x : Spatial.EuclideanSpace3) :
    lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
      (fun y => (yukawaKernel μ y : ℂ))) =ᵐ[volume]
        (fun y => (yukawaKernel μ (x - y) : ℂ)) := by
  have hmp := measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) x
  have hy := hmp.quasiMeasurePreserving.ae (yukawaKernel_complex_memLp_two hμ).coeFn_toLp
  filter_upwards [lpTranslation_ae 2 x
    ((yukawaKernel_complex_memLp_two hμ).toLp (fun y => (yukawaKernel μ y : ℂ))), hy]
      with y ht hy
  rw [ht, hy]
  simp only [yukawaKernel, norm_sub_rev]

private lemma yukawaPairing_ae {μ : ℝ} (hμ : 0 < μ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : MemLp f 2 volume)
    (x : Spatial.EuclideanSpace3) :
    (fun y => ⟪lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
        (fun z => (yukawaKernel μ z : ℂ))) y, hf.toLp f y⟫_ℂ) =ᵐ[volume]
      (fun y => (yukawaKernel μ (x - y) : ℂ) * f y) := by
  filter_upwards [translated_yukawaClass_ae hμ x, hf.coeFn_toLp] with y hy hfy
  rw [hy, hfy]
  simp only [RCLike.inner_apply', starRingEnd_apply]
  rw [show star (yukawaKernel μ (x - y) : ℂ) = (yukawaKernel μ (x - y) : ℂ) from
    RCLike.conj_ofReal _]

theorem integrable_yukawaConvolution {μ : ℝ} (hμ : 0 < μ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : MemLp f 2 volume)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => (yukawaKernel μ (x - y) : ℂ) * f y) volume :=
  (L2.integrable_inner
    (lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
      (fun z => (yukawaKernel μ z : ℂ)))) (hf.toLp f)).congr (yukawaPairing_ae hμ hf x)

lemma yukawaConvolution_eq_inner {μ : ℝ} (hμ : 0 < μ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : MemLp f 2 volume)
    (x : Spatial.EuclideanSpace3) :
    yukawaConvolution μ f x =
      ⟪lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
        (fun z => (yukawaKernel μ z : ℂ))), hf.toLp f⟫_ℂ := by
  rw [L2.inner_def]
  exact (integral_congr_ae (yukawaPairing_ae hμ hf x)).symm

theorem continuous_yukawaConvolution {μ : ℝ} (hμ : 0 < μ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : MemLp f 2 volume) :
    Continuous (yukawaConvolution μ f) := by
  have he : yukawaConvolution μ f = fun x =>
      ⟪lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
        (fun z => (yukawaKernel μ z : ℂ))), hf.toLp f⟫_ℂ :=
    funext (yukawaConvolution_eq_inner hμ hf)
  rw [he]
  exact (((continuous_lpTranslation 2 (by norm_num)).comp
    (continuous_id.prodMk continuous_const)).inner continuous_const)

theorem norm_yukawaConvolution_le {μ : ℝ} (hμ : 0 < μ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : MemLp f 2 volume)
    (x : Spatial.EuclideanSpace3) :
    ‖yukawaConvolution μ f x‖ ≤
      ‖(yukawaKernel_complex_memLp_two hμ).toLp (fun z => (yukawaKernel μ z : ℂ))‖ *
        ‖hf.toLp f‖ := by
  rw [yukawaConvolution_eq_inner hμ hf]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])

end Spatial.Analysis
