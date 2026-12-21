import ExcitationUpperBound.Analysis.Sobolev.SobolevProductWeight
import ExcitationUpperBound.Analysis.CompactTestMultipliers
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The weighted L² Fourier product bound on actual compact tests. The two
majorants are the already constructed L¹--L² translation convolutions.
This does not yet extend multiplication to the completed Sobolev graph. -/
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma integrable_test_fourier (f : CompactSchwartzTest) :
    Integrable (physicalFourierIntegral f.val) (volume : Measure E) := by
  have he : physicalFourierIntegral f.val = (schwartzPhysicalFourier f.val : E → ℂ) := by
    funext k
    exact (schwartzPhysicalFourier_apply f.val k).symm
  rw [he]
  exact (schwartzPhysicalFourier f.val).integrable (μ := (volume : Measure E))

private def absFourierOne (f : CompactSchwartzTest) : Lp ℂ 1 (volume : Measure E) :=
  (((memLp_one_iff_integrable.mpr (integrable_test_fourier f).norm).ofReal (K := ℂ))).toLp
    (fun k => (‖physicalFourierIntegral f.val k‖ : ℂ))

private lemma absFourierOne_ae (f : CompactSchwartzTest) :
    absFourierOne f =ᵐ[volume] (fun k => (‖physicalFourierIntegral f.val k‖ : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma absFourierOne_norm (f : CompactSchwartzTest) :
    ‖absFourierOne f‖ = ∫ k, ‖physicalFourierIntegral f.val k‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [absFourierOne_ae f] with k hk
  rw [hk, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private def absWeightedFourierTwo (m : ℕ) (f : CompactSchwartzTest) : Spatial.OnePhonon :=
  ((compactTest_weighted_fourier_norm_memLp m f).ofReal (K := ℂ)).toLp
    (fun k => ((sobolevPolynomialWeight m k * ‖physicalFourierIntegral f.val k‖ : ℝ) : ℂ))

private lemma absWeightedFourierTwo_ae (m : ℕ) (f : CompactSchwartzTest) :
    absWeightedFourierTwo m f =ᵐ[volume]
      (fun k => ((sobolevPolynomialWeight m k * ‖physicalFourierIntegral f.val k‖ : ℝ) : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma absWeightedFourierTwo_norm (m : ℕ) (f : CompactSchwartzTest) :
    ‖absWeightedFourierTwo m f‖ =
      lpNorm (fun k => (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral f.val k) 2 volume := by
  rw [absWeightedFourierTwo, Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    ((compactTest_weighted_fourier_norm_memLp m f).ofReal (K := ℂ)).aestronglyMeasurable
    (compactTest_weighted_fourier_memLp m f).aestronglyMeasurable
  filter_upwards [] with k
  rw [RCLike.norm_ofReal, abs_of_nonneg
    (mul_nonneg (sobolevPolynomialWeight_nonneg m k) (norm_nonneg _)),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]

private def realWeightedConvolution (m : ℕ) (f g : CompactSchwartzTest) (k : E) : ℝ :=
  ∫ q, ‖physicalFourierIntegral f.val q‖ *
    (sobolevPolynomialWeight m (k - q) * ‖physicalFourierIntegral g.val (k - q)‖)

private lemma realWeightedConvolution_nonneg (m : ℕ) (f g : CompactSchwartzTest) (k : E) :
    0 ≤ realWeightedConvolution m f g k :=
  integral_nonneg fun q => mul_nonneg (norm_nonneg _)
    (mul_nonneg (sobolevPolynomialWeight_nonneg m _) (norm_nonneg _))

private def weightedConvolutionClass (m : ℕ) (f g : CompactSchwartzTest) : Spatial.OnePhonon :=
  translationConvolution 2 (absFourierOne f) (absWeightedFourierTwo m g)

private lemma weightedConvolutionClass_ae (m : ℕ) (f g : CompactSchwartzTest) :
    weightedConvolutionClass m f g =ᵐ[volume]
      (fun k => (realWeightedConvolution m f g k : ℂ)) := by
  have ha := translationConvolution_ae 2 (by norm_num) (absFourierOne f) (absWeightedFourierTwo m g)
  have he := ordinaryConvolution_eq_of_ae_eq 2 (absFourierOne f) (absWeightedFourierTwo m g)
    (absFourierOne_ae f) (absWeightedFourierTwo_ae m g)
  filter_upwards [ha] with k hk
  change weightedConvolutionClass m f g k = _
  change weightedConvolutionClass m f g k =
    ordinaryConvolution 2 (absFourierOne f) (absWeightedFourierTwo m g) k at hk
  rw [hk, he]
  unfold realWeightedConvolution
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => (Complex.ofReal_mul _ _).symm

private lemma weightedConvolutionClass_norm_le (m : ℕ) (f g : CompactSchwartzTest) :
    ‖weightedConvolutionClass m f g‖ ≤ ‖absFourierOne f‖ * ‖absWeightedFourierTwo m g‖ :=
  norm_translationConvolution_le 2 _ _

private lemma weightedConvolution_swap (m : ℕ) (f g : CompactSchwartzTest) (k : E) :
    (∫ q, (sobolevPolynomialWeight m q * ‖physicalFourierIntegral f.val q‖) *
      ‖physicalFourierIntegral g.val (k - q)‖) = realWeightedConvolution m g f k := by
  calc
    _ = ∫ q, ‖physicalFourierIntegral g.val (k - q)‖ *
        (sobolevPolynomialWeight m (k - (k - q)) * ‖physicalFourierIntegral f.val (k - (k - q))‖) := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [sub_sub_cancel]
      ring
    _ = _ := by
      let F : E → ℝ := fun q => ‖physicalFourierIntegral g.val q‖ *
        (sobolevPolynomialWeight m (k - q) * ‖physicalFourierIntegral f.val (k - q)‖)
      have ht := ((volume : Measure E).measurePreserving_sub_left k).integral_comp
        (Homeomorph.subLeft k).measurableEmbedding F
      change (∫ q, F (k - q)) = ∫ q, F q
      exact ht

/-- The exact weighted Fourier L² estimate. It applies at every natural order;
the later algebra application uses m≥2 to bound the L¹ Fourier factors. -/
theorem compactTest_weighted_fourier_product_l2_bound (m : ℕ) (f g : CompactSchwartzTest) :
    lpNorm (fun k => (sobolevPolynomialWeight m k : ℂ) *
      physicalFourierIntegral (fun x => f.val x * g.val x) k) 2 volume ≤
      dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m *
        (lpNorm (fun k => (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral f.val k) 2 volume *
            (∫ k, ‖physicalFourierIntegral g.val k‖) +
          (∫ k, ‖physicalFourierIntegral f.val k‖) *
            lpNorm (fun k => (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral g.val k) 2 volume) := by
  let φ := CompactSchwartzTest.mulSmooth f.val (f.val.smooth (⊤ : ℕ∞)) g
  have hφ : (φ.val : E → ℂ) = (fun x => f.val x * g.val x) := by
    funext x
    rfl
  have hp : MemLp (fun k => (sobolevPolynomialWeight m k : ℂ) *
      physicalFourierIntegral (fun x => f.val x * g.val x) k) 2 (volume : Measure E) := by
    have hi := compactTest_weighted_fourier_memLp m φ
    rwa [hφ] at hi
  let W : Spatial.OnePhonon := hp.toLp _
  let C : Spatial.OnePhonon := weightedConvolutionClass m g f + weightedConvolutionClass m f g
  have hA : 0 ≤ dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m :=
    mul_nonneg (Real.rpow_pos_of_pos physicalFourierScale_pos _).le (pow_nonneg (by norm_num) _)
  have hb : ‖W‖ ≤ (dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m) * ‖C‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hp.coeFn_toLp, weightedConvolutionClass_ae m g f,
      weightedConvolutionClass_ae m f g,
      Lp.coeFn_add (weightedConvolutionClass m g f) (weightedConvolutionClass m f g)]
      with k hw hgf hfg hc
    change ‖W k‖ ≤ _
    change W k = _ at hw
    change C k = weightedConvolutionClass m g f k + weightedConvolutionClass m f g k at hc
    rw [hw, hc, hgf, hfg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k), ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (add_nonneg
        (realWeightedConvolution_nonneg m g f k) (realWeightedConvolution_nonneg m f g k))]
    have hh := compactTest_weighted_fourier_product_pointwise m f g k
    rw [weightedConvolution_swap] at hh
    exact hh
  have hC : ‖C‖ ≤ ‖absFourierOne g‖ * ‖absWeightedFourierTwo m f‖ +
      ‖absFourierOne f‖ * ‖absWeightedFourierTwo m g‖ :=
    (norm_add_le _ _).trans (add_le_add (weightedConvolutionClass_norm_le m g f)
      (weightedConvolutionClass_norm_le m f g))
  have hh := hb.trans (mul_le_mul_of_nonneg_left hC hA)
  rw [absFourierOne_norm, absFourierOne_norm, absWeightedFourierTwo_norm,
    absWeightedFourierTwo_norm] at hh
  change ‖hp.toLp _‖ ≤ _ at hh
  rw [Lp.norm_toLp] at hh
  rw [toReal_eLpNorm] at hh
  convert hh using 1 <;> first | rfl | ring

end Spatial.Analysis
