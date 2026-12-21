import ExcitationUpperBound.Analysis.Riesz.RieszKernelPairing
import ExcitationUpperBound.Analysis.Riesz.RieszTestConvolutionLimit

/-! The ordinary Coulomb square identity for nonnegative real compact tests.
The genuine L² convolution supplies finiteness of the positive Tonelli pairing. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Spatial.Analysis

private lemma nonnegative_test_riesz_norm (φ : CompactSchwartzTest)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0)
    (x : Spatial.EuclideanSpace3) :
    ‖rieszTestConvolution φ x‖ = ∫ a, rieszKernelOne a * (φ.val (x - a)).re := by
  have hc (y : Spatial.EuclideanSpace3) : φ.val y = ((φ.val y).re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have he : rieszTestConvolution φ x =
      ((∫ a, rieszKernelOne a * (φ.val (x - a)).re : ℝ) : ℂ) := by
    rw [rieszTestConvolution_apply, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall (fun a => by
      change rieszKernelOne a • φ.val (x - a) =
        (rieszKernelOne a * (φ.val (x - a)).re : ℝ)
      rw [hc (x - a), Complex.real_smul, ← Complex.ofReal_mul]
      simp only [Complex.ofReal_re])
  rw [he, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg (fun a => mul_nonneg (rieszKernelOne_nonneg a) (hpos _))

private lemma lintegral_riesz_nonnegative_test (φ : CompactSchwartzTest)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0)
    (x : Spatial.EuclideanSpace3) :
    (∫⁻ y, ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (φ.val y).re) =
      ENNReal.ofReal ‖rieszTestConvolution φ x‖ := by
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 =>
      ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (φ.val y).re) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp
      (measurable_const.sub measurable_id))).mul
        (ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp φ.val.continuous).measurable)
  have htr : MeasurePreserving (fun y : Spatial.EuclideanSpace3 => x - y)
      (volume : Measure Spatial.EuclideanSpace3) volume := volume.measurePreserving_sub_left x
  rw [← htr.lintegral_comp hm]
  simp only [sub_sub_cancel]
  simp_rw [← ENNReal.ofReal_mul (rieszKernelOne_nonneg _)]
  have hi : Integrable (fun a => rieszKernelOne a * (φ.val (x - a)).re) volume := by
    have hr := Complex.reCLM.integrable_comp (integrable_rieszTestConvolution_integrand φ x)
    change Integrable (fun a => (rieszKernelOne a • φ.val (x - a)).re) volume at hr
    simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun a => mul_nonneg (rieszKernelOne_nonneg a) (hpos _))),
    nonnegative_test_riesz_norm φ hpos hreal x]

/-- The source's test-density identity for the literal ordinary convolutions,
with all constants contained in the actual kernels v and w. -/
theorem rieszTestConvolution_square_pairing (φ : CompactSchwartzTest)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0) :
    Integrable (fun q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2)) volume ∧
    (∫ x, ‖rieszTestConvolution φ x‖ ^ 2) =
      ∫ q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2) := by
  let H : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ≥0∞ := fun q =>
    (ENNReal.ofReal (φ.val q.1).re * ENNReal.ofReal (φ.val q.2).re) *
      ENNReal.ofReal (rieszKernelTwo (q.1 - q.2))
  have hρ : Measurable (fun x => ENNReal.ofReal (φ.val x).re) :=
    ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp φ.val.continuous).measurable
  have hH : Measurable H :=
    ((hρ.comp measurable_fst).mul (hρ.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (measurable_rieszKernelTwo.comp
        (measurable_fst.sub measurable_snd)))
  have hs := lintegral_rieszDensityKernel_sq hρ
  simp_rw [lintegral_riesz_nonnegative_test φ hpos hreal] at hs
  have hi : Integrable (fun x => ‖rieszTestConvolution φ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_rieszTestConvolution φ).aestronglyMeasurable).mp (memLp_rieszTestConvolution φ)
  have hleft : ENNReal.ofReal (∫ x, ‖rieszTestConvolution φ x‖ ^ 2) = ∫⁻ q, H q := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => sq_nonneg _))]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2] using hs
  have hfin : (∫⁻ q, H q) ≠ ⊤ := hleft ▸ ENNReal.ofReal_ne_top
  have hae : ∀ᵐ q ∂(volume : Measure (Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3)),
      H q < ⊤ := Eventually.of_forall (fun q => by
    dsimp [H]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have he := integral_toReal hH.aemeasurable hae
  have hpoint (q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
      (H q).toReal = (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2) := by
    simp only [H, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos _),
      ENNReal.toReal_ofReal (rieszKernelTwo_nonneg _)]
  constructor
  · simpa only [hpoint] using integrable_toReal_of_lintegral_ne_top hH.aemeasurable hfin
  · rw [← hleft, ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at he
    simpa only [hpoint] using he.symm

theorem integral_rieszTestConvolution_norm_sq (φ : CompactSchwartzTest)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0) :
    (∫ x, ‖rieszTestConvolution φ x‖ ^ 2) =
      ∫ q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2) :=
  (rieszTestConvolution_square_pairing φ hpos hreal).2

theorem norm_rieszTestConvolutionLp_sq (φ : CompactSchwartzTest)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0) :
    ‖rieszTestConvolutionLp φ‖ ^ 2 =
      ∫ q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2) := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  calc
    (∫ x, ‖rieszTestConvolutionLp φ x‖ ^ 2) = ∫ x, ‖rieszTestConvolution φ x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [rieszTestConvolutionLp_ae φ] with x hx
      rw [hx]
    _ = _ := integral_rieszTestConvolution_norm_sq φ hpos hreal

end Spatial.Analysis
