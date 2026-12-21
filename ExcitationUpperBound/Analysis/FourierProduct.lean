import ExcitationUpperBound.Fiber.PhysicalFourierDecay
import ExcitationUpperBound.Analysis.CompactSchwartzTests
import Mathlib.Analysis.Fourier.Convolution

/-! The Schwartz product formula in the pinned Fourier convention and in the
actual physical convention A=(2π)^(-3/2). All convolutions below are ordinary
absolutely convergent integrals, not formal distributions. -/
noncomputable section
open MeasureTheory
open scoped FourierTransform Convolution ENNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- Unscaled Schwartz Fourier multiplication, proved from the existing
Schwartz convolution and both inversion identities. -/
theorem schwartz_fourier_product (f g : SchwartzMap E ℂ) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g) := by
  have hdouble (h : SchwartzMap E ℂ) (x : E) : (𝓕 (𝓕 h)) (-x) = h x := by
    change (𝓕⁻ (𝓕 h)) x = h x
    rw [FourierTransform.fourierInv_fourier_eq]
  have hi : 𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g)) =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g := by
    ext x
    change (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g))) (-x) =
      f x * g x
    rw [SchwartzMap.fourier_convolution]
    change (𝓕 (𝓕 f)) (-x) * (𝓕 (𝓕 g)) (-x) = f x * g x
    rw [hdouble, hdouble]
  have h := congrArg (fun h : SchwartzMap E ℂ => 𝓕 h) hi
  simpa only [FourierTransform.fourier_fourierInv_eq] using h.symm

lemma schwartz_convolution_product_integrable (f g : SchwartzMap E ℂ) (k : E) :
    Integrable (fun q => f q * g (k - q)) volume := by
  have hf : Integrable (f : E → ℂ) (volume : Measure E) := f.integrable (μ := (volume : Measure E))
  have hb : MemLp (fun q : E => g (k - q)) ∞ (volume : Measure E) :=
    memLp_top_of_bound (μ := (volume : Measure E))
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 g)
      (Filter.Eventually.of_forall fun q => SchwartzMap.norm_le_seminorm ℝ g (k - q))
  have hi : Integrable ((fun q : E => g (k - q)) * (f : E → ℂ)) (volume : Measure E) :=
    hf.mul_of_top_right (μ := (volume : Measure E)) hb
  change Integrable (fun q : E => g (k - q) * f q) (volume : Measure E) at hi
  simpa only [mul_comm] using hi

theorem schwartz_fourier_product_apply (f g : SchwartzMap E ℂ) (k : E) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) k =
      ∫ q, (𝓕 f) q * (𝓕 g) (k - q) := by
  rw [schwartz_fourier_product, SchwartzMap.convolution_apply]
  rfl

private lemma physical_amplitude_square (c : ℝ) (hc : 0 < c) :
    dilationAmplitude c ^ 2 = |(c ^ 3)⁻¹| := by
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le 3)), ← one_div]
  exact (eq_div_iff (pow_ne_zero 3 hc.ne')).mpr (dilationAmplitude_sq c hc)

lemma physicalFourier_product_integrand_integrable (f g : SchwartzMap E ℂ) (k : E) :
    Integrable (fun q => physicalFourierIntegral f q * physicalFourierIntegral g (k - q)) volume := by
  simpa only [schwartzPhysicalFourier_apply] using
    schwartz_convolution_product_integrable (schwartzPhysicalFourier f) (schwartzPhysicalFourier g) k

/-- The exact physical Fourier product formula, including its coefficient A.
The ordinary integral is integrable by the preceding theorem. -/
theorem physicalFourierIntegral_product (f g : SchwartzMap E ℂ) (k : E) :
    physicalFourierIntegral (fun x => f x * g x) k =
      (dilationAmplitude (2 * Real.pi) : ℂ) *
        ∫ q, physicalFourierIntegral f q * physicalFourierIntegral g (k - q) := by
  let c : ℝ := 2 * Real.pi
  let A : ℂ := (dilationAmplitude c : ℂ)
  let H : E → ℂ := fun q => physicalFourierIntegral f q * physicalFourierIntegral g (k - q)
  let I : ℂ := ∫ q, (𝓕 f) q * (𝓕 g) (c⁻¹ • k - q)
  have hc : 0 < c := physicalFourierScale_pos
  have hforward (h : SchwartzMap E ℂ) (p : E) :
      physicalFourierIntegral h p = A * (𝓕 h) (c⁻¹ • p) := by
    have he := schwartzDilation_apply c hc (𝓕 h) p
    change schwartzPhysicalFourier h p = (dilationAmplitude c : ℂ) • (𝓕 h) (c⁻¹ • p) at he
    rw [schwartzPhysicalFourier_apply] at he
    simpa only [smul_eq_mul] using he
  have hfcont : Continuous (physicalFourierIntegral (f : E → ℂ)) := by
    have he : physicalFourierIntegral (f : E → ℂ) = (schwartzPhysicalFourier f : E → ℂ) := by
      funext x
      exact (schwartzPhysicalFourier_apply f x).symm
    rw [he]
    exact (schwartzPhysicalFourier f).continuous
  have hgcont : Continuous (physicalFourierIntegral (g : E → ℂ)) := by
    have he : physicalFourierIntegral (g : E → ℂ) = (schwartzPhysicalFourier g : E → ℂ) := by
      funext x
      exact (schwartzPhysicalFourier_apply g x).symm
    rw [he]
    exact (schwartzPhysicalFourier g).continuous
  have hH : StronglyMeasurable H :=
    (hfcont.mul (hgcont.comp (continuous_const.sub continuous_id))).stronglyMeasurable
  have hscaled (q : E) : H (c • q) = A ^ 2 * ((𝓕 f) q * (𝓕 g) (c⁻¹ • k - q)) := by
    dsimp only [H]
    rw [hforward f, hforward g]
    rw [inv_smul_smul₀ hc.ne', smul_sub, inv_smul_smul₀ hc.ne']
    ring
  have hscale := scale_integral_vector c hc.ne' H hH
  have hleft : (∫ q, H (c • q)) = A ^ 2 * I := by
    simp_rw [hscaled]
    exact integral_const_mul _ _
  rw [hleft] at hscale
  have hA : A ^ 2 = ((|(c ^ 3)⁻¹| : ℝ) : ℂ) := by
    dsimp only [A]
    norm_cast
    exact physical_amplitude_square c hc
  rw [← hA, smul_eq_mul] at hscale
  have hAne : A ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.rpow_pos_of_pos hc _).ne'
  have hI : I = ∫ q, H q := (mul_left_cancel₀ (pow_ne_zero 2 hAne)) hscale
  calc
    physicalFourierIntegral (fun x => f x * g x) k =
        A * (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)) (c⁻¹ • k) := by
      have he : (fun x : E => f x * g x) =
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g : E → ℂ) := by
        funext x
        rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
      exact (congrArg (fun F : E → ℂ => physicalFourierIntegral F k) he).trans
        (hforward (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) k)
    _ = A * I := by rw [schwartz_fourier_product_apply]
    _ = A * ∫ q, H q := congrArg (fun z : ℂ => A * z) hI

theorem physicalFourierIntegral_compactTest_product (f g : CompactSchwartzTest) (k : E) :
    physicalFourierIntegral (fun x => f.val x * g.val x) k =
      (dilationAmplitude (2 * Real.pi) : ℂ) *
        ∫ q, physicalFourierIntegral f.val q * physicalFourierIntegral g.val (k - q) :=
  physicalFourierIntegral_product f.val g.val k

end Spatial.Analysis
