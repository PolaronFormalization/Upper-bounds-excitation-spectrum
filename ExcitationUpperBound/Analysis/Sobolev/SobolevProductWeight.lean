import ExcitationUpperBound.Analysis.FourierProduct
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactTests
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactMollification
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierNormBounds
import ExcitationUpperBound.Analysis.ConvolutionRepresentation

/-! The existing Sobolev radial weight is subadditive up to an explicit
constant. For actual compact tests it gives the weighted Fourier convolution
majorant, with both ordinary majorant integrals genuinely integrable. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

theorem sobolevPolynomialWeight_add_le (m : ℕ) (x y : E) :
    sobolevPolynomialWeight m (x + y) ≤ (2 : ℝ) ^ m *
      (sobolevPolynomialWeight m x + sobolevPolynomialWeight m y) := by
  have hpow : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ 2) ^ m := by norm_num
      _ = _ := pow_right_comm _ _ _
  have hhalf (p q : E) (hpq : ‖p‖ ^ 2 ≤ ‖q‖ ^ 2) :
      sobolevPolynomialWeight m (p + q) ≤ (2 : ℝ) ^ m * sobolevPolynomialWeight m q := by
    have hn : ‖p + q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg (p + q)) (norm_add_le p q) 2
      nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
    have hbase : 1 + ‖p + q‖ ^ 2 ≤ 4 * (1 + ‖q‖ ^ 2) := by nlinarith
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖p + q‖ ^ 2) hbase m
    rw [mul_pow, ← sobolevPolynomialWeight_sq, ← sobolevPolynomialWeight_sq, hpow, ← mul_pow] at hs
    exact (sq_le_sq₀ (sobolevPolynomialWeight_nonneg m _)
      (mul_nonneg (pow_nonneg (by norm_num) m) (sobolevPolynomialWeight_nonneg m q))).mp hs
  rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hxy | hyx
  · exact (hhalf x y hxy).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sobolevPolynomialWeight_nonneg m x)) (by positivity))
  · have hh := hhalf y x hyx
    rw [add_comm y x] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sobolevPolynomialWeight_nonneg m y)) (by positivity))

lemma compactTest_weighted_fourier_memLp (m : ℕ) (f : CompactSchwartzTest) :
    MemLp (fun k => (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral f.val k)
      2 (volume : Measure E) := by
  have hi := memLp_sobolevWeightedFourier_of_graph (compactTestToSobolev m f)
  rw [compactTestToSobolev_zeroth] at hi
  apply hi.ae_eq
  filter_upwards [physicalFourier_schwartz_ae f.val] with k hk
  change physicalFourierUnitary (CompactSchwartzTest.toLp 2 f) k =
    physicalFourierIntegral f.val k at hk
  change (sobolevPolynomialWeight m k : ℂ) * physicalFourierUnitary
      (CompactSchwartzTest.toLp 2 f) k =
    (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral f.val k
  rw [hk]

lemma compactTest_weighted_fourier_norm_memLp (m : ℕ) (f : CompactSchwartzTest) :
    MemLp (fun k => sobolevPolynomialWeight m k * ‖physicalFourierIntegral f.val k‖)
      2 (volume : Measure E) := by
  have hi := (compactTest_weighted_fourier_memLp m f).norm
  apply hi.ae_eq
  filter_upwards [] with k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]

private lemma compactTest_fourier_norm_memLp (f : CompactSchwartzTest) :
    MemLp (fun k => ‖physicalFourierIntegral f.val k‖) 2 (volume : Measure E) := by
  have hi : MemLp (physicalFourierUnitary (CompactSchwartzTest.toLp 2 f)) 2
      (volume : Measure E) := Lp.memLp _
  have he : MemLp (physicalFourierIntegral f.val) 2 (volume : Measure E) :=
    hi.ae_eq (physicalFourier_schwartz_ae f.val)
  exact he.norm

lemma integrable_weighted_fourier_product_left (m : ℕ) (f g : CompactSchwartzTest) (k : E) :
    Integrable (fun q => (sobolevPolynomialWeight m q * ‖physicalFourierIntegral f.val q‖) *
      ‖physicalFourierIntegral g.val (k - q)‖) (volume : Measure E) := by
  have hg : MemLp (fun q => ‖physicalFourierIntegral g.val (k - q)‖) 2 (volume : Measure E) := by
    simpa only [Function.comp_def] using (compactTest_fourier_norm_memLp g).comp_measurePreserving
      ((volume : Measure E).measurePreserving_sub_left k)
  have hi := (compactTest_weighted_fourier_norm_memLp m f).integrable_mul hg
  change Integrable (fun q => (sobolevPolynomialWeight m q * ‖physicalFourierIntegral f.val q‖) *
    ‖physicalFourierIntegral g.val (k - q)‖) (volume : Measure E) at hi
  exact hi

lemma integrable_weighted_fourier_product_right (m : ℕ) (f g : CompactSchwartzTest) (k : E) :
    Integrable (fun q => ‖physicalFourierIntegral f.val q‖ *
      (sobolevPolynomialWeight m (k - q) * ‖physicalFourierIntegral g.val (k - q)‖))
      (volume : Measure E) := by
  have hg : MemLp (fun q => sobolevPolynomialWeight m (k - q) *
      ‖physicalFourierIntegral g.val (k - q)‖) 2 (volume : Measure E) := by
    simpa only [Function.comp_def] using (compactTest_weighted_fourier_norm_memLp m g).comp_measurePreserving
      ((volume : Measure E).measurePreserving_sub_left k)
  have hi := (compactTest_fourier_norm_memLp f).integrable_mul hg
  change Integrable (fun q => ‖physicalFourierIntegral f.val q‖ *
    (sobolevPolynomialWeight m (k - q) * ‖physicalFourierIntegral g.val (k - q)‖))
      (volume : Measure E) at hi
  exact hi

/-- The literal weighted convolution bound, before taking its L² norm.
Its two right-hand integrals are finite by the preceding lemmas. -/
theorem compactTest_weighted_fourier_product_pointwise (m : ℕ) (f g : CompactSchwartzTest) (k : E) :
    sobolevPolynomialWeight m k *
      ‖physicalFourierIntegral (fun x => f.val x * g.val x) k‖ ≤
        dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m *
          ((∫ q, (sobolevPolynomialWeight m q * ‖physicalFourierIntegral f.val q‖) *
            ‖physicalFourierIntegral g.val (k - q)‖) +
           (∫ q, ‖physicalFourierIntegral f.val q‖ *
            (sobolevPolynomialWeight m (k - q) * ‖physicalFourierIntegral g.val (k - q)‖))) := by
  have hi := physicalFourier_product_integrand_integrable f.val g.val k
  have hl := integrable_weighted_fourier_product_left m f g k
  have hr := integrable_weighted_fourier_product_right m f g k
  have hbound : (∫ q, sobolevPolynomialWeight m k *
      ‖physicalFourierIntegral f.val q * physicalFourierIntegral g.val (k - q)‖) ≤
      (2 : ℝ) ^ m *
        ((∫ q, (sobolevPolynomialWeight m q * ‖physicalFourierIntegral f.val q‖) *
          ‖physicalFourierIntegral g.val (k - q)‖) +
         (∫ q, ‖physicalFourierIntegral f.val q‖ *
          (sobolevPolynomialWeight m (k - q) * ‖physicalFourierIntegral g.val (k - q)‖))) := by
    rw [← integral_add hl hr, ← integral_const_mul]
    apply integral_mono (hi.norm.const_mul _) ((hl.add hr).const_mul _)
    intro q
    dsimp only [Pi.add_apply]
    rw [norm_mul]
    have hw := sobolevPolynomialWeight_add_le m q (k - q)
    have he : q + (k - q) = k := by abel
    rw [he] at hw
    calc
      _ ≤ ((2 : ℝ) ^ m * (sobolevPolynomialWeight m q + sobolevPolynomialWeight m (k - q))) *
          (‖physicalFourierIntegral f.val q‖ * ‖physicalFourierIntegral g.val (k - q)‖) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hA : 0 ≤ dilationAmplitude (2 * Real.pi) :=
    (Real.rpow_pos_of_pos physicalFourierScale_pos _).le
  rw [physicalFourierIntegral_compactTest_product, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
  calc
    _ = dilationAmplitude (2 * Real.pi) * (sobolevPolynomialWeight m k *
        ‖∫ q, physicalFourierIntegral f.val q * physicalFourierIntegral g.val (k - q)‖) := by ring
    _ ≤ dilationAmplitude (2 * Real.pi) * (sobolevPolynomialWeight m k *
        ∫ q, ‖physicalFourierIntegral f.val q * physicalFourierIntegral g.val (k - q)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (sobolevPolynomialWeight_nonneg m k)) hA
    _ = dilationAmplitude (2 * Real.pi) * (∫ q, sobolevPolynomialWeight m k *
        ‖physicalFourierIntegral f.val q * physicalFourierIntegral g.val (k - q)‖) := by
      rw [integral_const_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hbound hA
      convert hh using 1 <;> ring

end Spatial.Analysis
