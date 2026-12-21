import ExcitationUpperBound.Analysis.Sobolev.SobolevProductConvolutionBound
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierL1

/-! The compact-core H^m multiplication inequality, m≥2, in the original
weak graph norm. The completed-graph multiplication is not constructed here. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma compactTest_weighted_lpNorm_eq (m : ℕ) (f : CompactSchwartzTest) :
    lpNorm (fun k => (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral f.val k) 2 volume =
      ‖sobolevWeightedFourierClass (compactTestToSobolev m f)‖ := by
  have he : sobolevWeightedFourierClass (compactTestToSobolev m f) =ᵐ[volume]
      (fun k => (sobolevPolynomialWeight m k : ℂ) * physicalFourierIntegral f.val k) := by
    filter_upwards [sobolevWeightedFourierClass_ae (compactTestToSobolev m f),
      physicalFourier_schwartz_ae f.val] with k hw hf
    rw [hw]
    rw [compactTestToSobolev_zeroth]
    change physicalFourierUnitary (CompactSchwartzTest.toLp 2 f) k = physicalFourierIntegral f.val k at hf
    change (sobolevPolynomialWeight m k : ℂ) * physicalFourierUnitary
      (CompactSchwartzTest.toLp 2 f) k = _
    rw [hf]
  rw [Lp.norm_def, eLpNorm_congr_ae he]
  rfl

lemma sobolevPolynomialWeight_two_le {m : ℕ} (hm : 2 ≤ m) (k : Spatial.EuclideanSpace3) :
    sobolevPolynomialWeight 2 k ≤ sobolevPolynomialWeight m k := by
  apply (sq_le_sq₀ (sobolevPolynomialWeight_nonneg 2 k) (sobolevPolynomialWeight_nonneg m k)).mp
  rw [sobolevPolynomialWeight_sq, sobolevPolynomialWeight_sq]
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖k‖]) hm

lemma weightedFourierClass_norm_le_sobolev {m : ℕ} (u : SobolevWeakSpace m) :
    ‖sobolevWeightedFourierClass u‖ ≤ (2 : ℝ) ^ m * ‖u‖ := by
  have hp : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ 2) ^ m := by norm_num
      _ = _ := pow_right_comm _ _ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) m) (norm_nonneg _))).mp
  rw [mul_pow, ← hp]
  exact weightedFourierClass_norm_sq_le_sobolev u

lemma sobolev_norm_le_weightedFourierClass {m : ℕ} (u : SobolevWeakSpace m) :
    ‖u‖ ≤ Real.sqrt (Fintype.card (SobolevMultiIndex m)) * ‖sobolevWeightedFourierClass u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact sobolev_norm_sq_le_weightedFourierClass u

/-- The verified reciprocal quadratic Fourier weight controls the L¹ factor
directly at order m; no lower-order graph is introduced. -/
lemma compactTest_fourier_l1_le_weighted {m : ℕ} (hm : 2 ≤ m) (f : CompactSchwartzTest) :
    (∫ k, ‖physicalFourierIntegral f.val k‖) ≤
      Real.pi * ‖sobolevWeightedFourierClass (compactTestToSobolev m f)‖ := by
  let u := compactTestToSobolev m f
  let u0 := u.val (SobolevMultiIndex.zero m)
  have hmW := memLp_sobolevWeightedFourier_of_graph u
  have htwo : MemLp (sobolevWeightedFourier 2 u0) 2 volume := by
    apply hmW.of_le_mul (c := 1) (aestronglyMeasurable_sobolevWeightedFourier 2 u0)
    filter_upwards [] with k
    change ‖(sobolevPolynomialWeight 2 k : ℂ) * physicalFourierUnitary u0 k‖ ≤
      1 * ‖(sobolevPolynomialWeight m k : ℂ) * physicalFourierUnitary u0 k‖
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg 2 k),
      Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]
    exact mul_le_mul_of_nonneg_right (sobolevPolynomialWeight_two_le hm k) (norm_nonneg _)
  have hnorm : ‖htwo.toLp (sobolevWeightedFourier 2 u0)‖ ≤ ‖sobolevWeightedFourierClass u‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [htwo.coeFn_toLp, sobolevWeightedFourierClass_ae u] with k h2 hmk
    rw [h2, hmk]
    change ‖(sobolevPolynomialWeight 2 k : ℂ) * physicalFourierUnitary u0 k‖ ≤
      1 * ‖(sobolevPolynomialWeight m k : ℂ) * physicalFourierUnitary u0 k‖
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg 2 k),
      Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]
    exact mul_le_mul_of_nonneg_right (sobolevPolynomialWeight_two_le hm k) (norm_nonneg _)
  calc
    _ = ∫ k, ‖physicalFourierUnitary u0 k‖ := by
      apply integral_congr_ae
      filter_upwards [physicalFourier_schwartz_ae f.val] with k hk
      change physicalFourierUnitary u0 k = physicalFourierIntegral f.val k at hk
      rw [hk]
    _ ≤ Real.pi * ‖htwo.toLp (sobolevWeightedFourier 2 u0)‖ :=
      integral_norm_fourier_le_pi_weighted u0 htwo
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le

def sobolevCompactProductConstant (m : ℕ) : ℝ :=
  Real.sqrt (Fintype.card (SobolevMultiIndex m)) *
    (2 * Real.pi * dilationAmplitude (2 * Real.pi) * ((2 : ℝ) ^ m) ^ 3)

lemma sobolevCompactProductConstant_nonneg (m : ℕ) : 0 ≤ sobolevCompactProductConstant m := by
  have hA : 0 ≤ dilationAmplitude (2 * Real.pi) :=
    (Real.rpow_pos_of_pos physicalFourierScale_pos _).le
  unfold sobolevCompactProductConstant
  positivity

theorem compactTest_sobolev_product_norm_le {m : ℕ} (hm : 2 ≤ m) (f g : CompactSchwartzTest) :
    ‖compactTestToSobolev m (CompactSchwartzTest.mul f g)‖ ≤
      sobolevCompactProductConstant m * ‖compactTestToSobolev m f‖ * ‖compactTestToSobolev m g‖ := by
  let F := compactTestToSobolev m f
  let G := compactTestToSobolev m g
  let P := compactTestToSobolev m (CompactSchwartzTest.mul f g)
  have hc := compactTest_weighted_fourier_product_l2_bound m f g
  have he : ((CompactSchwartzTest.mul f g).val : Spatial.EuclideanSpace3 → ℂ) =
      (fun x => f.val x * g.val x) := by
    funext x
    rfl
  rw [← he, compactTest_weighted_lpNorm_eq, compactTest_weighted_lpNorm_eq,
    compactTest_weighted_lpNorm_eq] at hc
  have hL := compactTest_fourier_l1_le_weighted hm f
  have hR := compactTest_fourier_l1_le_weighted hm g
  have hinside := add_le_add
    (mul_le_mul_of_nonneg_left hR (norm_nonneg (sobolevWeightedFourierClass F)))
    (mul_le_mul_of_nonneg_right hL (norm_nonneg (sobolevWeightedFourierClass G)))
  have hA : 0 ≤ dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m :=
    mul_nonneg (Real.rpow_pos_of_pos physicalFourierScale_pos _).le (pow_nonneg (by norm_num) _)
  have hprod : ‖sobolevWeightedFourierClass P‖ ≤
      (2 * Real.pi * dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m) *
        (‖sobolevWeightedFourierClass F‖ * ‖sobolevWeightedFourierClass G‖) := by
    have hh := hc.trans (mul_le_mul_of_nonneg_left hinside hA)
    convert hh using 1 <;> first | rfl | ring
  have hweights := mul_le_mul (weightedFourierClass_norm_le_sobolev F)
    (weightedFourierClass_norm_le_sobolev G) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _))
  have hcoef : 0 ≤ 2 * Real.pi * dilationAmplitude (2 * Real.pi) * (2 : ℝ) ^ m := by
    have hAA : 0 ≤ dilationAmplitude (2 * Real.pi) :=
      (Real.rpow_pos_of_pos physicalFourierScale_pos _).le
    positivity
  have hh := (sobolev_norm_le_weightedFourierClass P).trans
    (mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left hweights hcoef))
      (Real.sqrt_nonneg _))
  unfold sobolevCompactProductConstant
  convert hh using 1 <;> first | rfl | ring

theorem exists_compactTest_sobolev_product_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : CompactSchwartzTest,
      ‖compactTestToSobolev m (CompactSchwartzTest.mul f g)‖ ≤
        C * ‖compactTestToSobolev m f‖ * ‖compactTestToSobolev m g‖ :=
  ⟨sobolevCompactProductConstant m, sobolevCompactProductConstant_nonneg m,
    compactTest_sobolev_product_norm_le hm⟩

end Spatial.Analysis
