import ExcitationUpperBound.Analysis.SharpFourierCutoff
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneFourierNorm

/-! The actual sharp Fourier cutoff takes every L² vector into the original
H¹ graph, with exact value-plus-momentum norm. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem physicalFourier_sharpFourierCutoff_ae (L : ℝ) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (sharpFourierCutoff L f) =ᵐ[volume]
      fun k => momentumBallIndicator L k * physicalFourierUnitary (H := ℂ) f k := by
  rw [physicalFourier_sharpFourierCutoff]
  exact momentumBallProjection_ae L _

theorem physicalFourier_sharpFourierMomentumModulus_ae (L : ℝ) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (sharpFourierMomentumModulus L f) =ᵐ[volume]
      fun k => momentumModulusCutoffFunction L k * physicalFourierUnitary (H := ℂ) f k := by
  rw [physicalFourier_sharpFourierMomentumModulus]
  exact (boundedMultiplier_ae _ _ _ _).symm

theorem sharpFourierCutoff_exists_sobolev (L : ℝ) (f : Spatial.OnePhonon) :
    ∃ g : SobolevWeakSpace 1, g.val (SobolevMultiIndex.zero 1) = sharpFourierCutoff L f := by
  apply (exists_sobolevWeakSpace_iff_weightedFourier 1 _).mpr
  apply (Lp.memLp (physicalFourierUnitary (H := ℂ) f)).of_le_mul
    (c := Real.sqrt (1+L^2)) (aestronglyMeasurable_sobolevWeightedFourier 1 _)
  filter_upwards [physicalFourier_sharpFourierCutoff_ae L f] with k hk
  rw [sobolevWeightedFourier, hk]
  by_cases hsmall : ‖k‖ ≤ L
  · simp only [momentumBallIndicator, if_pos hsmall, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg 1 k)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hp := pow_le_pow_left₀ (norm_nonneg k) hsmall 2
    change (1+‖k‖^2)^((1 : ℝ)/2) ≤ Real.sqrt (1+L^2)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  · simp only [momentumBallIndicator, if_neg hsmall, zero_mul, mul_zero, norm_zero]
    positivity

theorem sharpFourierCutoff_sobolev_norm_sq (L : ℝ) (f : Spatial.OnePhonon)
    (g : SobolevWeakSpace 1)
    (hg : g.val (SobolevMultiIndex.zero 1) = sharpFourierCutoff L f) :
    ‖g‖^2 = ‖sharpFourierCutoff L f‖^2 + ‖sharpFourierMomentumModulus L f‖^2 := by
  rw [← sobolevOrderOne_weightedFourierClass_norm_sq, sobolevWeightedFourierClass_norm_sq, hg]
  have hzero : Integrable (fun k => ‖physicalFourierUnitary (H := ℂ) (sharpFourierCutoff L f) k‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hfirst : Integrable (fun k => ‖physicalFourierUnitary (H := ℂ)
      (sharpFourierMomentumModulus L f) k‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [← (physicalFourierUnitary (H := ℂ)).norm_map (sharpFourierCutoff L f),
    ← (physicalFourierUnitary (H := ℂ)).norm_map (sharpFourierMomentumModulus L f),
    l2_norm_sq (𝕜 := ℂ), l2_norm_sq (𝕜 := ℂ), ← integral_add hzero hfirst]
  apply integral_congr_ae
  filter_upwards [physicalFourier_sharpFourierCutoff_ae L f,
    physicalFourier_sharpFourierMomentumModulus_ae L f] with k hc hm
  rw [sobolevWeightedFourier_norm_sq, pow_one, hc, hm]
  by_cases hk : ‖k‖ ≤ L
  · simp only [momentumBallIndicator, momentumModulusCutoffFunction, if_pos hk, one_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k)]
    ring
  · simp [momentumBallIndicator, momentumModulusCutoffFunction, hk]

theorem sharpFourierMomentumModulus_norm_le (L : ℝ) :
    ‖sharpFourierMomentumModulus L‖ ≤ |L| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg L)
  intro f
  rw [← (physicalFourierUnitary (H := ℂ)).norm_map (sharpFourierMomentumModulus L f),
    physicalFourier_sharpFourierMomentumModulus]
  have hb : ‖momentumModulusCutoff L‖ ≤ |L| :=
    boundedMultiplier_opNorm_le _ _ (abs_nonneg L) _
  exact ((momentumModulusCutoff L).le_opNorm _).trans
    (by simpa only [LinearIsometryEquiv.norm_map] using
      mul_le_mul_of_nonneg_right hb (norm_nonneg (physicalFourierUnitary (H := ℂ) f)))

private def sharpCutoffSobolevValue (L : ℝ) (f : Spatial.OnePhonon) : SobolevWeakSpace 1 :=
  Classical.choose (sharpFourierCutoff_exists_sobolev L f)

private theorem sharpCutoffSobolevValue_zeroth (L : ℝ) (f : Spatial.OnePhonon) :
    (sharpCutoffSobolevValue L f).val (SobolevMultiIndex.zero 1) = sharpFourierCutoff L f :=
  Classical.choose_spec (sharpFourierCutoff_exists_sobolev L f)

private def sharpCutoffSobolevLinear (L : ℝ) : Spatial.OnePhonon →ₗ[ℂ] SobolevWeakSpace 1 where
  toFun := sharpCutoffSobolevValue L
  map_add' f g := by
    apply sobolevWeakSpace_zeroth_injective 1
    change (sharpCutoffSobolevValue L (f+g)).val (SobolevMultiIndex.zero 1) =
      (sharpCutoffSobolevValue L f).val (SobolevMultiIndex.zero 1) +
        (sharpCutoffSobolevValue L g).val (SobolevMultiIndex.zero 1)
    simp only [sharpCutoffSobolevValue_zeroth, map_add]
  map_smul' c f := by
    apply sobolevWeakSpace_zeroth_injective 1
    change (sharpCutoffSobolevValue L (c • f)).val (SobolevMultiIndex.zero 1) =
      c • (sharpCutoffSobolevValue L f).val (SobolevMultiIndex.zero 1)
    simp only [sharpCutoffSobolevValue_zeroth, map_smul]

private theorem sharpCutoffSobolevValue_norm (L : ℝ) (f : Spatial.OnePhonon) :
    ‖sharpCutoffSobolevValue L f‖ ≤ Real.sqrt (1+L^2) * ‖f‖ := by
  have he := sharpFourierCutoff_sobolev_norm_sq L f (sharpCutoffSobolevValue L f)
    (sharpCutoffSobolevValue_zeroth L f)
  have h0 : ‖sharpFourierCutoff L f‖ ≤ ‖f‖ :=
    ((sharpFourierCutoff L).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (sharpFourierCutoff_norm_le L))
  have h1 : ‖sharpFourierMomentumModulus L f‖ ≤ |L| * ‖f‖ :=
    ((sharpFourierMomentumModulus L).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (sharpFourierMomentumModulus_norm_le L) (norm_nonneg f))
  have h0sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h0
  have h1sq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg L) (norm_nonneg f))).mpr h1
  have hsqrt := Real.sq_sqrt (show 0 ≤ 1+L^2 by positivity)
  have hsq : ‖sharpCutoffSobolevValue L f‖^2 ≤ (Real.sqrt (1+L^2)*‖f‖)^2 := by
    rw [he, mul_pow, hsqrt]
    rw [mul_pow, sq_abs] at h1sq
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mp hsq

/-- The genuine physical Fourier cutoff as a bounded H¹ smoothing operator. -/
def sharpFourierCutoffSobolev (L : ℝ) : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  (sharpCutoffSobolevLinear L).mkContinuous (Real.sqrt (1+L^2))
    (sharpCutoffSobolevValue_norm L)

theorem sharpFourierCutoffSobolev_zeroth (L : ℝ) (f : Spatial.OnePhonon) :
    (sharpFourierCutoffSobolev L f).val (SobolevMultiIndex.zero 1) = sharpFourierCutoff L f :=
  sharpCutoffSobolevValue_zeroth L f

theorem sharpFourierCutoffSobolev_norm_sq (L : ℝ) (f : Spatial.OnePhonon) :
    ‖sharpFourierCutoffSobolev L f‖^2 =
      ‖sharpFourierCutoff L f‖^2 + ‖sharpFourierMomentumModulus L f‖^2 :=
  sharpFourierCutoff_sobolev_norm_sq L f _ (sharpFourierCutoffSobolev_zeroth L f)

theorem sharpFourierCutoffSobolev_norm_le (L : ℝ) :
    ‖sharpFourierCutoffSobolev L‖ ≤ Real.sqrt (1+L^2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (sharpCutoffSobolevValue_norm L)

end Spatial.Analysis
