import ExcitationUpperBound.Pekar.CrossDensityLimit
import ExcitationUpperBound.Pekar.Coercivity

/-! Exactly the L³ interpolation estimate used in the blueprint density-map
Lipschitz bound, on the original H¹ graph and canonical Lp classes. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Spatial.Analysis

private local instance densityFactSix : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
private local instance densityFactThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
private local instance densityHolderFourTwelveThree : ENNReal.HolderTriple
    (ENNReal.ofReal 4) (ENNReal.ofReal 12) (ENNReal.ofReal 3) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

private lemma three_enorm_interpolation (u : SobolevWeakSpace 1) :
    eLpNorm (u.val (SobolevMultiIndex.zero 1)) 3 volume ≤
      eLpNorm (u.val (SobolevMultiIndex.zero 1)) 2 volume ^ (1 / 2 : ℝ) *
      eLpNorm (u.val (SobolevMultiIndex.zero 1)) 6 volume ^ (1 / 2 : ℝ) := by
  let f := u.val (SobolevMultiIndex.zero 1)
  have hf := Lp.aestronglyMeasurable f
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure Spatial.EuclideanSpace3))
    (p := ENNReal.ofReal 4) (q := ENNReal.ofReal 12) (r := ENNReal.ofReal 3)
    (φ := fun x => ‖f x‖ ^ (1 / 2 : ℝ))
    (f := fun x => ‖f x‖ ^ (1 / 2 : ℝ)) (by positivity)
  have hfun : (fun x => (‖f x‖ ^ (1 / 2 : ℝ)) • (‖f x‖ ^ (1 / 2 : ℝ))) =
      (fun x => ‖f x‖) := by
    funext x
    change ‖f x‖ ^ (1 / 2 : ℝ) * ‖f x‖ ^ (1 / 2 : ℝ) = ‖f x‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  simp only [Pi.smul_def'] at hh
  rw [hfun, eLpNorm_norm _ hf, eLpNorm_norm_rpow _ hf (by norm_num),
    eLpNorm_norm_rpow _ hf (by norm_num)] at hh
  have h4 : ENNReal.ofReal 4 * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h12 : ENNReal.ofReal 12 * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 : ENNReal.ofReal 3 = (3 : ENNReal) := by norm_num
  rw [h3, h4, h12] at hh
  exact hh

lemma sobolev_memLp_three_from_enorm_interpolation (u : SobolevWeakSpace 1) :
    MemLp (u.val (SobolevMultiIndex.zero 1)) 3 (volume : Measure Spatial.EuclideanSpace3) := by
  apply lt_of_le_of_lt (three_enorm_interpolation u)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (sobolev_memLp_six u).eLpNorm_ne_top)

def sobolevToLpThree (u : SobolevWeakSpace 1) : Lp ℂ 3 (volume : Measure Spatial.EuclideanSpace3) :=
  (sobolev_memLp_three u).toLp (u.val (SobolevMultiIndex.zero 1))

lemma sobolevToLpThree_ae (u : SobolevWeakSpace 1) :
    sobolevToLpThree u =ᵐ[volume] u.val (SobolevMultiIndex.zero 1) :=
  (sobolev_memLp_three u).coeFn_toLp

lemma sobolevToLpThree_norm_sq_le (u : SobolevWeakSpace 1) :
    ‖sobolevToLpThree u‖ ^ 2 ≤
      ‖u.val (SobolevMultiIndex.zero 1)‖ * ‖sobolevToLpSix u‖ := by
  have ht : eLpNorm (u.val (SobolevMultiIndex.zero 1)) 2 volume ^ (1 / 2 : ℝ) *
      eLpNorm (u.val (SobolevMultiIndex.zero 1)) 6 volume ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (sobolev_memLp_six u).eLpNorm_ne_top)
  have h := ENNReal.toReal_mono ht (three_enorm_interpolation u)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Lp.norm_def] at h
  have hthree : (eLpNorm (u.val (SobolevMultiIndex.zero 1)) 3 volume).toReal = ‖sobolevToLpThree u‖ := by
    rw [sobolevToLpThree, Lp.norm_toLp]
  have hsix : (eLpNorm (u.val (SobolevMultiIndex.zero 1)) 6 volume).toReal = ‖sobolevToLpSix u‖ := by
    rw [sobolevToLpSix, Lp.norm_toLp]
  rw [hthree, hsix] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg (sobolevToLpThree u)) h 2
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg (u.val (SobolevMultiIndex.zero 1))),
    ← Real.rpow_mul_natCast (norm_nonneg (sobolevToLpSix u))] at hsq
  norm_num at hsq
  exact hsq

lemma sobolevToLpThree_norm_le (u : SobolevWeakSpace 1) :
    ‖sobolevToLpThree u‖ ≤ Real.sqrt (4 / Real.sqrt 3) * ‖u‖ := by
  have hnorm := sobolevOrderOne_norm_sq u
  have hg : 0 ≤ sobolevGradientNorm u := by unfold sobolevGradientNorm; positivity
  have hzero : ‖u.val (SobolevMultiIndex.zero 1)‖ ≤ ‖u‖ := by
    nlinarith [sq_nonneg (sobolevGradientNorm u), norm_nonneg u, norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  have hgrad : sobolevGradientNorm u ≤ ‖u‖ := by
    nlinarith [sq_nonneg ‖u.val (SobolevMultiIndex.zero 1)‖, norm_nonneg u]
  have hs : ‖sobolevToLpThree u‖ ^ 2 ≤ (4 / Real.sqrt 3) * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖u.val (SobolevMultiIndex.zero 1)‖ * ‖sobolevToLpSix u‖ := sobolevToLpThree_norm_sq_le u
      _ ≤ ‖u.val (SobolevMultiIndex.zero 1)‖ * ((4 / Real.sqrt 3) * sobolevGradientNorm u) :=
        mul_le_mul_of_nonneg_left (sobolevToLpSix_norm_le u) (norm_nonneg _)
      _ ≤ ‖u‖ * ((4 / Real.sqrt 3) * ‖u‖) :=
        mul_le_mul hzero (mul_le_mul_of_nonneg_left hgrad (by positivity))
          (mul_nonneg (by positivity) hg) (norm_nonneg u)
      _ = _ := by ring
  have hCS : 0 ≤ (4 / Real.sqrt 3 : ℝ) := by positivity
  have hroot := Real.sq_sqrt hCS
  have hmul := mul_nonneg (Real.sqrt_nonneg (4 / Real.sqrt 3)) (norm_nonneg u)
  have hrootmul : (Real.sqrt (4 / Real.sqrt 3) * ‖u‖) ^ 2 =
      (4 / Real.sqrt 3) * ‖u‖ ^ 2 := by rw [mul_pow, hroot]
  nlinarith [norm_nonneg (sobolevToLpThree u), hrootmul]

end Spatial.Analysis
