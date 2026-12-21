import ExcitationUpperBound.Pekar.Density.DensityMapInterpolation
import ExcitationUpperBound.Analysis.Sobolev.SobolevCrossDensity

/-! The specialized L³×L²→L^(6/5) cross-density bound, followed by the
verified Riesz L^(6/5)→L² operator. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis

private lemma densitySixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private local instance densityFactSixFifths : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← densitySixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩
private local instance densityFactThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
private local instance densityHolderThreeTwoSixFifths : ENNReal.HolderTriple 3 2 (6 / 5) := ⟨by
  have h3 : ENNReal.ofReal 3 = (3 : ENNReal) := by norm_num
  have h2 : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
  rw [← h3, ← h2, ← densitySixFifths_ofReal,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-- The exact mixed norm estimate needed for the source density map. -/
theorem sobolevCrossDensityField_norm_le_three_two (u h : SobolevWeakSpace 1) :
    ‖sobolevCrossDensityField u h‖ ≤
      (4 / Real.sqrt 3) * ‖sobolevToLpThree u‖ * ‖h.val (SobolevMultiIndex.zero 1)‖ := by
  let U := u.val (SobolevMultiIndex.zero 1)
  let H := h.val (SobolevMultiIndex.zero 1)
  have hC := sobolevCrossDensity_memLp_sixFifths u h
  have hHolder := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure Spatial.EuclideanSpace3))
    (p := (3 : ENNReal)) (q := (2 : ENNReal)) (r := (6 / 5 : ENNReal))
    (φ := fun x => ‖U x‖) (f := fun x => ‖H x‖) (by norm_num)
  simp only [Pi.smul_def'] at hHolder
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable U),
    eLpNorm_norm _ (Lp.aestronglyMeasurable H)] at hHolder
  have hproj : eLpNorm (sobolevCrossDensity u h) (6 / 5) volume ≤
      eLpNorm (fun x => ‖U x‖ * ‖H x‖) (6 / 5) volume := by
    apply eLpNorm_mono_ae_real hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change |(star (U x) * H x).re| ≤ ‖U x‖ * ‖H x‖
    calc
      _ ≤ ‖star (U x) * H x‖ := Complex.abs_re_le_norm _
      _ = _ := by rw [norm_mul, norm_star]
  have hright : eLpNorm U 3 volume * eLpNorm H 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (sobolev_memLp_three u).eLpNorm_ne_top (Lp.memLp H).eLpNorm_ne_top
  have hr := ENNReal.toReal_mono hright (hproj.trans hHolder)
  rw [ENNReal.toReal_mul, ← Lp.norm_def H] at hr
  have hthree : (eLpNorm U 3 volume).toReal = ‖sobolevToLpThree u‖ := by
    rw [sobolevToLpThree, Lp.norm_toLp]
  rw [hthree] at hr
  have hcast : eLpNorm (fun x => (sobolevCrossDensity u h x : ℂ)) (6 / 5) volume =
      eLpNorm (sobolevCrossDensity u h) (6 / 5) volume :=
    eLpNorm_congr_norm_ae hC.ofReal.aestronglyMeasurable hC.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simp))
  have hb := rieszDualSobolevOperator_norm_le
    ((hC.ofReal (K := ℂ)).toLp (fun x => (sobolevCrossDensity u h x : ℂ)))
  change ‖sobolevCrossDensityField u h‖ ≤ (4 / Real.sqrt 3) *
    ‖(hC.ofReal (K := ℂ)).toLp (fun x => (sobolevCrossDensity u h x : ℂ))‖ at hb
  rw [Lp.norm_toLp, hcast] at hb
  calc
    _ ≤ (4 / Real.sqrt 3) * (eLpNorm (sobolevCrossDensity u h) (6 / 5) volume).toReal := hb
    _ ≤ (4 / Real.sqrt 3) * (‖sobolevToLpThree u‖ * ‖H‖) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end Spatial.Analysis
