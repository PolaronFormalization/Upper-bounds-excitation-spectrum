import ExcitationUpperBound.Pekar.CrossDensityLimit
import ExcitationUpperBound.Analysis.Riesz.RieszDualSobolevOperator

/-! The actual cross-density field vanishes by continuity of the existing
real-to-complex Lp map and the verified dual Riesz operator. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

theorem sobolevCrossDensityField_tendsto_zero_of_local_l2
    (u : SobolevWeakSpace 1) (r : ℕ → SobolevWeakSpace 1)
    (M : ℝ) (hb : ∀ k, ‖(r k).val (SobolevMultiIndex.zero 1)‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => sobolevCrossDensityField u (r k)) atTop (𝓝 0) := by
  let d (k : ℕ) := (sobolevCrossDensity_memLp_sixFifths u (r k)).toLp
    (sobolevCrossDensity u (r k))
  have hreal := sobolevCrossDensity_local_l2_tendsto_zero u r M hb hr
  have hcast := ((Complex.ofRealCLM.compLpL (6 / 5)
    (volume : Measure Spatial.EuclideanSpace3)).continuous.tendsto 0).comp hreal
  have hfield := (rieszDualSobolevOperator.continuous.tendsto 0).comp hcast
  have he (k : ℕ) : rieszDualSobolevOperator
      (Complex.ofRealCLM.compLpL (6 / 5) volume (d k)) = sobolevCrossDensityField u (r k) := by
    change rieszDualSobolevOperator (Complex.ofRealCLM.compLpL (6 / 5) volume (d k)) =
      rieszDualSobolevOperator
        ((memLp_sixFifths_of_one_three (sobolevCrossDensity_memLp_one u (r k))
          (sobolevCrossDensity_memLp_three u (r k))).ofReal (K := ℂ)
            |>.toLp (fun x => (sobolevCrossDensity u (r k) x : ℂ)))
    apply congrArg rieszDualSobolevOperator
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := (6 / 5)) (μ := volume) (d k),
      (sobolevCrossDensity_memLp_sixFifths u (r k)).coeFn_toLp,
      ((memLp_sixFifths_of_one_three (sobolevCrossDensity_memLp_one u (r k))
        (sobolevCrossDensity_memLp_three u (r k))).ofReal (K := ℂ)).coeFn_toLp]
        with x hc hr ht
    change Complex.ofRealCLM.compLpL (6 / 5) volume (d k) x = ((d k x : ℝ) : ℂ) at hc
    change d k x = sobolevCrossDensity u (r k) x at hr
    exact hc.trans ((congrArg (fun t : ℝ => (t : ℂ)) hr).trans ht.symm)
  have ht : Tendsto (fun k => rieszDualSobolevOperator
      (Complex.ofRealCLM.compLpL (6 / 5) volume (d k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using hfield
  exact ht.congr' (Eventually.of_forall he)

end Spatial.Analysis
