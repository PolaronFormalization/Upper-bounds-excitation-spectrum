import ExcitationUpperBound.Analysis.SmoothRieszDensityCutoffLimit
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombPolarization
import ExcitationUpperBound.Analysis.LpRepresentativeLimits
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff ENNReal NNReal
namespace Spatial.Analysis
private lemma sixFifths_coe : ((6/5:ℝ≥0):ℝ≥0∞)=(6/5:ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6/5:ℝ≥0∞)) := ⟨by
  rw [←sixFifths_coe]
  exact_mod_cast (show (1:ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1:ℝ) ≤ 6/5 by norm_num))⟩

theorem rieszRealDensityValue_ae_convolution (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) :
    rieszRealDensityValue ρ h1 h3 =ᵐ[volume]
      (fun y => ((rieszBoundedDensityConvolution ρ y:ℝ):ℂ)) := by
  let φ (n : ℕ) := smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)
  have h6 := memLp_sixFifths_of_one_three h1 h3
  have ht : Tendsto (fun n : ℕ => rieszDualSobolevOperator (CompactSchwartzTest.toLp (6/5) (φ n)))
      atTop (𝓝 (rieszRealDensityValue ρ h1 h3)) := by
    have hc := smoothRieszDensityCutoff_toLp_tendsto (6/5) (by rw [←sixFifths_coe]; exact ENNReal.coe_ne_top) ρ hρ h6
    have hd := (rieszDualSobolevOperator.continuous.tendsto
      ((h6.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ)))).comp hc
    convert hd using 1 <;> rfl
  obtain ⟨σ,hσ,hsub⟩ := exists_strictMono_tendsto_ae_representatives ht
    (fun n => (rieszDualSobolevOperator_test_ae (φ n)).symm)
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [hsub] with y hy
  exact tendsto_nhds_unique hy ((tendsto_smoothRieszDensityCutoff_convolution ρ hρ
    (memLp_one_iff_integrable.mp h1) A hA y).comp hσ.tendsto_atTop)

/-- AE changes of a density give the SAME original dual Riesz L2 class. -/
theorem rieszRealDensityValue_congr_ae
    (ρ σ : Spatial.EuclideanSpace3 → ℝ)
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume)
    (k1 : MemLp σ 1 volume) (k3 : MemLp σ 3 volume)
    (he : ρ =ᵐ[volume] σ) : rieszRealDensityValue ρ h1 h3=rieszRealDensityValue σ k1 k3 := by
  unfold rieszRealDensityValue
  apply congrArg rieszDualSobolevOperator
  apply Lp.ext
  filter_upwards [((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)).coeFn_toLp,
    ((memLp_sixFifths_of_one_three k1 k3).ofReal (K := ℂ)).coeFn_toLp,he] with x hx hy heq
  exact hx.trans ((congrArg (fun t : ℝ => (t:ℂ)) heq).trans hy.symm)

end Spatial.Analysis
