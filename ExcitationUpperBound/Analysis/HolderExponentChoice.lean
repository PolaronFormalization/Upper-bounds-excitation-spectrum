module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

public section

namespace Spatial.Analysis

/-- Integer moment interpolation followed by Gaussian interpolation can
retain every exponent strictly below one. -/
theorem exists_integer_gaussian_interpolation_exponent {σ : ℝ} (hσ : 0<σ) :
    ∃ r : ℕ,0<r ∧ ∃ q : ℝ,0≤q ∧ q<1 ∧
      1-2*σ≤(1-(1:ℝ)/(r:ℝ))*q := by
  let δ := min σ (1/4:ℝ)
  have hδ : 0<δ := lt_min hσ (by norm_num)
  have hδσ : δ≤σ := min_le_left _ _
  have hδ1 : δ≤1/4 := min_le_right _ _
  obtain ⟨r,hr⟩ := exists_nat_gt (1/δ)
  have hr0 : (0:ℝ)<(r:ℝ) := (one_div_pos.mpr hδ).trans hr
  have hrn : 0<r := by exact_mod_cast hr0
  have hinv : (1:ℝ)/(r:ℝ)≤δ := by
    apply (div_le_iff₀ hr0).mpr
    have h := (div_lt_iff₀ hδ).mp hr
    nlinarith only [h]
  refine ⟨r,hrn,1-δ,by linarith,by linarith,?_⟩
  nlinarith only [hinv,hδσ,mul_nonneg hδ.le (div_nonneg zero_le_one hr0.le)]

end Spatial.Analysis
