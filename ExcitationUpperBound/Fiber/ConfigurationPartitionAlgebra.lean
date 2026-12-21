import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace Spatial.Analysis

/-- The exact adjacent-sector coefficient in configuration IMS. -/
theorem configuration_partition_defect_identity (a b c d : ℝ)
    (hab : a^2+b^2=1) (hcd : c^2+d^2=1) :
    1-(a*c+b*d)=((c-a)^2+(d-b)^2)/2 := by
  nlinarith only [hab,hcd]

theorem configuration_partition_defect_bound (a b c d κ : ℝ)
    (hab : a^2+b^2=1) (hcd : c^2+d^2=1)
    (hinc : |c-a|^2+|d-b|^2 ≤ κ) :
    |a*c+b*d-1| ≤ κ/2 := by
  have he := configuration_partition_defect_identity a b c d hab hcd
  have hnonneg : 0 ≤ 1-(a*c+b*d) := by nlinarith only [he,sq_nonneg (c-a),sq_nonneg (d-b)]
  rw [show a*c+b*d-1 = -(1-(a*c+b*d)) by ring,abs_neg,abs_of_nonneg hnonneg,he]
  have hh : (c-a)^2+(d-b)^2 ≤ κ := by simpa only [sq_abs] using hinc
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem configuration_partition_component_bound (a b : ℝ) (hab : a^2+b^2=1) :
    |a| ≤ 1 ∧ |b| ≤ 1 := by
  constructor
  · have hs := sq_nonneg b
    have ha := abs_nonneg a
    nlinarith only [hab,hs,ha,sq_abs a]
  · have hs := sq_nonneg a
    have hb := abs_nonneg b
    nlinarith only [hab,hs,hb,sq_abs b]

end Spatial.Analysis
