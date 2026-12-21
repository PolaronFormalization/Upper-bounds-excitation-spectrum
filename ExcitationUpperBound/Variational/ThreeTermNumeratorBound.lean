import ExcitationUpperBound.Variational.GramPowerBounds

/-! Scalar assembly of the three physical energy estimates. -/

namespace Spatial

/-- The cross term and correction term combine to the negative quarter
of the quadratic response in the effective number-minus-field energy. -/
theorem corrected_numerator_le_of_three_errors
    {E G K Z a N W V eE eG eK : ℝ} (ha : 0≤a)
    (hE : |E-Z*a^2*(N-(3/2)*V)|≤eE)
    (hG : |G-Z*a*((1/4)*W)|≤eG)
    (hK : |K-Z*a^2*((1/4)*W)|≤eK) :
    E-2*a*G+K≤Z*a^2*(N-(1/4)*W-(3/2)*V)+eE+2*a*eG+eK := by
  have he := (abs_le.mp hE).2
  have hg := mul_le_mul_of_nonneg_left (abs_le.mp hG).1 (show 0≤2*a by positivity)
  have hk := (abs_le.mp hK).2
  nlinarith only [he,hg,hk]

theorem inverse_mul_cross_error_power (α σ : ℝ) (hα : 0<α) :
    α⁻¹*α^(-9/2+σ)=α^(-11/2+σ) := by
  calc
    _ = α^(-9/2+σ)*(α^1)⁻¹ := by rw [pow_one,mul_comm]
    _ = α^((-9/2+σ)-(1:ℝ)) := rpow_mul_inverse_nat_power α (-9/2+σ) hα 1
    _ = _ := by congr 1; ring

theorem corrected_numerator_error_power (α σ CE CG CK V : ℝ) (hα : 0<α) :
    CE*α^(-11/2+σ)*V+2*α⁻¹*(CG*α^(-9/2+σ)*V)+CK*α^(-11/2+σ)*V=
      (CE+2*CG+CK)*α^(-11/2+σ)*V := by
  calc
    _ = CE*α^(-11/2+σ)*V+2*CG*(α⁻¹*α^(-9/2+σ))*V+CK*α^(-11/2+σ)*V := by ring
    _ = _ := by rw [inverse_mul_cross_error_power α σ hα]; ring

end Spatial
