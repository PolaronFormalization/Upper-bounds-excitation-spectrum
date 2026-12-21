import ExcitationUpperBound.Variational.GramPowerBounds
import ExcitationUpperBound.Variational.ParabolicParameters

/-! Scalar energy assembly at the Gaussian norm scale.
The reference norm may only replace the bounded target energy coefficient;
no sign condition on that coefficient or on the actual effective form is
used. -/

noncomputable section
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace Spatial

/-- Convert a reference-norm effective energy estimate into an estimate
centered at the actual physical norm. Only the fixed target coefficient
requires the Gram error; the effective remainder retains its source norm. -/
theorem centeredEnergy_le_of_referenceNorm
    {energy base normSq sourceNormSq reference scale quadratic zeroPoint
      target effectiveError physicalError gramError : ℝ}
    (hreference : 0≤reference) (hscale : 0≤scale)
    (hgram : |normSq-reference*sourceNormSq|≤gramError*sourceNormSq)
    (heffective : quadratic-zeroPoint*sourceNormSq≤(target+effectiveError)*sourceNormSq)
    (henergy : energy-base*normSq≤
      reference*scale*(quadratic-zeroPoint*sourceNormSq)+physicalError*sourceNormSq) :
    energy≤(base+scale*target)*normSq+
      (scale*|target| *gramError+reference*scale*effectiveError+physicalError)*sourceNormSq := by
  have hreplace : target*(reference*sourceNormSq-normSq)≤
      |target| *(gramError*sourceNormSq) := by
    calc
      _ ≤ |target*(reference*sourceNormSq-normSq)| := le_abs_self _
      _ = |target| *|normSq-reference*sourceNormSq| := by rw [abs_mul,abs_sub_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgram (abs_nonneg target)
  have heffective' := mul_le_mul_of_nonneg_left heffective (mul_nonneg hreference hscale)
  have henergy' : energy-base*normSq≤
      reference*scale*((target+effectiveError)*sourceNormSq)+physicalError*sourceNormSq := by
    linarith only [henergy,heffective']
  have hreplace' := mul_le_mul_of_nonneg_left hreplace hscale
  nlinarith only [henergy',hreplace']

/-- The three homogeneous numerator errors have the desired power after
combining the effective tail, Gram replacement, and physical remainder. -/
theorem matchedGaussianNumeratorRemainder_bound
    {α c target C D E p σ ε : ℝ} (hα : 1≤α)
    (hc : 0≤c) (hC : 0≤C) (hD : 0≤D) (hE : 0≤E)
    (hε : 0≤ε) (hpε : (1-p)/2≤ε) (hσε : σ≤ε) :
    α^(-2:ℝ)*|target| *(D*α^(-3-p/2))+
      (c/α^3)*α^(-2:ℝ)*(C*α^(-1/2:ℝ))+
      E*α^(-11/2+σ)≤
      (|target| *D+c*C+E)*α^(-11/2+ε) := by
  have hαpos := zero_lt_one.trans_le hα
  have hfirst : α^(-2:ℝ)*|target| *(D*α^(-3-p/2))=
      (|target| *D)*α^(-5-p/2) := by
    calc
      _ = (|target| *D)*(α^(-2:ℝ)*α^(-3-p/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hαpos]; congr 2; ring
  have hsecond : (c/α^3)*α^(-2:ℝ)*(C*α^(-1/2:ℝ))=
      (c*C)*α^(-11/2:ℝ) := by
    have hi : (α^3)⁻¹=α^(-3:ℝ) := by simpa using inverse_nat_power_eq_rpow α hαpos 3
    calc
      _ = (c*C)*(((α^3)⁻¹*α^(-2:ℝ))*α^(-1/2:ℝ)) := by ring
      _ = _ := by rw [hi,← Real.rpow_add hαpos,← Real.rpow_add hαpos]; norm_num
  rw [hfirst,hsecond,add_mul,add_mul]
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg target) hD)
      apply Real.rpow_le_rpow_of_exponent_le hα
      linarith
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hC)
      exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hα (by linarith)) hE

/-- Dividing the homogeneous numerator remainder by the actual Gaussian
lower norm yields the final α⁻⁵/²⁺ε error. -/
theorem gaussianNumeratorRemainder_divide {α c K ε : ℝ} (hα : 0<α) (hc : 0<c) :
    (K*α^(-11/2+ε))/(c/(2*α^3))=(2/c)*K*α^(-5/2+ε) := by
  have hpow : α^(-11/2+ε)*α^3=α^(-5/2+ε) := by
    calc
      _ = α^(-11/2+ε)*α^(3:ℝ) :=
        congrArg (fun x : ℝ => α^(-11/2+ε)*x) (Real.rpow_natCast α 3).symm
      _ = _ := by rw [← Real.rpow_add hα]; congr 1; ring
  calc
    _ = (2/c)*K*(α^(-11/2+ε)*α^3) := by field_simp
    _ = _ := by rw [hpow]

end Spatial
