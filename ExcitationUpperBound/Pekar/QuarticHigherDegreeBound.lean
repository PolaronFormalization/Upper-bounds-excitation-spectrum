import ExcitationUpperBound.Pekar.QuarticQuadraticBound

/-! The literal cubic/quartic numerator terms and their prescribed
numerical bound, before the already proved denominator estimate. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma quartic_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

def pekarQuarticHigherTerms (z : SobolevWeakSpace 1) : ℝ :=
  ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 *
      (2 * sobolevGradientInnerReal pekarCenteredMinimizer z) -
    2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ +
    ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 * sobolevGradientNorm z ^ 2 -
    ‖pekarDensityField z‖ ^ 2 - pekarMassEnergy 1 *
      (‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 2

def pekarQuarticC0 : ℝ := 2 * sobolevGradientNorm pekarCenteredMinimizer +
  2 * pekarQuarticS0 * pekarDensityMapConstant + 1 + pekarDensityMapConstant ^ 2 +
  |pekarMassEnergy 1|

lemma pekarQuarticC0_nonneg : 0 ≤ pekarQuarticC0 := by
  have hG : 0 ≤ sobolevGradientNorm pekarCenteredMinimizer := Real.sqrt_nonneg _
  have hS := pekarQuarticS0_nonneg
  have hJ := pekarDensityMapConstant_pos.le
  unfold pekarQuarticC0
  positivity

theorem pekarQuarticHigherTerms_abs_le (z : SobolevWeakSpace 1) (hz : ‖z‖ ≤ 1) :
    |pekarQuarticHigherTerms z| ≤ pekarQuarticC0 * ‖z‖ ^ 3 := by
  let t := ‖z‖
  let s := ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2
  let G := sobolevGradientNorm pekarCenteredMinimizer
  let J := pekarDensityMapConstant
  let S := pekarQuarticS0
  have ht : 0 ≤ t := norm_nonneg _
  have hs : 0 ≤ s := sq_nonneg _
  have hst : s ≤ t ^ 2 := pekar_quartic_mass_sq_le z
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := pekarDensityMapConstant_pos.le
  have hS : 0 ≤ S := pekarQuarticS0_nonneg
  have hinner : |2 * sobolevGradientInnerReal pekarCenteredMinimizer z| ≤ 2 * G * t := by
    calc
      _ = 2 * |sobolevGradientInnerReal pekarCenteredMinimizer z| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (G * t) :=
        mul_le_mul_of_nonneg_left (pekar_quartic_gradient_inner_abs_le _ _) (by norm_num)
      _ = _ := by ring
  have h₁ : |s * (2 * sobolevGradientInnerReal pekarCenteredMinimizer z)| ≤ 2 * G * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg hs]
    calc
      _ ≤ t ^ 2 * (2 * G * t) := mul_le_mul hst hinner (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h₂ : |2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ| ≤ 2 * S * J * t ^ 3 := by
    rw [abs_mul]
    norm_num
    calc
      _ ≤ 2 * (‖pekarQuarticLinearField z‖ * ‖pekarDensityField z‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * ((S * t) * (J * t ^ 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (pekarQuarticLinearField_norm_le z) (pekar_quartic_density_norm_le z)
          (norm_nonneg _) (mul_nonneg hS ht)) (by norm_num)
      _ = _ := by ring
  have h₃ : |s * sobolevGradientNorm z ^ 2| ≤ t ^ 4 := by
    rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ t ^ 2 * t ^ 2 := mul_le_mul hst (pekar_quartic_gradient_sq_le z)
        (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h₄ : |‖pekarDensityField z‖ ^ 2| ≤ J ^ 2 * t ^ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (pekar_quartic_density_norm_le z) 2
    calc
      _ ≤ (J * t ^ 2) ^ 2 := h
      _ = _ := by ring
  have h₅ : |pekarMassEnergy 1 * s ^ 2| ≤ |pekarMassEnergy 1| * t ^ 4 := by
    have hs2 : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
    rw [abs_mul, hs2]
    have h := pow_le_pow_left₀ hs hst 2
    calc
      _ ≤ |pekarMassEnergy 1| * (t ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have hsum : |pekarQuarticHigherTerms z| ≤
      (2 * G + 2 * S * J) * t ^ 3 + (1 + J ^ 2 + |pekarMassEnergy 1|) * t ^ 4 := by
    have ha := quartic_abs_sub_le (s * (2 * sobolevGradientInnerReal pekarCenteredMinimizer z))
      (2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ)
    have hb := abs_add_le
      (s * (2 * sobolevGradientInnerReal pekarCenteredMinimizer z) -
        2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ)
      (s * sobolevGradientNorm z ^ 2)
    have hc := quartic_abs_sub_le
      (s * (2 * sobolevGradientInnerReal pekarCenteredMinimizer z) -
        2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ + s * sobolevGradientNorm z ^ 2)
      (‖pekarDensityField z‖ ^ 2)
    have hd := quartic_abs_sub_le
      (s * (2 * sobolevGradientInnerReal pekarCenteredMinimizer z) -
        2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ + s * sobolevGradientNorm z ^ 2 -
        ‖pekarDensityField z‖ ^ 2) (pekarMassEnergy 1 * s ^ 2)
    change |s * (2 * sobolevGradientInnerReal pekarCenteredMinimizer z) -
      2 * ⟪pekarQuarticLinearField z, pekarDensityField z⟫_ℝ + s * sobolevGradientNorm z ^ 2 -
      ‖pekarDensityField z‖ ^ 2 - pekarMassEnergy 1 * s ^ 2| ≤ _
    nlinarith [h₁, h₂, h₃, h₄, h₅, ha, hb, hc, hd]
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    have ht1 : t ≤ 1 := hz
    nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
  have hcoef : 0 ≤ 1 + J ^ 2 + |pekarMassEnergy 1| := by positivity
  have hC : pekarQuarticC0 = (2 * G + 2 * S * J) + (1 + J ^ 2 + |pekarMassEnergy 1|) := by
    change 2 * G + 2 * S * J + 1 + J ^ 2 + |pekarMassEnergy 1| = _
    ring
  calc
    _ ≤ _ := hsum
    _ ≤ (2 * G + 2 * S * J) * t ^ 3 + (1 + J ^ 2 + |pekarMassEnergy 1|) * t ^ 3 :=
      add_le_add_right (mul_le_mul_of_nonneg_left ht4 hcoef) _
    _ = _ := by
      change (2 * G + 2 * S * J) * t ^ 3 + (1 + J ^ 2 + |pekarMassEnergy 1|) * t ^ 3 =
        pekarQuarticC0 * t ^ 3
      rw [hC, add_mul]
      ring

end Spatial.Analysis
