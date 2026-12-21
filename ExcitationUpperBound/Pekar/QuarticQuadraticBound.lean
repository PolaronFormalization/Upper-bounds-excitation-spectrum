import ExcitationUpperBound.Pekar.QuarticShiftBound

/-! The exact blueprint S₀ and C_Q bounds for the actual constrained
quadratic coefficient, retaining the literal shifted-potential L∞ norm. -/
noncomputable section
open scoped ENNReal InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

def pekarQuarticS0 : ℝ :=
  2 * (4 / Real.sqrt 3) * ‖sobolevToLpThree pekarCenteredMinimizer‖

def pekarQuarticLinearField (z : SobolevWeakSpace 1) : Spatial.OnePhonon :=
  (2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer z

def pekarQuarticQ (z : SobolevWeakSpace 1) : ℝ :=
  pekarElectronForm pekarCenteredMinimizer z - ‖pekarQuarticLinearField z‖ ^ 2

def pekarQuarticCQ : ℝ := 1 + pekarQuarticBV + pekarQuarticS0 ^ 2

lemma pekarQuarticS0_nonneg : 0 ≤ pekarQuarticS0 := by
  unfold pekarQuarticS0
  positivity

lemma pekarQuarticCQ_pos : 0 < pekarQuarticCQ := by
  have hb := pekarQuarticBV_nonneg
  have hs := sq_nonneg pekarQuarticS0
  unfold pekarQuarticCQ
  linarith

lemma pekarQuarticLinearField_norm (z : SobolevWeakSpace 1) :
    ‖pekarQuarticLinearField z‖ = 2 * ‖sobolevCrossDensityField pekarCenteredMinimizer z‖ := by
  unfold pekarQuarticLinearField
  rw [norm_smul]
  norm_num

lemma pekarQuarticLinearField_norm_le (z : SobolevWeakSpace 1) :
    ‖pekarQuarticLinearField z‖ ≤ pekarQuarticS0 * ‖z‖ := by
  rw [pekarQuarticLinearField_norm]
  calc
    _ ≤ 2 * ((4 / Real.sqrt 3) * ‖sobolevToLpThree pekarCenteredMinimizer‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (pekar_quartic_cross_norm_le pekarCenteredMinimizer z) (by norm_num)
    _ = _ := by unfold pekarQuarticS0; ring

lemma pekarQuarticQ_eq_constrained (z : SobolevWeakSpace 1) :
    pekarQuarticQ z = pekarElectronVariationQuadratic pekarCenteredMinimizer z -
      3 * pekarMassEnergy 1 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  rw [pekarQuarticQ, pekarElectronForm_eq_constrained_plus_cross, pekarQuarticLinearField_norm]
  ring

lemma pekarQuartic_electron_form_upper (z : SobolevWeakSpace 1) :
    pekarElectronForm pekarCenteredMinimizer z ≤ (1 + pekarQuarticBV) * ‖z‖ ^ 2 := by
  rw [pekarQuartic_electron_form_shift]
  calc
    _ ≤ sobolevGradientNorm z ^ 2 + pekarQuarticBV * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 :=
      add_le_add_right (abs_le.mp (pekarQuarticShift_pairing_bound _)).2 _
    _ ≤ ‖z‖ ^ 2 + pekarQuarticBV * ‖z‖ ^ 2 := add_le_add
      (pekar_quartic_gradient_sq_le z)
      (mul_le_mul_of_nonneg_left (pekar_quartic_mass_sq_le z) pekarQuarticBV_nonneg)
    _ = _ := by ring

/-- The exact C_Q estimate, valid for every original complex H¹ perturbation. -/
theorem pekarQuarticQ_abs_le (z : SobolevWeakSpace 1) :
    |pekarQuarticQ z| ≤ pekarQuarticCQ * ‖z‖ ^ 2 := by
  have ha := pekarElectronForm_nonneg pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy z
  have hb : ‖pekarQuarticLinearField z‖ ^ 2 ≤ pekarQuarticS0 ^ 2 * ‖z‖ ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (pekarQuarticLinearField_norm_le z) 2
  have hs : pekarElectronForm pekarCenteredMinimizer z + ‖pekarQuarticLinearField z‖ ^ 2 ≤
      pekarQuarticCQ * ‖z‖ ^ 2 := by
    calc
      _ ≤ (1 + pekarQuarticBV) * ‖z‖ ^ 2 + pekarQuarticS0 ^ 2 * ‖z‖ ^ 2 :=
        add_le_add (pekarQuartic_electron_form_upper z) hb
      _ = _ := by unfold pekarQuarticCQ; ring
  have h : |pekarElectronForm pekarCenteredMinimizer z - ‖pekarQuarticLinearField z‖ ^ 2| ≤
      |pekarElectronForm pekarCenteredMinimizer z| + |‖pekarQuarticLinearField z‖ ^ 2| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
      (pekarElectronForm pekarCenteredMinimizer z) (-(‖pekarQuarticLinearField z‖ ^ 2))
  have hsq : |‖pekarQuarticLinearField z‖ ^ 2| = ‖pekarQuarticLinearField z‖ ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  rw [abs_of_nonneg ha, hsq] at h
  exact h.trans hs

end Spatial.Analysis
