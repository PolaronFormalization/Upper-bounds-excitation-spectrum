import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoff
import ExcitationUpperBound.Analysis.Sobolev.SobolevMultiplierContinuity

/-! The fixed spatial cutoff as an actual bounded map on each weak Sobolev
graph. Its norm is bounded uniformly for all radii at least one. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

/-- Multiplication by the existing smooth spatial cutoff, on the original
weak derivative graph. -/
def sobolevCutoffOperator (m : ℕ) (R : ℝ) (hR : 0 < R) :
    SobolevWeakSpace m →L[ℂ] SobolevWeakSpace m where
  toFun := sobolevCutoff m R hR
  map_add' g h := by
    apply sobolevWeakSpace_zeroth_injective m
    change (sobolevCutoff m R hR (g+h)).val (SobolevMultiIndex.zero m) =
      (sobolevCutoff m R hR g).val (SobolevMultiIndex.zero m) +
        (sobolevCutoff m R hR h).val (SobolevMultiIndex.zero m)
    simp only [sobolevCutoff_zeroth, ← spatialCutoffDerivativeMultiplier_zero m R hR]
    exact (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero m) R hR).map_add _ _
  map_smul' c g := by
    apply sobolevWeakSpace_zeroth_injective m
    change (sobolevCutoff m R hR (c • g)).val (SobolevMultiIndex.zero m) =
      c • (sobolevCutoff m R hR g).val (SobolevMultiIndex.zero m)
    simp only [sobolevCutoff_zeroth, ← spatialCutoffDerivativeMultiplier_zero m R hR]
    exact (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero m) R hR).map_smul c _
  cont := continuous_sobolevMultiplication _ _ _ _

@[simp] theorem sobolevCutoffOperator_apply (m : ℕ) (R : ℝ) (hR : 0 < R)
    (g : SobolevWeakSpace m) :
    sobolevCutoffOperator m R hR g = sobolevCutoff m R hR g := rfl

theorem sobolevCutoffOperator_zeroth (m : ℕ) (R : ℝ) (hR : 0 < R)
    (g : SobolevWeakSpace m) :
    (sobolevCutoffOperator m R hR g).val (SobolevMultiIndex.zero m) =
      spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero m) R hR
        (g.val (SobolevMultiIndex.zero m)) := by
  rw [sobolevCutoffOperator_apply, sobolevCutoff_zeroth,
    spatialCutoffDerivativeMultiplier_zero]

theorem sobolevCoordinateCLM_norm_le (m : ℕ) (β : SobolevMultiIndex m) :
    ‖sobolevCoordinateCLM m β‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro g
  simp only [sobolevCoordinateCLM_apply, one_mul]
  exact PiLp.norm_apply_le g.val β

theorem sobolevWeakSpace_norm_le_sum (m : ℕ) (g : SobolevWeakSpace m) :
    ‖g‖ ≤ ∑ β : SobolevMultiIndex m, ‖g.val β‖ := by
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun β : SobolevMultiIndex m => ‖g.val β‖)
    (fun β _ => norm_nonneg _)
  rw [← sobolevWeakSpace_norm_sq] at hs
  have hn : 0 ≤ ∑ β : SobolevMultiIndex m, ‖g.val β‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [norm_nonneg g]

/-- The sum of the finitely many absolute Leibniz coefficients and derivative
bounds. It depends only on the fixed cutoff profile and Sobolev order. -/
def sobolevCutoffUniformConstant (m : ℕ) : ℝ :=
  ∑ β : SobolevMultiIndex m, ∑ γ ∈ β.lowerBox,
    (β.chooseCoeff γ : ℝ) * spatialCutoffDerivativeConstant γ

theorem sobolevCutoffUniformConstant_nonneg (m : ℕ) :
    0 ≤ sobolevCutoffUniformConstant m := by
  unfold sobolevCutoffUniformConstant
  exact Finset.sum_nonneg (fun β _ => Finset.sum_nonneg (fun γ _ =>
    mul_nonneg (Nat.cast_nonneg _) (spatialCutoffDerivativeConstant_nonneg γ)))

theorem spatialCutoffDerivativeMultiplier_uniform_norm {m : ℕ}
    (β : SobolevMultiIndex m) (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R) :
    ‖spatialCutoffDerivativeMultiplier β R hR‖ ≤ spatialCutoffDerivativeConstant β := by
  exact (spatialCutoffDerivativeMultiplier_opNorm_le β R hR).trans
    (mul_le_of_le_one_right (spatialCutoffDerivativeConstant_nonneg β)
      (pow_le_one₀ (inv_nonneg.mpr hR.le) ((inv_le_one₀ hR).mpr hlarge)))

theorem sobolevCutoffOperator_coordinate_norm (m : ℕ) (R : ℝ) (hR : 0 < R)
    (hlarge : 1 ≤ R) (g : SobolevWeakSpace m) (β : SobolevMultiIndex m) :
    ‖(sobolevCutoffOperator m R hR g).val β‖ ≤
      (∑ γ ∈ β.lowerBox, (β.chooseCoeff γ : ℝ) * spatialCutoffDerivativeConstant γ) * ‖g‖ := by
  rw [sobolevCutoffOperator_apply, sobolevCutoff_coordinate]
  unfold cutoffLeibnizCoordinate
  calc
    _ ≤ ∑ γ ∈ β.lowerBox, ‖β.chooseCoeff γ •
        spatialCutoffDerivativeMultiplier γ R hR (g.val (β.subIndex γ))‖ := norm_sum_le _ _
    _ ≤ ∑ γ ∈ β.lowerBox,
        ((β.chooseCoeff γ : ℝ) * spatialCutoffDerivativeConstant γ) * ‖g‖ := by
      apply Finset.sum_le_sum
      intro γ _
      apply norm_nsmul_le.trans
      have hmul := (spatialCutoffDerivativeMultiplier γ R hR).le_opNorm
        (g.val (β.subIndex γ))
      have hc : ‖g.val (β.subIndex γ)‖ ≤ ‖g‖ := PiLp.norm_apply_le g.val (β.subIndex γ)
      have hn := mul_le_mul (spatialCutoffDerivativeMultiplier_uniform_norm γ R hR hlarge)
        hc (norm_nonneg _) (spatialCutoffDerivativeConstant_nonneg γ)
      exact (mul_le_mul_of_nonneg_left (hmul.trans hn) (Nat.cast_nonneg _)).trans
        (le_of_eq (by ring))
    _ = _ := by rw [Finset.sum_mul]

theorem sobolevCutoffOperator_uniform_norm (m : ℕ) (R : ℝ) (hR : 0 < R)
    (hlarge : 1 ≤ R) : ‖sobolevCutoffOperator m R hR‖ ≤ sobolevCutoffUniformConstant m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sobolevCutoffUniformConstant_nonneg m)
  intro g
  calc
    _ ≤ ∑ β : SobolevMultiIndex m, ‖(sobolevCutoffOperator m R hR g).val β‖ :=
      sobolevWeakSpace_norm_le_sum m _
    _ ≤ ∑ β : SobolevMultiIndex m,
        (∑ γ ∈ β.lowerBox, (β.chooseCoeff γ : ℝ) * spatialCutoffDerivativeConstant γ) * ‖g‖ :=
      Finset.sum_le_sum (fun β _ => sobolevCutoffOperator_coordinate_norm m R hR hlarge g β)
    _ = _ := by unfold sobolevCutoffUniformConstant; rw [Finset.sum_mul]

end Spatial.Analysis
