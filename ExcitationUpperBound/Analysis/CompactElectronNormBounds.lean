import ExcitationUpperBound.Analysis.CompactElectronTranslationDerivatives
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The actual L¹ norm of a compact L² electron section is controlled by
the volume of its support ball, including its exact three-dimensional power. -/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Metric
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compactElectron_integrable (Z : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (R : ℝ)
    (hZ : ∀ᵐ x ∂volume, R < ‖x‖ → Z x = 0) : Integrable Z :=
  (memLp_one_iff_integrable.mp (Lp.memLp (ballL2ToL1 R Z))).congr
    (ballL2ToL1_ae_of_support le_rfl Z hZ)

theorem compactElectron_integral_norm_le (Z : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (R : ℝ)
    (hZ : ∀ᵐ x ∂volume, R < ‖x‖ → Z x = 0) :
    (∫ x, ‖Z x‖) ≤ Real.sqrt (volume.real (closedBall (0 : Spatial.EuclideanSpace3) R)) * ‖Z‖ := by
  have he : (∫ x, ‖Z x‖) = ‖ballL2ToL1 R Z‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((ballL2ToL1_ae_of_support le_rfl Z hZ).symm.fun_comp norm)
  rw [he]
  have hb := l2ProductL1Value_norm_le (H := H) volume
    (indicatorConstLp 2 (measurableSet_closedBall (α := Spatial.EuclideanSpace3))
      (isCompact_closedBall (0 : Spatial.EuclideanSpace3) R).measure_ne_top (1 : ℂ)) Z
  change ‖ballL2ToL1 R Z‖ ≤ _ at hb
  refine hb.trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
  rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), norm_one, one_mul]
  norm_num only [ENNReal.toReal_ofNat]
  rw [Real.sqrt_eq_rpow]

theorem compactElectron_integral_norm_sq_le
    (Z : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (R : ℝ)
    (hZ : ∀ᵐ x ∂volume, R < ‖x‖ → Z x = 0) :
    (∫ x, ‖Z x‖) ^ 2 ≤ volume.real (closedBall (0 : Spatial.EuclideanSpace3) R) * ‖Z‖ ^ 2 := by
  have h := pow_le_pow_left₀ (integral_nonneg (fun x => norm_nonneg (Z x)))
    (compactElectron_integral_norm_le Z R hZ) 2
  rwa [mul_pow, Real.sq_sqrt (measureReal_nonneg)] at h

/-- Exact dimension-three support dependence. -/
theorem compactElectron_integral_norm_sq_le_cubic
    (Z : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (R : ℝ) (hR : 0 ≤ R)
    (hZ : ∀ᵐ x ∂volume, R < ‖x‖ → Z x = 0) :
    (∫ x, ‖Z x‖) ^ 2 ≤ (4 / 3 * Real.pi * R ^ 3) * ‖Z‖ ^ 2 := by
  have he : volume.real (closedBall (0 : Spatial.EuclideanSpace3) R) = 4/3 * Real.pi * R^3 := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  simpa only [he] using compactElectron_integral_norm_sq_le Z R hZ

end Spatial.Analysis
