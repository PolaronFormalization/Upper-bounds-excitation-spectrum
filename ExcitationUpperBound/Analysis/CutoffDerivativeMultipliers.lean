import ExcitationUpperBound.Analysis.Sobolev.SobolevCoefficientDerivatives
import ExcitationUpperBound.Analysis.CutoffLpApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Existing bounded multipliers for the actual fixed cutoff derivatives,
including decay of every positive-order term in the Sobolev Leibniz formula. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace Spatial.Analysis

lemma contDiff_complex_spatialCutoff (R : ℝ) :
    ContDiff ℝ ∞ (fun x => (spatialCutoff R x : ℂ)) := by
  change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ spatialCutoff R)
  exact Complex.ofRealCLM.contDiff.comp (spatialCutoff_contDiff R)

/-- A fixed bound per admitted derivative, independent of the cutoff radius. -/
def spatialCutoffDerivativeConstant {m : ℕ} (β : SobolevMultiIndex m) : ℝ :=
  (spatialCutoff_sobolevCoefficientDerivative_bound β).choose

lemma spatialCutoffDerivativeConstant_nonneg {m : ℕ} (β : SobolevMultiIndex m) :
    0 ≤ spatialCutoffDerivativeConstant β :=
  (spatialCutoff_sobolevCoefficientDerivative_bound β).choose_spec.1

lemma spatialCutoffDerivativeConstant_bound {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0 < R) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x‖ ≤
        spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree :=
  Eventually.of_forall ((spatialCutoff_sobolevCoefficientDerivative_bound β).choose_spec.2 R hR)

/-- This is precisely the previously constructed bounded multiplier, not a new
notion of product or an assumed Sobolev multiplier. -/
def spatialCutoffDerivativeMultiplier {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0 < R) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)))
    (contDiff_sobolevCoefficientDerivative β (contDiff_complex_spatialCutoff R)).continuous.measurable
    (spatialCutoffDerivativeConstant_bound β R hR)

lemma spatialCutoffDerivativeMultiplier_ae {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0 < R) (u : Spatial.OnePhonon) :
    (fun x => sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x * u x)
      =ᵐ[volume] spatialCutoffDerivativeMultiplier β R hR u := by
  have he := boundedMultiplier_ae (K := ℂ) (E := ℂ)
    (sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)))
    (contDiff_sobolevCoefficientDerivative β (contDiff_complex_spatialCutoff R)).continuous.measurable
    (spatialCutoffDerivativeConstant_bound β R hR) u
  filter_upwards [he] with x hx
  simpa only [spatialCutoffDerivativeMultiplier, smul_eq_mul] using hx

lemma spatialCutoffDerivativeMultiplier_opNorm_le {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0 < R) :
    ‖spatialCutoffDerivativeMultiplier β R hR‖ ≤
      spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree :=
  boundedMultiplier_opNorm_le _ _
    (mul_nonneg (spatialCutoffDerivativeConstant_nonneg β) (pow_nonneg (inv_nonneg.mpr hR.le) _)) _

lemma spatialCutoffDerivativeMultiplier_norm_le {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0 < R) (u : Spatial.OnePhonon) :
    ‖spatialCutoffDerivativeMultiplier β R hR u‖ ≤
      (spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree) * ‖u‖ :=
  (spatialCutoffDerivativeMultiplier β R hR).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right (spatialCutoffDerivativeMultiplier_opNorm_le β R hR) (norm_nonneg u))

lemma spatialCutoffDerivativeMultiplier_zero (m : ℕ) (R : ℝ) (hR : 0 < R)
    (u : Spatial.OnePhonon) :
    spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero m) R hR u = cutoffLp 2 R u := by
  apply Lp.ext
  filter_upwards [spatialCutoffDerivativeMultiplier_ae (SobolevMultiIndex.zero m) R hR u,
    cutoffLp_ae 2 R u] with x hmul hcut
  simpa only [sobolevCoefficientDerivative_zero, cutoffRepresentative] using hmul.symm.trans hcut.symm

/-- Every positive-order derivative term vanishes along the blueprint's radii n+1. -/
lemma spatialCutoffDerivativeMultiplier_norm_tendsto_zero {m : ℕ} (β : SobolevMultiIndex m)
    (hβ : 0 < β.degree) (u : Spatial.OnePhonon) :
    Tendsto (fun n : ℕ => ‖spatialCutoffDerivativeMultiplier β ((n : ℝ) + 1)
      (by positivity) u‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp := hi.pow β.degree
  have hz : Tendsto (fun n : ℕ =>
      (spatialCutoffDerivativeConstant β * (((n : ℝ) + 1)⁻¹) ^ β.degree) * ‖u‖)
      atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hβ), mul_zero, zero_mul] using
      (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => spatialCutoffDerivativeMultiplier_norm_le β ((n : ℝ) + 1) (by positivity) u) hz

end Spatial.Analysis
