import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The one-variable derivative cancellation in the Newton radial formula. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The exact derivative of the Newton radial expression. The constant is
the full first radial moment in the later potential application. -/
theorem newton_radial_combination_hasDerivAt (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (C r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      (∫ s in (0 : ℝ)..t, s ^ 2 * ρ s) / t + C -
        ∫ s in (0 : ℝ)..t, s * ρ s)
      (-(∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r ^ 2) r := by
  let f : ℝ → ℝ := fun s => s ^ 2 * ρ s
  let g : ℝ → ℝ := fun s => s * ρ s
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hF : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hG : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h := ((hF.div (hasDerivAt_id r) hr).add_const C).sub hG
  convert h using 1
  · funext t
    dsimp [f, g]
  · dsimp [f, g]
    field_simp [hr]
    ring

end Spatial.Analysis
