import ExcitationUpperBound.Analysis.Radial.RadialVolterraKernel

/-! The exact radial Volterra-potential scaling used to normalize Pekar profiles. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Spatial.Analysis

/-- The Volterra potential of an amplitude and radius rescaling. -/
theorem radialVolterraPotential_scale (q : ℝ → ℝ) (A t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) :
    radialVolterraPotential (fun s => A * q (t * s)) r =
      (A ^ 2 / t ^ 2) * radialVolterraPotential q (t * r) := by
  let F : ℝ → ℝ := fun s => radialVolterraKernel (t * r) s * q s ^ 2
  have hk (s : ℝ) : radialVolterraKernel r s * (A * q (t * s)) ^ 2 =
      (A ^ 2 / t) * F (t * s) := by
    dsimp [F, radialVolterraKernel]
    field_simp [ht.ne', hr.ne']
    <;> ring
  have hsub : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (A * q (t * s)) ^ 2) =
      ∫ s in (0 : ℝ)..r, (A ^ 2 / t) * F (t * s) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hk s
  have hchange := intervalIntegral.integral_comp_mul_left
    (f := F) (a := (0 : ℝ)) (b := r) (c := t) ht.ne'
  simp only [mul_zero] at hchange
  unfold radialVolterraPotential
  rw [hsub, intervalIntegral.integral_const_mul, hchange]
  simp only [smul_eq_mul]
  field_simp [ht.ne']
  <;> ring

theorem radialVolterraPotential_scale_nonneg (q : ℝ → ℝ) (A t r : ℝ)
    (ht : 0 < t) (hr : 0 ≤ r) :
    radialVolterraPotential (fun s => A * q (t * s)) r =
      (A ^ 2 / t ^ 2) * radialVolterraPotential q (t * r) := by
  rcases hr.eq_or_lt with hzero | hpos
  · subst r
    simp [radialVolterraPotential_zero]
  · exact radialVolterraPotential_scale q A t r ht hpos

end Spatial.Analysis
