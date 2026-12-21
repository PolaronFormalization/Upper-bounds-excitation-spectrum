import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The scalar angular Coulomb integral in `lem:v5-lib-polar`
(`SpatialChangeOfVariables`). The integrable real power `t^(-1/2)` and
an affine substitution include the endpoint singularity when `r = s`.
No spherical-coordinate measure formula is assumed here. -/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace Real

/-- The angular Coulomb kernel with the source normalization. -/
def coulombAngularKernel (r s u : ℝ) : ℝ :=
  (r ^ 2 + s ^ 2 - 2 * r * s * u) ^ (-(1 : ℝ) / 2)

/-- The full interval is integrable, including the singular endpoint for equal radii. -/
lemma intervalIntegrable_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntervalIntegrable (coulombAngularKernel r s) volume (-1) 1 := by
  let A := r ^ 2 + s ^ 2
  let B := 2 * r * s
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hr) hs
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) volume
      (A - B) (A + B) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hj := hi.comp_sub_left A
  have hj' : IntervalIntegrable (fun t : ℝ => (A - t) ^ (-(1 : ℝ) / 2))
      volume B (-B) := by
    convert hj using 1 <;> ring
  have hk := hj'.comp_mul_left (c := B)
  have hl : IntervalIntegrable (fun u : ℝ => (A - B * u) ^ (-(1 : ℝ) / 2))
      volume 1 (-1) := by
    simpa only [div_self hB.ne', neg_div, neg_one_mul] using hk
  exact hl.symm

lemma integrableOn_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (coulombAngularKernel r s) (Icc (-1) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (intervalIntegrable_coulombAngularKernel hr hs)

private lemma sum_sub_abs_sub_div_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((r + s) - |r - s|) / (r * s) = 2 / max r s := by
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs, abs_of_nonpos (sub_nonpos.mpr hrs)]
    field_simp [hr.ne', hs.ne']
    ring
  · rw [max_eq_left hsr, abs_of_nonneg (sub_nonneg.mpr hsr)]
    field_simp [hr.ne', hs.ne']
    ring

/-- The unweighted angular integral is twice the reciprocal of the larger radius. -/
theorem integral_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u) = 2 / max r s := by
  let A := r ^ 2 + s ^ 2
  let B := 2 * r * s
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hr) hs
  have hlo : A - B * 1 = (r - s) ^ 2 := by dsimp [A, B]; ring
  have hhi : A - B * (-1) = (r + s) ^ 2 := by dsimp [A, B]; ring
  have hp : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  calc
    (∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u) =
        B⁻¹ * (∫ t in (r - s) ^ 2..(r + s) ^ 2, t ^ (-(1 : ℝ) / 2)) := by
      change (∫ u in (-1 : ℝ)..1, (A - B * u) ^ (-(1 : ℝ) / 2)) = _
      rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) hB.ne' A, hlo, hhi, smul_eq_mul]
    _ = B⁻¹ * (((r + s) - |r - s|) / (1 / 2)) := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)), hp,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs,
        Real.sqrt_sq_eq_abs, abs_of_pos (add_pos hr hs)]
    _ = ((r + s) - |r - s|) / (r * s) := by
      dsimp [B]
      field_simp [hr.ne', hs.ne']
    _ = 2 / max r s := sum_sub_abs_sub_div_mul hr hs

/-- Exactly the `2π`-weighted scalar identity used in the source's angular reduction. -/
theorem two_pi_mul_integral_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (2 * Real.pi) * (∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u) =
      (4 * Real.pi) / max r s := by
  rw [integral_coulombAngularKernel hr hs]
  ring

end Real
