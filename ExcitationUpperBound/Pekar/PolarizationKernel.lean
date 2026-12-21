import ExcitationUpperBound.Analysis.HalfSpaceReflection
import ExcitationUpperBound.Pekar.PolarizationAlgebra

/-! The exact reflected Coulomb-distance gap required by the blueprint's
two-point polarization identity. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma halfSpaceReflection_distance_sq_gap
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    (x y : Spatial.EuclideanSpace3) :
    ‖x - halfSpaceReflection n b y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (⟪n, x⟫_ℝ - b) * (⟪n, y⟫_ℝ - b) := by
  rw [halfSpaceReflection_apply_of_unit n hn b y]
  have hv : x - (y - (2 * (⟪n, y⟫_ℝ - b)) • n) =
      (x - y) + (2 * (⟪n, y⟫_ℝ - b)) • n := by abel
  rw [hv, norm_add_sq_real, real_inner_smul_right, norm_smul, hn]
  have hi : ⟪x - y, n⟫_ℝ = ⟪n, x⟫_ℝ - ⟪n, y⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm x n, real_inner_comm y n]
  rw [hi]
  simp only [mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma halfSpaceReflection_distance_gap_pos
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {x y : Spatial.EuclideanSpace3}
    (hx : x ∈ affinePositiveHalfSpace n b)
    (hy : y ∈ affinePositiveHalfSpace n b) :
    ‖x - y‖ < ‖x - halfSpaceReflection n b y‖ := by
  have hgap := halfSpaceReflection_distance_sq_gap n hn b x y
  have hpos : 0 < 4 * (⟪n, x⟫_ℝ - b) * (⟪n, y⟫_ℝ - b) := by
    have hxx : 0 < ⟪n, x⟫_ℝ - b := by simpa [affinePositiveHalfSpace] using hx
    have hyy : 0 < ⟪n, y⟫_ℝ - b := by simpa [affinePositiveHalfSpace] using hy
    positivity
  have hs : ‖x - y‖ ^ 2 < ‖x - halfSpaceReflection n b y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - halfSpaceReflection n b y)]

/-- The two-point Coulomb kernel is strictly larger on the same side of
the reflecting plane, away from the null diagonal. -/
lemma halfSpaceReflection_coulomb_kernel_gap_pos
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {x y : Spatial.EuclideanSpace3}
    (hx : x ∈ affinePositiveHalfSpace n b)
    (hy : y ∈ affinePositiveHalfSpace n b) (hxy : x ≠ y) :
    0 < ‖x - y‖⁻¹ - ‖x - halfSpaceReflection n b y‖⁻¹ := by
  have hsmall : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hgap := halfSpaceReflection_distance_gap_pos n hn b hx hy
  have hinv : ‖x - halfSpaceReflection n b y‖⁻¹ < ‖x - y‖⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt hsmall hgap
  linarith

end Spatial.Analysis
