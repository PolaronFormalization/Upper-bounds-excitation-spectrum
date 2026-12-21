import ExcitationUpperBound.Analysis.CompactSchwartzTests
import ExcitationUpperBound.Analysis.SegmentCalculus
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The coordinate-line fundamental-theorem bound used in the elementary Sobolev inequality.
This is a statement about actual compact smooth representatives, not arbitrary `Lp` evaluations. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped ContDiff

namespace ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Elementary one-dimensional compact-support FTC, followed by the integral norm bound. -/
lemma norm_le_integral_norm_deriv_of_hasCompactSupport {f : ℝ → F}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ ≤ ∫ t : ℝ, ‖deriv f t‖ := by
  have hi : Integrable (deriv f) volume :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  calc
    ‖f x‖ = ‖∫ t in Iic x, deriv f t‖ := by
      rw [HasCompactSupport.integral_Iic_deriv_eq hf hc x]
    _ ≤ ∫ t in Iic x, ‖deriv f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ‖deriv f t‖ :=
      setIntegral_le_integral hi.norm (Eventually.of_forall (fun t => norm_nonneg _))

end ContDiff

namespace Spatial.Analysis

/-- A coordinate affine line is a closed embedding, so restricting a compact test to it
has genuine compact support on the real line. -/
lemma compact_coordinate_line_hasCompactSupport (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    HasCompactSupport (fun t : ℝ => φ.val (x + t • momentumAxis j)) := by
  have hv : momentumAxis j ≠ 0 := norm_pos_iff.mp (by rw [momentumAxis_norm]; norm_num)
  have hs : IsClosedEmbedding (fun t : ℝ => t • momentumAxis j) :=
    isClosedEmbedding_smul_left hv
  have hl : IsClosedEmbedding (fun t : ℝ => x + t • momentumAxis j) :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp hs
  exact φ.property.comp_isClosedEmbedding hl

lemma compact_coordinate_line_contDiff (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    ContDiff ℝ 1 (fun t : ℝ => φ.val (x + t • momentumAxis j)) :=
  (φ.val.smooth 1).comp (contDiff_const.add (contDiff_id.smul contDiff_const))

/-- The real line derivative is exactly the selected ordinary real coordinate derivative. -/
lemma compact_coordinate_line_deriv (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) :
    deriv (fun s : ℝ => φ.val (x + s • momentumAxis j)) t =
      fderiv ℝ φ.val (x + t • momentumAxis j) (momentumAxis j) :=
  (Differentiable.segment_hasDerivAt ((φ.val.smooth 1).differentiable (by norm_num))
    x (momentumAxis j) t).deriv

lemma integrable_compact_coordinate_line_derivative (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    Integrable (fun t : ℝ => fderiv ℝ φ.val (x + t • momentumAxis j) (momentumAxis j)) volume := by
  have hi : Integrable (deriv (fun t : ℝ => φ.val (x + t • momentumAxis j))) volume :=
    ((compact_coordinate_line_contDiff φ j x).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (compact_coordinate_line_hasCompactSupport φ j x).deriv
  exact hi.congr (Eventually.of_forall (fun t => compact_coordinate_line_deriv φ j x t))

/-- The source's bound `|f(x)| ≤ A_j(x_hat_j)`, with the full coordinate-line integral. -/
theorem compactSobolev_coordinate_bound (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    ‖φ.val x‖ ≤ ∫ t : ℝ, ‖fderiv ℝ φ.val (x + t • momentumAxis j) (momentumAxis j)‖ := by
  have h := (compact_coordinate_line_contDiff φ j x).norm_le_integral_norm_deriv_of_hasCompactSupport (compact_coordinate_line_hasCompactSupport φ j x) 0
  simp_rw [compact_coordinate_line_deriv φ j x] at h
  simpa only [zero_smul, add_zero] using h

end Spatial.Analysis
