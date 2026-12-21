import ExcitationUpperBound.Pekar.LocalQuotientCoreLimit
import ExcitationUpperBound.Analysis.Sobolev.SobolevCubeZeroGradient
import ExcitationUpperBound.Analysis.BoundedSetRestriction

/-! Actual local constancy of a form-null vector divided by its positive ground state. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace Spatial.Analysis

/-- No weak-gradient constancy principle is assumed: the conclusion follows
from the original compact core, fixed local multiplier, and cube Poincaré. -/
theorem pekar_null_quotient_constant_on_cube (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (hnull : pekarElectronForm u h = 0) (a b R : ℝ) (hab : a < b) (hR : 0 < R)
    (hsub : coordinateCube a b ⊆ ball (0 : Spatial.EuclideanSpace3) R) :
    ∃ c : ℂ, (fun x => h.val (SobolevMultiIndex.zero 1) x / (r x : ℂ))
      =ᵐ[volume.restrict (coordinateCube a b)] (fun _ => c) := by
  obtain ⟨v, hv, hd⟩ := exists_pekar_local_quotient_zero_gradient
    u h hmass henergy r hr hpos hu hnull R hR
  have hd' (j : Fin 3) : LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (coordinateCube a b) (v.val (sobolevFirstIndex j)) = 0 := by
    apply norm_eq_zero.mp
    have hh := norm_restriction_mono (coordinateCube a b) (ball (0 : Spatial.EuclideanSpace3) R)
      hsub (v.val (sobolevFirstIndex j))
    rw [hd j, norm_zero] at hh
    exact le_antisymm hh (norm_nonneg _)
  obtain ⟨c, hc⟩ := sobolev_cube_constant_of_zero_gradient v a b hab hd'
  refine ⟨c, ?_⟩
  have hv' := ae_restrict_of_ae (s := coordinateCube a b) hv
  filter_upwards [hc, hv', ae_restrict_mem (isClosed_coordinateCube a b).measurableSet]
    with x hcx hvx hx
  have hxR : ‖x‖ ≤ R := (mem_ball_zero_iff.mp (hsub hx)).le
  have hvq : v.val (SobolevMultiIndex.zero 1) x =
      h.val (SobolevMultiIndex.zero 1) x / (r x : ℂ) := by
    rw [hvx, spatialCutoff_eq_one hR hxR]
    simp only [one_div, Complex.ofReal_inv, div_eq_mul_inv]
    simp only [one_mul, Complex.ofReal_inv]
    exact mul_comm ((r x : ℂ)⁻¹) (h.val (SobolevMultiIndex.zero 1) x)
  exact hvq.symm.trans hcx

end Spatial.Analysis
