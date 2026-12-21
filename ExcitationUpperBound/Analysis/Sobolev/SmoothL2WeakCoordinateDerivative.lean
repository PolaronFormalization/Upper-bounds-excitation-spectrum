import ExcitationUpperBound.Analysis.CompactCoordinateComplexIBP
import ExcitationUpperBound.Analysis.LpTranslations
import Mathlib.Analysis.Calculus.FDeriv.Star
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

theorem smoothL2_weak_coordinate_derivative (u : Spatial.EuclideanSpace3 → ℂ)
    (hu : ContDiff ℝ ∞ u) (huL2 : MemLp u 2 volume) (j : Fin 3)
    (hdL2 : MemLp (fun x => fderiv ℝ u x (momentumAxis j)) 2 volume)
    (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ,hdL2.toLp (fun x => fderiv ℝ u x (momentumAxis j))⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),huL2.toLp u⟫_ℂ := by
  have h := compact_coordinate_ibp_complex (fun x => star (φ.val x)) u
    (Complex.conjCLE.contDiff.comp (φ.val.smooth (⊤ : ℕ∞))) hu
    (φ.property.comp_left (g := fun z : ℂ => star z) (by simp)) j
  have hfirst :
      ⟪CompactSchwartzTest.toLp 2 φ,hdL2.toLp (fun x => fderiv ℝ u x (momentumAxis j))⟫_ℂ =
      ∫ x, fderiv ℝ u x (momentumAxis j)*star (φ.val x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 φ,hdL2.coeFn_toLp] with x hφ hd
    rw [hφ,hd,RCLike.inner_apply']
    change star (φ.val x) * fderiv ℝ u x (momentumAxis j) = fderiv ℝ u x (momentumAxis j) * star (φ.val x)
    exact mul_comm _ _
  have hsecond :
      ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),huL2.toLp u⟫_ℂ =
      ∫ x, fderiv ℝ (fun z => star (φ.val z)) x (momentumAxis j)*u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ),huL2.coeFn_toLp] with x hφ hx
    rw [hφ,hx,CompactSchwartzTest.coordinateDerivative_apply,RCLike.inner_apply',fderiv_star]
    rfl
  have hswap : (∫ x, u x*fderiv ℝ (fun z => star (φ.val z)) x (momentumAxis j)) =
      ∫ x, fderiv ℝ (fun z => star (φ.val z)) x (momentumAxis j)*u x := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact mul_comm _ _
  rw [hswap] at h
  rw [hfirst,hsecond]
  simpa only [neg_neg] using congrArg Neg.neg h.symm

end Spatial.Analysis
