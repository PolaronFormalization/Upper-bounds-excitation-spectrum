import ExcitationUpperBound.Analysis.Sobolev.SobolevProductBilinear
import ExcitationUpperBound.Pekar.EulerPotential

/-! Identification of the high-order graph square with the original Pekar
density. Reality is an explicit property of the actual zeroth representative. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The high-order square is the original squared-modulus density for an
actually real electron class. -/
theorem sobolevProduct_square_eq_coulombDensity {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0) :
    (sobolevProduct hm v v).val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => (sobolevCoulombDensity u x : ℂ)) := by
  filter_upwards [sobolevProduct_zeroth_ae hm v v, hu] with x hp hx
  rw [hp, hv]
  let z := u.val (SobolevMultiIndex.zero 1) x
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hx
  change z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [hz]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, pow_two]

/-- The integral defining the Coulomb potential depends only on the density
class, so the preceding identification holds at every spatial point. -/
theorem coulombPotential_sobolevProduct_square {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential ((sobolevProduct hm v v).val (SobolevMultiIndex.zero m)) x =
      coulombPotential (fun y => (sobolevCoulombDensity u y : ℂ)) x := by
  unfold coulombPotential
  apply integral_congr_ae
  filter_upwards [sobolevProduct_square_eq_coulombDensity hm u v hv hu] with y hy
  exact congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z) hy

/-- Exact normalization of the high-order density potential used in the
Pekar bootstrap; no new potential or density carrier is introduced. -/
theorem pekarCoulombPotential_eq_highOrder_square {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (x : Spatial.EuclideanSpace3) :
    pekarCoulombPotential u x = (1 / (2 * Real.pi) : ℂ) *
      coulombPotential ((sobolevProduct hm v v).val (SobolevMultiIndex.zero m)) x := by
  rw [coulombPotential_sobolevProduct_square hm u v hv hu]
  rfl

end Spatial.Analysis
