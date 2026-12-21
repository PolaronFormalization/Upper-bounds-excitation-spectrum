import ExcitationUpperBound.Trial.WeylGaussianDamping
import ExcitationUpperBound.Trial.PhaseCubicBound
import ExcitationUpperBound.Analysis.Gaussian.GaussianInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Phase and Fock-translation errors in the physical overlap

The translation error is controlled both by the literal translated-vector
difference and by the global Gaussian. Interpolation keeps a positive
Gaussian rate while allowing the small loss already present in the target.
-/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace

theorem fockTranslation_weyl_pairing_difference {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖⟪u, fockTranslation b (-y) (Spatial.Bosons.weylUnitary f v)⟫_ℂ - ⟪u, Spatial.Bosons.weylUnitary f v⟫_ℂ‖ ≤
      ‖fockTranslation b y u - u‖ * ‖v‖ := by
  have he : ⟪u, fockTranslation b (-y) (Spatial.Bosons.weylUnitary f v)⟫_ℂ =
      ⟪fockTranslation b y u, Spatial.Bosons.weylUnitary f v⟫_ℂ := by
    have h := (fockTranslation b y).inner_map_map u
      (fockTranslation b (-y) (Spatial.Bosons.weylUnitary f v))
    rw [fockTranslation_add, add_neg_cancel, fockTranslation_zero] at h
    exact h.symm
  rw [he, ← inner_sub_left]
  simpa only [LinearIsometryEquiv.norm_map] using
    norm_inner_le_norm (fockTranslation b y u - u) (Spatial.Bosons.weylUnitary f v)

/-- The exact cubic physical phase multiplies an already localized
matrix coefficient. It does not consume the translation interpolation. -/
theorem pekarRelativeWeylKernel_phase_error {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {α : ℝ} (hα : α ≠ 0)
    (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖⟪u, Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ -
      ⟪u, fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ‖ ≤
      pekarPhaseCubicConstant * ‖P‖ * ‖y‖ ^ 3 *
        ‖⟪u, fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ‖ := by
  rw [inner_smul_right, ← sub_one_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (by simpa only [Real.norm_eq_abs] using pekarRelativePhase_cubic_bound α hα P y)

/-- A pointwise interpolation bound for the actual physical kernel.
The only translation premise is an estimate of the actual Fock orbit,
so it can be discharged directly from the phonon momentum graph. -/
theorem pekarRelativeWeylKernel_translation_phase_error {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {α c A p : ℝ}
    (hα : α ≠ 0) (hA : 0 ≤ A) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace)
    (htrans : ‖fockTranslation b y u - u‖ ≤ A * ‖y‖ * ‖u‖)
    (hkernel : ∀ z : Spatial.EuclideanSpace3,
      ‖⟪u, fockTranslation b z (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ‖ ≤
        4 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * ‖u‖ * ‖v‖) :
    ‖⟪u, Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ -
      ⟪u, Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v⟫_ℂ‖ ≤
      ((A * ‖y‖) ^ p * (8 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1)) ^ (1 - p) +
        4 * pekarPhaseCubicConstant * ‖P‖ * ‖y‖ ^ 3 *
          Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1)) * (‖u‖ * ‖v‖) := by
  let f := (α : ℂ) • pekarRelativeField α P y
  let E := Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1)
  let z := ⟪u, fockTranslation b (-y) (Spatial.Bosons.weylUnitary f v)⟫_ℂ
  let w := ⟪u, Spatial.Bosons.weylUnitary f v⟫_ℂ
  have hsmall : ‖z - w‖ ≤ (A * ‖y‖) * (‖u‖ * ‖v‖) :=
    ((fockTranslation_weyl_pairing_difference b y f u v).trans
      (mul_le_mul_of_nonneg_right htrans (norm_nonneg v))).trans_eq (by ring)
  have hlarge : ‖z - w‖ ≤ (8 * E) * (‖u‖ * ‖v‖) := by
    have hw := hkernel 0
    rw [fockTranslation_zero] at hw
    exact ((norm_sub_le z w).trans (add_le_add (hkernel (-y)) hw)).trans_eq (by ring)
  have hi := le_geometric_interpolation (mul_nonneg hA (norm_nonneg y))
    (show 0 ≤ 8 * E by positivity) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      hp hp1 hsmall hlarge
  have hphase := (pekarRelativeWeylKernel_phase_error b hα P y u v).trans
    (mul_le_mul_of_nonneg_left (hkernel (-y)) (by positivity [pekarPhaseCubicConstant_nonneg]))
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (⟪u, Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
      fockTranslation b (-y) (Spatial.Bosons.weylUnitary f v)⟫_ℂ) z w
  exact (ht.trans (add_le_add hphase hi)).trans_eq (by
    dsimp only [E]
    ring)

/-- Rescaled interpolated radial factors need only the zeroth and first
integer Gaussian moments. -/
theorem interpolated_translation_gaussian_polynomial
    {A c α p r : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 ≤ r)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (A * r) ^ p * (8 * Real.exp (-c * α ^ 2 * r ^ 2)) ^ (1 - p) ≤
      (8 : ℝ) ^ (1 - p) * A ^ p * α ^ (-p) * (1 + α * r) *
        Real.exp (-(c * (1 - p)) * α ^ 2 * r ^ 2) := by
  rw [Real.mul_rpow hA hr, Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
    ← Real.exp_mul]
  have he : (-c * α ^ 2 * r ^ 2) * (1 - p) = -(c * (1 - p)) * α ^ 2 * r ^ 2 := by ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left (radial_rpow_scaled_bound hr hα hp hp1)
    (Real.rpow_nonneg hA p)
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (8 : ℝ) ^ (1 - p) *
    Real.exp (-(c * (1 - p)) * α ^ 2 * r ^ 2) by positivity)
  exact hh.trans_eq (by ring)

end Spatial
