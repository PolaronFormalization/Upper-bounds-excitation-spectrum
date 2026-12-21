import ExcitationUpperBound.Trial.ImaginaryFieldCancellation
import ExcitationUpperBound.Pekar.Orbit.OrbitGenerators
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual H¹ translation control and the quadratic electron overlap. -/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped InnerProductSpace BigOperators

/-- A fixed sum of the H¹ norms of the genuine electron translation generators. -/
def pekarElectronSobolevTranslationConstant : ℝ :=
  ∑ j : Fin 3, ‖pekarOrbitSpatialGenerator j‖

theorem pekarElectronSobolevTranslationConstant_nonneg :
    0 ≤ pekarElectronSobolevTranslationConstant :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem pekarElectronSobolevTranslation_hasFDerivAt (a : Spatial.EuclideanSpace3) :
    HasFDerivAt (fun y => sobolevTranslation 1 y pekarCenteredMinimizer)
      (axisDerivativeCLM (fun j => sobolevTranslation 1 a (pekarOrbitSpatialGenerator j))) a :=
  axisDerivative_hasFDerivAt
    ((Classical.choose_spec exists_pekarCenteredMinimizer_spatial_generators).2)
    (fun j => continuous_sobolevTranslation_orbit 1 (pekarOrbitSpatialGenerator j)) a

theorem pekarElectronSobolevTranslation_norm_sub (y : Spatial.EuclideanSpace3) :
    ‖sobolevTranslation 1 y pekarCenteredMinimizer - pekarCenteredMinimizer‖ ≤
      pekarElectronSobolevTranslationConstant * ‖y‖ := by
  have hd (t : ℝ) : HasDerivAt
      (fun s : ℝ => sobolevTranslation 1 (s • y) pekarCenteredMinimizer)
      (∑ j : Fin 3, y j • sobolevTranslation 1 (t • y) (pekarOrbitSpatialGenerator j)) t := by
    simpa only [axisDerivativeCLM_apply, one_smul, Function.comp_def, id_eq] using
      (pekarElectronSobolevTranslation_hasFDerivAt (t • y)).comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const y)
  have hb (t : ℝ) :
      ‖∑ j : Fin 3, y j • sobolevTranslation 1 (t • y) (pekarOrbitSpatialGenerator j)‖ ≤
        pekarElectronSobolevTranslationConstant * ‖y‖ := by
    calc
      _ ≤ ∑ j : Fin 3, ‖y j • sobolevTranslation 1 (t • y) (pekarOrbitSpatialGenerator j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ‖y‖ * ‖pekarOrbitSpatialGenerator j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_eq_abs, sobolevTranslation_norm]
        exact mul_le_mul_of_nonneg_right (spatialCoordinate_abs_le_norm y j) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_comm]; rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t)
  simpa only [one_smul, zero_smul, sobolevTranslation_zero] using h

/-- Exact overlap defect as a genuine L² translation square. -/
theorem pekarElectronAutocorrelation_re_defect (y : Spatial.EuclideanSpace3) :
    1 - (pekarElectronAutocorrelation y).re =
      ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) -
        lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))‖^2 / 2 := by
  rw [pekarElectronAutocorrelation_inner, norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map,
    pekarCenteredMinimizer_norm]
  simp only [one_pow, RCLike.re_eq_complex_re]
  ring

/-- The actual real electron overlap has a global quadratic error. -/
theorem pekarElectronAutocorrelation_re_sub_one (y : Spatial.EuclideanSpace3) :
    |(pekarElectronAutocorrelation y).re - 1| ≤
      (pekarElectronTranslationConstant^2 / 2) * ‖y‖^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (pekarElectronAutocorrelation_re_le_one y))]
  have h := lpTranslation_sobolev_norm_sub_le pekarCenteredMinimizer (-y)
  change ‖lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) -
    pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ≤
      pekarElectronTranslationConstant * ‖-y‖ at h
  rw [norm_neg, norm_sub_rev] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [neg_sub, pekarElectronAutocorrelation_re_defect]
  nlinarith only [hs]

end Spatial
