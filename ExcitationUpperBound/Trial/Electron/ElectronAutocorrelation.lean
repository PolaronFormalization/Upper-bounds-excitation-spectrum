import ExcitationUpperBound.Pekar.Electron.ElectronIntegrableDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslationLipschitz
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Autocorrelation of the actual centered Pekar electron

The electron envelope in the physical Gram kernel is an ordinary integral.
Its Hilbert-space identity, normalization, global bound, integrability,
and first-order translation error are proved from the existing minimizer.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped InnerProductSpace BigOperators

/-- The electron envelope in the relative-coordinate physical overlap. -/
def pekarElectronAutocorrelation (y : Spatial.EuclideanSpace3) : ℂ :=
  ∫ x, ⟪pekarCenteredRepresentative x, pekarCenteredRepresentative (x + y)⟫_ℂ

theorem pekarCenteredMinimizer_norm :
    ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ = 1 := by
  have h := pekarCenteredMinimizer_mass
  nlinarith [norm_nonneg (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))]

theorem pekarElectronAutocorrelation_integrand_ae (y : Spatial.EuclideanSpace3) :
    (fun x => ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) x,
      lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) x⟫_ℂ) =ᵐ[volume]
    (fun x => ⟪pekarCenteredRepresentative x, pekarCenteredRepresentative (x + y)⟫_ℂ) := by
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) (-y)).quasiMeasurePreserving.ae
    pekarCenteredRepresentative_ae
  filter_upwards [pekarCenteredRepresentative_ae,
    lpTranslation_ae 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)), hp]
    with x hx ht hp
  rw [hx, ht, hp, sub_neg_eq_add]

theorem pekarElectronAutocorrelation_integrand_integrable (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => ⟪pekarCenteredRepresentative x,
      pekarCenteredRepresentative (x + y)⟫_ℂ) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
    (lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)))).congr
      (pekarElectronAutocorrelation_integrand_ae y)

/-- Identification with the genuine L² inner product, with the sign of
the x+y convention made explicit. -/
theorem pekarElectronAutocorrelation_inner (y : Spatial.EuclideanSpace3) :
    pekarElectronAutocorrelation y =
      ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
        lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))⟫_ℂ := by
  rw [pekarElectronAutocorrelation, L2.inner_def]
  exact integral_congr_ae (pekarElectronAutocorrelation_integrand_ae y).symm

@[simp] theorem pekarElectronAutocorrelation_zero : pekarElectronAutocorrelation 0 = 1 := by
  rw [pekarElectronAutocorrelation_inner, neg_zero, lpTranslation_zero,
    inner_self_eq_norm_sq_to_K, pekarCenteredMinimizer_norm]
  norm_num

theorem pekarElectronAutocorrelation_norm_le (y : Spatial.EuclideanSpace3) :
    ‖pekarElectronAutocorrelation y‖ ≤ 1 := by
  rw [pekarElectronAutocorrelation_inner]
  simpa only [LinearIsometry.norm_map, pekarCenteredMinimizer_norm, one_mul]
    using norm_inner_le_norm (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
      (lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)))

theorem pekarElectronAutocorrelation_continuous : Continuous pekarElectronAutocorrelation := by
  have ht : Continuous (fun y : Spatial.EuclideanSpace3 =>
      lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))) :=
    (continuous_lpTranslation_orbit 2 (by norm_num)
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))).comp continuous_neg
  exact (continuous_const.inner ht).congr (fun y => (pekarElectronAutocorrelation_inner y).symm)

/-- Absolute integrability of the full two-electron relative envelope. -/
theorem pekarElectronAutocorrelation_product_integrable :
    Integrable (fun xy : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ⟪pekarCenteredRepresentative xy.1,
        pekarCenteredRepresentative (xy.1 + xy.2)⟫_ℂ) (volume.prod volume) := by
  have hψ : Integrable pekarCenteredRepresentative volume := by
    simpa only [coordinateWordDerivative, List.map_nil, ContDiff.directionWordDerivative] using
      pekarElectronWord_integrable []
  have hprod := hψ.op_fst_snd (continuous_inner (𝕜 := ℂ))
    ⟨1, fun u v => by simpa only [one_mul] using norm_inner_le_norm u v⟩ hψ
  have h := (measurePreserving_prod_add (volume : Measure Spatial.EuclideanSpace3) volume).integrable_comp_of_integrable hprod
  simpa only [Function.comp_def] using h

theorem pekarElectronAutocorrelation_integrable : Integrable pekarElectronAutocorrelation volume :=
  pekarElectronAutocorrelation_product_integrable.integral_prod_right

/-- A fixed coefficient for the electron translation error. -/
def pekarElectronTranslationConstant : ℝ :=
  ∑ j : Fin 3, ‖pekarCenteredMinimizer.val (sobolevFirstIndex j)‖

theorem pekarElectronTranslationConstant_nonneg : 0 ≤ pekarElectronTranslationConstant :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- Quantitative error from replacing the exact electron envelope by its
normalization at the origin. -/
theorem pekarElectronAutocorrelation_sub_one (y : Spatial.EuclideanSpace3) :
    ‖pekarElectronAutocorrelation y - 1‖ ≤ pekarElectronTranslationConstant * ‖y‖ := by
  have hone : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, pekarCenteredMinimizer_norm]
    norm_num
  rw [pekarElectronAutocorrelation_inner, ← hone, ← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  rw [pekarCenteredMinimizer_norm, one_mul]
  simpa only [norm_neg, pekarElectronTranslationConstant] using
    lpTranslation_sobolev_norm_sub_le pekarCenteredMinimizer (-y)

end Spatial
