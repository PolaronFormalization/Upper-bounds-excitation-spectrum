import StrongCoupling.Spatial.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# The norm autocorrelation of a Hilbert-valued electron section

The L² bound is a genuine Cauchy--Schwarz estimate. L¹ regularity supplies
the integrable exterior envelope and its exact integral.
-/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H]

/-- The scalar norm correlation under the x+y translation convention. -/
def normTranslationCorrelation (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) : ℝ :=
  ∫ x, ‖u x‖ * ‖u (x + y)‖

private def normL2 (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Lp.memLp u).norm.toLp (fun x => ‖u x‖)

private theorem normL2_norm (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖normL2 u‖ = ‖u‖ := by
  rw [normL2, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]

private theorem normTranslationCorrelation_integrand_ae
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    (fun x => ⟪normL2 u x,
      Lp.compMeasurePreserving (fun x : Spatial.EuclideanSpace3 => x + y)
        (measurePreserving_add_right volume y) (normL2 u) x⟫_ℝ) =ᵐ[volume]
      (fun x => ‖u x‖ * ‖u (x + y)‖) := by
  have hn : normL2 u =ᵐ[volume] (fun x => ‖u x‖) := (Lp.memLp u).norm.coeFn_toLp
  have ht := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae hn
  filter_upwards [hn, ht, Lp.coeFn_compMeasurePreserving (normL2 u)
    (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y)] with x hx hy hT
  simp only [Function.comp_apply] at hT
  rw [hT, hx, hy]
  simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial]

theorem normTranslationCorrelation_integrand_integrable
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => ‖u x‖ * ‖u (x + y)‖) volume :=
  (L2.integrable_inner (𝕜 := ℝ) (normL2 u)
    (Lp.compMeasurePreserving (fun x : Spatial.EuclideanSpace3 => x + y)
      (measurePreserving_add_right volume y) (normL2 u))).congr
        (normTranslationCorrelation_integrand_ae u y)

theorem normTranslationCorrelation_nonneg
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    0 ≤ normTranslationCorrelation u y :=
  integral_nonneg (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem normTranslationCorrelation_le
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    normTranslationCorrelation u y ≤ ‖u‖ ^ 2 := by
  have he : normTranslationCorrelation u y =
      ⟪normL2 u, Lp.compMeasurePreserving (fun x : Spatial.EuclideanSpace3 => x + y)
        (measurePreserving_add_right volume y) (normL2 u)⟫_ℝ := by
    rw [normTranslationCorrelation, L2.inner_def]
    exact integral_congr_ae (normTranslationCorrelation_integrand_ae u y).symm
  rw [he]
  have h := real_inner_le_norm (normL2 u)
    (Lp.compMeasurePreserving (fun x : Spatial.EuclideanSpace3 => x + y)
      (measurePreserving_add_right volume y) (normL2 u))
  simpa only [Lp.norm_compMeasurePreserving, normL2_norm, pow_two] using h

theorem normTranslationCorrelation_product_integrable
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (hu : Integrable u) :
    Integrable (fun xy : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖u xy.1‖ * ‖u (xy.1 + xy.2)‖) (volume.prod volume) := by
  have h := (measurePreserving_prod_add (volume : Measure Spatial.EuclideanSpace3) volume).integrable_comp_of_integrable
    (hu.norm.mul_prod hu.norm)
  simpa only [Function.comp_def] using h

theorem normTranslationCorrelation_integrable
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (hu : Integrable u) :
    Integrable (normTranslationCorrelation u) :=
  (normTranslationCorrelation_product_integrable u hu).integral_prod_right

/-- Fubini and Haar translation invariance give the exact L¹ envelope mass. -/
theorem normTranslationCorrelation_integral
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (hu : Integrable u) :
    (∫ y, normTranslationCorrelation u y) = (∫ x, ‖u x‖) ^ 2 := by
  change (∫ y, ∫ x, ‖u x‖ * ‖u (x + y)‖) = _
  calc
    _ = ∫ x, ∫ y, ‖u x‖ * ‖u (x + y)‖ :=
      (integral_integral_swap (normTranslationCorrelation_product_integrable u hu)).symm
    _ = _ := by
      simp_rw [integral_const_mul, integral_add_left_eq_self (fun x => ‖u x‖)]
      rw [integral_mul_const, pow_two]

end Spatial.Analysis
