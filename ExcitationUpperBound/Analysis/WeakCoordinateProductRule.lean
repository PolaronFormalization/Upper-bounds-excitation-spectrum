module
public import ExcitationUpperBound.Analysis.CompactTestMultipliers
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Spatial.Analysis

/-- The ordinary real coordinate derivative of a coefficient. -/
abbrev coordinateCoefficientDerivative (b : Spatial.EuclideanSpace3 → ℂ) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) : ℂ := fderiv ℝ b x (momentumAxis j)

lemma contDiff_coordinateCoefficientDerivative (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (j : Fin 3) :
    ContDiff ℝ ∞ (coordinateCoefficientDerivative b j) :=
  (hb.fderiv_right (by simp)).clm_apply contDiff_const

namespace CompactSchwartzTest

lemma toLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ ψ : CompactSchwartzTest) :
    toLp p (add φ ψ) = toLp p φ + toLp p ψ := by
  apply Lp.ext
  filter_upwards [toLp_ae p (add φ ψ), toLp_ae p φ, toLp_ae p ψ,
    Lp.coeFn_add (toLp p φ) (toLp p ψ)] with x hsum hφ hψ hadd
  rw [hsum, hadd, Pi.add_apply, hφ, hψ]
  rfl

/-- The conjugated coefficient product identity is an equality of actual compact tests. -/
lemma coordinateDerivative_mulSmooth_star (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (j : Fin 3) (φ : CompactSchwartzTest) :
    coordinateDerivative j (mulSmooth (fun x => star (b x)) (contDiff_star_coefficient b hb) φ) =
      add (mulSmooth (fun x => star (coordinateCoefficientDerivative b j x))
        (contDiff_star_coefficient _ (contDiff_coordinateCoefficientDerivative b hb j)) φ)
        (mulSmooth (fun x => star (b x)) (contDiff_star_coefficient b hb)
          (coordinateDerivative j φ)) := by
  apply Subtype.ext
  ext x
  simp only [coordinateDerivative_mulSmooth_apply, add_apply, mulSmooth_apply]
  rw [fderiv_star]
  rfl

end CompactSchwartzTest

/-- The represented first-order weak product rule. Bounds are assumed only for the coefficient
and its single chosen coordinate derivative; every product is the existing bounded multiplier. -/
theorem weak_coordinate_product_rule (j : Fin 3) (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) {C D : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (hD : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖coordinateCoefficientDerivative b j x‖ ≤ D)
    (u v : Spatial.OnePhonon)
    (hweak : ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, v⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ) :
    ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ,
        boundedMultiplier b hb.continuous.measurable hC v +
          boundedMultiplier (coordinateCoefficientDerivative b j)
            (contDiff_coordinateCoefficientDerivative b hb j).continuous.measurable hD u⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
        boundedMultiplier b hb.continuous.measurable hC u⟫_ℂ := by
  intro φ
  have h := hweak (CompactSchwartzTest.mulSmooth (fun x => star (b x))
    (CompactSchwartzTest.contDiff_star_coefficient b hb) φ)
  rw [CompactSchwartzTest.coordinateDerivative_mulSmooth_star b hb j φ,
    CompactSchwartzTest.toLp_add, inner_add_left,
    CompactSchwartzTest.inner_mulSmooth_star
      (coordinateCoefficientDerivative b j) (contDiff_coordinateCoefficientDerivative b hb j) hD φ u,
    CompactSchwartzTest.inner_mulSmooth_star b hb hC (CompactSchwartzTest.coordinateDerivative j φ) u,
    CompactSchwartzTest.inner_mulSmooth_star b hb hC φ v] at h
  rw [inner_add_right, h]
  ring

end Spatial.Analysis
