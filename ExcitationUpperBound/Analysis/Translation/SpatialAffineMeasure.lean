module
public import StrongCoupling.Spatial.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Affine volume interfaces used by the scalar branch, on the existing
three-dimensional Euclidean volume. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma measurePreserving_spatialTranslation (a : Spatial.EuclideanSpace3) :
    MeasurePreserving (fun x => x - a) (volume : Measure Spatial.EuclideanSpace3) volume :=
  measurePreserving_sub_right volume a

lemma measurePreserving_spatialOrthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    MeasurePreserving U (volume : Measure Spatial.EuclideanSpace3) volume :=
  U.measurePreserving

/-- The inverse cubic volume factor, including negative nonzero dilations. -/
lemma map_volume_spatialDilation (s : ℝ) (hs : s ≠ 0) :
    Measure.map (fun x : Spatial.EuclideanSpace3 => s • x) volume =
      ENNReal.ofReal (|(s ^ 3)⁻¹|) • (volume : Measure Spatial.EuclideanSpace3) := by
  simpa only [Spatial.EuclideanSpace3, finrank_euclideanSpace_fin] using
    (Measure.map_addHaar_smul (volume : Measure Spatial.EuclideanSpace3) hs)

/-- The same cubic Jacobian for complex integrals. The library formula is
valid also for totalized nonintegrable integrals. -/
lemma integral_complex_spatialDilation (F : Spatial.EuclideanSpace3 → ℂ) (s : ℝ) :
    (∫ x, F (s • x) ∂(volume : Measure Spatial.EuclideanSpace3)) =
      |(s ^ 3)⁻¹| • ∫ x, F x ∂(volume : Measure Spatial.EuclideanSpace3) := by
  simpa only [Spatial.EuclideanSpace3, finrank_euclideanSpace_fin] using
    (Measure.integral_comp_smul (volume : Measure Spatial.EuclideanSpace3) F s)

end Spatial.Analysis
