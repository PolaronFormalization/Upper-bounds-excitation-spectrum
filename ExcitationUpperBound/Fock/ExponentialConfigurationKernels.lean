import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Fock.NumberConjugation
import ExcitationUpperBound.Analysis.LpTranslations
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem tensorPower_physicalSector (n : ℕ) (f : Spatial.Bosons.OneBoson) :
    SpatialInteraction.physicalSector n (tensorPower n f) = rawTensor n (fun _ => f) := by
  rw [← ordinarySectorKernel_physicalSector]
  cases n with
  | zero => rw [rawTensor_zero]; rfl
  | succ n => rfl

/-- Literal unnormalized exponential-vector kernel, including the original
vacuum adapter. -/
theorem exponentialVector_physical_kernel (f : Spatial.Bosons.OneBoson) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (exponentialVector f n) Y =
        (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ∏ i, f (Y i) := by
  have he : SpatialInteraction.physicalSector n (exponentialVector f n) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • rawTensor n (fun _ => f) := by
    rw [exponentialVector_apply, exponentialRaw, map_smul, tensorPower_physicalSector]
  rw [he]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ)
      (rawTensor n (fun _ => f)), rawTensor_ae n (fun _ => f)] with Y hs ht
  rw [hs]
  change (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * rawTensor n (fun _ => f) Y = _
  rw [ht]
  rfl

/-- Pull an original sector AE statement to every deletion of one particle.
This uses the native coordinate split and product projection. -/
theorem sector_ae_delete {n : ℕ} {p : Spatial.Bosons.Coordinates n → Prop}
    (h : ∀ᵐ Y ∂sectorMeasure n, p Y) (j : Fin (n + 1)) :
    ∀ᵐ Y ∂sectorMeasure (n + 1), p (fun i => Y (j.succAbove i)) := by
  have hs := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)).ae h
  have ht := (splitCoordinates_preserving n j).quasiMeasurePreserving.ae hs
  simpa only [splitCoordinates_apply] using ht

/-- The finite product identity underlying the literal density sum on E(t). -/
theorem density_product_insertion (n : ℕ) (a t : Fin (n + 1) → ℂ) :
    ∑ j, (a j * t j) * ∏ i : Fin n, t (j.succAbove i) =
      (∑ j, a j) * ∏ i, t i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ← Fin.prod_univ_succAbove t j]

end Spatial.Bosons
