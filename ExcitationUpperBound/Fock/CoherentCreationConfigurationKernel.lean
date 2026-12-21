import ExcitationUpperBound.Fock.ExponentialConfigurationKernels
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem exponentialCoefficient_succ (n : ℕ) :
    (((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((n + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
  have he : Real.sqrt ((n + 1).factorial : ℝ) =
      Real.sqrt (n + 1 : ℕ) * Real.sqrt (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← he]

/-- Actual creator applied to the unnormalized exponential vector. The
finite insertion sum retains the literal factorial coefficient. -/
theorem coherentCreatorOne_physical_kernel_succ (f h : Spatial.Bosons.OneBoson) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure (n + 1),
      SpatialInteraction.physicalSector (n + 1) (coherentCreatorOne f h (n + 1)) Y =
        (((Real.sqrt ((n + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin (n + 1), h (Y j) * ∏ i : Fin n, f (Y (j.succAbove i)) := by
  have hE (j : Fin (n + 1)) := sector_ae_delete (exponentialVector_physical_kernel f n) j
  have hC := Spatial.Bosons.ordinaryCreationSector_ae h n (exponentialVector f n)
  have he : SpatialInteraction.physicalSector (n + 1) (coherentCreatorOne f h (n + 1)) =
      (sectorInclusion n (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel h) n
        (exponentialVector f n)) : Spatial.Bosons.AmbientSector (n + 1)) := by
    rw [coherentCreatorOne, Spatial.Bosons.ordinaryCreation_succ]
    rfl
  rw [he]
  filter_upwards [hC, ae_all_iff.mpr hE] with Y hY hT
  rw [hY]
  have hs : (∑ j : Fin (n + 1), h (Y j) *
      (ordinarySectorKernel n (exponentialVector f n) : Spatial.Bosons.AmbientSector n)
        (fun i => Y (j.succAbove i))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin (n + 1), h (Y j) * ∏ i : Fin n, f (Y (j.succAbove i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ordinarySectorKernel_physicalSector, hT j]
    ring
  rw [hs, ← mul_assoc, exponentialCoefficient_succ]

end Spatial.Bosons
