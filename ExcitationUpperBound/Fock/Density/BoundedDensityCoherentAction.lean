import ExcitationUpperBound.Fock.Density.BoundedDensityKernels
import ExcitationUpperBound.Fock.Density.BoundedDensityTest
import ExcitationUpperBound.Fock.CoherentCreationConfigurationKernel
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

/-- The literal sector density sum sends E(t) to a*(g t) E(t). This is the
same absolutely convergent coherent-sector computation used by the source. -/
theorem boundedDensityOnNumber_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (t : Spatial.Bosons.OneBoson) :
    boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) =
      coherentCreatorOne t (boundedDensityTest g hg C hb t) := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  cases n with
  | zero =>
    have hz : coherentCreatorOne t (boundedDensityTest g hg C hb t) 0 = 0 :=
      Spatial.Bosons.ordinaryCreation_zero _ _
    rw [hz, map_zero]
    have hzero : ∀ᵐ Y ∂sectorMeasure 0, (0 : Spatial.Bosons.AmbientSector 0) Y = 0 := Lp.coeFn_zero ℂ 2 (sectorMeasure 0)
    filter_upwards [boundedDensityOnNumber_kernel g hg C hC hb (coherentNumberInput t) 0,
      hzero] with Y hY hZ
    rw [hZ]
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, zero_smul] using hY
  | succ n =>
    have ht (j : Fin (n + 1)) :=
      (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (n + 1) => (volume : Measure Spatial.EuclideanSpace3)) j).ae
          (boundedDensityTest_ae g hg C hb t)
    filter_upwards [boundedDensityOnNumber_kernel g hg C hC hb (coherentNumberInput t) (n + 1),
      exponentialVector_physical_kernel t (n + 1),
      coherentCreatorOne_physical_kernel_succ t (boundedDensityTest g hg C hb t) n,
      ae_all_iff.mpr ht] with Y hD hE hCrt hgt
    change SpatialInteraction.physicalSector (n + 1)
      (boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) (n + 1)) Y = _
    rw [hD]
    change ((∑ i, g (Y i) : ℝ) : ℂ) •
      SpatialInteraction.physicalSector (n + 1) (exponentialVector t (n + 1)) Y = _
    rw [hE, hCrt, smul_eq_mul]
    have hs : (∑ j : Fin (n + 1), (boundedDensityTest g hg C hb t) (Y j) *
        ∏ i : Fin n, t (Y (j.succAbove i))) =
        ((∑ j : Fin (n + 1), (g (Y j) : ℂ)) * ∏ i : Fin (n + 1), t (Y i)) := by
      calc
        _ = ∑ j : Fin (n + 1), ((g (Y j) : ℂ) * t (Y j)) *
            ∏ i : Fin n, t (Y (j.succAbove i)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hgt j]
          rfl
        _ = _ := density_product_insertion n _ _
    rw [hs, Complex.ofReal_sum]
    ring

end Spatial.Bosons
