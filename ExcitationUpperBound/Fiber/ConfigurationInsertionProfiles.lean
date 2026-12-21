import ExcitationUpperBound.Fiber.ConfigurationPartitionWeights
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- AE identities on the original (n+1)-sector give genuine iterated
slice identities for the original added coordinate, including n=0. -/
theorem configurationInsertion_ae (n : ℕ) (P : Spatial.Bosons.Coordinates (n+1) → Prop)
    (h : ∀ᵐ K ∂sectorMeasure (n+1), P K) :
    ∀ᵐ Y ∂sectorMeasure n, ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      P ((splitCoordinates n 0).symm (y,Y)) := by
  have hi := (splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae h
  have hs := (Measure.measurePreserving_swap (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).quasiMeasurePreserving.ae hi
  exact Measure.ae_ae_of_ae_prod hs

theorem configurationInsertion_tail (n : ℕ) (y : Spatial.EuclideanSpace3) (Y : Spatial.Bosons.Coordinates n) :
    (fun i : Fin n => (splitCoordinates n 0).symm (y,Y) i.succ)=Y := by
  funext i
  simpa only [Fin.zero_succAbove] using insertCoordinate_succAbove n 0 y Y i

theorem configurationPartitionWeight_insert (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (n : ℕ) (y : Spatial.EuclideanSpace3) (Y : Spatial.Bosons.Coordinates n) :
    configurationPartitionWeight a b n ((splitCoordinates n 0).symm (y,Y))=
      (a n Y:ℂ)*(a (n+1) ((splitCoordinates n 0).symm (y,Y)):ℂ)+
      (b n Y:ℂ)*(b (n+1) ((splitCoordinates n 0).symm (y,Y)):ℂ)-1 := by
  unfold configurationPartitionWeight configurationPartitionDefect
  rw [configurationInsertion_tail]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]

end Spatial.Analysis
