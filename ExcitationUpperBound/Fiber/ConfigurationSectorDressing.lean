import ExcitationUpperBound.Analysis.RealConfigurationSectorMultipliers
import ExcitationUpperBound.Fiber.ConfigurationInsertionProfiles
import StrongCoupling.Spatial.Energy.EnergyWindowBounds
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Multiplication on the output and input of the ORIGINAL contraction
produces the exact adjacent-sector product weight. Vacuum output included. -/
theorem configurationSectorAnnihilation_dressing
    (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n)) (r : ℝ)
    (bm : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (pm : ∀ n (τ : Equiv.Perm (Fin n)) K, m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (hfactor : ∀ n K, m n K=(a n (fun i => K i.succ):ℂ)*(a (n+1) K:ℂ))
    (g : Spatial.Bosons.OneBoson) (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    realConfigurationSectorMultiplier a ha hb hp n
      (configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
        unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
        (realConfigurationSectorMultiplier a ha hb hp (n+1) u))=
      configurationWeightedSectorAnnihilation m hm bm pm g n u := by
  let v := realConfigurationSectorMultiplier a ha hb hp (n+1) u
  let A := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  have hOut := realConfigurationSectorMultiplier_kernel a ha hb hp n (A v)
  have hIn := configurationInsertion_ae n
    (fun K => SpatialInteraction.physicalSector (n+1) v K=(a (n+1) K:ℂ) • SpatialInteraction.physicalSector (n+1) u K)
    (realConfigurationSectorMultiplier_kernel a ha hb hp (n+1) u)
  have hA := configurationWeightedSectorAnnihilation_integral unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g n v
  have hM := configurationWeightedSectorAnnihilation_integral m hm bm pm g n u
  filter_upwards [hOut,hIn,hA,hM] with Y hOut hIn hA hM
  have hInt : (∫ y : Spatial.EuclideanSpace3, starRingEnd ℂ (g y)*m n ((splitCoordinates n 0).symm (y,Y))*
      SpatialInteraction.physicalSector (n+1) u ((splitCoordinates n 0).symm (y,Y)))=
      (a n Y:ℂ)*(∫ y : Spatial.EuclideanSpace3, starRingEnd ℂ (g y)*
        unitConfigurationWeight n ((splitCoordinates n 0).symm (y,Y))*
        SpatialInteraction.physicalSector (n+1) v ((splitCoordinates n 0).symm (y,Y))) := by
    calc
      _ = ∫ y : Spatial.EuclideanSpace3, (a n Y:ℂ)*(starRingEnd ℂ (g y)*
          unitConfigurationWeight n ((splitCoordinates n 0).symm (y,Y))*
          SpatialInteraction.physicalSector (n+1) v ((splitCoordinates n 0).symm (y,Y))) := by
        apply integral_congr_ae
        filter_upwards [hIn] with y hy
        rw [hy,hfactor,configurationInsertion_tail]
        simp only [unitConfigurationWeight,smul_eq_mul,mul_one]
        ring
      _ = _ := integral_const_mul _ _
  change SpatialInteraction.physicalSector n (realConfigurationSectorMultiplier a ha hb hp n (A v)) Y=_
  rw [hOut,smul_eq_mul,hA.2,hM.2,hInt]
  ring

end Spatial.Analysis
