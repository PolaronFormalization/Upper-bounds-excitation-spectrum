import ExcitationUpperBound.Fiber.ConfigurationPartitionL2Norm
import ExcitationUpperBound.Fiber.ConfigurationPartitionAlgebra
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import ExcitationUpperBound.Analysis.LpTranslations
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

def realConfigurationMultiplier : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  fockSpatialMultiplier (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y))

theorem realConfigurationMultiplier_norm : ‖realConfigurationMultiplier a ha hb hp‖ ≤ 1 :=
  fockSpatialMultiplier_norm _ _ _ _ _

theorem realConfigurationMultiplier_kernel (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (realConfigurationMultiplier a ha hb hp u n) Y=
        (a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  (fockSpatialMultiplier_ae _ _ _ _ _ u n).symm

end Spatial.Analysis
