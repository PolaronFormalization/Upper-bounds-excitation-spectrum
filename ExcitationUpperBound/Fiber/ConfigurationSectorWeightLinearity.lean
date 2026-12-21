import ExcitationUpperBound.Fiber.ConfigurationInsertionProfiles
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Linearity in the literal configuration weight, on the ORIGINAL sector
operators. Integrability is supplied by the verified contraction theorem. -/
theorem configurationWeightedSectorAnnihilation_weight_add
    (m₁ m₂ m₃ : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ)
    (h₁ : ∀ n, Measurable (m₁ n)) (h₂ : ∀ n, Measurable (m₂ n)) (h₃ : ∀ n, Measurable (m₃ n))
    (r₁ r₂ r₃ : ℝ)
    (b₁ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₁ n K‖ ≤ r₁)
    (b₂ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₂ n K‖ ≤ r₂)
    (b₃ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₃ n K‖ ≤ r₃)
    (p₁ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₁ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₁ n K)
    (p₂ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₂ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₂ n K)
    (p₃ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₃ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₃ n K)
    (hm : ∀ n K, m₃ n K=m₁ n K+m₂ n K) (g : Spatial.Bosons.OneBoson) (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    configurationWeightedSectorAnnihilation m₃ h₃ b₃ p₃ g n u=
      configurationWeightedSectorAnnihilation m₁ h₁ b₁ p₁ g n u+
        configurationWeightedSectorAnnihilation m₂ h₂ b₂ p₂ g n u := by
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_add]
  apply Lp.ext
  have hi₁ := configurationWeightedSectorAnnihilation_integral m₁ h₁ b₁ p₁ g n u
  have hi₂ := configurationWeightedSectorAnnihilation_integral m₂ h₂ b₂ p₂ g n u
  have hi₃ := configurationWeightedSectorAnnihilation_integral m₃ h₃ b₃ p₃ g n u
  filter_upwards [hi₁,hi₂,hi₃,Lp.coeFn_add
    (SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m₁ h₁ b₁ p₁ g n u))
    (SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m₂ h₂ b₂ p₂ g n u))] with Y hY₁ hY₂ hY₃ hAdd
  rw [hAdd,Pi.add_apply,hY₁.2,hY₂.2,hY₃.2,←mul_add,←integral_add hY₁.1 hY₂.1]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only; rw [hm]; ring)

end Spatial.Analysis
