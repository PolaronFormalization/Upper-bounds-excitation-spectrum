import ExcitationUpperBound.Fiber.OriginalConfigurationExpectations
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact squared multiplier norm against the DERIVED original Born law,
for every correlated physical vector. No normalization is required. -/
theorem originalConfigurationMeasure_boundedFockAction_norm_sq
    (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ n Y, |m n Y| ≤ A)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (u : Spatial.Bosons.ElectronPhononSpace) :
    (∫ c : OriginalConfiguration, (m c.1 c.2) ^ 2 ∂originalConfigurationMeasure u) =
      ‖(SpatialInteraction.boundedFockAction m hm A hA hb hp).compLp u‖ ^ 2 := by
  let T := SpatialInteraction.boundedFockAction m hm A hA hb hp
  have hsq : ∀ c : OriginalConfiguration, |(m c.1 c.2) ^ 2| ≤ A ^ 2 := by
    intro c
    have h := (sq_le_sq₀ (abs_nonneg (m c.1 c.2)) hA).mpr (hb c.1 c.2)
    rw [abs_of_nonneg (sq_nonneg (m c.1 c.2))]
    simpa only [sq_abs] using h
  rw [originalConfigurationMeasure_integral u (fun c => (m c.1 c.2) ^ 2)
    ((originalConfiguration_measurable _ hm).pow_const 2) (A ^ 2) hsq]
  calc
    _ = ∑' n : ℕ, ∫ Y : Spatial.Bosons.Coordinates n, ‖originalConfigurationKernel (T.compLp u) n Y‖ ^ 2 ∂sectorMeasure n := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [originalConfigurationKernel_boundedFockAction_ae m hm A hA hb hp u n] with Y hY
      change ‖originalConfigurationKernel u n Y‖ ^ 2 * (m n Y) ^ 2 = _
      rw [← hY, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    _ = ∑' n : ℕ, ‖originalConfigurationKernel (T.compLp u) n‖ ^ 2 := by
      apply tsum_congr
      intro n
      exact (l2_norm_sq (𝕜 := ℂ) (originalConfigurationKernel (T.compLp u) n)).symm
    _ = _ := originalConfigurationKernel_sq_sum (T.compLp u)

end Spatial.Analysis
