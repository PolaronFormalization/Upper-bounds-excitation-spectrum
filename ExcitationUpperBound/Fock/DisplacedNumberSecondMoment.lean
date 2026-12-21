import ExcitationUpperBound.Fock.DisplacedNumberMomentConstant

noncomputable section
namespace Spatial.Bosons

/-- Exact source second moment, with the strong number domain constructed from
    the original hard cutoff. No normalization or additive norm term is used. -/
theorem displacedNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (b : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.BosonicFockSpace)
    (hu : cutoff Spatial.Bosons.Sector ⌊C₀ * α ^ 2⌋₊ u = u) :
    ∃ w : Spatial.Bosons.numberOperator.domain, w.val = (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm u ∧
      α⁻¹ ^ 4 * ‖Spatial.Bosons.numberOperator w‖ ^ 2 ≤
        displacedNumberMomentConstant C₀ b * α⁻¹ ^ 2 *
          ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2) (numberConjugationHalfInput w)‖ ^ 2 := by
  obtain ⟨w, hw, hm⟩ := weyl_number_second_moment_cutoff (-((α : ℂ) • b))
    ⌊C₀ * α ^ 2⌋₊ u hu
  refine ⟨w, ?_, ?_⟩
  · rw [Spatial.Bosons.weylUnitary_symm]
    exact hw
  · have hc := displacedNumberMomentConstant_bound C₀ α hC ha b
      ⌊C₀ * α ^ 2⌋₊ (Nat.floor_le (mul_nonneg hC.le (sq_nonneg α)))
    have h₁ := mul_le_mul_of_nonneg_left hm (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α)) 4)
    have h₂ := mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg α⁻¹)
        (sq_nonneg ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2) (numberConjugationHalfInput w)‖))
    nlinarith only [h₁, h₂]

end Spatial.Bosons
