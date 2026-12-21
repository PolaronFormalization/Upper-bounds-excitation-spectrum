import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeKernelSymmetry
import ExcitationUpperBound.Pekar.PolarizationQuadrants

/-! Exact four-quadrant reduction of a real odd Coulomb density to the
literal reflected half-space double integral. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem real_coulombPairing_eq_odd_halfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (hodd : ∀ x, ρ (halfSpaceReflection n 0 x) = -ρ x) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          2 * (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) * ρ x * ρ y := by
  rw [real_coulombPairing_eq_halfSpace_quadrants n hn 0 h₁ h₃]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x _
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y _
  have hs : halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  unfold pekarCoulombQuadrantIntegrand
  dsimp only
  rw [hodd x, hodd y, hs]
  ring

end Spatial.Analysis
