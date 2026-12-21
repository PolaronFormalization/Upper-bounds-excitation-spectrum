import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeRealDensity
import ExcitationUpperBound.Analysis.HalfSpaceReflectionIntegral
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity

/-! The exact odd reflection split of the absolutely convergent real Coulomb
integral for the literal positive translation mode. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceMode_realCoulomb_split
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) :
    (∫ y, ‖x - y‖⁻¹ * positiveHalfSpaceModeRealDensity n y) =
      ∫ y in positiveNormalHalfSpace n,
        (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
          positiveHalfSpaceModeRealDensity n y := by
  let ρ := positiveHalfSpaceModeRealDensity n
  have hi : Integrable (fun y => ‖x - y‖⁻¹ * ρ y) volume :=
    integrable_real_coulombIntegrand
      (positiveHalfSpaceModeRealDensity_memLp_one n)
      (positiveHalfSpaceModeRealDensity_memLp_three n) x
  rw [integral_halfSpaceReflection_pair n hn 0 hi]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y _
  have he : halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  change ‖x - y‖⁻¹ * ρ y +
    ‖x - halfSpaceReflection n 0 y‖⁻¹ * ρ (halfSpaceReflection n 0 y) =
      (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) * ρ y
  rw [he]
  dsimp only [ρ]
  rw [positiveHalfSpaceModeRealDensity_odd n hn]
  ring

end Spatial.Analysis
