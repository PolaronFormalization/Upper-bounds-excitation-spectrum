import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddCore
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationSpatial
import ExcitationUpperBound.Analysis.HalfSpaceReflectionIntegral

/-! The radial potential contribution of a real compact odd core splits
exactly into twice its positive-half-space contribution. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem positiveHalfSpaceOddCore_potential_split
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x, (pekarUnitChoquardPotential x).re *
      (positiveHalfSpaceOddRealCore n φ x) ^ 2) =
      ∫ x in positiveNormalHalfSpace n,
        2 * (pekarUnitChoquardPotential x).re *
          (positiveHalfSpaceOddRealCore n φ x) ^ 2 := by
  let F := positiveHalfSpaceOddRealCore n φ
  have hF : Continuous F := (positiveHalfSpaceOddRealCore_smooth n φ).continuous
  have hc : Continuous (fun x => (pekarUnitChoquardPotential x).re * F x ^ 2) :=
    (Complex.continuous_re.comp pekarUnitChoquardPotential_continuous).mul (hF.pow 2)
  have hi : Integrable (fun x => (pekarUnitChoquardPotential x).re * F x ^ 2) volume :=
    hc.integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => (pekarUnitChoquardPotential x).re * F x ^ 2)
      have hs : HasCompactSupport (fun x => F x ^ 2) :=
        (positiveHalfSpaceOddRealCore_compact n φ).comp_left
          (g := fun v : ℝ => v ^ 2) (by norm_num)
      exact hs.mul_left)
  rw [integral_halfSpaceReflection_pair n hn 0 hi]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x _
  have hs : halfSpaceReflection n 0 x = normalReflection n x := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  have hV : (pekarUnitChoquardPotential (normalReflection n x)).re =
      (pekarUnitChoquardPotential x).re := by
    rw [pekarUnitChoquardPotential_radial_real,
      pekarUnitChoquardPotential_radial_real,
      (normalReflection n).norm_map]
  change (pekarUnitChoquardPotential x).re * F x ^ 2 +
    (pekarUnitChoquardPotential (halfSpaceReflection n 0 x)).re *
      F (halfSpaceReflection n 0 x) ^ 2 =
        2 * (pekarUnitChoquardPotential x).re * F x ^ 2
  dsimp only [F]
  rw [hs, hV, positiveHalfSpaceOddRealCore_odd]
  ring

end Spatial.Analysis
