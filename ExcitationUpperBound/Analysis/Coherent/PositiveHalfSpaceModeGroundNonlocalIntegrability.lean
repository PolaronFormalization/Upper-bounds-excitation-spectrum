import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundSymmetry
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddCore
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundInside
import ExcitationUpperBound.Pekar.PolarizationQuadrants

/-! Absolute integrability of the actual compact nonlocal half-space form,
obtained from the audited four-quadrant Coulomb integrability theorem. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_compact_nonlocal_integrable
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    IntegrableOn (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      positiveHalfSpaceModeKernel n t.1 t.2 *
        (φ.val.val t.1).re * (φ.val.val t.2).re)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let ρ := positiveHalfSpaceOddCoreDensity n φ
  have hi : IntegrableOn (pekarCoulombQuadrantIntegrand n 0 ρ)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    (integrable_pekarCoulombQuadrantIntegrand n 0
      (positiveHalfSpaceOddCoreDensity_memLp_one n φ)
      (positiveHalfSpaceOddCoreDensity_memLp_three n φ)).integrableOn
  apply hi.congr
  filter_upwards [ae_restrict_mem
    ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
      (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
  have hoddx := positiveHalfSpaceOddCoreDensity_odd n hn φ t.1
  have hoddy := positiveHalfSpaceOddCoreDensity_odd n hn φ t.2
  have hfx := positiveHalfSpaceOddRealCore_eq_inside n hn φ ht.1
  have hfy := positiveHalfSpaceOddRealCore_eq_inside n hn φ ht.2
  have hs (y : Spatial.EuclideanSpace3) :
      halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  dsimp only [pekarCoulombQuadrantIntegrand, ρ]
  rw [hoddx, hoddy, hs]
  dsimp only [positiveHalfSpaceOddCoreDensity, positiveHalfSpaceModeKernel]
  rw [hfx, hfy,
    pekarUnitChoquardRepresentative_radial_profile,
    pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.ofReal_re]
  ring

end Spatial.Analysis
