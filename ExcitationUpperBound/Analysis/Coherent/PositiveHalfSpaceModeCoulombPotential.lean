import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeCoulombSplit

/-! Identification of the actual complex linearized Coulomb source with the
real reflected half-space integral of the positive mode. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceMode_coulomb_halfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb (positiveHalfSpaceModeSobolev n) x =
      ((∫ y in positiveNormalHalfSpace n,
        (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
          positiveHalfSpaceModeRealDensity n y : ℝ) : ℂ) := by
  have he : pekarUnitLinearizedCoulomb (positiveHalfSpaceModeSobolev n) x =
      coulombPotential (fun y => (positiveHalfSpaceModeRealDensity n y : ℂ)) x := by
    unfold pekarUnitLinearizedCoulomb coulombPotential
    apply integral_congr_ae
    filter_upwards [positiveHalfSpaceMode_crossDensity_ae n] with y hy
    rw [hy]
  rw [he, coulombPotential_ofReal,
    positiveHalfSpaceMode_realCoulomb_split n hn x]

end Spatial.Analysis
