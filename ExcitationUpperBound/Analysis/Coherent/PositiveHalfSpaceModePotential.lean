import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeDensityIntegrability
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeCoulombDerivative
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWeakRegularity

/-! The actual differentiated Coulomb potential, with its exact translation
mode sign and coefficient. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma unitChoquardSquareDensity_potential :
    coulombPotential (unitChoquardSquareDensity.val (SobolevMultiIndex.zero 3)) =
      pekarUnitChoquardPotential := by
  funext x
  unfold pekarUnitChoquardPotential coulombPotential
  apply integral_congr_ae
  filter_upwards [unitChoquardSquareDensity_zeroth_ae] with y hy
  apply congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z)
  rw [hy, pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pekarUnitChoquardRadialProfile_pos _), Complex.ofReal_pow, pow_two]

lemma pekarUnitChoquardPotential_directional_axis (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    fderiv ℝ pekarUnitChoquardPotential x (momentumAxis j) =
      (-2 : ℂ) * pekarUnitLinearizedCoulomb
        (positiveHalfSpaceModeSobolev (momentumAxis j)) x := by
  have hword : (unitChoquardSquareFirstIndex j).word = [j] := by
    fin_cases j <;> simp [unitChoquardSquareFirstIndex, SobolevMultiIndex.word,
      SobolevMultiIndex.increment, SobolevMultiIndex.zero]
  have he := coulombPotential_coordinate_eq_coordinatePotential unitChoquardSquareDensity
    (unitChoquardSquareFirstIndex j) unitChoquardSquareDensity_integrable
    unitChoquardSquareDensity_memLp_three (unitChoquardSquareDensity_first_integrable j)
    (unitChoquardSquareDensity_first_memLp_three j)
  rw [unitChoquardSquareDensity_potential, hword] at he
  have hx := congrFun he x
  change fderiv ℝ pekarUnitChoquardPotential x (momentumAxis j) =
    coulombPotential (unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j)) x at hx
  rw [hx]
  unfold pekarUnitLinearizedCoulomb coulombPotential
  have hI : (∫ y, (‖x-y‖⁻¹ : ℂ) *
      unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j) y) =
      ∫ y, (-2 : ℂ) * ((‖x-y‖⁻¹ : ℂ) *
        (sobolevCrossDensity pekarUnitChoquard
          (positiveHalfSpaceModeSobolev (momentumAxis j)) y : ℂ)) := by
    apply integral_congr_ae
    filter_upwards [unitChoquardSquareDensity_first_cross_ae j] with y hy
    rw [hy]
    ring
  rw [hI, integral_const_mul]

end Spatial.Analysis
