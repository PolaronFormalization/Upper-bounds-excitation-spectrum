import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormCoordinates
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormNonlocal

/-! Exact real Coulomb source of the compact odd H¹ core. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma positiveHalfSpaceOddRealSobolev_crossDensity_ae
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    sobolevCrossDensity pekarUnitChoquard
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ))
      =ᵐ[volume] positiveHalfSpaceOddCoreDensity n φ := by
  filter_upwards [pekarUnitChoquard_zeroth_ae,
    positiveHalfSpaceOddRealSobolev_zeroth_ae n φ] with x hq hf
  unfold sobolevCrossDensity positiveHalfSpaceOddCoreDensity
  rw [hq, hf, pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem positiveHalfSpaceOddRealSobolev_coulomb_real
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)) x =
      ((∫ y, ‖x - y‖⁻¹ * positiveHalfSpaceOddCoreDensity n φ y : ℝ) : ℂ) := by
  have he : pekarUnitLinearizedCoulomb
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)) x =
      coulombPotential (fun y => (positiveHalfSpaceOddCoreDensity n φ y : ℂ)) x := by
    unfold pekarUnitLinearizedCoulomb coulombPotential
    apply integral_congr_ae
    filter_upwards [positiveHalfSpaceOddRealSobolev_crossDensity_ae n φ] with y hy
    rw [hy]
  rw [he, coulombPotential_ofReal]

end Spatial.Analysis
