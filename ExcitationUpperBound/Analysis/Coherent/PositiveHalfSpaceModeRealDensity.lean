import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflection

/-! A real, smooth representative of the actual translation-mode Coulomb
cross-density, with the integrability inherited from the H¹ source. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def positiveHalfSpaceModeRealDensity (n : Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) : ℝ :=
  (pekarUnitChoquardRepresentative x).re *
    (positiveHalfSpaceModeRepresentative n x).re

lemma positiveHalfSpaceMode_crossDensity_ae (n : Spatial.EuclideanSpace3) :
    sobolevCrossDensity pekarUnitChoquard (positiveHalfSpaceModeSobolev n)
      =ᵐ[volume] positiveHalfSpaceModeRealDensity n := by
  filter_upwards [pekarUnitChoquard_zeroth_ae,
    positiveHalfSpaceModeSobolev_zeroth_ae n] with x hq hp
  unfold sobolevCrossDensity positiveHalfSpaceModeRealDensity
    positiveHalfSpaceModeRepresentative
  rw [hq, hp]
  rw [pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma positiveHalfSpaceModeRealDensity_memLp_one (n : Spatial.EuclideanSpace3) :
    MemLp (positiveHalfSpaceModeRealDensity n) 1 volume :=
  (memLp_congr_ae (positiveHalfSpaceMode_crossDensity_ae n)).mp
    (sobolevCrossDensity_memLp_one pekarUnitChoquard
      (positiveHalfSpaceModeSobolev n))

lemma positiveHalfSpaceModeRealDensity_memLp_three (n : Spatial.EuclideanSpace3) :
    MemLp (positiveHalfSpaceModeRealDensity n) 3 volume :=
  (memLp_congr_ae (positiveHalfSpaceMode_crossDensity_ae n)).mp
    (sobolevCrossDensity_memLp_three pekarUnitChoquard
      (positiveHalfSpaceModeSobolev n))

lemma positiveHalfSpaceModeRealDensity_odd (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (x : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeRealDensity n (normalReflection n x) =
      -positiveHalfSpaceModeRealDensity n x :=
  positiveHalfSpaceModeDensity_odd n hn x

end Spatial.Analysis
