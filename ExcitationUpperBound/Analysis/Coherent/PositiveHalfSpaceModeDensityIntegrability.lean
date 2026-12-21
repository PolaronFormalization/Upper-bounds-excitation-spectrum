import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeDensity
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeRegularity
import ExcitationUpperBound.Pekar.HighOrderDensityIdentification

/-! The differentiated square density is the genuine H¹ cross-density.
Its L¹ and L³ hypotheses for Coulomb differentiation are conclusions. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma unitChoquardSquareDensity_density_ae :
    unitChoquardSquareDensity.val (SobolevMultiIndex.zero 3) =ᵐ[volume]
      (fun x => (sobolevCoulombDensity pekarUnitChoquard x : ℂ)) := by
  apply sobolevProduct_square_eq_coulombDensity (by norm_num)
    pekarUnitChoquard (pekarUnitChoquardOrder 3) (pekarUnitChoquardOrder_zero 3)
  filter_upwards [pekarUnitChoquard_zeroth_ae] with x hx
  rw [hx]
  exact pekarUnitChoquardRepresentative_im x

lemma unitChoquardSquareDensity_integrable :
    Integrable (unitChoquardSquareDensity.val (SobolevMultiIndex.zero 3)) volume := by
  apply memLp_one_iff_integrable.mp
  exact (memLp_congr_ae unitChoquardSquareDensity_density_ae).mpr
    (sobolevCoulombDensity_memLp_one pekarUnitChoquard).ofReal

lemma unitChoquardSquareDensity_memLp_three :
    MemLp (unitChoquardSquareDensity.val (SobolevMultiIndex.zero 3)) 3 volume :=
  (memLp_congr_ae unitChoquardSquareDensity_density_ae).mpr
    (sobolevCoulombDensity_memLp_three pekarUnitChoquard).ofReal

lemma unitChoquardSquareDensity_first_cross_ae (j : Fin 3) :
    unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j) =ᵐ[volume]
      (fun x => (-2 : ℂ) * (sobolevCrossDensity pekarUnitChoquard
        (positiveHalfSpaceModeSobolev (momentumAxis j)) x : ℂ)) := by
  filter_upwards [unitChoquardSquareDensity_first_ae j,
    pekarUnitChoquard_zeroth_ae,
    positiveHalfSpaceModeSobolev_zeroth_ae (momentumAxis j)] with x hd hq hp
  rw [hd]
  unfold sobolevCrossDensity
  rw [hq, hp]
  have hs : star (pekarUnitChoquardRepresentative x) = pekarUnitChoquardRepresentative x := by
    apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
      pekarUnitChoquardRepresentative_im, neg_zero]
  have hi : (pekarUnitChoquardRepresentative x *
      positiveHalfSpaceModeRepresentative (momentumAxis j) x).im = 0 := by
    simp only [Complex.mul_im, pekarUnitChoquardRepresentative_im,
      positiveHalfSpaceModeRepresentative_im, mul_zero, zero_mul, add_zero]
  have hc : (((pekarUnitChoquardRepresentative x *
      positiveHalfSpaceModeRepresentative (momentumAxis j) x).re : ℝ) : ℂ) =
      pekarUnitChoquardRepresentative x * positiveHalfSpaceModeRepresentative (momentumAxis j) x := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hi.symm
  rw [hs]
  change (2 : ℂ) * pekarUnitChoquardRepresentative x *
      fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) =
    (-2 : ℂ) * ((pekarUnitChoquardRepresentative x *
      positiveHalfSpaceModeRepresentative (momentumAxis j) x).re : ℂ)
  rw [hc]
  unfold positiveHalfSpaceModeRepresentative
  ring

lemma unitChoquardSquareDensity_first_integrable (j : Fin 3) :
    Integrable (unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j)) volume := by
  apply memLp_one_iff_integrable.mp
  exact (memLp_congr_ae (unitChoquardSquareDensity_first_cross_ae j)).mpr
    ((sobolevCrossDensity_memLp_one pekarUnitChoquard
      (positiveHalfSpaceModeSobolev (momentumAxis j))).ofReal.const_mul (-2 : ℂ))

lemma unitChoquardSquareDensity_first_memLp_three (j : Fin 3) :
    MemLp (unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j)) 3 volume :=
  (memLp_congr_ae (unitChoquardSquareDensity_first_cross_ae j)).mpr
    ((sobolevCrossDensity_memLp_three pekarUnitChoquard
      (positiveHalfSpaceModeSobolev (momentumAxis j))).ofReal.const_mul (-2 : ℂ))

end Spatial.Analysis
