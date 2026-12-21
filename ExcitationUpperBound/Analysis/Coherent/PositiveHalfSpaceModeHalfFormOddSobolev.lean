import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddCore
import ExcitationUpperBound.Analysis.Radial.OddSobolevNorm

/-! The smooth real odd core is represented in the original H¹ graph and
satisfies its literal Sobolev reflection identity. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def positiveHalfSpaceOddRealSobolev (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : SobolevRealWeakSpace 1 :=
  realCompactTestToSobolev (positiveHalfSpaceOddRealCore n φ)
    (positiveHalfSpaceOddRealCore_smooth n φ)
    (positiveHalfSpaceOddRealCore_compact n φ)

lemma positiveHalfSpaceOddRealSobolev_zeroth_ae
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => (positiveHalfSpaceOddRealCore n φ x : ℂ)) := by
  change (compactTestToSobolev 1
    (CompactSchwartzTest.ofRealFunction (positiveHalfSpaceOddRealCore n φ)
      (positiveHalfSpaceOddRealCore_smooth n φ)
      (positiveHalfSpaceOddRealCore_compact n φ))).val
        (SobolevMultiIndex.zero 1) =ᵐ[volume] _
  rw [compactTestToSobolev_zeroth]
  exact CompactSchwartzTest.toLp_ae 2 _

lemma positiveHalfSpaceOddRealSobolev_odd
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)) =
      -SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ) := by
  let g := SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)
  apply sobolevWeakSpace_zeroth_injective 1
  change (sobolevOrthogonalIsometry (normalReflection n) g).val
      (SobolevMultiIndex.zero 1) = (-g).val (SobolevMultiIndex.zero 1)
  rw [sobolevOrthogonalIsometry_zero]
  apply Lp.ext
  have hAE := positiveHalfSpaceOddRealSobolev_zeroth_ae n φ
  have ha := (measurePreserving_spatialOrthogonal (normalReflection n)).quasiMeasurePreserving.ae hAE
  filter_upwards [orthogonalPullback_ae (normalReflection n)
      (g.val (SobolevMultiIndex.zero 1)), ha, hAE,
      Lp.coeFn_neg (g.val (SobolevMultiIndex.zero 1))]
      with x hp hy hx hneg
  change _ = (-g.val (SobolevMultiIndex.zero 1)) x
  rw [hp, hy, hneg]
  simp only [Pi.neg_apply]
  rw [hx, positiveHalfSpaceOddRealCore_odd n φ x, Complex.ofReal_neg]

end Spatial.Analysis
