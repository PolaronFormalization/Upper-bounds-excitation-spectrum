import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeDomain

/-! Smoothness and reality of the literal directional translation mode.
The original H¹ representative remains the one already constructed. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

def positiveHalfSpaceModeRepresentative (n : Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  -fderiv ℝ pekarUnitChoquardRepresentative x n

lemma positiveHalfSpaceModeRepresentative_contDiff (n : Spatial.EuclideanSpace3) :
    ContDiff ℝ ∞ (positiveHalfSpaceModeRepresentative n) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ pekarUnitChoquardRepresentative) :=
    (contDiff_infty_iff_fderiv.mp pekarUnitChoquardRepresentative_contDiff).2
  exact (hd.clm_apply contDiff_const).neg

lemma positiveHalfSpaceModeRepresentative_im (n x : Spatial.EuclideanSpace3) :
    (positiveHalfSpaceModeRepresentative n x).im = 0 := by
  have hae : (fun y => (positiveHalfSpaceModeRepresentative n y).im) =ᵐ[volume]
      (fun _ => (0 : ℝ)) := by
    have hne : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with y hy
    change (-fderiv ℝ pekarUnitChoquardRepresentative y n).im = 0
    rw [← positiveHalfSpaceModeProfile_eq_neg_derivative n hy, Complex.ofReal_im]
  exact congrFun (continuous_eq_of_ae_eq_volume
    (Complex.continuous_im.comp (positiveHalfSpaceModeRepresentative_contDiff n).continuous)
    continuous_const hae) x

lemma positiveHalfSpaceModeSobolev_ae_real (n : Spatial.EuclideanSpace3) :
    ∀ᵐ x ∂volume, ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1) x).im = 0 := by
  filter_upwards [positiveHalfSpaceModeSobolev_zeroth_ae n] with x hx
  rw [hx]
  exact positiveHalfSpaceModeRepresentative_im n x

lemma positiveHalfSpaceModeRepresentative_pos (n : Spatial.EuclideanSpace3)
    {x : Spatial.EuclideanSpace3} (hx : x ∈ positiveNormalHalfSpace n) :
    0 < (positiveHalfSpaceModeRepresentative n x).re :=
  pekarUnitChoquard_neg_directional_pos n hx

end Spatial.Analysis
