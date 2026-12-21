import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeKernel

/-! Pointwise reflection parity of the smooth positive mode and its real
Q-weighted Coulomb density. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem positiveHalfSpaceModeRepresentative_odd
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeRepresentative n (normalReflection n x) =
      -positiveHalfSpaceModeRepresentative n x := by
  have hae : (fun y => positiveHalfSpaceModeRepresentative n (normalReflection n y))
      =ᵐ[volume] (fun y => -positiveHalfSpaceModeRepresentative n y) := by
    have hne : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with y hy
    have hsy : normalReflection n y ≠ 0 := by
      intro hz
      have hnorm := congrArg (fun z : Spatial.EuclideanSpace3 => ‖z‖) hz
      rw [(normalReflection n).norm_map] at hnorm
      exact hy (norm_eq_zero.mp (by simpa only [norm_zero] using hnorm))
    change -fderiv ℝ pekarUnitChoquardRepresentative
      (normalReflection n y) n = -(-fderiv ℝ pekarUnitChoquardRepresentative y n)
    rw [← positiveHalfSpaceModeProfile_eq_neg_derivative n hsy,
      ← positiveHalfSpaceModeProfile_eq_neg_derivative n hy,
      positiveHalfSpaceModeProfile_odd n hn, Complex.ofReal_neg]
  exact congrFun (continuous_eq_of_ae_eq_volume
    ((positiveHalfSpaceModeRepresentative_contDiff n).continuous.comp
      (normalReflection n).continuous)
    (positiveHalfSpaceModeRepresentative_contDiff n).continuous.neg hae) x

theorem positiveHalfSpaceModeDensity_odd
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) :
    (pekarUnitChoquardRepresentative (normalReflection n x)).re *
        (positiveHalfSpaceModeRepresentative n (normalReflection n x)).re =
      -((pekarUnitChoquardRepresentative x).re *
        (positiveHalfSpaceModeRepresentative n x).re) := by
  have hQ : pekarUnitChoquardRepresentative (normalReflection n x) =
      pekarUnitChoquardRepresentative x := by
    rw [pekarUnitChoquardRepresentative_radial_profile,
      pekarUnitChoquardRepresentative_radial_profile,
      (normalReflection n).norm_map]
  rw [hQ, positiveHalfSpaceModeRepresentative_odd n hn x, Complex.neg_re]
  ring

end Spatial.Analysis
