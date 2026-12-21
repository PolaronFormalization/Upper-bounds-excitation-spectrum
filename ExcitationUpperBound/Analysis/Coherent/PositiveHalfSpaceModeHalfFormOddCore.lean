import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormCoulomb
import ExcitationUpperBound.Analysis.CompactHalfSpaceOddExtension
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelRealTests

/-! The actual smooth real odd extension of an interior half-space core and
its Q-weighted signed Coulomb density. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

def positiveHalfSpaceOddRealCore (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) : ℝ :=
  ((compactHalfSpaceOddExtension n φ).val x).re

lemma positiveHalfSpaceOddRealCore_smooth (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    ContDiff ℝ ∞ (positiveHalfSpaceOddRealCore n φ) :=
  Complex.reCLM.contDiff.comp ((compactHalfSpaceOddExtension n φ).val.smooth (⊤ : ℕ∞))

lemma positiveHalfSpaceOddRealCore_compact (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    HasCompactSupport (positiveHalfSpaceOddRealCore n φ) :=
  (compactHalfSpaceOddExtension n φ).property.comp_left (g := Complex.re) (by simp)

lemma positiveHalfSpaceOddRealCore_odd (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) :
    positiveHalfSpaceOddRealCore n (φ) (normalReflection n x) =
      -positiveHalfSpaceOddRealCore n φ x := by
  unfold positiveHalfSpaceOddRealCore
  rw [compactHalfSpaceOddExtension_odd n φ x, Complex.neg_re]

def positiveHalfSpaceOddCoreDensity (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) : ℝ :=
  (pekarUnitChoquardRepresentative x).re * positiveHalfSpaceOddRealCore n φ x

lemma positiveHalfSpaceOddCoreDensity_odd (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) :
    positiveHalfSpaceOddCoreDensity n φ (halfSpaceReflection n 0 x) =
      -positiveHalfSpaceOddCoreDensity n φ x := by
  have hs : halfSpaceReflection n 0 x = normalReflection n x := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  have hQ : (pekarUnitChoquardRepresentative (normalReflection n x)).re =
      (pekarUnitChoquardRepresentative x).re := by
    rw [pekarUnitChoquardRepresentative_radial_profile,
      pekarUnitChoquardRepresentative_radial_profile,
      (normalReflection n).norm_map]
  unfold positiveHalfSpaceOddCoreDensity
  rw [hs, hQ, positiveHalfSpaceOddRealCore_odd]
  ring

lemma positiveHalfSpaceOddCoreDensity_memLp_one (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    MemLp (positiveHalfSpaceOddCoreDensity n φ) 1 volume := by
  have hc : Continuous (positiveHalfSpaceOddCoreDensity n φ) :=
    (Complex.continuous_re.comp pekarUnitChoquardRepresentative_contDiff.continuous).mul
      (positiveHalfSpaceOddRealCore_smooth n φ).continuous
  exact hc.memLp_of_hasCompactSupport
    (positiveHalfSpaceOddRealCore_compact n φ).mul_left

lemma positiveHalfSpaceOddCoreDensity_memLp_three (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    MemLp (positiveHalfSpaceOddCoreDensity n φ) 3 volume := by
  have hc : Continuous (positiveHalfSpaceOddCoreDensity n φ) :=
    (Complex.continuous_re.comp pekarUnitChoquardRepresentative_contDiff.continuous).mul
      (positiveHalfSpaceOddRealCore_smooth n φ).continuous
  exact hc.memLp_of_hasCompactSupport
    (positiveHalfSpaceOddRealCore_compact n φ).mul_left

end Spatial.Analysis
