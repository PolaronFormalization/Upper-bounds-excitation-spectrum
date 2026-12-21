import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRatioTest

/-! The glued quotient is exactly the compact trial f=pz, while the
canonical Euler test is the previously constructed f²/p test. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma halfMode_real_smooth (n : Spatial.EuclideanSpace3) :
    ContDiff ℝ ∞ (fun x => (positiveHalfSpaceModeRepresentative n x).re) :=
  Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)

def positiveHalfSpaceRealCoreTest (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (fun x => (φ.val.val x).re)
    (Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞)))
    (φ.val.property.comp_left (g := Complex.re) (by simp))

theorem positiveHalfSpaceGroundProduct_eq_realCore
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    CompactSchwartzTest.groundStateProduct
      (fun x => (positiveHalfSpaceModeRepresentative n x).re)
      (halfMode_real_smooth n) (positiveHalfSpaceGroundRatioTest n φ).val =
        positiveHalfSpaceRealCoreTest n φ := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [CompactSchwartzTest.groundStateProduct_apply,
    positiveHalfSpaceGroundRatioTest_apply]
  change (positiveHalfSpaceModeRepresentative n x).re •
      (positiveHalfSpaceGroundRatioFunction n φ x : ℂ) =
        ((φ.val.val x).re : ℂ)
  rw [Complex.real_smul]
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hp : (positiveHalfSpaceModeRepresentative n x).re ≠ 0 :=
      (positiveHalfSpaceModeRepresentative_pos n hx).ne'
    simp only [positiveHalfSpaceGroundRatioFunction, if_pos hx, ← Complex.ofReal_mul]
    congr 1
    field_simp [hp]
  · have hf : φ.val.val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (φ.property hs))
    simp only [positiveHalfSpaceGroundRatioFunction, if_neg hx, Complex.ofReal_zero,
      mul_zero, hf, Complex.zero_re]

theorem positiveHalfSpaceGroundEuler_eq_squareTest
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    CompactSchwartzTest.groundStateEulerTest
      (fun x => (positiveHalfSpaceModeRepresentative n x).re)
      (halfMode_real_smooth n) (positiveHalfSpaceGroundRatioTest n φ).val =
        (positiveHalfSpaceGroundSquareTest n φ).val := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [CompactSchwartzTest.groundStateEulerTest_apply]
  change (((positiveHalfSpaceModeRepresentative n x).re *
      ‖(positiveHalfSpaceGroundRatioTest n φ).val.val x‖ ^ 2 : ℝ) : ℂ) =
        (positiveHalfSpaceGroundSquareFunction n φ x : ℂ)
  rw [positiveHalfSpaceGroundRatioTest_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hp : (positiveHalfSpaceModeRepresentative n x).re ≠ 0 :=
      (positiveHalfSpaceModeRepresentative_pos n hx).ne'
    simp only [positiveHalfSpaceGroundRatioFunction,
      positiveHalfSpaceGroundSquareFunction, if_pos hx]
    congr 1
    field_simp [hp]
  · simp only [positiveHalfSpaceGroundRatioFunction,
      positiveHalfSpaceGroundSquareFunction, if_neg hx, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      Complex.ofReal_zero]

end Spatial.Analysis
