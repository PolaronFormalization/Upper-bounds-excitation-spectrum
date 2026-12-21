import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealEquation
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundQuotientTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Real integration by parts for the compact Euler test f²/p, with all
integrals restricted to the actual open half-space. -/
noncomputable section
open Classical MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace Spatial.Analysis

private lemma integral_eq_halfSpace_of_zero_outside
    (n : Spatial.EuclideanSpace3) (F : Spatial.EuclideanSpace3 → ℝ)
    (hF : ∀ x, x ∉ positiveNormalHalfSpace n → F x = 0) :
    (∫ x, F x) = ∫ x in positiveNormalHalfSpace n, F x := by
  rw [← integral_indicator (isOpen_affinePositiveHalfSpace n 0).measurableSet]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hF x hx]

private lemma square_test_support_inside
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    tsupport (positiveHalfSpaceGroundSquareFunction n φ) ⊆
      positiveNormalHalfSpace n := by
  have hs := (positiveHalfSpaceGroundSquareTest n φ).property
  change tsupport (CompactSchwartzTest.ofRealFunction
    (positiveHalfSpaceGroundSquareFunction n φ)
    (positiveHalfSpaceGroundSquareFunction_smooth n φ)
    (positiveHalfSpaceGroundSquareFunction_compact n φ)).val ⊆
      positiveNormalHalfSpace n at hs
  rw [CompactSchwartzTest.tsupport_ofRealFunction] at hs
  exact hs

private lemma square_test_zero_outside
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) (hx : x ∉ positiveNormalHalfSpace n) :
    positiveHalfSpaceGroundSquareFunction n φ x = 0 := by
  exact image_eq_zero_of_notMem_tsupport
    (fun hs => hx (square_test_support_inside n φ hs))

private lemma square_test_derivative_zero_outside
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) (x : Spatial.EuclideanSpace3)
    (hx : x ∉ positiveNormalHalfSpace n) :
    fderiv ℝ (positiveHalfSpaceGroundSquareFunction n φ) x (momentumAxis j) = 0 := by
  have hnot : x ∉ tsupport (positiveHalfSpaceGroundSquareFunction n φ) :=
    fun hs => hx (square_test_support_inside n φ hs)
  have hz : positiveHalfSpaceGroundSquareFunction n φ =ᶠ[𝓝 x]
      (fun _ : Spatial.EuclideanSpace3 => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have he := hz.fderiv_eq (𝕜 := ℝ)
  have hd := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ =>
    L (momentumAxis j)) he
  simpa only [fderiv_const_apply, zero_apply] using hd

theorem positiveHalfSpaceGroundSquare_coordinate_ibp
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) :
    let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
      (positiveHalfSpaceModeRepresentative n x).re
    let q := positiveHalfSpaceGroundSquareFunction n φ
    (∫ x in positiveNormalHalfSpace n,
      q x * fderiv ℝ (fun y => fderiv ℝ p y (momentumAxis j)) x
        (momentumAxis j)) =
      -(∫ x in positiveNormalHalfSpace n,
        fderiv ℝ q x (momentumAxis j) * fderiv ℝ p x (momentumAxis j)) := by
  dsimp only
  let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (positiveHalfSpaceModeRepresentative n x).re
  let q := positiveHalfSpaceGroundSquareFunction n φ
  let D : Spatial.EuclideanSpace3 → ℝ := fun x => fderiv ℝ p x (momentumAxis j)
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  have hq : ContDiff ℝ ∞ q := positiveHalfSpaceGroundSquareFunction_smooth n φ
  have hD : ContDiff ℝ ∞ D :=
    ((contDiff_infty_iff_fderiv.mp hp).2).clm_apply contDiff_const
  have hqD : Continuous (fun x => fderiv ℝ q x (momentumAxis j)) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDD : Continuous (fun x => fderiv ℝ D x (momentumAxis j)) :=
    (hD.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqs : HasCompactSupport q := positiveHalfSpaceGroundSquareFunction_compact n φ
  have hi₁ : Integrable (fun x => fderiv ℝ q x (momentumAxis j) * D x) volume :=
    (hqD.mul hD.continuous).integrable_of_hasCompactSupport
      (hqs.fderiv_apply ℝ (momentumAxis j)).mul_right
  have hi₂ : Integrable (fun x => q x * fderiv ℝ D x (momentumAxis j)) volume :=
    (hq.continuous.mul hDD).integrable_of_hasCompactSupport hqs.mul_right
  have hi₀ : Integrable (fun x => q x * D x) volume :=
    (hq.continuous.mul hD.continuous).integrable_of_hasCompactSupport hqs.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (hq.differentiable (by simp)) x)
    (fun x _ => (hD.differentiable (by simp)) x)
  change (∫ x, q x * fderiv ℝ D x (momentumAxis j)) =
    -(∫ x, fderiv ℝ q x (momentumAxis j) * D x) at hibp
  rw [integral_eq_halfSpace_of_zero_outside n _
      (fun x hx => by
        have hqx : q x = 0 := square_test_zero_outside n φ x hx
        rw [hqx]
        ring),
    integral_eq_halfSpace_of_zero_outside n _
      (fun x hx => by
        have hqdx : fderiv ℝ q x (momentumAxis j) = 0 :=
          square_test_derivative_zero_outside n φ j x hx
        rw [hqdx]
        ring)] at hibp
  exact hibp

end Spatial.Analysis
