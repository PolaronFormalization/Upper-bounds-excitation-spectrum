import ExcitationUpperBound.Analysis.CompactDifferentiableSobolev
import ExcitationUpperBound.Analysis.WeakEllipticFourierCharacterization

/-! Compact-test integration by parts for ordinary smooth functions without
an artificial compact-support hypothesis on the function being tested. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

/-- Compact support of the test alone justifies the first integration by
parts, including every required product integrability premise. -/
lemma compactTest_coordinate_ibp {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (φ : CompactSchwartzTest) :
    (∫ x, star (φ.val x) * fderiv ℝ f x (momentumAxis j)) =
      -(∫ x, star ((CompactSchwartzTest.coordinateDerivative j φ).val x) * f x) := by
  let ψ := CompactSchwartzTest.conj φ
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (momentumAxis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => fderiv ℝ ψ.val x (momentumAxis j) * f x) volume :=
    (hcψ.mul hf.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (momentumAxis j)).mul_right)
  have hi₂ : Integrable (fun x => ψ.val x * fderiv ℝ f x (momentumAxis j)) volume :=
    (ψ.val.continuous.mul hcf).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi₀ : Integrable (fun x => ψ.val x * f x) volume :=
    (ψ.val.continuous.mul hf.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
  have hstar (x : Spatial.EuclideanSpace3) :
      fderiv ℝ ψ.val x (momentumAxis j) =
        star ((CompactSchwartzTest.coordinateDerivative j φ).val x) := by
    rw [CompactSchwartzTest.coordinateDerivative_apply]
    change fderiv ℝ (fun y => star (φ.val y)) x (momentumAxis j) = _
    exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : Spatial.EuclideanSpace3 → ℂ)) (x := x))
  change (∫ x, star (φ.val x) * fderiv ℝ f x (momentumAxis j)) =
    -(∫ x, fderiv ℝ ψ.val x (momentumAxis j) * f x) at hibp
  simp_rw [hstar] at hibp
  exact hibp

/-- Two compact-test integrations by parts transfer the actual second
coordinate derivative. The ordinary function need not be compact supported. -/
lemma compactTest_second_coordinate_ibp {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 3) (φ : CompactSchwartzTest) :
    (∫ x, star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ f y (momentumAxis j)) x (momentumAxis j)) =
      ∫ x, star ((CompactSchwartzTest.coordinateDerivative j
        (CompactSchwartzTest.coordinateDerivative j φ)).val x) * f x := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hdir : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hdf.clm_apply contDiff_const
  have h₁ := compactTest_coordinate_ibp (hf.of_le (by simp)) j
    (CompactSchwartzTest.coordinateDerivative j φ)
  have h₂ := compactTest_coordinate_ibp (hdir.of_le (by simp)) j φ
  linear_combination h₂ - h₁

end Spatial.Analysis
