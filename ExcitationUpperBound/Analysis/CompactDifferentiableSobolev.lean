import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual compactly supported C¹ functions embedded in the existing weak H¹
graph. The coordinate representatives are their genuine Fréchet derivatives;
conjugated compact tests implement the conjugate-first complex inner product. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma compactDifferentiable_memLp_two {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : MemLp f 2 volume :=
  hf.continuous.memLp_of_hasCompactSupport hs

lemma compactDifferentiable_coordinate_memLp_two {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ f x (momentumAxis j)) 2 volume := by
  have hc : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ (momentumAxis j))

/-- The ordinary integration-by-parts identity supplies the actual weak H¹ equations. -/
theorem compactDifferentiable_weakDerivative_inner {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ,
      (compactDifferentiable_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (momentumAxis j))⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
        (compactDifferentiable_memLp_two hf hs).toLp f⟫_ℂ := by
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
      fderiv ℝ ψ.val x (momentumAxis j) = star (fderiv ℝ φ.val x (momentumAxis j)) := by
    change fderiv ℝ (fun y => star (φ.val y)) x (momentumAxis j) = _
    exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : Spatial.EuclideanSpace3 → ℂ)) (x := x))
  have hleft : ⟪CompactSchwartzTest.toLp 2 φ,
      (compactDifferentiable_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (momentumAxis j))⟫_ℂ =
        ∫ x, ψ.val x * fderiv ℝ f x (momentumAxis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 φ,
      (compactDifferentiable_coordinate_memLp_two hf hs j).coeFn_toLp] with x hφ hd
    rw [hφ, hd]
    exact RCLike.inner_apply' _ _
  have hright : ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
      (compactDifferentiable_memLp_two hf hs).toLp f⟫_ℂ =
        ∫ x, fderiv ℝ ψ.val x (momentumAxis j) * f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ),
      (compactDifferentiable_memLp_two hf hs).coeFn_toLp] with x hφ hd
    rw [hφ, hd, hstar]
    exact RCLike.inner_apply' _ _
  rw [hleft, hright]
  exact hibp

/-- Canonical embedding of a compact C¹ function into the actual weak graph. -/
def compactDifferentiableToSobolev {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives
    ((compactDifferentiable_memLp_two hf hs).toLp f)
    (fun j => (compactDifferentiable_coordinate_memLp_two hf hs j).toLp
      (fun x => fderiv ℝ f x (momentumAxis j)))
    (compactDifferentiable_weakDerivative_inner hf hs)

@[simp] lemma compactDifferentiableToSobolev_zeroth {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (compactDifferentiableToSobolev hf hs).val (SobolevMultiIndex.zero 1) =
      (compactDifferentiable_memLp_two hf hs).toLp f :=
  sobolevOrderOneCoordinates_zero _ _

@[simp] lemma compactDifferentiableToSobolev_first {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) :
    (compactDifferentiableToSobolev hf hs).val (sobolevFirstIndex j) =
      (compactDifferentiable_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (momentumAxis j)) :=
  sobolevOrderOneCoordinates_first _ _ _

end Spatial.Analysis
