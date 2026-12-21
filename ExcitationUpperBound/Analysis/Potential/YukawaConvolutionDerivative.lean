import ExcitationUpperBound.Pekar.Decay.ExponentialDerivativeDecay
import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionContinuity
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The differentiated Yukawa convolution for actual compact smooth sources,
proved from the verified weak derivative of the singular Yukawa kernel. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Convolution
namespace Spatial.Analysis

private def yukawaReflectedSourceTest (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) : CompactSchwartzTest :=
  CompactSchwartzTest.ofFunction (fun y => φ.val (x - y))
    ((φ.val.smooth (⊤ : ℕ∞)).comp (contDiff_const.sub contDiff_id))
    (φ.property.comp_homeomorph (Homeomorph.subLeft x))

private lemma yukawaReflectedSourceTest_derivative (φ : CompactSchwartzTest)
    (x y : Spatial.EuclideanSpace3) (j : Fin 3) :
    (CompactSchwartzTest.coordinateDerivative j (yukawaReflectedSourceTest φ x)).val y =
      -fderiv ℝ φ.val (x - y) (momentumAxis j) := by
  rw [CompactSchwartzTest.coordinateDerivative_apply]
  have hd : HasFDerivAt (fun a : Spatial.EuclideanSpace3 => φ.val (x - a))
      ((fderiv ℝ φ.val (x - y)).comp
        (0 - ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3)) y :=
    φ.val.differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (fun a => φ.val (x - a)) y (momentumAxis j) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- Integration by parts transfers the derivative onto the actual singular
Yukawa kernel for a compact smooth source, with the correct sign. -/
lemma integral_yukawa_mul_compactTest_derivative {μ : ℝ} (hμ : 0 < μ)
    (φ : CompactSchwartzTest) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (∫ y, yukawaKernel μ y • fderiv ℝ φ.val (x - y) (momentumAxis j)) =
      yukawaDirectionalConvolution μ j φ.val x := by
  have h := yukawaKernel_integration_by_parts hμ j (yukawaReflectedSourceTest φ x)
  have hf : (fun y => yukawaKernel μ y •
      (CompactSchwartzTest.coordinateDerivative j (yukawaReflectedSourceTest φ x)).val y) =
      (fun y => -(yukawaKernel μ y • fderiv ℝ φ.val (x - y) (momentumAxis j))) := by
    funext y
    rw [yukawaReflectedSourceTest_derivative, smul_neg]
  rw [hf, integral_neg] at h
  exact neg_injective h

/-- Actual classical derivative of the ordinary Yukawa convolution, first
for the canonical compact test source. -/
theorem fderiv_yukawaConvolution_compactTest {μ : ℝ} (hμ : 0 < μ)
    (φ : CompactSchwartzTest) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (yukawaConvolution μ φ.val) x (momentumAxis j) =
      yukawaDirectionalConvolution μ j φ.val x := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hY : LocallyIntegrable (yukawaKernel μ) (volume : Measure Spatial.EuclideanSpace3) :=
    (yukawaKernel_integrable hμ).locallyIntegrable
  have hφ : ContDiff ℝ 1 φ.val := φ.val.smooth 1
  have hd := φ.property.hasFDerivAt_convolution_right L hY hφ x
  have heq : (yukawaKernel μ ⋆[L, volume] φ.val) = yukawaConvolution μ φ.val := by
    funext a
    rw [convolution_eq_swap (L := L)]
    change (∫ y, yukawaKernel μ (a - y) • φ.val y) =
      ∫ y, (yukawaKernel μ (a - y) : ℂ) * φ.val y
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      change yukawaKernel μ (a - y) • φ.val y = (yukawaKernel μ (a - y) : ℂ) * φ.val y
      rw [Complex.real_smul])
  rw [← heq, hd.fderiv,
    convolution_precompR_apply L hY (φ.property.fderiv ℝ) (hφ.continuous_fderiv one_ne_zero)]
  change (∫ y, yukawaKernel μ y • fderiv ℝ φ.val (x - y) (momentumAxis j)) = _
  exact integral_yukawa_mul_compactTest_derivative hμ φ j x

end Spatial.Analysis
