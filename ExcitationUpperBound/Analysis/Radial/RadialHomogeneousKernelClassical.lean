import ExcitationUpperBound.Analysis.Coherent.ClassicalRealLaplacian
import ExcitationUpperBound.Analysis.CompactTestProfiles
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! A smooth ordinary representative satisfying the genuine L² weak
elliptic predicate satisfies its equation everywhere. Compact tests, twice
integration by parts, and the fundamental lemma supply the implication. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

/-- The converse of the classical-to-weak adapter for an already smooth
representative and a continuous source. Smoothness is explicit; no weak
regularity theorem is silently presumed. -/
theorem classicalLaplacian_eq_of_weak (μ : ℝ) (u f : Spatial.OnePhonon)
    (P F : Spatial.EuclideanSpace3 → ℂ) (hP : ContDiff ℝ ∞ P) (hF : Continuous F)
    (hu : u =ᵐ[volume] P) (hf : f =ᵐ[volume] F)
    (hw : WeakLaplacianEquation μ u f) :
    ∀ x, -spatialClassicalLaplacian P x + (μ : ℂ) * P x = F x := by
  let A : Spatial.EuclideanSpace3 → ℂ := fun x =>
    -spatialClassicalLaplacian P x + (μ : ℂ) * P x
  have hA : Continuous A := (spatialClassicalLaplacian_continuous hP).neg.add
    (continuous_const.mul hP.continuous)
  have htest (φ : CompactSchwartzTest) :
      (∫ x, star (φ.val x) * A x) = ∫ x, star (φ.val x) * F x := by
    have hinner (ψ : CompactSchwartzTest) :
        ⟪CompactSchwartzTest.toLp 2 ψ, u⟫_ℂ = ∫ x, star (ψ.val x) * P x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [CompactSchwartzTest.toLp_ae 2 ψ, hu] with x hx hy
      rw [hx, hy]
      exact RCLike.inner_apply' _ _
    have hinnerF : ⟪CompactSchwartzTest.toLp 2 φ, f⟫_ℂ =
        ∫ x, star (φ.val x) * F x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [CompactSchwartzTest.toLp_ae 2 φ, hf] with x hx hy
      rw [hx, hy]
      exact RCLike.inner_apply' _ _
    have hsecond (j : Fin 3) : (compactTestToSobolev 2 φ).val (SobolevMultiIndex.pureAxis 2 j) =
        CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j
          (CompactSchwartzTest.coordinateDerivative j φ)) := by
      change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.pureAxis 2 j) φ) = _
      rw [sobolevTestDerivative_pureAxis_two]
    have hc : ⟪sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ), u⟫_ℂ =
        ⟪CompactSchwartzTest.toLp 2 φ, f⟫_ℂ := by
      calc
        _ = star ⟪u, sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ)⟫_ℂ :=
          (inner_conj_symm _ _).symm
        _ = star ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ := congrArg star (hw φ)
        _ = _ := inner_conj_symm _ _
    have hμ : (starRingEnd ℂ) (μ : ℂ) = (μ : ℂ) := Complex.conj_ofReal μ
    rw [sobolevEllipticTestOperator_apply, inner_add_left, inner_neg_left, sum_inner,
      inner_smul_left, hμ, compactTestToSobolev_zeroth] at hc
    simp_rw [hsecond, hinner] at hc
    rw [hinnerF] at hc
    simp_rw [← compactTest_second_coordinate_ibp hP] at hc
    have hdf : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
    have hI (j : Fin 3) : Integrable (fun x => star (φ.val x) * fderiv ℝ
        (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) volume := by
      have hj : ContDiff ℝ ∞ (fun y => fderiv ℝ P y (momentumAxis j)) :=
        hdf.clm_apply contDiff_const
      have hd : Continuous (fun x => fderiv ℝ
          (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) :=
        (hj.continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((CompactSchwartzTest.conj φ).val.continuous.mul hd).integrable_of_hasCompactSupport
        (CompactSchwartzTest.conj φ).property.mul_right
    have hI₀ : Integrable (fun x => star (φ.val x) * P x) volume :=
      ((CompactSchwartzTest.conj φ).val.continuous.mul hP.continuous).integrable_of_hasCompactSupport
        (CompactSchwartzTest.conj φ).property.mul_right
    have hsum : Integrable (fun x => ∑ j : Fin 3, star (φ.val x) * fderiv ℝ
        (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) volume :=
      integrable_finsetSum Finset.univ (fun j _ => hI j)
    have hformula : (∫ x, star (φ.val x) * A x) =
        -(∑ j : Fin 3, ∫ x, star (φ.val x) * fderiv ℝ
          (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) +
          (μ : ℂ) * ∫ x, star (φ.val x) * P x := by
      have he : (fun x => star (φ.val x) * A x) =
          fun x => -(∑ j : Fin 3, star (φ.val x) * fderiv ℝ
            (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) +
            (μ : ℂ) * (star (φ.val x) * P x) := by
        funext x
        dsimp only [A, spatialClassicalLaplacian]
        rw [mul_add, mul_neg, Finset.mul_sum]
        ring
      rw [he]
      have hadd := integral_add hsum.neg (hI₀.const_mul (μ : ℂ))
      simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply] at hadd
      rw [hadd, integral_neg, integral_finsetSum Finset.univ (fun j _ => hI j), integral_const_mul]
    rw [hformula]
    exact hc
  have hae : A =ᵐ[volume] F := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (hA.locallyIntegrable (μ := volume)) (hF.locallyIntegrable (μ := volume))
    intro ψ hs hc
    let φ := CompactSchwartzTest.ofRealFunction ψ hs hc
    have he := htest φ
    simpa only [φ, CompactSchwartzTest.ofRealFunction_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.real_smul] using he
  exact fun x => congrFun (continuous_eq_of_ae_eq_volume hA hF hae) x

end Spatial.Analysis
