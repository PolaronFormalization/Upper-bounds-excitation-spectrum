import ExcitationUpperBound.Analysis.Coherent.ClassicalWeakLaplacian

/-! The actual classical equation implies the original compact-test weak
elliptic predicate. Compact support is required only of the test. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

def spatialClassicalLaplacian (P : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)

private lemma compactTest_second_product_integrable {P : Spatial.EuclideanSpace3 → ℂ}
    (hP : ContDiff ℝ ∞ P) (φ : CompactSchwartzTest) (j : Fin 3) :
    Integrable (fun x => star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) volume := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
  have hj : ContDiff ℝ ∞ (fun y => fderiv ℝ P y (momentumAxis j)) :=
    hd.clm_apply contDiff_const
  have hc : Continuous (fun x => fderiv ℝ
      (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) :=
    (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((CompactSchwartzTest.conj φ).val.continuous.mul hc).integrable_of_hasCompactSupport
    (CompactSchwartzTest.conj φ).property.mul_right

/-- A genuine ordinary smooth representative satisfying the pointwise PDE
supplies the actual L² weak equation. Neither derivatives in L² nor a weak
PDE are hidden among the assumptions. -/
theorem weakLaplacianEquation_of_classical (μ : ℝ) (u f : Spatial.OnePhonon)
    (P F : Spatial.EuclideanSpace3 → ℂ) (hP : ContDiff ℝ ∞ P)
    (hu : u =ᵐ[volume] P) (hf : f =ᵐ[volume] F)
    (hPDE : ∀ x, -spatialClassicalLaplacian P x + (μ : ℂ) * P x = F x) :
    WeakLaplacianEquation μ u f := by
  intro φ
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
  have hsecond (j : Fin 3) :
      (compactTestToSobolev 2 φ).val (SobolevMultiIndex.pureAxis 2 j) =
      CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j
        (CompactSchwartzTest.coordinateDerivative j φ)) := by
    change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.pureAxis 2 j) φ) = _
    rw [sobolevTestDerivative_pureAxis_two]
  have hI (j : Fin 3) : Integrable (fun x => star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) volume :=
    compactTest_second_product_integrable hP φ j
  have hI₀ : Integrable (fun x => star (φ.val x) * P x) volume :=
    ((CompactSchwartzTest.conj φ).val.continuous.mul hP.continuous).integrable_of_hasCompactSupport
      (CompactSchwartzTest.conj φ).property.mul_right
  have hsum : Integrable (fun x => ∑ j : Fin 3, star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) volume :=
    integrable_finsetSum Finset.univ (fun j _ => hI j)
  have hformula : (∫ x, star (φ.val x) * F x) =
      -(∑ j : Fin 3, ∫ x, star (φ.val x) * fderiv ℝ
        (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) +
        (μ : ℂ) * ∫ x, star (φ.val x) * P x := by
    have hfun : (fun x => star (φ.val x) * F x) =
        fun x => -(∑ j : Fin 3, star (φ.val x) * fderiv ℝ
          (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j)) +
          (μ : ℂ) * (star (φ.val x) * P x) := by
      funext x
      rw [← hPDE x]
      unfold spatialClassicalLaplacian
      rw [mul_add, mul_neg, Finset.mul_sum]
      ring
    rw [hfun]
    have hadd := integral_add hsum.neg (hI₀.const_mul (μ : ℂ))
    simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply] at hadd
    rw [hadd, integral_neg, integral_finsetSum Finset.univ (fun j _ => hI j), integral_const_mul]
  have hμ : (starRingEnd ℂ) (μ : ℂ) = (μ : ℂ) := Complex.conj_ofReal μ
  have ht : ⟪sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ), u⟫_ℂ =
      ⟪CompactSchwartzTest.toLp 2 φ, f⟫_ℂ := by
    rw [sobolevEllipticTestOperator_apply, inner_add_left, inner_neg_left, sum_inner,
      inner_smul_left, hμ, compactTestToSobolev_zeroth]
    simp_rw [hsecond, hinner]
    rw [hinnerF, hformula]
    simp_rw [compactTest_second_coordinate_ibp hP]
  have hconj := congrArg (star : ℂ → ℂ) ht
  have hl : star ⟪sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ), u⟫_ℂ =
      ⟪u, sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ)⟫_ℂ := inner_conj_symm _ _
  have hr : star ⟪CompactSchwartzTest.toLp 2 φ, f⟫_ℂ =
      ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ := inner_conj_symm _ _
  rw [hl, hr] at hconj
  exact hconj

end Spatial.Analysis
