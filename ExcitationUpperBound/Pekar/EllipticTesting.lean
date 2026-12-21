import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevCompletion
import ExcitationUpperBound.Analysis.Sobolev.SobolevEllipticTesting

/-! The exact compact-test integration by parts needed to use the verified
Yukawa inverse for the Pekar Euler equation. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma sobolevGradient_compactTest_inner (u : SobolevWeakSpace 1) (φ : CompactSchwartzTest) :
    ⟪sobolevGradientCLM u, sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℂ =
      -(∑ j : Fin 3, ⟪u.val (SobolevMultiIndex.zero 1), CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.coordinateDerivative j φ))⟫_ℂ) := by
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [sobolevGradientCLM_apply, sobolevGradientCLM_apply, compactTestToSobolev_first_coordinate]
  have ht := sobolevWeakSpace_adjacent_identity u (SobolevMultiIndex.zero 1) j
    (by simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero])
    (CompactSchwartzTest.coordinateDerivative j φ)
  change ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
    u.val (sobolevFirstIndex j)⟫_ℂ = -⟪CompactSchwartzTest.toLp 2
      (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.coordinateDerivative j φ)),
      u.val (SobolevMultiIndex.zero 1)⟫_ℂ at ht
  have hc := congrArg (star : ℂ → ℂ) ht
  have hleft : star ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
      u.val (sobolevFirstIndex j)⟫_ℂ =
      ⟪u.val (sobolevFirstIndex j),
        CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)⟫_ℂ :=
    inner_conj_symm _ _
  have hright : star ⟪CompactSchwartzTest.toLp 2
      (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.coordinateDerivative j φ)),
      u.val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ⟪u.val (SobolevMultiIndex.zero 1), CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.coordinateDerivative j φ))⟫_ℂ :=
    inner_conj_symm _ _
  rw [hleft, star_neg, hright] at hc
  exact hc

/-- A genuine gradient weak identity is the already verified compact-test
Laplacian predicate; the Sobolev graph supplies every integration by parts. -/
theorem weakLaplacianEquation_of_sobolev_gradient
    (μ : ℝ) (u : SobolevWeakSpace 1) (f : Spatial.OnePhonon)
    (hf : ∀ φ : CompactSchwartzTest,
      ⟪sobolevGradientCLM u, sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℂ +
        (μ : ℂ) * ⟪u.val (SobolevMultiIndex.zero 1), CompactSchwartzTest.toLp 2 φ⟫_ℂ =
        ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ) :
    WeakLaplacianEquation μ (u.val (SobolevMultiIndex.zero 1)) f := by
  intro φ
  have hsecond (j : Fin 3) : (compactTestToSobolev 2 φ).val (SobolevMultiIndex.pureAxis 2 j) =
      CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.coordinateDerivative j φ)) := by
    change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.pureAxis 2 j) φ) = _
    rw [sobolevTestDerivative_pureAxis_two]
  rw [sobolevEllipticTestOperator_apply, inner_add_right, inner_neg_right, inner_sum,
    inner_smul_right, compactTestToSobolev_zeroth]
  simp_rw [hsecond]
  rw [← sobolevGradient_compactTest_inner]
  exact hf φ

end Spatial.Analysis
