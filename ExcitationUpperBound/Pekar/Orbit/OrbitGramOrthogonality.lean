import ExcitationUpperBound.Pekar.Orbit.OrbitRadialCovariance
import ExcitationUpperBound.Analysis.HalfSpaceReflection

/-! Off-diagonal L² Gram entries of the actual chosen orbit generators.
Spatial orthogonality follows from genuine orthogonal reflection pullback;
phase orthogonality uses the established reality of the weak coordinates. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma axis_reflection (i l : Fin 3) :
    normalReflection (momentumAxis i) (momentumAxis l) =
      if l = i then -momentumAxis l else momentumAxis l := by
  rw [normalReflection_apply _ (momentumAxis_norm i)]
  have hi : ⟪momentumAxis i, momentumAxis l⟫_ℝ = if l = i then 1 else 0 := by
    simp [momentumAxis, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [hi]
  by_cases h : l = i
  · subst l
    simp only [ite_true]
    module
  · simp [h]

lemma pekarCenteredMinimizer_gradient_inner_eq_zero {j k : Fin 3} (hjk : j ≠ k) :
    ⟪pekarCenteredMinimizer.val (sobolevFirstIndex j),
      pekarCenteredMinimizer.val (sobolevFirstIndex k)⟫_ℂ = 0 := by
  let U := normalReflection (momentumAxis j)
  have hj := pekarCenteredMinimizer_gradient_covariance U j
  have hk := pekarCenteredMinimizer_gradient_covariance U k
  have haj : U (momentumAxis j) = -momentumAxis j := by
    simp only [U, axis_reflection, ite_true]
  have hak : U (momentumAxis k) = momentumAxis k := by
    simp only [U, axis_reflection, Ne.symm hjk, ite_false]
  rw [haj] at hj
  rw [hak] at hk
  simp only [PiLp.neg_apply, momentumAxis, EuclideanSpace.single, PiLp.single_apply,
    neg_smul, ite_smul, one_smul, zero_smul, neg_zero,
    Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hj hk
  have hj' : orthogonalPullback U
      (pekarCenteredMinimizer.val (sobolevFirstIndex j)) =
        -pekarCenteredMinimizer.val (sobolevFirstIndex j) := neg_eq_iff_eq_neg.mp hj
  have he := (orthogonalPullback U).inner_map_map
    (pekarCenteredMinimizer.val (sobolevFirstIndex j))
    (pekarCenteredMinimizer.val (sobolevFirstIndex k))
  rw [hj', hk, inner_neg_left] at he
  linear_combination (-1 / 2 : ℂ) * he

private lemma real_coordinate_inner_im_eq_zero (β γ : SobolevMultiIndex 1) :
    (⟪pekarCenteredMinimizer.val β, pekarCenteredMinimizer.val γ⟫_ℂ).im = 0 := by
  have hi := integral_im (L2.integrable_inner (𝕜 := ℂ)
    (pekarCenteredMinimizer.val β) (pekarCenteredMinimizer.val γ))
  change (∫ x : Spatial.EuclideanSpace3,
    (⟪pekarCenteredMinimizer.val β x, pekarCenteredMinimizer.val γ x⟫_ℂ).im ∂volume) =
      (∫ x : Spatial.EuclideanSpace3,
        ⟪pekarCenteredMinimizer.val β x, pekarCenteredMinimizer.val γ x⟫_ℂ ∂volume).im at hi
  rw [L2.inner_def, ← hi]
  have hβ := SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer β
  have hγ := SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer γ
  calc
    _ = ∫ _x : Spatial.EuclideanSpace3, (0 : ℝ) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hβ, hγ] with x hx hy
      change (pekarCenteredMinimizer.val β x).im = 0 at hx
      change (pekarCenteredMinimizer.val γ x).im = 0 at hy
      simp [RCLike.inner_apply', Complex.mul_im, hx, hy]
    _ = 0 := integral_zero _ _

lemma pekarOrbitGenerator_phase_spatial_real_inner (j : Fin 3) :
    (⟪(pekarOrbitGenerator none).val (SobolevMultiIndex.zero 1),
      (pekarOrbitGenerator (some j)).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0 := by
  change (⟪Complex.I • pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
    (pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0
  rw [pekarOrbitSpatialGenerator_zeroth, inner_neg_right, inner_smul_left]
  simp [Complex.mul_re, real_coordinate_inner_im_eq_zero]

lemma pekarOrbitGenerator_spatial_inner_eq_zero {j k : Fin 3} (hjk : j ≠ k) :
    ⟪(pekarOrbitGenerator (some j)).val (SobolevMultiIndex.zero 1),
      (pekarOrbitGenerator (some k)).val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
  change ⟪(pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1),
    (pekarOrbitSpatialGenerator k).val (SobolevMultiIndex.zero 1)⟫_ℂ = 0
  rw [pekarOrbitSpatialGenerator_zeroth, pekarOrbitSpatialGenerator_zeroth,
    inner_neg_neg]
  exact pekarCenteredMinimizer_gradient_inner_eq_zero hjk

end Spatial.Analysis
