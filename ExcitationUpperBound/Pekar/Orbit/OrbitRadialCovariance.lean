import ExcitationUpperBound.Pekar.Orbit.OrbitGenerators
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrthogonalIsometry
import ExcitationUpperBound.Pekar.Minimizers.CenteredReferenceProperties

/-! Radial covariance of the chosen electron and equality of the three
original L² derivative norms. All pullbacks act on the original graph. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma pekarCenteredMinimizer_orthogonal_zeroth
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    orthogonalPullback U (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) =
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) := by
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    pekarCenteredRepresentative_ae
  filter_upwards [orthogonalPullback_ae U
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)), hp,
    pekarCenteredRepresentative_ae] with x ht hx hy
  rw [ht, hx, hy]
  exact pekarCenteredRepresentative_radial (U x) x (U.norm_map x)

lemma pekarCenteredMinimizer_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    sobolevOrthogonalPullback U pekarCenteredMinimizer = pekarCenteredMinimizer := by
  apply sobolevWeakSpace_zeroth_injective 1
  change (sobolevOrthogonalPullback U pekarCenteredMinimizer).val
    (SobolevMultiIndex.zero 1) = pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
  rw [sobolevOrthogonalPullback_zero, pekarCenteredMinimizer_orthogonal_zeroth]

/-- The actual derivative coordinates satisfy the exact orthogonal chain rule. -/
lemma pekarCenteredMinimizer_gradient_covariance
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (j : Fin 3) :
    (∑ k : Fin 3, (U (momentumAxis j)) k • orthogonalPullback U
      (pekarCenteredMinimizer.val (sobolevFirstIndex k))) =
        pekarCenteredMinimizer.val (sobolevFirstIndex j) := by
  have he := congrArg (fun g : SobolevWeakSpace 1 => g.val (sobolevFirstIndex j))
    (pekarCenteredMinimizer_orthogonal U)
  change sobolevOrderOneCoordinates _ _ (sobolevFirstIndex j) = _ at he
  rw [sobolevOrderOneCoordinates_first] at he
  exact he

lemma pekarCenteredMinimizer_gradient_norm_eq (j k : Fin 3) :
    ‖pekarCenteredMinimizer.val (sobolevFirstIndex j)‖ =
      ‖pekarCenteredMinimizer.val (sobolevFirstIndex k)‖ := by
  classical
  let U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j k)
  have haxis : U (momentumAxis j) = momentumAxis k := by
    simpa only [U, momentumAxis, Equiv.swap_apply_left] using
      EuclideanSpace.piLpCongrLeft_single (Equiv.swap j k) j (1 : ℝ)
  have he := pekarCenteredMinimizer_gradient_covariance U j
  rw [haxis] at he
  simp only [momentumAxis, EuclideanSpace.single, PiLp.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at he
  have hn := congrArg norm he
  rw [(orthogonalPullback U).norm_map] at hn
  exact hn.symm

/-- Each spatial generator has precisely one third of the kinetic energy. -/
lemma pekarOrbitSpatialGenerator_norm_sq (j : Fin 3) :
    ‖(pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)‖ ^ 2 =
      sobolevGradientNorm pekarCenteredMinimizer ^ 2 / 3 := by
  rw [pekarOrbitSpatialGenerator_zeroth, norm_neg]
  have hs : sobolevGradientNorm pekarCenteredMinimizer ^ 2 =
      ∑ k : Fin 3, ‖pekarCenteredMinimizer.val (sobolevFirstIndex k)‖ ^ 2 := by
    unfold sobolevGradientNorm
    exact Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have he : (∑ k : Fin 3, ‖pekarCenteredMinimizer.val (sobolevFirstIndex k)‖ ^ 2) =
      3 * ‖pekarCenteredMinimizer.val (sobolevFirstIndex j)‖ ^ 2 := by
    simp_rw [pekarCenteredMinimizer_gradient_norm_eq _ j]
    simp
  rw [he] at hs
  linarith

end Spatial.Analysis
