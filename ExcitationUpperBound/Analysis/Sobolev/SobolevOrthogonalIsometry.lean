import ExcitationUpperBound.Analysis.Sobolev.SobolevOrthogonalPullback

/-! The actual orthogonal change of variables is a complex-linear isometry
of the original first-order Sobolev space. -/
noncomputable section
namespace Spatial.Analysis

/-- This assertion is deliberately restricted to order one: the unweighted
multi-index norms at higher orders need not be rotation invariant. -/
def sobolevOrthogonalIsometry
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    SobolevWeakSpace 1 ≃ₗᵢ[ℂ] SobolevWeakSpace 1 where
  toFun := sobolevOrthogonalPullback U
  invFun := sobolevOrthogonalPullback U.symm
  left_inv g := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      sobolevOrthogonalPullback_symm_apply U.symm g
  right_inv := sobolevOrthogonalPullback_symm_apply U
  map_add' g h := by
    apply sobolevWeakSpace_zeroth_injective 1
    change (sobolevOrthogonalPullback U (g + h)).val (SobolevMultiIndex.zero 1) =
      (sobolevOrthogonalPullback U g).val (SobolevMultiIndex.zero 1) +
        (sobolevOrthogonalPullback U h).val (SobolevMultiIndex.zero 1)
    simp only [sobolevOrthogonalPullback_zero]
    exact (orthogonalPullback U).map_add _ _
  map_smul' c g := by
    apply sobolevWeakSpace_zeroth_injective 1
    change (sobolevOrthogonalPullback U (c • g)).val (SobolevMultiIndex.zero 1) =
      c • (sobolevOrthogonalPullback U g).val (SobolevMultiIndex.zero 1)
    simp only [sobolevOrthogonalPullback_zero]
    exact (orthogonalPullback U).map_smul c _
  norm_map' := sobolevOrthogonalPullback_norm U

@[simp] lemma sobolevOrthogonalIsometry_zero
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) :
    (sobolevOrthogonalIsometry U g).val (SobolevMultiIndex.zero 1) =
      orthogonalPullback U (g.val (SobolevMultiIndex.zero 1)) :=
  sobolevOrthogonalPullback_zero U g

@[simp] lemma sobolevOrthogonalIsometry_first
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) (j : Fin 3) :
    (sobolevOrthogonalIsometry U g).val (sobolevFirstIndex j) =
      ∑ k : Fin 3, (U (momentumAxis j)) k • orthogonalPullback U (g.val (sobolevFirstIndex k)) :=
  sobolevOrderOneCoordinates_first _ _ j

lemma sobolevOrthogonalIsometry_compactTest
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    sobolevOrthogonalIsometry U (compactTestToSobolev 1 φ) =
      compactTestToSobolev 1 (CompactSchwartzTest.compOrthogonal φ U) := by
  apply Subtype.ext
  exact sobolevOrthogonalCoordinates_compactTest U φ

end Spatial.Analysis
