import ExcitationUpperBound.Analysis.Sobolev.SobolevOrthogonalIsometry
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates

/-! Actual real orthogonal transport on the existing fixed-conjugation H¹
graph, obtained by restricting the verified complex orthogonal isometry. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma orthogonalPullback_fixed_conjugation
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (u : Spatial.OnePhonon) (hu : ∀ᵐ x ∂volume, (u x).im = 0) :
    sobolevL2Conjugation (orthogonalPullback U u) = orthogonalPullback U u := by
  apply Lp.ext
  have hreal := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hu
  filter_upwards [sobolevL2Conjugation_ae (orthogonalPullback U u),
    orthogonalPullback_ae U u, hreal] with x hc hp hr
  rw [hc, hp]
  apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hr, neg_zero]

lemma sobolevOrthogonalIsometry_mem_realGraph
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace 1) :
    (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val ∈
      sobolevRealWeakGraph 1 := by
  apply (mem_sobolevRealWeakGraph_iff _).mpr
  refine ⟨(sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).property, ?_⟩
  intro β
  have hfix (γ : SobolevMultiIndex 1) :
      sobolevL2Conjugation (orthogonalPullback U (g.val γ)) = orthogonalPullback U (g.val γ) :=
    orthogonalPullback_fixed_conjugation U _ (SobolevRealWeakSpace.coordinate_ae_real g γ)
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change sobolevL2Conjugation
      ((sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val (SobolevMultiIndex.zero 1)) =
        (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val (SobolevMultiIndex.zero 1)
    rw [sobolevOrthogonalIsometry_zero]
    exact hfix _
  | some j =>
    change sobolevL2Conjugation
      ((sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val (sobolevFirstIndex j)) =
        (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val (sobolevFirstIndex j)
    rw [sobolevOrthogonalIsometry_first, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    exact congrArg (fun v : Spatial.OnePhonon => (U (momentumAxis j)) k • v) (hfix _)

def sobolevRealOrthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  ⟨(sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val,
    sobolevOrthogonalIsometry_mem_realGraph U g⟩

/-- The original real H¹ space is carried isometrically to itself, with the
actual inverse orthogonal change of variables. -/
def sobolevRealOrthogonalIsometry
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    SobolevRealWeakSpace 1 ≃ₗᵢ[ℝ] SobolevRealWeakSpace 1 where
  toFun := sobolevRealOrthogonal U
  invFun := sobolevRealOrthogonal U.symm
  left_inv g := by
    apply Subtype.ext
    change (sobolevOrthogonalPullback U.symm
      (sobolevOrthogonalPullback U (SobolevRealWeakSpace.toComplex g))).val =
        (SobolevRealWeakSpace.toComplex g).val
    have h := sobolevOrthogonalPullback_symm_apply U.symm (SobolevRealWeakSpace.toComplex g)
    simpa only [LinearIsometryEquiv.symm_symm] using
      congrArg (fun v : SobolevWeakSpace 1 => v.val) h
  right_inv g := by
    apply Subtype.ext
    change (sobolevOrthogonalPullback U
      (sobolevOrthogonalPullback U.symm (SobolevRealWeakSpace.toComplex g))).val =
        (SobolevRealWeakSpace.toComplex g).val
    exact congrArg (fun v : SobolevWeakSpace 1 => v.val)
      (sobolevOrthogonalPullback_symm_apply U (SobolevRealWeakSpace.toComplex g))
  map_add' g h := by
    apply Subtype.ext
    change (sobolevOrthogonalIsometry U
      (SobolevRealWeakSpace.toComplex g + SobolevRealWeakSpace.toComplex h)).val =
        (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val +
          (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex h)).val
    exact congrArg (fun v : SobolevWeakSpace 1 => v.val) ((sobolevOrthogonalIsometry U).map_add
      (SobolevRealWeakSpace.toComplex g) (SobolevRealWeakSpace.toComplex h))
  map_smul' c g := by
    apply Subtype.ext
    change (sobolevOrthogonalIsometry U (c • SobolevRealWeakSpace.toComplex g)).val =
      c • (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g)).val
    exact congrArg (fun v : SobolevWeakSpace 1 => v.val)
      ((sobolevOrthogonalIsometry U).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower
        c (SobolevRealWeakSpace.toComplex g))
  norm_map' g := (sobolevOrthogonalIsometry U).norm_map (SobolevRealWeakSpace.toComplex g)

@[simp] lemma sobolevRealOrthogonalIsometry_zero
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace 1) :
    (sobolevRealOrthogonalIsometry U g).val (SobolevMultiIndex.zero 1) =
      orthogonalPullback U (g.val (SobolevMultiIndex.zero 1)) :=
  sobolevOrthogonalIsometry_zero U (SobolevRealWeakSpace.toComplex g)

@[simp] lemma sobolevRealOrthogonalIsometry_first
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace 1) (j : Fin 3) :
    (sobolevRealOrthogonalIsometry U g).val (sobolevFirstIndex j) =
      ∑ k : Fin 3, (U (momentumAxis j)) k • orthogonalPullback U (g.val (sobolevFirstIndex k)) :=
  sobolevOrthogonalIsometry_first U (SobolevRealWeakSpace.toComplex g) j

end Spatial.Analysis
