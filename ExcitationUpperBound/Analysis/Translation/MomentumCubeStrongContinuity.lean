import ExcitationUpperBound.Analysis.Translation.MomentumCubeTranslationCovariance

/-! Strong continuity of the blueprint's physical finite-rank projections. -/
noncomputable section
namespace Spatial.Analysis

/-- The physical projections depend strongly continuously on their center. -/
theorem continuous_momentumCubePhysicalProjection (Λ h : ℝ) (hΛ : 0 < Λ)
    (f : Spatial.OnePhonon) :
    Continuous (fun y : Spatial.EuclideanSpace3 => momentumCubePhysicalProjection Λ h hΛ y f) := by
  let P : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := momentumCubePhysicalProjection Λ h hΛ 0
  have hi : Continuous (fun y : Spatial.EuclideanSpace3 => lpTranslation 2 (-y) f) :=
    (continuous_lpTranslation_orbit 2 (by norm_num) f).comp
      (continuous_neg : Continuous (fun y : Spatial.EuclideanSpace3 => -y))
  have hm : Continuous (fun y : Spatial.EuclideanSpace3 => P (lpTranslation 2 (-y) f)) :=
    P.continuous.comp hi
  have ht : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.OnePhonon =>
      lpTranslation 2 p.1 p.2) := continuous_lpTranslation 2 (by norm_num)
  have hpair : Continuous (fun y : Spatial.EuclideanSpace3 => (y, P (lpTranslation 2 (-y) f))) :=
    continuous_id.prodMk hm
  have ho := ht.comp hpair
  change Continuous (fun y : Spatial.EuclideanSpace3 => lpTranslation 2 y (P (lpTranslation 2 (-y) f))) at ho
  exact ho.congr (fun y => (momentumCubePhysicalProjection_translation Λ h hΛ y f).symm)

end Spatial.Analysis
