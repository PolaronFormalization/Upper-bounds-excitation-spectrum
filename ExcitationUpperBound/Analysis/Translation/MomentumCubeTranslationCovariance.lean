import ExcitationUpperBound.Analysis.Translation.MomentumCubePhysicalRank
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations

/-! The exact source translation conjugation for the physical finite projection. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def momentumCubePhysicalWeight (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm (momentumCubePhasedWeight Λ h hΛ y a)

private lemma momentumCubePhasedWeight_zero (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) :
    momentumCubePhasedWeight Λ h hΛ 0 a = momentumCubeUnitWeight Λ h hΛ a := by
  apply Lp.ext
  filter_upwards [modulation_ae (0 : Spatial.EuclideanSpace3) (momentumCubeUnitWeight Λ h hΛ a)] with k hk
  change momentumCubePhasedWeight Λ h hΛ 0 a k = _
  change momentumCubePhasedWeight Λ h hΛ 0 a k = physicalPhase 0 k • momentumCubeUnitWeight Λ h hΛ a k at hk
  simpa only [physicalPhase, inner_zero_right, neg_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_smul] using hk

lemma momentumCubePhysicalWeight_translation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) :
    momentumCubePhysicalWeight Λ h hΛ y a =
      lpTranslation 2 y (momentumCubePhysicalWeight Λ h hΛ 0 a) := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  change physicalFourierUnitary (physicalFourierUnitary.symm (momentumCubePhasedWeight Λ h hΛ y a)) =
    physicalFourierUnitary (translation y (physicalFourierUnitary.symm (momentumCubePhasedWeight Λ h hΛ 0 a)))
  rw [physicalFourier_translation]
  simp only [physicalFourierUnitary.apply_symm_apply, momentumCubePhasedWeight_zero]
  rfl

private lemma momentumCubePhysicalSpan_eq_span (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    momentumCubePhysicalSpan Λ h hΛ y = Submodule.span ℂ
      (Set.range (fun a : ↥(momentumCubeActive Λ h hΛ) => momentumCubePhysicalWeight Λ h hΛ y a.val)) := by
  unfold momentumCubePhysicalSpan momentumCubeSpan
  rw [Submodule.map_span, ← Set.range_comp']
  rfl

lemma momentumCubePhysicalSpan_translation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    momentumCubePhysicalSpan Λ h hΛ y =
      (momentumCubePhysicalSpan Λ h hΛ 0).map (lpTranslationTwoEquiv y).toLinearEquiv.toLinearMap := by
  rw [momentumCubePhysicalSpan_eq_span, momentumCubePhysicalSpan_eq_span,
    Submodule.map_span, ← Set.range_comp']
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext a
  exact momentumCubePhysicalWeight_translation Λ h hΛ y a.val

/-- Source P_y = τ_y P_0 τ_y*, on original physical L². -/
theorem momentumCubePhysicalProjection_translation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    momentumCubePhysicalProjection Λ h hΛ y f =
      lpTranslation 2 y (momentumCubePhysicalProjection Λ h hΛ 0 (lpTranslation 2 (-y) f)) := by
  have hs : (lpTranslationTwoEquiv y).symm f = lpTranslation 2 (-y) f := by
    apply (lpTranslation 2 y).injective
    change lpTranslation 2 y ((lpTranslationTwoEquiv y).symm f) = lpTranslation 2 y (lpTranslation 2 (-y) f)
    rw [lpTranslation_neg_right]
    exact (lpTranslationTwoEquiv y).apply_symm_apply f
  have he := Submodule.starProjection_map_apply (lpTranslationTwoEquiv y)
    (momentumCubePhysicalSpan Λ h hΛ 0) f
  rw [hs] at he
  have ht (v : Spatial.OnePhonon) : (lpTranslationTwoEquiv y) v = lpTranslation 2 y v := rfl
  simp only [ht] at he
  simpa only [momentumCubePhysicalProjection_eq_starProjection,
    ← momentumCubePhysicalSpan_translation Λ h hΛ y] using he

end Spatial.Analysis
