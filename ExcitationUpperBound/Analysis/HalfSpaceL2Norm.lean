import ExcitationUpperBound.Analysis.CompactTestOrthogonal
import ExcitationUpperBound.Analysis.HalfSpaceReflection
import StrongCoupling.Spatial.Analysis.L2Quotient

/-! Actual L² splitting across a null reflection plane. The second half-space
integral is transported to the first by the genuine orthogonal pullback;
no parity assumption or alternative restricted-space carrier is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Standard canonical L² restriction to the source's positive half-space. -/
def halfSpaceL2Restriction (n : Spatial.EuclideanSpace3) : Spatial.OnePhonon →L[ℂ]
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict (affinePositiveHalfSpace n 0)) :=
  LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (affinePositiveHalfSpace n 0)

lemma halfSpaceL2Restriction_norm_sq (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    ‖halfSpaceL2Restriction n u‖^2 = ∫ x in affinePositiveHalfSpace n 0, ‖u x‖^2 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (affinePositiveHalfSpace n 0) u] with x hx
  change ‖halfSpaceL2Restriction n u x‖^2 = _
  change halfSpaceL2Restriction n u x = u x at hx
  rw [hx]

lemma positiveHalfSpace_compl_ae_eq_negative (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (affinePositiveHalfSpace n 0)ᶜ =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      affineNegativeHalfSpace n 0 := by
  have hplane : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ⟪n, x⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure Spatial.EuclideanSpace3) (affineReflectionPlane n 0) = 0
    exact volume_affineReflectionPlane n hn 0
  filter_upwards [hplane] with x hx
  change (¬ (0 : ℝ) < ⟪n, x⟫_ℝ) ↔ ⟪n, x⟫_ℝ < 0
  constructor <;> intro h <;> rcases lt_or_gt_of_ne hx with hn | hp <;> linarith

lemma halfSpaceL2Restriction_reflection_norm_sq
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (u : Spatial.OnePhonon) :
    ‖halfSpaceL2Restriction n (orthogonalPullback (normalReflection n) u)‖^2 =
      ∫ x in affineNegativeHalfSpace n 0, ‖u x‖^2 := by
  let U := normalReflection n
  have hR (x : Spatial.EuclideanSpace3) : halfSpaceReflection n 0 x = U x := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
    rfl
  have hpre : U ⁻¹' affineNegativeHalfSpace n 0 = affinePositiveHalfSpace n 0 := by
    ext x
    change U x ∈ affineNegativeHalfSpace n 0 ↔ x ∈ affinePositiveHalfSpace n 0
    rw [← hR]
    exact halfSpaceReflection_mem_negative_iff n hn 0 x
  have hchange := (measurePreserving_spatialOrthogonal U).setIntegral_preimage_emb
    U.toHomeomorph.measurableEmbedding (fun x => ‖u x‖^2) (affineNegativeHalfSpace n 0)
  rw [hpre] at hchange
  rw [halfSpaceL2Restriction_norm_sq]
  calc
    (∫ x in affinePositiveHalfSpace n 0, ‖orthogonalPullback U u x‖^2) =
        ∫ x in affinePositiveHalfSpace n 0, ‖u (U x)‖^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := affinePositiveHalfSpace n 0)
        (orthogonalPullback_ae U u)] with x hx
      rw [hx]
    _ = _ := hchange

/-- Full-space L² energy is the sum of the actual two reflected restrictions. -/
theorem halfSpaceL2_norm_sq_split (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : Spatial.OnePhonon) :
    ‖u‖^2 = ‖halfSpaceL2Restriction n u‖^2 +
      ‖halfSpaceL2Restriction n (orthogonalPullback (normalReflection n) u)‖^2 := by
  have hu : Integrable (fun x => ‖u x‖^2) (volume : Measure Spatial.EuclideanSpace3) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hs := integral_add_compl (isOpen_affinePositiveHalfSpace n 0).measurableSet hu
  rw [setIntegral_congr_set (positiveHalfSpace_compl_ae_eq_negative n hn)] at hs
  rw [l2_norm_sq (𝕜 := ℂ) u, halfSpaceL2Restriction_norm_sq,
    halfSpaceL2Restriction_reflection_norm_sq n hn]
  exact hs.symm

end Spatial.Analysis
