import ExcitationUpperBound.Analysis.HalfSpaceReflection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual affine reflection pairing of ordinary integrable functions. The
boundary is null and the reflected term is genuinely integrable before the
ordinary integral is added. No positivity or Fubini premise is imposed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma affinePositiveHalfSpace_compl_ae_eq_negative
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ) :
    (affinePositiveHalfSpace n b)ᶜ =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      affineNegativeHalfSpace n b := by
  have hplane : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ⟪n, x⟫_ℝ ≠ b := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure Spatial.EuclideanSpace3) (affineReflectionPlane n b) = 0
    exact volume_affineReflectionPlane n hn b
  filter_upwards [hplane] with x hx
  change (¬ b < ⟪n, x⟫_ℝ) ↔ ⟪n, x⟫_ℝ < b
  constructor <;> intro h <;> rcases lt_or_gt_of_ne hx with hn | hp <;> linarith

lemma integrable_halfSpaceReflection_comp (n : Spatial.EuclideanSpace3) (b : ℝ)
    {F : Spatial.EuclideanSpace3 → ℝ} (hF : Integrable F volume) :
    Integrable (fun x => F (halfSpaceReflection n b x)) volume :=
  (measurePreserving_halfSpaceReflection n b).integrable_comp_of_integrable hF

lemma integrable_halfSpaceReflection_pair (n : Spatial.EuclideanSpace3) (b : ℝ)
    {F : Spatial.EuclideanSpace3 → ℝ} (hF : Integrable F volume) :
    Integrable (fun x => F x + F (halfSpaceReflection n b x)) volume :=
  hF.add (integrable_halfSpaceReflection_comp n b hF)

/-- Genuine change of variables from the reflected positive half-space to the
negative half-space, on the original E3 volume. -/
lemma integral_halfSpaceReflection_positive_eq_negative
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    (F : Spatial.EuclideanSpace3 → ℝ) :
    (∫ x in affinePositiveHalfSpace n b, F (halfSpaceReflection n b x)) =
      ∫ x in affineNegativeHalfSpace n b, F x := by
  have hpre : halfSpaceReflection n b ⁻¹' affineNegativeHalfSpace n b = affinePositiveHalfSpace n b := by
    ext x
    exact halfSpaceReflection_mem_negative_iff n hn b x
  have ht := (measurePreserving_halfSpaceReflection n b).setIntegral_preimage_emb
    (halfSpaceReflection n b).toHomeomorph.measurableEmbedding F (affineNegativeHalfSpace n b)
  rw [hpre] at ht
  exact ht

/-- The full ordinary integral equals the actual paired positive-side integral,
for arbitrary signed integrable F and any affine reflection plane. -/
theorem integral_halfSpaceReflection_pair
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {F : Spatial.EuclideanSpace3 → ℝ} (hF : Integrable F volume) :
    (∫ x, F x) = ∫ x in affinePositiveHalfSpace n b, F x + F (halfSpaceReflection n b x) := by
  have hcomp := integrable_halfSpaceReflection_comp n b hF
  have hsplit := integral_add_compl (isOpen_affinePositiveHalfSpace n b).measurableSet hF
  rw [setIntegral_congr_set (affinePositiveHalfSpace_compl_ae_eq_negative n hn b)] at hsplit
  calc
    (∫ x, F x) = (∫ x in affinePositiveHalfSpace n b, F x) +
        ∫ x in affineNegativeHalfSpace n b, F x := hsplit.symm
    _ = (∫ x in affinePositiveHalfSpace n b, F x) +
        ∫ x in affinePositiveHalfSpace n b, F (halfSpaceReflection n b x) := by
      rw [integral_halfSpaceReflection_positive_eq_negative n hn b F]
    _ = _ := (integral_add hF.integrableOn hcomp.integrableOn).symm

end Spatial.Analysis
