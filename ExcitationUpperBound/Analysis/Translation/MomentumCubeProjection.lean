import ExcitationUpperBound.Analysis.Translation.MomentumCubeOrthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The literal finite weighted momentum span and its orthogonal projection.
The error reduction below uses the source's finite weighted-cell approximant. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
open Classical
namespace Spatial.Analysis

def momentumCubeSpan (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Submodule ℂ Spatial.OnePhonon :=
  Submodule.span ℂ (Set.range (fun a : ↥(momentumCubeActive Λ h hΛ) =>
    momentumCubePhasedWeight Λ h hΛ y a.val))

private instance momentumCubeSpan_finiteDimensional (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : FiniteDimensional ℂ (momentumCubeSpan Λ h hΛ y) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Fourier-side orthogonal projection onto the blueprint weighted span. -/
def momentumCubeProjection (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (momentumCubeSpan Λ h hΛ y).starProjection

lemma momentumCubeProjection_mem (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    momentumCubeProjection Λ h hΛ y f ∈ momentumCubeSpan Λ h hΛ y :=
  Submodule.starProjection_apply_mem _ _

/-- Thus the actual projection rank has the prescribed cube-count bound. -/
theorem momentumCubeSpan_finrank_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) : ℝ) ≤ (2 * Λ / h + 3) ^ 3 := by
  have hc : Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) ≤
      Fintype.card ↥(momentumCubeActive Λ h hΛ) := finrank_range_le_card _
  have he : Fintype.card ↥(momentumCubeActive Λ h hΛ) = (momentumCubeActive Λ h hΛ).card :=
    Fintype.card_coe _
  rw [he] at hc
  calc
    _ ≤ ((momentumCubeActive Λ h hΛ).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := momentumCubeActive_card_le Λ h hΛ hh

/-- Orthogonal projection makes no larger error than any literal span element. -/
lemma momentumCubeProjection_error_le (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f v : Spatial.OnePhonon)
    (hv : v ∈ momentumCubeSpan Λ h hΛ y) :
    ‖f - momentumCubeProjection Λ h hΛ y f‖ ≤ ‖f - v‖ := by
  change ‖f - (momentumCubeSpan Λ h hΛ y).starProjection f‖ ≤ _
  rw [Submodule.starProjection_minimal]
  apply ciInf_le _ (⟨v, hv⟩ : momentumCubeSpan Λ h hΛ y)
  refine ⟨0, ?_⟩
  rintro r ⟨z, rfl⟩
  exact norm_nonneg _

/-- The source approximant coefficients n_C exp(-i k_C·(x-y)). -/
def momentumCubeApproximation (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  ∑ a : ↥(momentumCubeActive Λ h hΛ),
    ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val +
        WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
      momentumCubePhasedWeight Λ h hΛ y a.val

lemma momentumCubeApproximation_mem (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) :
    momentumCubeApproximation Λ h hΛ x y ∈ momentumCubeSpan Λ h hΛ y := by
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self a)

/-- The quantitative projection error reduces to the blueprint's explicit
cell-center phase approximation, with no alternative finite-rank argument. -/
theorem momentumCubeProjection_error_le_approximation (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    ‖f - momentumCubeProjection Λ h hΛ y f‖ ≤
      ‖f - momentumCubeApproximation Λ h hΛ x y‖ :=
  momentumCubeProjection_error_le Λ h hΛ y f _
    (momentumCubeApproximation_mem Λ h hΛ x y)

end Spatial.Analysis
