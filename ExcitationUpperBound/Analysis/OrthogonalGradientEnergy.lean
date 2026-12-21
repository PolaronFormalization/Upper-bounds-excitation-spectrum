import StrongCoupling.Spatial.Analysis.PhaseDerivative
import StrongCoupling.Spatial.Analysis.L2Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal energy invariance for the three actual first-gradient
coordinates. The real-Hilbert proof applies also to actual complex L² vectors. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma orthogonal_gradient_coefficients
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (k l : Fin 3) :
    (∑ j : Fin 3, (U (momentumAxis j)) k * (U (momentumAxis j)) l) =
      if k = l then 1 else 0 := by
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).map U).sum_inner_mul_inner
    (momentumAxis k) (momentumAxis l)
  simpa [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, momentumAxis,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.single, PiLp.single_apply, eq_comm] using h

/-- A genuine real orthogonal change of the three coordinates preserves
their total energy, for any real Hilbert-valued coordinates. -/
theorem sum_norm_sq_orthogonal_gradient_mix
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (z : Fin 3 → F) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (U (momentumAxis j)) k • z k‖ ^ 2) =
      ∑ k : Fin 3, ‖z k‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  calc
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (U (momentumAxis j)) k * ((U (momentumAxis j)) l * ⟪z k, z l⟫_ℝ)) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          (∑ j : Fin 3, (U (momentumAxis j)) k * (U (momentumAxis j)) l) *
            ⟪z k, z l⟫_ℝ := by
      simp_rw [← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ k : Fin 3, ⟪z k, z k⟫_ℝ := by
      simp only [orthogonal_gradient_coefficients]
      simp

/-- The pointwise complex gradient energy uses real coefficients and the
existing coordinate axes, with no auxiliary matrix carrier. -/
theorem complex_sum_norm_sq_orthogonal_gradient_mix
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (z : Fin 3 → ℂ) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (U (momentumAxis j)) k • z k‖ ^ 2) =
      ∑ k : Fin 3, ‖z k‖ ^ 2 :=
  sum_norm_sq_orthogonal_gradient_mix U z

/-- The same finite real-Hilbert identity applies directly to actual L²
classes; no pointwise representatives or unproved integral interchange occur. -/
theorem l2_sum_norm_sq_orthogonal_gradient_mix
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (u : Fin 3 → Spatial.OnePhonon) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (U (momentumAxis j)) k • u k‖ ^ 2) =
      ∑ k : Fin 3, ‖u k‖ ^ 2 :=
  sum_norm_sq_orthogonal_gradient_mix U u

end Spatial.Analysis
