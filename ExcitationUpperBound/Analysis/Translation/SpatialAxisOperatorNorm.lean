import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import StrongCoupling.Spatial.Analysis.WeakDerivatives
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Spatial.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem spatialAxis_expansion (x : Spatial.EuclideanSpace3) :
    (∑ j : Fin 3, x j • momentumAxis j)=x := by
  simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,momentumAxis] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

theorem spatialCoordinate_abs_le_norm (x : Spatial.EuclideanSpace3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (momentumAxis j)
  rw [inner_momentumAxis,momentumAxis_norm,mul_one] at h
  exact h

theorem spatialAxis_clm_norm_le_sum (L : Spatial.EuclideanSpace3 →L[ℝ] F) :
    ‖L‖ ≤ ∑ j : Fin 3, ‖L (momentumAxis j)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  calc
    ‖L x‖ = ‖L (∑ j : Fin 3, x j • momentumAxis j)‖ := congrArg (fun z => ‖L z‖) (spatialAxis_expansion x).symm
    _ = ‖∑ j : Fin 3, x j • L (momentumAxis j)‖ := by rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ j : Fin 3, ‖x j • L (momentumAxis j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin 3, |x j| *‖L (momentumAxis j)‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 3, ‖x‖*‖L (momentumAxis j)‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (spatialCoordinate_abs_le_norm x j) (norm_nonneg _)
    _ = (∑ j : Fin 3, ‖L (momentumAxis j)‖)*‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

end Spatial.Analysis
