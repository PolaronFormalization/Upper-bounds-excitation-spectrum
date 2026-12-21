import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslationAxisLipschitz
import ExcitationUpperBound.Analysis.Translation.SpatialAxisOperatorNorm
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem lpTranslation_sobolev_norm_sub_le (u : SobolevWeakSpace 1) (a : Spatial.EuclideanSpace3) :
    ‖lpTranslation 2 a (u.val (SobolevMultiIndex.zero 1))-u.val (SobolevMultiIndex.zero 1)‖ ≤
      (∑ j : Fin 3, ‖u.val (sobolevFirstIndex j)‖)*‖a‖ := by
  let U := u.val (SobolevMultiIndex.zero 1)
  let g : Fin 3 → ℝ := fun j => ‖u.val (sobolevFirstIndex j)‖
  have haxis (j : Fin 3) (b : Spatial.EuclideanSpace3) (t : ℝ) :
      ‖lpTranslation 2 (b+t • momentumAxis j) U-lpTranslation 2 b U‖ ≤ g j*|t| := by
    have h := (lpTranslation_sobolev_axis_lipschitz u j b).dist_le_mul t 0
    simpa only [zero_smul,add_zero,dist_eq_norm,sub_zero,Real.norm_eq_abs,coe_nnNorm,U,g] using h
  let b₀ := a 0 • momentumAxis 0
  let b₁ := b₀+a 1 • momentumAxis 1
  have he : b₁+a 2 • momentumAxis 2=a := by
    simpa only [b₁,b₀,Fin.sum_univ_three] using spatialAxis_expansion a
  have h₀ : ‖lpTranslation 2 b₀ U-U‖ ≤ g 0*|a 0| := by
    simpa only [zero_add,lpTranslation_zero] using haxis 0 0 (a 0)
  have h₁ := haxis 1 b₀ (a 1)
  have h₂ := haxis 2 b₁ (a 2)
  rw [he] at h₂
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (lpTranslation 2 a U) (lpTranslation 2 b₁ U) U
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (lpTranslation 2 b₁ U) (lpTranslation 2 b₀ U) U
  have htotal : ‖lpTranslation 2 a U-U‖ ≤ g 0*|a 0|+g 1*|a 1|+g 2*|a 2| := by
    change ‖lpTranslation 2 b₁ U-lpTranslation 2 b₀ U‖ ≤ _ at h₁
    linarith only [h₀,h₁,h₂,ht₁,ht₂]
  have hcoord (j : Fin 3) : g j*|a j| ≤ g j*‖a‖ :=
    mul_le_mul_of_nonneg_left (spatialCoordinate_abs_le_norm a j) (norm_nonneg _)
  calc
    _ ≤ g 0*|a 0|+g 1*|a 1|+g 2*|a 2| := htotal
    _ ≤ g 0*‖a‖+g 1*‖a‖+g 2*‖a‖ := add_le_add (add_le_add (hcoord 0) (hcoord 1)) (hcoord 2)
    _ = _ := by rw [Fin.sum_univ_three]; dsimp only [g]; ring

end Spatial.Analysis
