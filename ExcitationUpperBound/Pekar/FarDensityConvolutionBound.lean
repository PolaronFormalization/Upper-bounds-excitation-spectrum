import ExcitationUpperBound.Pekar.FarDensityRadiusMajorant
import ExcitationUpperBound.Analysis.Riesz.RieszRadiusExponentialBound
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarFarDensity_word_convolution_bound :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R → ∀ y : Spatial.EuclideanSpace3,
        |rieszBoundedDensityConvolution (coordinateWordDerivative w (pekarFarDensity R)) y| ≤ C*Real.exp (-a*R) := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_radius_majorant
  refine ⟨a,ha,?_⟩
  intro w
  obtain ⟨B,hB,hbound⟩ := hall w
  let C : ℝ := B*(rieszNearKernelNormMass+(1/(2*Real.pi^2))*
    (∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖)))
  have hnear := rieszNearKernelNormMass_nonneg
  have hint : 0 ≤ ∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨C,by dsimp only [C]; exact mul_nonneg hB (add_nonneg hnear (mul_nonneg (by positivity) hint)),?_⟩
  intro R hR y
  have hρc := (coordinateWordDerivative_contDiff_infty (pekarFarDensity R) (pekarFarDensity_contDiff R) w).continuous
  apply rieszBoundedDensityConvolution_radius_bound _ hρc ha hB
  intro x
  simpa only [Real.norm_eq_abs] using hbound R hR x

end Spatial.Analysis
