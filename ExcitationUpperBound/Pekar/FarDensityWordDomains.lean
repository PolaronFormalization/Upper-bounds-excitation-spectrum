import ExcitationUpperBound.Pekar.FarDensityExponential
import ExcitationUpperBound.Analysis.Riesz.RieszDensityChangeVariables
import ExcitationUpperBound.Analysis.Riesz.RieszExponentialKernel
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem integrable_pekarFarDensity_word (R : ℝ) (hR : 1 ≤ R) (w : List (Fin 3)) :
    Integrable (coordinateWordDerivative w (pekarFarDensity R)) volume := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_uniform_exponential
  obtain ⟨B,_,hbound⟩ := hall w
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => B*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (integrable_spatial_norm_pow_mul_exp 0 ha).const_mul B
  exact hi.mono' (coordinateWordDerivative_contDiff_infty (pekarFarDensity R) (pekarFarDensity_contDiff R) w).continuous.aestronglyMeasurable
    (Eventually.of_forall (hbound R hR))

theorem pekarFarDensity_word_bounded (R : ℝ) (hR : 1 ≤ R) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |coordinateWordDerivative w (pekarFarDensity R) x| ≤ B := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_uniform_exponential
  obtain ⟨B,hB,hbound⟩ := hall w
  refine ⟨B,hB,?_⟩
  intro x
  have h := (hbound R hR x).trans ((mul_le_mul_of_nonneg_left
    (spatial_exp_negative_norm_le_one ha.le x) hB).trans_eq (mul_one _))
  simpa only [Real.norm_eq_abs] using h

theorem integrable_pekarFarDensity_word_electronIntegrand (R : ℝ) (hR : 1 ≤ R)
    (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => rieszKernelOne (y-x)*coordinateWordDerivative w (pekarFarDensity R) x) volume := by
  obtain ⟨B,_,hbound⟩ := pekarFarDensity_word_bounded R hR w
  exact integrable_rieszBoundedDensity_electronIntegrand _ (integrable_pekarFarDensity_word R hR w) B hbound y

end Spatial.Analysis
