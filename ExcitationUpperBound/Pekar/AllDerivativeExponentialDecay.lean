import ExcitationUpperBound.Pekar.YukawaWordDerivative

/-! Every coordinate-word derivative inherits the independently established
base exponential bound, with exactly the same admissible exponent. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- Finite Leibniz and the actual differentiated Yukawa representation give
all derivative orders at the base exponent. This is the derivative induction;
the base electron bound remains an explicit intermediate hypothesis. -/
theorem pekar_all_derivative_exponential_bound_of_base
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    {a C : ℝ} (ha : 0 < a) (haμ : a < Real.sqrt (-3 * pekarMassEnergy 1))
    (hC : 0 ≤ C)
    (hdec : ∀ x, ‖pekarMinimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (pekarMinimizerRepresentative u) x‖ ≤
        B * Real.exp (-a * ‖x‖) := by
  let U := pekarMinimizerRepresentative u
  let F := fun y => pekarCoulombPotential u y * U y
  have hU : ContDiff ℝ ∞ U := (pekar_complex_minimizer_smooth u hmass henergy).1
  have hF : ContDiff ℝ ∞ F :=
    (pekar_minimizer_potential_contDiff_infty u hmass henergy).mul hU
  have hall : ∀ n : ℕ, ∀ w : List (Fin 3), w.length ≤ n →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
        ‖coordinateWordDerivative w U x‖ ≤ B * Real.exp (-a * ‖x‖) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have he : w = [] := by
        cases w with
        | nil => rfl
        | cons j w => simp at hw
      subst w
      exact ⟨C, hC, hdec⟩
    | succ n ih =>
      intro w hw
      rcases List.eq_nil_or_concat' w with rfl | ⟨v, j, rfl⟩
      · exact ⟨C, hC, hdec⟩
      · have hv : v.length ≤ n := by simp only [List.length_append, List.length_singleton] at hw; omega
        obtain ⟨A, hA, hAF⟩ := exists_coordinateWord_product_exponential_bound
          (pekarCoulombPotential u) U
          (pekar_minimizer_potential_contDiff_infty u hmass henergy) hU
          (exists_pekarPotential_word_bound u hmass henergy) a n ih v hv
        have hFw : ContDiff ℝ ∞ (coordinateWordDerivative v F) :=
          hF.directionWordDerivative_contDiff_infty (v.map momentumAxis)
        refine ⟨A * ∫ y : Spatial.EuclideanSpace3, Real.exp (a * ‖y‖) *
            ‖fderiv ℝ (yukawaKernel (-3 * pekarMassEnergy 1)) y (momentumAxis j)‖,
          mul_nonneg hA (integral_nonneg (fun _ => by positivity)), ?_⟩
        intro x
        have hword := pekarMinimizerRepresentative_word_yukawa_of_exponential
          u hmass henergy ha hC hdec v j
        change coordinateWordDerivative (v ++ [j]) U =
          (fun x => yukawaDirectionalConvolution (-3 * pekarMassEnergy 1) j
            (coordinateWordDerivative v F) x) at hword
        rw [hword]
        exact (yukawaDirectionalConvolution_exponential_bound pekar_multiplier_mu_pos ha haμ hA
          (coordinateWordDerivative v F) hFw.continuous hAF j x).2
  intro w
  exact hall w.length w le_rfl

end Spatial.Analysis
