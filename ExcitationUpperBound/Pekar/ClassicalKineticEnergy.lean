import ExcitationUpperBound.Pekar.ConstantPhase
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction

/-! The classical first derivatives of the actual smooth Pekar representative
are the original graph coordinates; their integral is the actual kinetic energy. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma first_coordinates_of_order_three (g : SobolevWeakSpace 3)
    (u : SobolevWeakSpace 1)
    (hg : g.val (SobolevMultiIndex.zero 3) = u.val (SobolevMultiIndex.zero 1)) :
    ∀ j : Fin 3, g.val ((SobolevMultiIndex.zero 3).increment j (by
      simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero])) = u.val (sobolevFirstIndex j) := by
  let β := fun j : Fin 3 => (SobolevMultiIndex.zero 3).increment j (by
    simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero])
  let d := fun j => g.val (β j)
  have hmem : sobolevOrderOneCoordinates (g.val (SobolevMultiIndex.zero 3)) d ∈ sobolevWeakGraph 1 := by
    apply sobolevOrderOneCoordinates_mem
    intro j φ
    exact sobolevWeakSpace_adjacent_identity g (SobolevMultiIndex.zero 3) j
      (by simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]) φ
  let w : SobolevWeakSpace 1 := ⟨_, hmem⟩
  have hw : w = u := by
    apply sobolevWeakSpace_zeroth_injective 1
    change sobolevOrderOneCoordinates (g.val (SobolevMultiIndex.zero 3)) d
      (SobolevMultiIndex.zero 1) = u.val (SobolevMultiIndex.zero 1)
    rw [sobolevOrderOneCoordinates_zero]
    exact hg
  intro j
  have hd : w.val (sobolevFirstIndex j) = d j :=
    sobolevOrderOneCoordinates_first _ d j
  rw [hw] at hd
  exact hd.symm

/-- First derivatives of the existing representative agree with the actual
L² derivative classes in the original H¹ graph. -/
theorem pekarMinimizerRepresentative_first_ae (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (j : Fin 3) :
    (fun x => fderiv ℝ (pekarMinimizerRepresentative u) x (momentumAxis j)) =ᵐ[volume]
      (u.val (sobolevFirstIndex j) : Spatial.EuclideanSpace3 → ℂ) := by
  obtain ⟨g, hg⟩ := exists_pekar_complex_minimizer_all_sobolev u hmass henergy 3
  let β := (SobolevMultiIndex.zero 3).increment j (by
    simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero])
  have hβ : β.degree ≤ 1 := by
    simp only [β, SobolevMultiIndex.degree_increment]
    simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]
  have hword : β.word = [j] := by
    fin_cases j <;> simp [β, SobolevMultiIndex.word, SobolevMultiIndex.increment,
      SobolevMultiIndex.zero]
  have hd := (sobolevClassicalRepresentative_derivative (r := 1) g β hβ).2.2
  have hgrep := sobolevClassicalRepresentative_ae (r := 1) g
  rw [hg] at hgrep
  have heq : pekarMinimizerRepresentative u = sobolevClassicalRepresentative g :=
    continuous_eq_of_ae_eq_volume (continuous_pekarMinimizerRepresentative u)
      (sobolevClassicalRepresentative_contDiff (r := 1) g).continuous
      ((pekarMinimizerRepresentative_ae u hmass henergy).symm.trans hgrep.symm)
  rw [← heq, hword] at hd
  have hfirst := first_coordinates_of_order_three g u hg j
  change g.val β = u.val (sobolevFirstIndex j) at hfirst
  rw [hfirst] at hd
  exact hd

lemma integrable_pekarMinimizerRepresentative_first_sq (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (j : Fin 3) :
    Integrable (fun x => ‖fderiv ℝ (pekarMinimizerRepresentative u) x (momentumAxis j)‖ ^ 2) volume := by
  apply ((Lp.memLp (u.val (sobolevFirstIndex j))).integrable_norm_pow (by norm_num)).congr
  filter_upwards [pekarMinimizerRepresentative_first_ae u hmass henergy j] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm

/-- The kinetic energy is the ordinary integral of the actual classical gradient. -/
theorem integral_pekarMinimizerRepresentative_gradient_sq (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    (∫ x, ∑ j : Fin 3, ‖fderiv ℝ (pekarMinimizerRepresentative u) x (momentumAxis j)‖ ^ 2) =
      sobolevGradientNorm u ^ 2 := by
  rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_pekarMinimizerRepresentative_first_sq u hmass henergy j)]
  have he (j : Fin 3) :
      (∫ x, ‖fderiv ℝ (pekarMinimizerRepresentative u) x (momentumAxis j)‖ ^ 2) =
        ‖u.val (sobolevFirstIndex j)‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [pekarMinimizerRepresentative_first_ae u hmass henergy j] with x hx
    rw [hx]
  simp only [he]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

end Spatial.Analysis
