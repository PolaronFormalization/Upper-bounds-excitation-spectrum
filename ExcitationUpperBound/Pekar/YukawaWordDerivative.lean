import ExcitationUpperBound.Pekar.SourceWordBounds
import ExcitationUpperBound.Analysis.Potential.YukawaSourceDerivative

/-! The actual all-word differentiated Yukawa formula. Only the first
kernel derivative is used; all further derivatives are moved onto the source. -/
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

/-- A genuine all-order convolution identity, obtained by dominated source
differentiation and uniqueness of ordinary line derivatives. -/
theorem pekarMinimizerRepresentative_word_yukawa_of_exponential
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hdec : ∀ x, ‖pekarMinimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖))
    (w : List (Fin 3)) (j : Fin 3) :
    coordinateWordDerivative (w ++ [j]) (pekarMinimizerRepresentative u) =
      (fun x => yukawaDirectionalConvolution (-3 * pekarMassEnergy 1) j
        (coordinateWordDerivative w (fun y =>
          pekarCoulombPotential u y * pekarMinimizerRepresentative u y)) x) := by
  let U := pekarMinimizerRepresentative u
  let F := fun y => pekarCoulombPotential u y * U y
  have hU : ContDiff ℝ ∞ U := (pekar_complex_minimizer_smooth u hmass henergy).1
  have hF : ContDiff ℝ ∞ F :=
    (pekar_minimizer_potential_contDiff_infty u hmass henergy).mul hU
  induction w with
  | nil =>
    funext x
    exact pekarMinimizerRepresentative_first_yukawa_of_exponential u hmass henergy ha hC hdec j x
  | cons l w ih =>
    let g := coordinateWordDerivative (w ++ [j]) U
    let Fw := coordinateWordDerivative w F
    have hg : ContDiff ℝ ∞ g :=
      hU.directionWordDerivative_contDiff_infty ((w ++ [j]).map momentumAxis)
    have hFw : ContDiff ℝ ∞ Fw :=
      hF.directionWordDerivative_contDiff_infty (w.map momentumAxis)
    have hgeq : g = (fun x => yukawaDirectionalConvolution (-3 * pekarMassEnergy 1) j Fw x) := ih
    obtain ⟨A, _, hAb⟩ := exists_pekar_smoothSource_word_bound u hmass henergy w
    obtain ⟨B, _, hBb⟩ := exists_pekar_smoothSource_word_bound u hmass henergy (l :: w)
    have hAb' : ∀ y, ‖Fw y‖ ≤ A := hAb
    have hBb' : ∀ y, ‖fderiv ℝ Fw y (momentumAxis l)‖ ≤ B := hBb
    funext x
    change fderiv ℝ g x (momentumAxis l) =
      yukawaDirectionalConvolution (-3 * pekarMassEnergy 1) j
        (coordinateWordDerivative (l :: w) F) x
    have h1 := (hg.differentiable (by simp)).segment_hasDerivAt x (momentumAxis l) (0 : ℝ)
    have h2 := yukawaDirectionalConvolution_hasDerivAt_source pekar_multiplier_mu_pos
      Fw (hFw.of_le (by simp)) A B hAb' j l hBb' x (0 : ℝ)
    have hcons : coordinateWordDerivative (l :: w) F =
        (fun y => fderiv ℝ Fw y (momentumAxis l)) := rfl
    have h2' : HasDerivAt (fun q : ℝ => g (x + q • momentumAxis l))
        (yukawaDirectionalConvolution (-3 * pekarMassEnergy 1) j
          (coordinateWordDerivative (l :: w) F) x) 0 := by
      simpa only [hgeq, hcons, zero_smul, add_zero] using h2
    simpa only [zero_smul, add_zero] using h1.unique h2'

end Spatial.Analysis
