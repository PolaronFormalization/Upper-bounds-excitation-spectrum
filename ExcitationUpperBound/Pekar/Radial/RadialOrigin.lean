import ExcitationUpperBound.Pekar.ClassicalEuler

/-! The actual smooth centered electron profile is even. In particular its
ordinary derivative at the origin vanishes; no radial ODE is assumed. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma pekarRadialElectronProfile_even (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) (r : ℝ) :
    pekarRadialElectronProfile u (-r) = pekarRadialElectronProfile u r := by
  apply congrArg Complex.re
    (pekarMinimizerRepresentative_radial u hmass henergy hpos
      ((-r) • momentumAxis 2 + pekarMinimizerBarycenter u)
      (r • momentumAxis 2 + pekarMinimizerBarycenter u) ?_)
  simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_neg]

lemma pekarRadialElectronProfile_deriv_zero (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    deriv (pekarRadialElectronProfile u) 0 = 0 := by
  have hd : HasDerivAt (pekarRadialElectronProfile u)
      (deriv (pekarRadialElectronProfile u) 0) 0 :=
    ((pekarRadialElectronProfile_contDiff u hmass henergy).differentiable (by simp)).differentiableAt.hasDerivAt
  have hdneg := hd.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
  have he : pekarRadialElectronProfile u ∘ (fun r : ℝ => -r) =
      pekarRadialElectronProfile u := by
    funext r
    exact pekarRadialElectronProfile_even u hmass henergy hpos r
  change HasDerivAt (pekarRadialElectronProfile u ∘ (fun r : ℝ => -r))
    (deriv (pekarRadialElectronProfile u) 0 * (-1)) 0 at hdneg
  rw [he] at hdneg
  have hh := hd.unique hdneg
  nlinarith

end Spatial.Analysis
