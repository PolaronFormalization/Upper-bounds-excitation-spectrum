import ExcitationUpperBound.Pekar.Radial.RadialEuler

/-! The actual one-dimensional centered electron profile tends to zero at
positive infinity, by the audited vanishing-at-infinity representative. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem pekarRadialElectronProfile_tendsto_zero (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    Tendsto (pekarRadialElectronProfile u) atTop (𝓝 0) := by
  let b := pekarMinimizerBarycenter u
  have hb (r : ℝ) : r - ‖b‖ ≤ ‖r • momentumAxis 2 + b‖ := by
    have ht := norm_sub_le (r • momentumAxis 2 + b) b
    simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      momentumAxis_norm, mul_one] at ht
    linarith [le_abs_self r]
  have hsub : Tendsto (fun r : ℝ => r - ‖b‖) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (z + ‖b‖)] with t ht
    linarith
  have hn : Tendsto (fun r : ℝ => ‖r • momentumAxis 2 + b‖) atTop atTop :=
    tendsto_atTop_mono hb hsub
  have ht : Tendsto (fun r : ℝ => r • momentumAxis 2 + b) atTop
      (cocompact Spatial.EuclideanSpace3) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Spatial.EuclideanSpace3)
      (by simpa only [dist_zero_right] using hn)
  have hs := pekar_real_minimizer_smooth (SobolevRealWeakSpace.toComplex u) hmass henergy
    (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1))
  have hv := (hs.2.1 []).2.1
  change Tendsto (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u))
    (cocompact Spatial.EuclideanSpace3) (𝓝 0) at hv
  have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hv.comp ht)
  change Tendsto (fun r : ℝ =>
    (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
      (r • momentumAxis 2 + b)).re) atTop (𝓝 0)
  simpa only [Function.comp_def, Complex.zero_re] using h

end Spatial.Analysis
