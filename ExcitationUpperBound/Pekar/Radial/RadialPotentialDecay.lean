import ExcitationUpperBound.Pekar.NewtonProfile
import ExcitationUpperBound.Pekar.ExteriorThreshold
import Mathlib.Topology.MetricSpace.Bounded

/-! The actual centered radial Euler potential tends to zero, for recovery
of the original multiplier after Volterra profile normalization. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

theorem pekarRadialPotentialProfile_tendsto_zero (u : SobolevRealWeakSpace 1) :
    Tendsto (pekarRadialPotentialProfile u) atTop (𝓝 0) := by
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
  have hv := pekarCoulombPotential_tendsto_zero (SobolevRealWeakSpace.toComplex u)
  have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hv.comp ht)
  change Tendsto (pekarRadialPotentialProfile u) atTop (𝓝 (0 : ℝ)) at h
  exact h

end Spatial.Analysis
