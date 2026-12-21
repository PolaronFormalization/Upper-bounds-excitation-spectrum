import ExcitationUpperBound.Analysis.Sobolev.SobolevCoordinateLimits
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Derivatives in the original finite Sobolev graph can be checked on its
original L² coordinates. The derivative candidate is already in that graph;
this lemma adds no regularity hypothesis or new carrier. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- Finite-coordinate assembly of a scalar derivative in the actual Hᵐ norm. -/
theorem sobolev_hasDerivAt_of_coordinates {m : ℕ}
    (f : ℝ → SobolevWeakSpace m) (d : SobolevWeakSpace m) (a : ℝ)
    (h : ∀ β : SobolevMultiIndex m,
      HasDerivAt (fun t : ℝ => (f t).val β) (d.val β) a) :
    HasDerivAt f d a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_subtype_rng.mpr
  have hc : Tendsto
      (fun t : ℝ => fun β : SobolevMultiIndex m => (slope f a t).val β)
      (𝓝[≠] a) (𝓝 (fun β => d.val β)) := by
    apply tendsto_pi_nhds.mpr
    intro β
    have ht := (h β).tendsto_slope
    change Tendsto
      (fun t : ℝ => (t - a)⁻¹ • ((f t).val β - (f a).val β))
      (𝓝[≠] a) (𝓝 (d.val β)) at ht
    exact ht
  exact ((PiLp.continuous_toLp 2
    (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)).tendsto
      (fun β => d.val β)).comp hc

end Spatial.Analysis
