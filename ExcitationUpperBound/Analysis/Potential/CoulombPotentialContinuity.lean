import ExcitationUpperBound.Analysis.Potential.CoulombPotentialBound
import Mathlib.Analysis.Convolution

/-! Local integrability of the actual Coulomb kernel and continuity on the compact core. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal Convolution
namespace Spatial.Analysis

lemma locallyIntegrable_complexCoulombKernel :
    LocallyIntegrable (fun z : Spatial.EuclideanSpace3 => (‖z‖ : ℂ)⁻¹) volume := by
  have h15 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    have he : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = (3 / 2 : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
      norm_num
    rw [← he]
    exact_mod_cast (show (1 : ℝ≥0) ≤ 3 / 2 by
      exact_mod_cast (show (1 : ℝ) ≤ 3 / 2 by norm_num))
  have hn : LocallyIntegrable (fun z : Spatial.EuclideanSpace3 =>
      (localCoulombKernel 1 z : ℂ)) volume :=
    (memLp_localCoulombKernel 1 (by norm_num)).ofReal.locallyIntegrable h15
  have hf : MemLp (farCoulombKernel 1) ∞ (volume : Measure Spatial.EuclideanSpace3) := by
    apply memLp_top_of_bound (measurable_farCoulombKernel 1).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (farCoulombKernel_nonneg 1 z)]
      simpa only [inv_one] using farCoulombKernel_le (by norm_num : (0 : ℝ) < 1) z)
  have hfar : LocallyIntegrable (fun z : Spatial.EuclideanSpace3 =>
      (farCoulombKernel 1 z : ℂ)) volume := hf.ofReal.locallyIntegrable (by simp)
  apply (hn.add hfar).congr
  exact Eventually.of_forall (fun z => by
    change (localCoulombKernel 1 z : ℂ) + (farCoulombKernel 1 z : ℂ) = (‖z‖ : ℂ)⁻¹
    rw [← Complex.ofReal_add, local_add_farCoulombKernel, Complex.ofReal_inv])

/-- For a compact smooth density, convolution with the locally integrable kernel is continuous. -/
theorem continuous_coulombPotential_compactTest (φ : CompactSchwartzTest) :
    Continuous (coulombPotential φ.val) := by
  let K : Spatial.EuclideanSpace3 → ℂ := fun z => (‖z‖ : ℂ)⁻¹
  have he : coulombPotential φ.val =
      (φ.val ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] K) := by
    funext x
    change (∫ y, (‖x - y‖ : ℂ)⁻¹ * φ.val y) = ∫ y, φ.val y * K (x - y)
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => mul_comm _ _)
  rw [he]
  exact φ.property.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
    φ.val.continuous locallyIntegrable_complexCoulombKernel

end Spatial.Analysis
