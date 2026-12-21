import ExcitationUpperBound.Pekar.EnergySplitting
import ExcitationUpperBound.Pekar.Electron.ElectronPotentialForm

/-! The fixed minimizer field pairing is continuous under bounded weak H¹
sequences with actual local L² convergence. This is the precise compactness
input for the electron spectral gap. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

theorem pekar_fixed_field_pairing_tendsto_of_local_l2
    (u g : SobolevWeakSpace 1) (r : ℕ → SobolevWeakSpace 1)
    (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => (⟪pekarDensityField u, pekarDensityField (g + r k)⟫_ℂ).re)
      atTop (𝓝 (⟪pekarDensityField u, pekarDensityField g⟫_ℂ).re) := by
  have hz (k : ℕ) : ‖(r k).val (SobolevMultiIndex.zero 1)‖ ≤
      ‖sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)‖ * M :=
    ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).le_opNorm (r k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg _))
  have hcross := sobolevCrossDensityField_tendsto_zero_of_local_l2 g r _ hz hr
  have hweak := pekarDensityField_weak_zero_of_local_l2 r M hb hr (pekarDensityField u)
  have hweak' : Tendsto (fun k => ⟪pekarDensityField u, pekarDensityField (r k)⟫_ℂ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto 0).comp hweak
  have hinner : Continuous (fun z : Spatial.OnePhonon =>
      ⟪pekarDensityField u, (2 : ℝ) • z⟫_ℂ) := by fun_prop
  have hcross' : Tendsto (fun k =>
      ⟪pekarDensityField u, (2 : ℝ) • sobolevCrossDensityField g (r k)⟫_ℂ)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (hinner.tendsto 0).comp hcross
  have hfield (k : ℕ) : pekarDensityField (g + r k) =
      pekarDensityField g + pekarDensityField (r k) +
        (2 : ℝ) • sobolevCrossDensityField g (r k) := by
    have h := riesz_sobolevCoulombDensity_add g (r k)
    change pekarDensityField (g + r k) =
      pekarDensityField g + (2 : ℝ) • sobolevCrossDensityField g (r k) +
        pekarDensityField (r k) at h
    rw [h]
    abel
  have hconst : Tendsto (fun _ : ℕ => ⟪pekarDensityField u, pekarDensityField g⟫_ℂ)
      atTop (𝓝 ⟪pekarDensityField u, pekarDensityField g⟫_ℂ) := tendsto_const_nhds
  have hsum := (hconst.add hweak').add hcross'
  have hcomplex : Tendsto (fun k =>
      ⟪pekarDensityField u, pekarDensityField (g + r k)⟫_ℂ)
      atTop (𝓝 ⟪pekarDensityField u, pekarDensityField g⟫_ℂ) := by
    convert hsum using 1
    · funext k
      rw [hfield]
      simp only [inner_add_right]
    · simp
  exact (Complex.continuous_re.tendsto _).comp hcomplex

end Spatial.Analysis
