import ExcitationUpperBound.Pekar.Electron.ElectronFormWeakLimit
import ExcitationUpperBound.Pekar.WeakNormSplitting

/-! Exact weak/local splitting of the actual electron form, retaining the
positive free remainder with the genuine Pekar multiplier. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

private lemma pekarField_real_inner_eq_complex_re (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

theorem pekarElectronForm_weak_local_splitting
    (u : SobolevWeakSpace 1) (v : ℕ → SobolevWeakSpace 1) (g : SobolevWeakSpace 1)
    (hw : ∀ y : SobolevWeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k).val (SobolevMultiIndex.zero 1))) atTop
      (𝓝 (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (SobolevMultiIndex.zero 1))))) :
    Tendsto (fun k => pekarElectronForm u (v k) - pekarElectronForm u g -
      (sobolevGradientNorm (v k - g) ^ 2 -
        3 * pekarMassEnergy 1 * ‖(v k - g).val (SobolevMultiIndex.zero 1)‖ ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := pekar_weak_sobolev_norm_bounded v g hw
  have hb (k : ℕ) : ‖v k - g‖ ≤ M + ‖g‖ :=
    (norm_sub_le _ _).trans (add_le_add (hM k) le_rfl)
  have hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k - g).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0) := by
    intro R hR
    have ht := (hl R hR).sub_const
      (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (SobolevMultiIndex.zero 1)))
    let L := (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (Metric.closedBall 0 R)).comp (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))
    change Tendsto (fun k => L (v k - g)) atTop (𝓝 0)
    change Tendsto (fun k => L (v k) - L g) atTop (𝓝 (L g - L g)) at ht
    simpa only [sub_self, map_sub] using ht
  have hp := pekar_fixed_field_pairing_tendsto_of_local_l2 u g
    (fun k => v k - g) _ hb hr
  have hp' : Tendsto (fun k => ⟪pekarDensityField u, pekarDensityField (v k)⟫_ℝ)
      atTop (𝓝 ⟪pekarDensityField u, pekarDensityField g⟫_ℝ) := by
    have he (k : ℕ) : g + (v k - g) = v k := by abel
    convert hp using 1
    · funext k
      rw [he]
      exact pekarField_real_inner_eq_complex_re
        (pekarDensityField u) (pekarDensityField (v k))
    · congr 1
      exact pekarField_real_inner_eq_complex_re
        (pekarDensityField u) (pekarDensityField g)
  have hk := pekar_weak_kinetic_splitting v g hw
  have hm := pekar_weak_mass_splitting v g hw
  have h := (hk.sub (hm.const_mul (3 * pekarMassEnergy 1))).sub
    ((hp'.sub_const ⟪pekarDensityField u, pekarDensityField g⟫_ℝ).const_mul 2)
  convert h using 1
  · funext k
    simp only [pekarElectronForm]
    ring
  · simp

end Spatial.Analysis
