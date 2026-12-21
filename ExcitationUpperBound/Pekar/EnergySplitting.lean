import ExcitationUpperBound.Pekar.RemainderFieldWeak
import ExcitationUpperBound.Pekar.CrossFieldLimit
import ExcitationUpperBound.Pekar.Field.FieldNormSplitting
import ExcitationUpperBound.Pekar.WeakNormSplitting

/-! Nonlocal Pekar splitting on the original H¹ graph. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- The interaction defect for an actual H¹-bounded, locally vanishing remainder. -/
theorem pekar_interaction_splitting (u : SobolevWeakSpace 1)
    (r : ℕ → SobolevWeakSpace 1) (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => ‖pekarDensityField (u + r k)‖ ^ 2 -
      ‖pekarDensityField u‖ ^ 2 - ‖pekarDensityField (r k)‖ ^ 2) atTop (𝓝 0) := by
  have hz (k : ℕ) : ‖(r k).val (SobolevMultiIndex.zero 1)‖ ≤
      ‖sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)‖ * M :=
    ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).le_opNorm (r k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg _))
  have hc := sobolevCrossDensityField_tendsto_zero_of_local_l2 u r _ hz hr
  have he := hc.const_smul (2 : ℝ)
  obtain ⟨C, hC, hd⟩ := exists_sobolevDensityLp65_norm_bound r M hb
  have hfield (k : ℕ) : ‖pekarDensityField (r k)‖ ≤ (4 / Real.sqrt 3) * C := by
    apply (rieszDualSobolevOperator_norm_le _).trans
    exact mul_le_mul_of_nonneg_left (hd k) (by positivity)
  have hw := pekarDensityField_weak_zero_of_local_l2 r M hb hr (pekarDensityField u)
  have hw' : Tendsto (fun k => ⟪pekarDensityField u, pekarDensityField (r k)⟫_ℂ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto 0).comp hw
  have ht := pekar_field_norm_splitting (pekarDensityField u)
    (fun k => pekarDensityField (r k)) (fun k => (2 : ℝ) • sobolevCrossDensityField u (r k))
    _ hfield hw' (by simpa only [smul_zero] using he)
  have hid (k : ℕ) : pekarDensityField (u + r k) =
      pekarDensityField u + pekarDensityField (r k) + (2 : ℝ) • sobolevCrossDensityField u (r k) := by
    have h := riesz_sobolevCoulombDensity_add u (r k)
    change pekarDensityField (u + r k) =
      pekarDensityField u + (2 : ℝ) • sobolevCrossDensityField u (r k) + pekarDensityField (r k) at h
    rw [h]
    abel
  simpa only [← hid] using ht

/-- The source's full energy splitting under actual weak H¹ and local L² convergence. -/
theorem pekar_energy_splitting (v : ℕ → SobolevWeakSpace 1) (u : SobolevWeakSpace 1)
    (hw : ∀ y : SobolevWeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k).val (SobolevMultiIndex.zero 1))) atTop
      (𝓝 (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (u.val (SobolevMultiIndex.zero 1))))) :
    Tendsto (fun k => pekarElectronEnergy (v k) - pekarElectronEnergy u -
      pekarElectronEnergy (v k - u)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := pekar_weak_sobolev_norm_bounded v u hw
  have hb (k : ℕ) : ‖v k - u‖ ≤ M + ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add (hM k) le_rfl)
  have hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k - u).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0) := by
    intro R hR
    have ht := (hl R hR).sub_const
      (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (u.val (SobolevMultiIndex.zero 1)))
    let L := (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (Metric.closedBall 0 R)).comp (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))
    change Tendsto (fun k => L (v k - u)) atTop (𝓝 0)
    change Tendsto (fun k => L (v k) - L u) atTop (𝓝 (L u - L u)) at ht
    simpa only [sub_self, map_sub] using ht
  have hd := pekar_interaction_splitting u (fun k => v k - u) _ hb hr
  have hk := pekar_weak_kinetic_splitting v u hw
  have ht := hk.sub hd
  have hsum (k : ℕ) : u + (v k - u) = v k := by abel
  have hid (k : ℕ) : pekarElectronEnergy (v k) - pekarElectronEnergy u -
      pekarElectronEnergy (v k - u) =
      (sobolevGradientNorm (v k) ^ 2 - sobolevGradientNorm u ^ 2 - sobolevGradientNorm (v k - u) ^ 2) -
      (‖pekarDensityField (v k)‖ ^ 2 - ‖pekarDensityField u‖ ^ 2 - ‖pekarDensityField (v k - u)‖ ^ 2) := by
    unfold pekarElectronEnergy
    ring
  simpa only [sub_zero, hsum, hid] using ht

end Spatial.Analysis
