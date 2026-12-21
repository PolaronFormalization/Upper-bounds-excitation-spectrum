import ExcitationUpperBound.Pekar.Electron.ElectronGroundStateGap

/-! Actual compactness excludes a normalized orthogonal zero-energy sequence. -/
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- The positive free remainder prevents loss of mass in a hypothetical
normalized orthogonal sequence whose electron form tends to zero. -/
theorem pekarElectronForm_no_normalized_zero_sequence (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (v : ℕ → SobolevWeakSpace 1)
    (hv : ∀ n, ‖(v n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (ho : ∀ n, ⟪(v n).val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0)
    (ha : Tendsto (fun n => pekarElectronForm u (v n)) atTop (𝓝 0)) : False := by
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ ha).exists_norm_le
  obtain ⟨B, hB⟩ := pekarElectronForm_normalized_sublevel_bounded u hmass henergy A
  have hb (n : ℕ) : ‖v n‖ ≤ B := hB (v n) (hv n)
    ((le_abs_self _).trans (hA _ ⟨n, rfl⟩))
  obtain ⟨σ, hσ, g, hg, hw, hliminf, hcoord, hlocal⟩ :=
    SobolevWeakSpace.exists_weak_boundedSetSubsequence v hb
  have hl (R : ℝ) (_hR : 0 < R) := hlocal (closedBall (0 : Spatial.EuclideanSpace3) R)
    (isBounded_closedBall)
  have hs := pekarElectronForm_weak_local_splitting u (fun n => v (σ n)) g hw hl
  have hav := ha.comp hσ.tendsto_atTop
  have hfree : ∀ n, 0 ≤ sobolevGradientNorm (v (σ n) - g) ^ 2 -
      3 * pekarMassEnergy 1 * ‖(v (σ n) - g).val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
    intro n
    have he : 3 * pekarMassEnergy 1 ≤ 0 := by linarith [pekarMassEnergy_one_neg]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)).trans (sq_nonneg _))
  have hsum : Tendsto (fun n => pekarElectronForm u g +
      (sobolevGradientNorm (v (σ n) - g) ^ 2 -
        3 * pekarMassEnergy 1 * ‖(v (σ n) - g).val (SobolevMultiIndex.zero 1)‖ ^ 2))
      atTop (𝓝 0) := by
    convert hav.sub hs using 1
    · funext n
      dsimp only [Function.comp_def]
      ring
    · simp
  have hgle : pekarElectronForm u g ≤ 0 :=
    ge_of_tendsto hsum (Eventually.of_forall (fun n => le_add_of_nonneg_right (hfree n)))
  have hgz : pekarElectronForm u g = 0 :=
    le_antisymm hgle (pekarElectronForm_nonneg u hmass henergy g)
  obtain ⟨c, hc⟩ := pekarElectronForm_null u g hmass henergy r hr hpos hu hgz
  have horth : ⟪g.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
    have hh := hcoord (SobolevMultiIndex.zero 1) (u.val (SobolevMultiIndex.zero 1))
    have hh0 : Tendsto (fun n => ⟪(v (σ n)).val (SobolevMultiIndex.zero 1),
        u.val (SobolevMultiIndex.zero 1)⟫_ℂ) atTop (𝓝 0) := by
      simpa only [ho] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    exact tendsto_nhds_unique hh hh0
  have hunorm : ‖u.val (SobolevMultiIndex.zero 1)‖ = 1 := by
    nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  have hc0 : c = 0 := by
    rw [hc] at horth
    change ⟪c • u.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 at horth
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hunorm] at horth
    change star c * (1 : ℂ) ^ 2 = 0 at horth
    rw [one_pow, mul_one] at horth
    exact star_eq_zero.mp horth
  have hg0 : g = 0 := by simpa only [hc0, zero_smul] using hc
  have hfree0 : Tendsto (fun n => sobolevGradientNorm (v (σ n)) ^ 2 -
      3 * pekarMassEnergy 1 * ‖(v (σ n)).val (SobolevMultiIndex.zero 1)‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [hg0, sub_zero, pekarElectronForm_zero, zero_add] using hsum
  have hmu : -3 * pekarMassEnergy 1 ≤ 0 := by
    apply ge_of_tendsto hfree0
    apply Eventually.of_forall
    intro n
    rw [hv (σ n), mul_one]
    nlinarith [sq_nonneg (sobolevGradientNorm (v (σ n)))]
  linarith [pekarMassEnergy_one_neg]

end Spatial.Analysis
