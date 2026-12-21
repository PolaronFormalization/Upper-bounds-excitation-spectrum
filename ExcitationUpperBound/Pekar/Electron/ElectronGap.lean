import ExcitationUpperBound.Pekar.Electron.ElectronGapCompactness

/-! The positive electron L² gap and equivalence with the original H¹ norm
on the actual L²-orthogonal complement of its positive ground state. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Spatial.Analysis

private theorem exists_normalized_electron_gap (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h : SobolevWeakSpace 1,
      ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 →
      ⟪h.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 →
      γ ≤ pekarElectronForm u h := by
  by_contra hn
  push_neg at hn
  have hex (n : ℕ) := hn (1 / (n + 1 : ℝ)) (by positivity)
  choose v hv ho ha using hex
  have ht : Tendsto (fun n => pekarElectronForm u (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => pekarElectronForm_nonneg u hmass henergy (v n))
      (fun n => (ha n).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact pekarElectronForm_no_normalized_zero_sequence u hmass henergy r hr hpos hu v hv ho ht

/-- A strictly positive L² gap, proved from actual compactness and nullspace simplicity. -/
theorem exists_pekarElectronForm_l2_gap (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h : SobolevWeakSpace 1,
      ⟪h.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 →
      γ * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≤ pekarElectronForm u h := by
  obtain ⟨γ, hγ, hgap⟩ := exists_normalized_electron_gap u hmass henergy r hr hpos hu
  refine ⟨γ, hγ, ?_⟩
  intro h ho
  by_cases hz : ‖h.val (SobolevMultiIndex.zero 1)‖ = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact pekarElectronForm_nonneg u hmass henergy h
  let c : ℝ := ‖h.val (SobolevMultiIndex.zero 1)‖⁻¹
  have hcunit : c ^ 2 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
    dsimp [c]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz)]
  have hmc : ‖(c • h).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
    change ‖c • h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact hcunit
  have hoc : ⟪(c • h).val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
    change ⟪(c : ℂ) • h.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0
    rw [inner_smul_left, ho, mul_zero]
  have hh := hgap (c • h) hmc hoc
  rw [pekarElectronForm_real_smul] at hh
  calc
    γ * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≤
        (c ^ 2 * pekarElectronForm u h) * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = (c ^ 2 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2) * pekarElectronForm u h := by ring
    _ = pekarElectronForm u h := by rw [hcunit, one_mul]

/-- On the actual orthogonal complement, the electron form is equivalent to
the original H¹ norm, with finite positive constants. -/
theorem exists_pekarElectronForm_h1_equivalence (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : SobolevWeakSpace 1,
      ⟪h.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 →
      c * ‖h‖ ^ 2 ≤ pekarElectronForm u h ∧ pekarElectronForm u h ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := exists_pekarElectronForm_l2_gap u hmass henergy r hr hpos hu
  obtain ⟨B, hB, hb⟩ := exists_pekarElectronPotential_pairing_bound u hmass henergy
  have he : 0 < -3 * pekarMassEnergy 1 := by linarith [pekarMassEnergy_one_neg]
  have hd : 0 < γ + B + 1 := by positivity
  refine ⟨γ / (γ + B + 1), 1 - 3 * pekarMassEnergy 1 + B,
    div_pos hγ hd, by linarith, ?_⟩
  intro h ho
  have hp := hb (h.val (SobolevMultiIndex.zero 1))
  have hpup := (abs_le.mp hp).2
  have hplow := (abs_le.mp hp).1
  have ha := pekarElectronForm_eq_potential u h
  have hn := sobolevOrderOne_norm_sq h
  have hm : 0 ≤ ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 := sq_nonneg _
  have hT : 0 ≤ sobolevGradientNorm h ^ 2 := sq_nonneg _
  have hfree : 0 ≤ (-3 * pekarMassEnergy 1) * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 :=
    mul_nonneg he.le hm
  have hgraph : ‖h‖ ^ 2 ≤ pekarElectronForm u h +
      (B + 1) * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hgraph hγ.le
  have h2 := mul_le_mul_of_nonneg_left (hgap h ho) (by linarith : 0 ≤ B + 1)
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith
  · rw [hn]
    have hcoef : 0 ≤ -3 * pekarMassEnergy 1 + B := by linarith
    have ht := mul_nonneg hcoef hT
    have hm' := mul_nonneg (by linarith : 0 ≤ B) hm
    nlinarith

end Spatial.Analysis
