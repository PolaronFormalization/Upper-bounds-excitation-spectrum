import ExcitationUpperBound.Pekar.LocalSobolevCube
import ExcitationUpperBound.Pekar.CubeSummation

/-! The global 10/3 estimate from the literal lattice cubes. Global
integrability is proved from the original L²/L⁶ representatives before summing. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

theorem integrable_sobolev_tenThirds (u : SobolevWeakSpace 1) :
    Integrable (fun x => ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) volume := by
  let f := u.val (SobolevMultiIndex.zero 1)
  have h2 : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) volume :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have h6 : Integrable (fun x => ‖f x‖ ^ (6 : ℕ)) volume :=
    (sobolev_memLp_six u).integrable_norm_pow (by norm_num)
  apply (h2.add h6).mono'
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).norm)
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    change ‖f x‖ ^ (10 / 3 : ℝ) ≤ ‖f x‖ ^ (2 : ℕ) + ‖f x‖ ^ (6 : ℕ)
    by_cases hx : ‖f x‖ ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (f x)) hx
        (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 10 / 3)
      have h' : ‖f x‖ ^ (10 / 3 : ℝ) ≤ ‖f x‖ ^ (2 : ℕ) := by
        simpa only [Real.rpow_ofNat] using h
      exact h'.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg (f x)) 6))
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx)
        (by norm_num : (10 / 3 : ℝ) ≤ 6)
      have h' : ‖f x‖ ^ (10 / 3 : ℝ) ≤ ‖f x‖ ^ (6 : ℕ) := by
        simpa only [Real.rpow_ofNat] using h
      exact h'.trans (le_add_of_nonneg_left (sq_nonneg _)))

lemma integral_pekarLocalEnergyDensity (u : SobolevWeakSpace 1) :
    (∫ x, pekarLocalEnergyDensity u x) = ‖u‖ ^ 2 := by
  have hi (β : SobolevMultiIndex 1) : Integrable (fun x => ‖u.val β x‖ ^ 2) volume :=
    (Lp.memLp (u.val β)).integrable_norm_pow (by norm_num)
  change (∫ x, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 +
    ∑ j : Fin 3, ‖u.val (sobolevFirstIndex j) x‖ ^ 2) = _
  rw [integral_add (hi _) (integrable_finsetSum Finset.univ (fun j _ => hi (sobolevFirstIndex j))),
    integral_finsetSum Finset.univ (fun j _ => hi (sobolevFirstIndex j))]
  simp only [← l2_norm_sq (𝕜 := ℂ)]
  have h := sobolevWeakSpace_norm_sq 1 u
  rw [sum_sobolevOrderOneIndex] at h
  exact h.symm

/-- The exact global lattice estimate, with an explicit common upper bound
on the unit-cube masses and the actual full H¹ norm. -/
theorem pekar_global_tenThirds_bound (u : SobolevWeakSpace 1) (M : ℝ) (hM : 0 ≤ M)
    (hmass : ∀ a : Fin 3 → ℤ,
      (∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2) ≤ M) :
    (∫ x, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
      27 * pekarLocalSobolevConstant * M ^ (2 / 3 : ℝ) * ‖u‖ ^ 2 := by
  have hC : 0 ≤ pekarLocalSobolevConstant := pekarLocalSobolevConstant_pos.le
  have hP : 0 ≤ M ^ (2 / 3 : ℝ) := Real.rpow_nonneg hM _
  have hlocal (a : Fin 3 → ℤ) :
      (∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
        (pekarLocalSobolevConstant * M ^ (2 / 3 : ℝ)) *
          ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x := by
    have hp := Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _))
      (hmass a) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    exact (pekar_local_tenThirds_bound a u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
        (integral_nonneg (pekarLocalEnergyDensity_nonneg u)))
  rw [integral_eq_tsum_pekarLatticeCube (integrable_sobolev_tenThirds u)]
  apply Real.tsum_le_of_sum_le
    (fun a => integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _))
  intro s
  calc
    _ ≤ ∑ a ∈ s, (pekarLocalSobolevConstant * M ^ (2 / 3 : ℝ)) *
        ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x :=
      Finset.sum_le_sum (fun a _ => hlocal a)
    _ = (pekarLocalSobolevConstant * M ^ (2 / 3 : ℝ)) *
        ∑ a ∈ s, ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (pekarLocalSobolevConstant * M ^ (2 / 3 : ℝ)) *
        (27 * ∫ x, pekarLocalEnergyDensity u x) :=
      mul_le_mul_of_nonneg_left (sum_integral_pekarEnlargedLatticeCube_le s
        (pekarLocalEnergyDensity_integrable u)
        (Eventually.of_forall (pekarLocalEnergyDensity_nonneg u))) (mul_nonneg hC hP)
    _ = _ := by rw [integral_pekarLocalEnergyDensity]; ring

/-- Vanishing of the unit-cube masses forces the genuine global 10/3 moment
to zero along every bounded original H¹ sequence. -/
theorem pekar_tenThirds_moment_tendsto_zero
    (u : ℕ → SobolevWeakSpace 1) (B : ℝ) (hB : ∀ k, ‖u k‖ ≤ B)
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (ht : Tendsto M atTop (𝓝 0))
    (hmass : ∀ k a, (∫ x in pekarLatticeCube a,
      ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2) ≤ M k) :
    Tendsto (fun k => ∫ x, ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ))
      atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  apply squeeze_zero
    (fun k => integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _))
    (fun k => (pekar_global_tenThirds_bound (u k) (M k) (hM k) (hmass k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB k) 2)
        (mul_nonneg (mul_nonneg (by norm_num) pekarLocalSobolevConstant_pos.le)
          (Real.rpow_nonneg (hM k) _))))
  have h := ((ht.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))).const_mul
    (27 * pekarLocalSobolevConstant)).mul_const (B ^ 2)
  simpa only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero, zero_mul] using h

end Spatial.Analysis
