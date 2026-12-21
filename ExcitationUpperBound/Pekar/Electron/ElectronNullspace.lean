import ExcitationUpperBound.Pekar.LocalQuotientConstancy

/-! Full H¹ electron-form nullspace simplicity by actual local quotient limits
and positive-volume overlapping cube exhaustion. No spectral gap is assumed. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace Spatial.Analysis

private def nullspaceCube (n : ℕ) : Set Spatial.EuclideanSpace3 :=
  coordinateCube (-(n + 1 : ℝ)) (n + 1 : ℝ)

private lemma nullspaceCube_subset_ball (n : ℕ) :
    nullspaceCube n ⊆ ball (0 : Spatial.EuclideanSpace3) (4 * (n + 1 : ℝ)) := by
  intro x hx
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hsq (j : Fin 3) : (x j) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
    have hj := hx j
    have ha : 0 ≤ (n + 1 : ℝ) - x j := sub_nonneg.mpr hj.2
    have hb : 0 ≤ x j + (n + 1 : ℝ) := by linarith [hj.1]
    nlinarith [mul_nonneg ha hb]
  have he := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_three] at he
  rw [mem_ball_zero_iff]
  nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

private lemma nullspaceCube_zero_subset (n : ℕ) : nullspaceCube 0 ⊆ nullspaceCube n := by
  intro x hx j
  have hj : -(1 : ℝ) ≤ x j ∧ x j ≤ 1 := by
    simpa only [Set.mem_Icc, Nat.cast_zero, zero_add] using hx j
  change -(n + 1 : ℝ) ≤ x j ∧ x j ≤ (n + 1 : ℝ)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> linarith [hj.1, hj.2]

private lemma mem_nullspaceCube_some (x : Spatial.EuclideanSpace3) :
    ∃ n : ℕ, x ∈ nullspaceCube n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine ⟨n, fun j => ?_⟩
  have hj : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hlt : |x j| < (n + 1 : ℝ) := by linarith
  exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

/-- The nullspace of the actual electron form, on the full original H¹ graph,
is contained in the complex span of its positive smooth normalized ground state. -/
theorem pekarElectronForm_null (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (hnull : pekarElectronForm u h = 0) : ∃ c : ℂ, h = c • u := by
  let q : Spatial.EuclideanSpace3 → ℂ := fun x =>
    h.val (SobolevMultiIndex.zero 1) x / (r x : ℂ)
  have hcubes (n : ℕ) : ∃ c : ℂ, q =ᵐ[volume.restrict (nullspaceCube n)] (fun _ => c) := by
    exact pekar_null_quotient_constant_on_cube u h hmass henergy r hr hpos hu hnull
      (-(n + 1 : ℝ)) (n + 1 : ℝ) (4 * (n + 1 : ℝ)) (by linarith [show 0 < (n + 1 : ℝ) by positivity])
      (by positivity) (nullspaceCube_subset_ball n)
  choose c hc using hcubes
  have hne : (volume : Measure Spatial.EuclideanSpace3) (nullspaceCube 0) ≠ 0 := by
    rw [nullspaceCube, volume_coordinateCube _ _ (by norm_num)]
    norm_num
  have hsame (n : ℕ) : c n = c 0 := by
    have hh : q =ᵐ[volume.restrict (nullspaceCube 0)] (fun _ => c n) :=
      (hc n).filter_mono (ae_mono (Measure.restrict_mono (nullspaceCube_zero_subset n) le_rfl))
    haveI : NeBot (ae (volume.restrict (nullspaceCube 0))) := ae_restrict_neBot.mpr hne
    obtain ⟨x, hx, hy⟩ := (hh.and (hc 0)).exists
    exact hx.symm.trans hy
  have hglobal : q =ᵐ[volume] (fun _ => c 0) := by
    have hh : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
        x ∈ nullspaceCube n → q x = c 0 := by
      intro n
      have hs : MeasurableSet (nullspaceCube n) := (isClosed_coordinateCube _ _).measurableSet
      apply (ae_restrict_iff' hs).mp
      filter_upwards [hc n] with x hx
      exact hx.trans (hsame n)
    have hall := (ae_all_iff).mpr hh
    filter_upwards [hall] with x hx
    obtain ⟨n, hn⟩ := mem_nullspaceCube_some x
    exact hx n hn
  refine ⟨c 0, sobolevWeakSpace_zeroth_injective 1 ?_⟩
  apply Lp.ext
  filter_upwards [hglobal, hu, Lp.coeFn_smul (c 0) (u.val (SobolevMultiIndex.zero 1))] with x hx hux hs
  change h.val (SobolevMultiIndex.zero 1) x = ((c 0) • u.val (SobolevMultiIndex.zero 1)) x
  rw [hs]
  change h.val (SobolevMultiIndex.zero 1) x = c 0 * u.val (SobolevMultiIndex.zero 1) x
  rw [hux]
  change h.val (SobolevMultiIndex.zero 1) x / (r x : ℂ) = c 0 at hx
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (hpos x).ne')).mp hx

end Spatial.Analysis
