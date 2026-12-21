import ExcitationUpperBound.Pekar.LocalQuotientEnergy
import ExcitationUpperBound.Pekar.Electron.ElectronPotentialForm

/-! The local quotient of an actual form-null H¹ vector has zero weak gradient.
The proof passes through the original compact core and fixed graph multiplier. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology
namespace Spatial.Analysis

private lemma localized_compact_first_norm (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (φ : CompactSchwartzTest) (j : Fin 3) :
    ‖LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (ball 0 R)
      ((compactTestToSobolev 1 (CompactSchwartzTest.mulSmooth
        (CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR).val
        ((CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ)).val
          (sobolevFirstIndex j))‖ ^ 2 =
    ∫ x in ball (0 : Spatial.EuclideanSpace3) R,
      ‖(CompactSchwartzTest.coordinateDerivative j
        (CompactSchwartzTest.groundStateQuotient r hr hpos φ)).val x‖ ^ 2 := by
  let p := CompactSchwartzTest.mulSmooth
    (CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR).val
    ((CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  have ht : ∀ᵐ x ∂(volume.restrict (ball (0 : Spatial.EuclideanSpace3) R)),
      (compactTestToSobolev 1 p).val (sobolevFirstIndex j) x =
        (CompactSchwartzTest.coordinateDerivative j p).val x := by
    rw [compactTestToSobolev_first_coordinate]
    exact ae_restrict_of_ae (CompactSchwartzTest.toLp_ae 2 _)
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (ball (0 : Spatial.EuclideanSpace3) R)
    ((compactTestToSobolev 1 p).val (sobolevFirstIndex j)), ht,
    ae_restrict_mem measurableSet_ball] with x hx ht hxball
  rw [hx, ht, CompactSchwartzTest.groundStateLocalCutoff_derivative r hr hpos R hR φ j
    (by simpa only [mem_ball_zero_iff] using hxball)]

/-- A genuine localized quotient graph, with every derivative zero on the
inner ball, for an arbitrary H¹ vector in the electron form's nullspace. -/
theorem exists_pekar_local_quotient_zero_gradient (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (hnull : pekarElectronForm u h = 0) (R : ℝ) (hR : 0 < R) :
    ∃ v : SobolevWeakSpace 1,
      v.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => ((spatialCutoff R x / r x : ℝ) : ℂ) * h.val (SobolevMultiIndex.zero 1) x) ∧
      ∀ j : Fin 3, LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
        (ball (0 : Spatial.EuclideanSpace3) R) (v.val (sobolevFirstIndex j)) = 0 := by
  let b := CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR
  let hb : ContDiff ℝ ∞ (b.val : Spatial.EuclideanSpace3 → ℂ) := b.val.smooth (⊤ : ℕ∞)
  obtain ⟨C, hCpos, hCb⟩ := exists_groundStateLocalCutoff_bounds r hr hpos R hR
  have hC : ∀ γ : SobolevMultiIndex 1, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b.val x‖ ≤ C γ :=
    fun γ => Eventually.of_forall (hCb γ)
  let v := sobolevMultiplication b.val hb C hC h
  refine ⟨v, ?_, ?_⟩
  · have hC0 : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
        ‖b.val x‖ ≤ C (SobolevMultiIndex.zero 1) := by
      simpa only [sobolevCoefficientDerivative_zero] using hC (SobolevMultiIndex.zero 1)
    change (sobolevMultiplication b.val hb C hC h).val _ =ᵐ[volume] _
    rw [sobolevMultiplication_zeroth]
    filter_upwards [(boundedMultiplier_ae b.val hb.continuous.measurable hC0
      (h.val (SobolevMultiIndex.zero 1))).symm] with x hx
    rw [hx, smul_eq_mul, CompactSchwartzTest.groundStateLocalCutoff_apply]
  · obtain ⟨c, hc, hcr⟩ := exists_groundState_ball_lower_bound r hr.continuous hpos R hR.le
    obtain ⟨_, _, φ, _, _, _, hφ⟩ := exists_sobolevCore_approximation 1 h
    have hv := sobolevMultiplication_tendsto b.val hb C hC h
      (fun n => compactTestToSobolev 1 (φ n)) hφ
    have he := pekarElectronForm_tendsto_of_sobolev_tendsto u h hmass henergy
      (fun n => compactTestToSobolev 1 (φ n)) hφ
    rw [hnull] at he
    intro j
    let A := LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (ball (0 : Spatial.EuclideanSpace3) R)
    have hnorm := ((A.continuous.comp (sobolevCoordinateCLM 1 (sobolevFirstIndex j)).continuous).tendsto v).comp hv
    have hlim := (hnorm.norm.pow 2).const_mul (c ^ 2)
    have hle : c ^ 2 * ‖A (v.val (sobolevFirstIndex j))‖ ^ 2 ≤ (0 : ℝ) := by
      apply le_of_tendsto_of_tendsto hlim he
      apply Eventually.of_forall
      intro n
      change c ^ 2 * ‖A ((sobolevMultiplication b.val hb C hC
        (compactTestToSobolev 1 (φ n))).val (sobolevFirstIndex j))‖ ^ 2 ≤
          pekarElectronForm u (compactTestToSobolev 1 (φ n))
      rw [sobolevMultiplication_compactTest]
      rw [localized_compact_first_norm r hr hpos R hR (φ n) j]
      exact pekar_compact_local_quotient_energy u hmass henergy r hr hpos hu R c hc.le
        (fun x hx => hcr x (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx).le)) (φ n) j
    have hz : ‖A (v.val (sobolevFirstIndex j))‖ = 0 := by
      have hn2 : ‖A (v.val (sobolevFirstIndex j))‖ ^ 2 ≤ 0 :=
        (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp (by
          simpa only [mul_zero] using hle)
      nlinarith [sq_nonneg ‖A (v.val (sobolevFirstIndex j))‖,
        norm_nonneg (A (v.val (sobolevFirstIndex j)))]
    exact norm_eq_zero.mp hz

end Spatial.Analysis
