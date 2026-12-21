import ExcitationUpperBound.Pekar.LocalQuotientCutoff
import ExcitationUpperBound.Analysis.Sobolev.SobolevMultiplierContinuity

/-! Local quotient energy bounds on the original compact core. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace Spatial.Analysis

/-- Strict positivity gives an actual uniform lower bound on every closed ball. -/
lemma exists_groundState_ball_lower_bound (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : Continuous r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closedBall (0 : Spatial.EuclideanSpace3) R, c ≤ r x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : Spatial.EuclideanSpace3) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR⟩ hr.continuousOn
  exact ⟨r x, hpos x, fun y hy => hmin hy⟩

private lemma compact_derivative_sq_integrable (q : CompactSchwartzTest) (j : Fin 3) :
    Integrable (fun x => ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) := by
  let d := CompactSchwartzTest.coordinateDerivative j q
  have hd : MemLp (d.val : Spatial.EuclideanSpace3 → ℂ) 2 volume := d.val.memLp 2
  exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd

/-- The genuine compact transform controls every localized quotient derivative.
The lower bound is only required on the indicated ball. -/
theorem pekar_compact_local_quotient_energy (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (R c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x ∈ ball (0 : Spatial.EuclideanSpace3) R, c ≤ r x)
    (φ : CompactSchwartzTest) (j : Fin 3) :
    c ^ 2 * (∫ x in ball (0 : Spatial.EuclideanSpace3) R,
      ‖(CompactSchwartzTest.coordinateDerivative j
        (CompactSchwartzTest.groundStateQuotient r hr hpos φ)).val x‖ ^ 2) ≤
      pekarElectronForm u (compactTestToSobolev 1 φ) := by
  classical
  let q := CompactSchwartzTest.groundStateQuotient r hr hpos φ
  let W : Spatial.EuclideanSpace3 → ℝ := fun x =>
    r x ^ 2 * ∑ k : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative k q).val x‖ ^ 2
  obtain ⟨hWi, heq⟩ := pekar_compact_quotient_groundState_transform
    u hmass henergy r hr hpos hu φ
  have hWi' : Integrable W volume := hWi
  have hnonneg : ∀ x, 0 ≤ W x := fun x =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hdi := compact_derivative_sq_integrable q j
  have hpoint : ∀ x ∈ ball (0 : Spatial.EuclideanSpace3) R,
      c ^ 2 * ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2 ≤ W x := by
    intro x hx
    have hs : ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2 ≤
        ∑ k : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative k q).val x‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 =>
        ‖(CompactSchwartzTest.coordinateDerivative k q).val x‖ ^ 2)
        (fun k _ => sq_nonneg ‖(CompactSchwartzTest.coordinateDerivative k q).val x‖)
        (Finset.mem_univ j)
    have hc2 : c ^ 2 ≤ r x ^ 2 := by nlinarith [hbound x hx, hpos x]
    exact (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  calc
    c ^ 2 * (∫ x in ball (0 : Spatial.EuclideanSpace3) R,
        ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2) =
        ∫ x in ball (0 : Spatial.EuclideanSpace3) R,
          c ^ 2 * ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2 :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ x in ball (0 : Spatial.EuclideanSpace3) R, W x := by
      apply integral_mono_ae ((hdi.const_mul _).restrict) hWi'.restrict
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hpoint x hx
    _ ≤ ∫ x, W x := setIntegral_le_integral hWi' (Filter.Eventually.of_forall hnonneg)
    _ = pekarElectronForm u (compactTestToSobolev 1 φ) := heq.symm

end Spatial.Analysis
