import ExcitationUpperBound.Pekar.IntegratedGroundStateTransform
import ExcitationUpperBound.Analysis.ScaledCompactTests

/-! Actual compact quotients and their fixed compact localization coefficients.
The local derivative identity uses an open neighborhood, not a trace assertion. -/
noncomputable section
open MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace Spatial.Analysis
namespace CompactSchwartzTest

def groundStateQuotient (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x) (φ : CompactSchwartzTest) : CompactSchwartzTest :=
  mulSmooth (fun x => ((r x)⁻¹ : ℂ))
    (by simpa only [Function.comp_def, Pi.inv_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
      (Complex.ofRealCLM.contDiff.comp (hr.inv (fun x => (hpos x).ne')))) φ

@[simp] lemma groundStateQuotient_apply (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    (groundStateQuotient r hr hpos φ).val x = φ.val x / (r x : ℂ) := by
  change ((r x)⁻¹ : ℂ) * φ.val x = φ.val x / (r x : ℂ)
  rw [div_eq_mul_inv, mul_comm]

lemma groundStateProduct_quotient (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (φ : CompactSchwartzTest) :
    groundStateProduct r hr (groundStateQuotient r hr hpos φ) = φ := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [groundStateProduct_apply, groundStateQuotient_apply, Complex.real_smul]
  have hrne : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
  field_simp [hrne]
  <;> ring

/-- The fixed coefficient χ_R/r is itself an actual compact Schwartz test. -/
def groundStateLocalCutoff (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R) : CompactSchwartzTest :=
  groundStateQuotient r hr hpos (compactScaledCutoff R hR)

@[simp] lemma groundStateLocalCutoff_apply (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (x : Spatial.EuclideanSpace3) :
    (groundStateLocalCutoff r hr hpos R hR).val x = ((spatialCutoff R x / r x : ℝ) : ℂ) := by
  rw [groundStateLocalCutoff, groundStateQuotient_apply, compactScaledCutoff_apply, Complex.ofReal_div]

lemma groundStateLocalCutoff_mul_apply (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (mulSmooth (groundStateLocalCutoff r hr hpos R hR).val
      ((groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ).val x =
      spatialCutoff R x • (groundStateQuotient r hr hpos φ).val x := by
  rw [mulSmooth_apply, groundStateLocalCutoff_apply, groundStateQuotient_apply,
    Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Inside the actual open ball, localization preserves the quotient's
ordinary derivative by equality on a genuine neighborhood. -/
lemma groundStateLocalCutoff_derivative (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (φ : CompactSchwartzTest) (j : Fin 3) {x : Spatial.EuclideanSpace3}
    (hx : ‖x‖ < R) :
    (coordinateDerivative j (mulSmooth (groundStateLocalCutoff r hr hpos R hR).val
      ((groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ)).val x =
      (coordinateDerivative j (groundStateQuotient r hr hpos φ)).val x := by
  let b := groundStateLocalCutoff r hr hpos R hR
  have happly (y : Spatial.EuclideanSpace3) :
      (mulSmooth b.val (b.val.smooth (⊤ : ℕ∞)) φ).val y =
        spatialCutoff R y • (groundStateQuotient r hr hpos φ).val y :=
    groundStateLocalCutoff_mul_apply r hr hpos R hR φ y
  have he : ((mulSmooth b.val (b.val.smooth (⊤ : ℕ∞)) φ).val : Spatial.EuclideanSpace3 → ℂ) =ᶠ[𝓝 x]
      ((groundStateQuotient r hr hpos φ).val : Spatial.EuclideanSpace3 → ℂ) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    change (mulSmooth b.val (b.val.smooth (⊤ : ℕ∞)) φ).val y =
      (groundStateQuotient r hr hpos φ).val y
    rw [happly y, spatialCutoff_eq_one hR hy.le, one_smul]
  rw [coordinateDerivative_apply, coordinateDerivative_apply]
  exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j)) he.fderiv_eq

end CompactSchwartzTest

private lemma compact_coefficient_bounded {m : ℕ} (φ : CompactSchwartzTest) (β : SobolevMultiIndex m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖sobolevCoefficientDerivative β φ.val x‖ ≤ C := by
  let d := CompactSchwartzTest.coordinateWordDerivative β.word φ
  obtain ⟨C, hC⟩ := d.property.exists_bound_of_continuous d.val.continuous
  have heq : (d.val : Spatial.EuclideanSpace3 → ℂ) = sobolevCoefficientDerivative β φ.val :=
    CompactSchwartzTest.coordinateWordDerivative_coe β.word φ
  refine ⟨C, (norm_nonneg (d.val 0)).trans (hC 0), ?_⟩
  intro x
  rw [← heq]
  exact hC x

/-- Genuine finite coefficient bounds, sufficient to apply the existing
order-one multiplier and its verified continuity to a core sequence. -/
theorem exists_groundStateLocalCutoff_bounds (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R) :
    ∃ C : SobolevMultiIndex 1 → ℝ, (∀ β, 0 ≤ C β) ∧ ∀ β x,
      ‖sobolevCoefficientDerivative β (CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR).val x‖ ≤ C β := by
  choose C hC hb using fun β : SobolevMultiIndex 1 =>
    compact_coefficient_bounded (CompactSchwartzTest.groundStateLocalCutoff r hr hpos R hR) β
  exact ⟨C, hC, hb⟩

/-- Every compact trial has the literal quotient version of the transform. -/
theorem pekar_compact_quotient_groundState_transform (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (φ : CompactSchwartzTest) :
    Integrable (fun x => (r x) ^ 2 * ∑ j : Fin 3,
      ‖(CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.groundStateQuotient r hr hpos φ)).val x‖ ^ 2) volume ∧
    pekarElectronForm u (compactTestToSobolev 1 φ) =
      ∫ x, (r x) ^ 2 * ∑ j : Fin 3,
        ‖(CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.groundStateQuotient r hr hpos φ)).val x‖ ^ 2 := by
  have h := pekar_compact_groundState_transform u hmass henergy r hr hu
    (CompactSchwartzTest.groundStateQuotient r hr hpos φ)
  rw [CompactSchwartzTest.groundStateProduct_quotient] at h
  exact h

end Spatial.Analysis
