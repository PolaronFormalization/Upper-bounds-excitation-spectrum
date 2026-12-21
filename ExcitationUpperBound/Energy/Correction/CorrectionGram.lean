import ExcitationUpperBound.Energy.Correction.CorrectionDamping
import ExcitationUpperBound.Trial.Projection.NumberDampedFiberProjection
import ExcitationUpperBound.Analysis.CompactElectronNormBounds

/-!
# The actual correction norm in the physical fiber

The explicit damping preimage and its uniform H¹ estimate give the
leading α⁻³ projection scale. Compact electron support controls the
exterior term by its precise cubic volume factor.
-/

noncomputable section
set_option maxHeartbeats 1200000

namespace Spatial

open Analysis Bosons MeasureTheory

/-- Explicit physical correction norm coefficient, uniform in momentum
and the ultraviolet cutoff. -/
def pekarCorrectionGramBound (c r α R : ℝ) : ℝ :=
  pekarCorrectionDampingBound r ^ 2 *
    ((α ^ 3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
      (32/3 * Real.pi * R^3) * Real.exp (-c * α^2))

theorem pekarCorrectionGramBound_nonneg (c r : ℝ) {α R : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) :
    0 ≤ pekarCorrectionGramBound c r α R := by
  unfold pekarCorrectionGramBound
  exact mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hα _)) (gaussianMoment_nonneg 0 c)) (by positivity))

/-- The norm bound is for the original correction vector in the original
fiber form domain. Its preimage equality is a concrete number-damping
identity, and every electron and field estimate is discharged here. -/
theorem pekarCorrectionFiberFormInput_damped_norm_sq {I J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3)
      (R : ℝ) (hR : 0 < R), 1 ≤ R → ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (Γ : PhononNumberGraph) (z : Spatial.Bosons.BosonicFockSpace),
      numberDomainEmbedding 1 zero_le_one Γ =
        numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z →
      ‖(pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val‖ ^ 2 ≤
        pekarCorrectionGramBound c r α R * ‖z‖ ^ 2 := by
  have hr : |r| < 1 := by rwa [abs_of_pos hr0]
  obtain ⟨c, hc, hproj⟩ := numberDampedFiberProjection_norm_sq b r hr
  refine ⟨c, hc, ?_⟩
  intro bF α hα P R hR hR1 L hL hL1 Γ z hΓ
  let U := pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z
  let Z := U.val (SobolevMultiIndex.zero 1)
  have hsupport : ∀ᵐ x ∂volume, 2*R < ‖x‖ → Z x = 0 :=
    pekarCorrectionDampingPreimage_support bF R hR L hL r hr0.le hr1 z
  have hZ : Integrable Z := compactElectron_integrable Z (2*R) hsupport
  have hnorm : ‖Z‖ ≤ pekarCorrectionDampingBound r * ‖z‖ :=
    (PiLp.norm_apply_le U.val (SobolevMultiIndex.zero 1)).trans
      (pekarCorrectionDampingPreimage_sobolev_norm bF R hR hR1 L hL hL1 r hr0.le hr1 z)
  have htail := compactElectron_integral_norm_sq_le_cubic Z (2*R) (by positivity) hsupport
  have he : (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val =
      fiberTrialProjection b P (pekarCoherentDisplacement α P) (fun x => numberDamping r hr.le (Z x)) := by
    rw [pekarCorrectionFiberFormInput_physical_value]
    apply fiberTrialProjection_congr
    have ha := (numberDamping r hr.le).coeFn_compLpL Z
    have hid := pekarCorrectionDampingPreimage_component bF R hR L hL r hr0 hr1 z Γ hΓ
      (SobolevMultiIndex.zero 1)
    change (numberDamping r hr.le).compLpL 2 volume Z = _ at hid
    rw [hid] at ha
    exact ha
  rw [he]
  calc
    _ ≤ ‖Z‖^2 * (α^3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
        Real.exp (-c*α^2) * (∫ x, ‖Z x‖)^2 := hproj α hα P Z hZ
    _ ≤ ‖Z‖^2 * (α^3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
        Real.exp (-c*α^2) * ((4/3 * Real.pi * (2*R)^3) * ‖Z‖^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le)
    _ = ((α^3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
        (32/3 * Real.pi * R^3) * Real.exp (-c*α^2)) * ‖Z‖^2 := by ring
    _ ≤ ((α^3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
        (32/3 * Real.pi * R^3) * Real.exp (-c*α^2)) * (pekarCorrectionDampingBound r * ‖z‖)^2 := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      exact add_nonneg
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hα.le _)) (gaussianMoment_nonneg 0 c)) (by positivity)
    _ = _ := by unfold pekarCorrectionGramBound; ring

end Spatial
