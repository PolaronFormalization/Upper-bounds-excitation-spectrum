import ExcitationUpperBound.Pekar.ConstrainedKernelResponseForm
import ExcitationUpperBound.Pekar.QuarticCubicRemainder

/-! The precise constrained electron kernel. Positivity on ψ-perp and the
actual dilation response eliminate a projection-created null direction. -/
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis

private lemma unit_form_add_right (h k l : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm h (k+l) = unitLinearizedRealForm h k + unitLinearizedRealForm h l := by
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  change (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex k + SobolevRealWeakSpace.toComplex l)⟫_ℂ +
      ⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
        (SobolevRealWeakSpace.toComplex k + SobolevRealWeakSpace.toComplex l).val (SobolevMultiIndex.zero 1)⟫_ℂ -
      ⟪pekarUnitLinearizedSource (SobolevRealWeakSpace.toComplex h),
        (SobolevRealWeakSpace.toComplex k + SobolevRealWeakSpace.toComplex l).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = _
  have hz := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_add
    (SobolevRealWeakSpace.toComplex k) (SobolevRealWeakSpace.toComplex l)
  simp only [sobolevCoordinateCLM_apply] at hz
  rw [sobolevGradientCLM.map_add, hz]
  simp only [inner_add_right, Complex.add_re, Complex.sub_re]
  ring

theorem pekarPhysicalLinearizedRealForm_symm (h k : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm h k = pekarPhysicalLinearizedRealForm k h := by
  apply mul_left_cancel₀ pekarUnitLinearizedFormScale_pos.ne'
  rw [← pekarUnitLinearizedRealForm_scaling, ← pekarUnitLinearizedRealForm_scaling,
    unitLinearizedRealForm_symm]

theorem pekarPhysicalLinearizedRealForm_add_right (h k l : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm h (k+l) =
      pekarPhysicalLinearizedRealForm h k + pekarPhysicalLinearizedRealForm h l := by
  apply mul_left_cancel₀ pekarUnitLinearizedFormScale_pos.ne'
  have hT : pekarUnitLinearizedTransport (k+l) =
      pekarUnitLinearizedTransport k + pekarUnitLinearizedTransport l :=
    pekarUnitLinearizedTransportLinear.map_add k l
  rw [mul_add, ← pekarUnitLinearizedRealForm_scaling, ← pekarUnitLinearizedRealForm_scaling,
    ← pekarUnitLinearizedRealForm_scaling, hT, unit_form_add_right]

theorem pekarPhysicalLinearizedRealForm_smul_right (c : ℝ) (h k : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm h (c • k) = c * pekarPhysicalLinearizedRealForm h k := by
  apply mul_left_cancel₀ pekarUnitLinearizedFormScale_pos.ne'
  have hT : pekarUnitLinearizedTransport (c • k) = c • pekarUnitLinearizedTransport k :=
    pekarUnitLinearizedTransportLinear.map_smul c k
  calc
    _ = unitLinearizedRealForm (pekarUnitLinearizedTransport h) (c • pekarUnitLinearizedTransport k) := by
      rw [← pekarUnitLinearizedRealForm_scaling, hT]
    _ = c * unitLinearizedRealForm (pekarUnitLinearizedTransport h) (pekarUnitLinearizedTransport k) := by
      rw [unitLinearizedRealForm_symm, positiveHalfSpaceGround_realForm_smul_left,
        unitLinearizedRealForm_symm (pekarUnitLinearizedTransport k) (pekarUnitLinearizedTransport h)]
    _ = _ := by rw [pekarUnitLinearizedRealForm_scaling]; ring

theorem pekarPhysicalLinearizedRealForm_add_left (h k l : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm (h+k) l =
      pekarPhysicalLinearizedRealForm h l + pekarPhysicalLinearizedRealForm k l := by
  rw [pekarPhysicalLinearizedRealForm_symm (h+k) l,
    pekarPhysicalLinearizedRealForm_add_right,
    pekarPhysicalLinearizedRealForm_symm l h, pekarPhysicalLinearizedRealForm_symm l k]

theorem pekarPhysicalLinearizedRealForm_smul_left (c : ℝ) (h k : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm (c • h) k = c * pekarPhysicalLinearizedRealForm h k := by
  rw [pekarPhysicalLinearizedRealForm_symm (c • h) k,
    pekarPhysicalLinearizedRealForm_smul_right, pekarPhysicalLinearizedRealForm_symm k h]

private def realValueLinear : SobolevRealWeakSpace 1 →ₗ[ℝ] Spatial.OnePhonon where
  toFun h := h.val (SobolevMultiIndex.zero 1)
  map_add' h k := by with_unfolding_all rfl
  map_smul' c h := by with_unfolding_all rfl

private def centeredMass : SobolevRealWeakSpace 1 →ₗ[ℝ] ℝ :=
  (innerSL ℝ (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))).toLinearMap.comp realValueLinear

private lemma centeredMass_apply (h : SobolevRealWeakSpace 1) :
    centeredMass h = ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℝ := rfl

private lemma centeredMass_reference : centeredMass pekarCenteredRealMinimizer = 1 := by
  change ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
    pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq, pekarCenteredMinimizer_mass]

private lemma centeredMass_eq_re (h : SobolevRealWeakSpace 1) :
    centeredMass h = (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  have hr := norm_add_sq_real (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
    ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1))
  have hc := norm_add_sq (𝕜 := ℂ) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
    ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1))
  change _ = _ + 2 * (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
    (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℂ).re + _ at hc
  rw [centeredMass_apply]
  linarith

private lemma tangent_form_nonneg (h : SobolevRealWeakSpace 1) (ho : centeredMass h = 0) :
    0 ≤ pekarPhysicalLinearizedRealForm h h := by
  rw [pekarPhysicalLinearizedRealForm_self]
  exact pekarQuarticQ_nonneg (SobolevRealWeakSpace.toComplex h) ho

private lemma tangent_null_pairing (h : SobolevRealWeakSpace 1) (ho : centeredMass h = 0)
    (hz : pekarPhysicalLinearizedRealForm h h = 0)
    (g : SobolevRealWeakSpace 1) (hg : centeredMass g = 0) :
    pekarPhysicalLinearizedRealForm g h = 0 := by
  have hp (t : ℝ) : 0 ≤ pekarPhysicalLinearizedRealForm g g +
      2 * t * pekarPhysicalLinearizedRealForm g h := by
    have ht := tangent_form_nonneg (g + t • h) (by
      simp only [map_add, map_smul, ho, hg, smul_eq_mul, mul_zero, add_zero])
    simp only [pekarPhysicalLinearizedRealForm_add_left, pekarPhysicalLinearizedRealForm_add_right,
      pekarPhysicalLinearizedRealForm_smul_left, pekarPhysicalLinearizedRealForm_smul_right,
      hz, mul_zero, add_zero, pekarPhysicalLinearizedRealForm_symm h g] at ht
    nlinarith
  by_contra hb
  let t := -(pekarPhysicalLinearizedRealForm g g + 1) /
    (2 * pekarPhysicalLinearizedRealForm g h)
  have he : pekarPhysicalLinearizedRealForm g g + 2 * t *
      pekarPhysicalLinearizedRealForm g h = -1 := by
    dsimp only [t]
    field_simp [hb]
    <;> ring
  have ht := hp t
  rw [he] at ht
  norm_num at ht

/-- Exact nullspace of the nonnegative real form on ψ-perp. The response
pairing excludes the extra multiplier created by tangent projection. -/
theorem constrainedHessian_kernel_iff (h : SobolevRealWeakSpace 1) :
    (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℝ = 0 ∧
      pekarPhysicalLinearizedRealForm h h = 0) ↔
      ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j • pekarCenteredRealDerivativeMode j := by
  change (centeredMass h = 0 ∧ pekarPhysicalLinearizedRealForm h h = 0) ↔ _
  have hη : centeredMass pekarPhysicalDilationResponse = 1/2 := by
    rw [centeredMass_eq_re]
    exact pekarPhysicalDilationResponse_mass_pairing
  constructor
  · rintro ⟨ho, hz⟩
    let c := pekarPhysicalLinearizedRealForm pekarCenteredRealMinimizer h
    have hgeneral (g : SobolevRealWeakSpace 1) :
        pekarPhysicalLinearizedRealForm g h = centeredMass g * c := by
      let k := g + (-centeredMass g) • pekarCenteredRealMinimizer
      have hk : centeredMass k = 0 := by
        simp only [k, map_add, map_smul, centeredMass_reference, smul_eq_mul, mul_one, add_neg_cancel]
      have he := tangent_null_pairing h ho hz k hk
      change pekarPhysicalLinearizedRealForm (g + (-centeredMass g) • pekarCenteredRealMinimizer) h = 0 at he
      rw [pekarPhysicalLinearizedRealForm_add_left, pekarPhysicalLinearizedRealForm_smul_left] at he
      change pekarPhysicalLinearizedRealForm g h + (-centeredMass g) * c = 0 at he
      linarith
    have hr := pekarPhysicalDilationResponse_form h
    rw [← centeredMass_eq_re, ho, mul_zero] at hr
    have hc : c = 0 := by
      have he := hgeneral pekarPhysicalDilationResponse
      rw [hη, hr] at he
      linarith
    apply (pekarPhysicalLinearizedRealForm_kernel_iff h).mp
    intro g
    rw [hgeneral, hc, mul_zero]
  · intro hs
    have hh := (pekarPhysicalLinearizedRealForm_kernel_iff h).mpr hs
    refine ⟨?_, hh h⟩
    have he := hh pekarPhysicalDilationResponse
    rw [pekarPhysicalDilationResponse_form] at he
    have hne : 2 * (3 * pekarMassEnergy 1) ≠ 0 := by nlinarith [pekarMassEnergy_one_neg]
    exact (centeredMass_eq_re h).trans ((mul_eq_zero.mp he).resolve_left hne)

end Spatial.Analysis
