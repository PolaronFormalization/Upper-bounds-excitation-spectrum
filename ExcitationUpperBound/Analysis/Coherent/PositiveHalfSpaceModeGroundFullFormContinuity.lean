import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundFullFormSource

/-! Continuity of the actual normalized real L₊ quadratic form on the
original real H¹ graph, derived from its exact bounded potential and Riesz
cross-field decomposition. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private def realSobolevInclusionCLM :
    SobolevRealWeakSpace 1 →L[ℝ] SobolevWeakSpace 1 :=
  LinearMap.mkContinuous
    { toFun := SobolevRealWeakSpace.toComplex
      map_add' := fun h k => Subtype.ext rfl
      map_smul' := fun t h => Subtype.ext rfl }
    1
    (fun h => by
      change ‖SobolevRealWeakSpace.toComplex h‖ ≤ 1 * ‖h‖
      rw [SobolevRealWeakSpace.norm_toComplex, one_mul])

private theorem full_realForm_eq_continuous_terms (h : SobolevRealWeakSpace 1) :
    let g := SobolevRealWeakSpace.toComplex h
    unitLinearizedRealForm h h =
      ‖sobolevGradientCLM g‖ ^ 2 +
      ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      (⟪positiveHalfSpaceGroundPotentialCLM
          (g.val (SobolevMultiIndex.zero 1)),
        g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re -
      8 * Real.pi * ‖positiveHalfSpaceGroundCrossFieldCLM g‖ ^ 2 := by
  dsimp only
  have hs := positiveHalfSpaceGround_full_source_pairing h
  dsimp only at hs
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  rw [Complex.sub_re, Complex.add_re,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hs]
  change ((‖sobolevGradientCLM (SobolevRealWeakSpace.toComplex h)‖ : ℂ) ^ 2).re +
    ((‖(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)‖ : ℂ) ^ 2).re -
    ((⟪positiveHalfSpaceGroundPotentialCLM
      ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)),
      (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℂ).re +
      8 * Real.pi * ‖positiveHalfSpaceGroundCrossFieldCLM
        (SobolevRealWeakSpace.toComplex h)‖ ^ 2) = _
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

theorem continuous_positiveHalfSpaceGround_full_realForm_diagonal :
    Continuous (fun h : SobolevRealWeakSpace 1 => unitLinearizedRealForm h h) := by
  let I := realSobolevInclusionCLM
  let G : SobolevRealWeakSpace 1 →L[ℝ]
      PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon) :=
    (sobolevGradientCLM.restrictScalars ℝ).comp I
  let Z : SobolevRealWeakSpace 1 →L[ℝ] Spatial.OnePhonon :=
    ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).restrictScalars ℝ).comp I
  let C : SobolevRealWeakSpace 1 →L[ℝ] Spatial.OnePhonon :=
    positiveHalfSpaceGroundCrossFieldCLM.comp I
  have hrep : (fun h : SobolevRealWeakSpace 1 => unitLinearizedRealForm h h) =
      fun h => ‖G h‖ ^ 2 + ‖Z h‖ ^ 2 -
        (⟪positiveHalfSpaceGroundPotentialCLM (Z h), Z h⟫_ℂ).re -
        8 * Real.pi * ‖C h‖ ^ 2 := by
    funext h
    exact full_realForm_eq_continuous_terms h
  rw [hrep]
  have hpot : Continuous (fun h : SobolevRealWeakSpace 1 =>
      (⟪positiveHalfSpaceGroundPotentialCLM (Z h), Z h⟫_ℂ).re) :=
    Complex.continuous_re.comp
      (((positiveHalfSpaceGroundPotentialCLM.continuous.comp Z.continuous).inner
        Z.continuous))
  exact (((G.continuous.norm.pow 2).add (Z.continuous.norm.pow 2)).sub hpot).sub
    (continuous_const.mul (C.continuous.norm.pow 2))

end Spatial.Analysis
