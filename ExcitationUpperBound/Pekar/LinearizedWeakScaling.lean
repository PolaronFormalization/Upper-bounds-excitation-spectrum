import ExcitationUpperBound.Pekar.LinearizedOperatorScaling
import ExcitationUpperBound.Analysis.ChoquardRealFormSymmetry

/-! Exact normalization constants and weak-form transport for physical L₊. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma pekarUnitChoquardScale_sq :
    pekarUnitChoquardScale ^ 2 = -3 * pekarMassEnergy 1 := by
  exact Real.sq_sqrt (by linarith [pekarMassEnergy_one_neg])

lemma pekarUnitLinearizedTransportFactor_sq :
    pekarUnitLinearizedTransportFactor ^ 2 =
      pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale ^ 3 := by
  unfold pekarUnitLinearizedTransportFactor
  rw [div_pow]
  have hA := dilationAmplitude_sq pekarUnitChoquardScale pekarUnitChoquardScale_pos
  have hne : dilationAmplitude pekarUnitChoquardScale ≠ 0 :=
    (Real.rpow_pos_of_pos pekarUnitChoquardScale_pos _).ne'
  apply (div_eq_iff (pow_ne_zero 2 hne)).mpr
  calc
    _ = pekarUnitChoquardAmplitude ^ 2 * 1 := by ring
    _ = pekarUnitChoquardAmplitude ^ 2 *
        (dilationAmplitude pekarUnitChoquardScale ^ 2 * pekarUnitChoquardScale ^ 3) := by rw [hA]
    _ = _ := by ring

lemma pekarUnitChoquard_amplitude_scale_fourth :
    pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale ^ 4 = 1 / (2 * Real.pi) := by
  have hμ : -3 * pekarMassEnergy 1 ≠ 0 := by linarith [pekarMassEnergy_one_neg]
  calc
    _ = (pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale ^ 2) *
      pekarUnitChoquardScale ^ 2 := by ring
    _ = ((1 / (2 * Real.pi)) / (-3 * pekarMassEnergy 1)) *
      (-3 * pekarMassEnergy 1) := by
        rw [pekarUnitChoquard_amplitude_scale_identity, pekarUnitChoquardScale_sq]
    _ = _ := div_mul_cancel₀ _ hμ

/-- The positive factor introduced by using the profile amplitude on tests,
in addition to the unitary spatial dilation. -/
def pekarUnitLinearizedFormScale : ℝ :=
  pekarUnitLinearizedTransportFactor ^ 2 * pekarUnitChoquardScale⁻¹ ^ 2

lemma pekarUnitLinearizedFormScale_pos : 0 < pekarUnitLinearizedFormScale := by
  unfold pekarUnitLinearizedFormScale
  exact mul_pos (sq_pos_of_pos pekarUnitLinearizedTransportFactor_pos)
    (sq_pos_of_pos (inv_pos.mpr pekarUnitChoquardScale_pos))

lemma pekarUnitLinearizedFormScale_eq :
    pekarUnitLinearizedFormScale = pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale := by
  unfold pekarUnitLinearizedFormScale
  rw [pekarUnitLinearizedTransportFactor_sq]
  field_simp [pekarUnitChoquardScale_pos.ne']

lemma pekarUnitLinearizedFormScale_coulomb :
    2 * (pekarUnitChoquardAmplitude ^ 4 * pekarUnitChoquardScale ^ 5) =
      pekarUnitLinearizedFormScale * (1 / Real.pi) := by
  rw [pekarUnitLinearizedFormScale_eq]
  calc
    _ = (pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale) *
      (2 * (pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale ^ 4)) := by ring
    _ = _ := by rw [pekarUnitChoquard_amplitude_scale_fourth]; field_simp

private lemma scaled_real_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c d : ℝ) (x y : E) :
    (⟪c • x, d • y⟫_ℂ).re = c * d * (⟪x, y⟫_ℂ).re := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_real_right, smul_eq_mul]
  change ((d : ℂ) * ((c : ℂ) * ⟪x, y⟫_ℂ)).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma transport_toComplex (h : SobolevRealWeakSpace 1) :
    SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h) =
      pekarUnitLinearizedTransportFactor • sobolevDilation pekarUnitChoquardScale
        pekarUnitChoquardScale_pos (SobolevRealWeakSpace.toComplex h) := by
  apply Subtype.ext
  rfl

private lemma transport_zeroth (h : SobolevRealWeakSpace 1) :
    (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)).val
      (SobolevMultiIndex.zero 1) =
      pekarUnitLinearizedTransportFactor •
        dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos
          ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)) := by
  rw [transport_toComplex]
  have hs := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_smul_of_tower
    pekarUnitLinearizedTransportFactor
    (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos
      (SobolevRealWeakSpace.toComplex h))
  exact hs.trans (congrArg (fun v : Spatial.OnePhonon => pekarUnitLinearizedTransportFactor • v)
    (sobolevDilation_zeroth _ _ _))

private lemma transport_gradient_pairing (h k : SobolevRealWeakSpace 1) :
    (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport k))⟫_ℂ).re =
      pekarUnitLinearizedFormScale *
        (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h),
          sobolevGradientCLM (SobolevRealWeakSpace.toComplex k)⟫_ℂ).re := by
  rw [transport_toComplex, transport_toComplex,
    sobolevGradientCLM.map_smul_of_tower, sobolevGradientCLM.map_smul_of_tower]
  calc
    _ = pekarUnitLinearizedTransportFactor * pekarUnitLinearizedTransportFactor *
      (⟪sobolevGradientCLM (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos
          (SobolevRealWeakSpace.toComplex h)),
        sobolevGradientCLM (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos
          (SobolevRealWeakSpace.toComplex k))⟫_ℂ).re := by
      with_unfolding_all exact (scaled_real_inner pekarUnitLinearizedTransportFactor
        pekarUnitLinearizedTransportFactor _ _)
    _ = _ := by
      rw [pekarLinearized_gradient_dilation]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      unfold pekarUnitLinearizedFormScale
      ring

private lemma transport_mass_pairing (h k : SobolevRealWeakSpace 1) :
    (⟪(SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)).val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport k)).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      pekarUnitLinearizedTransportFactor ^ 2 *
        (⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
          (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  rw [transport_zeroth, transport_zeroth]
  calc
    _ = pekarUnitLinearizedTransportFactor * pekarUnitLinearizedTransportFactor *
      (⟪dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos
          ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)),
        dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos
          ((SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1))⟫_ℂ).re := by
      with_unfolding_all exact (scaled_real_inner pekarUnitLinearizedTransportFactor
        pekarUnitLinearizedTransportFactor _ _)
    _ = _ := by
      rw [(dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos).inner_map_map
        (𝕜 := ℂ) ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1))
        ((SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1))]
      ring

private lemma transport_potential_pairing (h k : SobolevRealWeakSpace 1) :
    (⟪positiveHalfSpaceGroundPotentialCLM
      ((SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)).val (SobolevMultiIndex.zero 1)),
      (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport k)).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      pekarUnitLinearizedFormScale *
        (⟪pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
          pekarCenteredMinimizer_energy
            ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)),
          (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  rw [transport_zeroth, transport_zeroth,
    positiveHalfSpaceGroundPotentialCLM.map_smul_of_tower, pekarUnitPotential_dilation, smul_smul]
  calc
    _ = (pekarUnitLinearizedTransportFactor * (-3 * pekarMassEnergy 1)⁻¹) *
      pekarUnitLinearizedTransportFactor *
      (⟪dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos
          (pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
            pekarCenteredMinimizer_energy
              ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1))),
        dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos
          ((SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1))⟫_ℂ).re := by
      with_unfolding_all exact (scaled_real_inner
        (pekarUnitLinearizedTransportFactor * (-3 * pekarMassEnergy 1)⁻¹)
        pekarUnitLinearizedTransportFactor _ _)
    _ = _ := by
      rw [(dilationUnitary pekarUnitChoquardScale pekarUnitChoquardScale_pos).inner_map_map
        (𝕜 := ℂ)
        (pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
          pekarCenteredMinimizer_energy
            ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)))
        ((SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1))]
      have hscale : pekarUnitChoquardScale⁻¹ ^ 2 = (-3 * pekarMassEnergy 1)⁻¹ := by
        rw [inv_pow, pekarUnitChoquardScale_sq]
      unfold pekarUnitLinearizedFormScale
      rw [hscale]
      ring

/-- The physical and unit real H¹ forms intertwine with exactly the positive
factor coming from the manuscript's length and amplitude normalization. -/
theorem pekarUnitLinearizedRealForm_scaling (h k : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm (pekarUnitLinearizedTransport h) (pekarUnitLinearizedTransport k) =
      pekarUnitLinearizedFormScale * pekarPhysicalLinearizedRealForm h k := by
  have hs := choquardReal_source_pairing (pekarUnitLinearizedTransport h)
    (pekarUnitLinearizedTransport k)
  dsimp only at hs
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  simp only [Complex.sub_re, Complex.add_re]
  rw [hs, transport_gradient_pairing, transport_mass_pairing, transport_potential_pairing,
    pekarUnitLinearizedTransport_coulomb_pairing]
  have hc := realCoulombPairing_symm
    (sobolevCrossDensity_memLp_one pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k))
    (sobolevCrossDensity_memLp_three pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k))
    (sobolevCrossDensity_memLp_one pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
    (sobolevCrossDensity_memLp_three pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
  rw [hc, pekarPhysicalLinearizedRealForm_coulomb]
  have hnonlocal := pekarUnitLinearizedFormScale_coulomb
  have hmass : pekarUnitLinearizedFormScale * (-3 * pekarMassEnergy 1) =
      pekarUnitLinearizedTransportFactor ^ 2 := by
    unfold pekarUnitLinearizedFormScale
    rw [← pekarUnitChoquardScale_sq]
    field_simp [pekarUnitChoquardScale_pos.ne']
  unfold pekarElectronSesq
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [congrArg (fun t : ℝ => t * realCoulombPairing
    (sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
    (sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k))) hnonlocal,
    congrArg (fun t : ℝ => t *
      (⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
        (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re) hmass]

/-- Exact L² mass-pairing transport, shared by the constrained kernel and
its scaling response. This exposes the already proved normalization identity. -/
theorem pekarUnitLinearizedTransport_mass_pairing (h k : SobolevRealWeakSpace 1) :
    (⟪(SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)).val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport k)).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      pekarUnitLinearizedTransportFactor ^ 2 *
        (⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
          (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re :=
  transport_mass_pairing h k

end Spatial.Analysis
