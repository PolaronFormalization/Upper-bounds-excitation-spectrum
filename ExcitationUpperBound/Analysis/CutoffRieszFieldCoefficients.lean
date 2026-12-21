import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffRieszPairing
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponse
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Exact physical cutoff-field coefficients with the unitary Fourier
normalization and the negative interaction sign. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal NNReal
namespace Spatial.Analysis
set_option maxHeartbeats 1000000
local notation "E" => Spatial.EuclideanSpace3
local notation "cv" => dilationAmplitude (2 * Real.pi)
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem sixFifths_coe : ((6/5 : ℝ≥0) : ℝ≥0∞) = (6/5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6/5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1:ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1:ℝ) ≤ 6/5 by norm_num))⟩

theorem momentumBallProjection_riesz_support (L : ℝ) (f : Spatial.OnePhonon) :
    ∀ᵐ k ∂(volume : Measure E),
      ((‖k‖⁻¹ : ℝ) : ℂ) * momentumBallProjection L f k =
        (SpatialInteraction.Model.cutoff 1 L k : ℂ) * momentumBallProjection L f k := by
  filter_upwards [momentumBallProjection_ae L f] with k hk
  rw [hk]
  unfold momentumBallIndicator SpatialInteraction.Model.cutoff SpatialInteraction.Model.v
  by_cases h : ‖k‖ ≤ L <;> simp [h, div_eq_mul_inv]

theorem cutoffPacketPotential_projection (L : ℝ) (hL : 0 < L)
    (f : Spatial.OnePhonon) (x : E) :
    cutoffPacketPotential L hL (momentumBallProjection L f) x =
      cutoffPacketPotential L hL f x := by
  rw [cutoffPacketPotential_eq_integral, cutoffPacketPotential_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [momentumBallProjection_ae L f] with k hk
  rw [hk]
  unfold momentumBallIndicator SpatialInteraction.Model.cutoff SpatialInteraction.Model.v
  by_cases h : ‖k‖ ≤ L <;> simp [h]

/-- The actual L²→L⁶ Riesz extension equals the bounded physical packet
potential after a sharp ultraviolet cutoff. No false global L² inverse is used. -/
theorem rieszSobolevOperator_sharpCutoff_ae (L : ℝ) (hL : 0 < L)
    (f : Spatial.OnePhonon) :
    rieszSobolevOperator (sharpFourierCutoff L f) =ᵐ[volume]
      cutoffPacketPotential L hL (physicalFourierUnitary f) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (rieszSobolevOperator (sharpFourierCutoff L f))).locallyIntegrable (by norm_num))
    (cutoffPacketPotential_continuous L hL _).locallyIntegrable
  intro q hq hqs
  let φ : CompactSchwartzTest := CompactSchwartzTest.ofFunction
    (Complex.ofRealCLM ∘ q) (Complex.ofRealCLM.contDiff.comp hq)
      (hqs.comp_left (g := Complex.ofRealCLM) rfl)
  have he := rieszDualTest_inner_eq_packet φ L hL
    (momentumBallProjection L (physicalFourierUnitary f))
    (momentumBallProjection_riesz_support L (physicalFourierUnitary f))
  have hf : (physicalFourierUnitary (H := ℂ)).symm
      (momentumBallProjection L (physicalFourierUnitary f)) = sharpFourierCutoff L f := rfl
  rw [hf, rieszDualSobolevOperator_pairing] at he
  calc
    (∫ x, q x • rieszSobolevOperator (sharpFourierCutoff L f) x) =
        ∫ x, star ((CompactSchwartzTest.toLp (6/5) φ) x) *
          rieszSobolevOperator (sharpFourierCutoff L f) x := by
      apply integral_congr_ae
      filter_upwards [CompactSchwartzTest.toLp_ae (6/5) φ] with x hx
      rw [hx]
      change (q x : ℂ) * _ = star (q x : ℂ) * _
      simp only [Complex.star_def, Complex.conj_ofReal]
    _ = _ := he
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        dsimp only
        rw [cutoffPacketPotential_projection]
        change star (q x : ℂ) * _ = (q x : ℂ) * _
        simp only [Complex.star_def, Complex.conj_ofReal])

theorem negativeCutoffSmearing_inner (L : ℝ) (hL : 0 < L)
    (x : E) (f : Spatial.OnePhonon) :
    ⟪lpTranslation 2 x (Spatial.Bosons.physicalInverseNormCutoffSmearing (-cv) L hL), f⟫_ℂ =
      -cutoffPacketPotential L hL (physicalFourierUnitary f) x := by
  rw [← (physicalFourierUnitary (H := ℂ)).inner_map_map,
    pekarCutoffSmearing_fourier, inner_smul_left]
  simp only [Complex.ofReal_neg, map_neg, Complex.conj_ofReal, cutoffPacketPotential, neg_mul]

/-- The coefficient of the original negative cutoff interaction is precisely
minus the existing Riesz multiplier, with C_L before the internal projection. -/
theorem internalCutoffField_coefficient_ae (L : ℝ) (hL : 0 < L)
    (ψ : E → ℂ) (hψ : MemLp ψ 3 (volume : Measure E)) (f : Spatial.OnePhonon) :
    (fun x => ψ x * ⟪pekarComplexInternalProjection
      (lpTranslation 2 x (Spatial.Bosons.physicalInverseNormCutoffSmearing (-cv) L hL)), f⟫_ℂ) =ᵐ[volume]
      (fun x => -hessianRieszProduct ψ hψ (sharpFourierCutoff L (pekarComplexInternalProjection f)) x) := by
  have hs (g : Spatial.OnePhonon) : ⟪pekarComplexInternalProjection g, f⟫_ℂ =
      ⟪g, pekarComplexInternalProjection f⟫_ℂ :=
    pekarComplexInternalProjection_isPositive.isSymmetric g f
  filter_upwards [rieszSobolevOperator_sharpCutoff_ae L hL (pekarComplexInternalProjection f),
    hessianRieszProduct_ae ψ hψ (sharpFourierCutoff L (pekarComplexInternalProjection f))]
    with x hR hP
  change ψ x * ⟪pekarComplexInternalProjection
      (lpTranslation 2 x (Spatial.Bosons.physicalInverseNormCutoffSmearing (-cv) L hL)), f⟫_ℂ = _
  rw [hs, negativeCutoffSmearing_inner, hP, hR]
  ring

end Spatial.Analysis
