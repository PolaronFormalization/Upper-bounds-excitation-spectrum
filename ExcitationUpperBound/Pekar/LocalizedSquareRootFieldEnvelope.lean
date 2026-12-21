import ExcitationUpperBound.Pekar.SquareRootFieldDampingProducts
import ExcitationUpperBound.Pekar.Translations.TranslatedElectronEnvelope
import ExcitationUpperBound.Trial.Electron.ElectronTranslationPairing
import ExcitationUpperBound.Trial.Electron.ElectronMultiplierAmplification

/-! The localized translated singular field has an integrable exterior
translation envelope, including its literal number-damping preimage. -/
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter
namespace Spatial.Analysis
open Bosons
variable {I : Type*}
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

theorem pekarTranslatedCutoffDampedFieldProduct
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) :
    electronOperatorAmplification bF
      (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
      (electronTranslationL2 y
        (numberDampedElectronFieldPreimage A z (pekarInteractionCutoffSmearing M hM) ψ r hr0 hr1 v))=
      numberDampedElectronFieldPreimage A (z+y) (pekarInteractionCutoffSmearing M hM)
        ((pekarTranslatedCutoffElectron R hR (-y)).val (SobolevMultiIndex.zero 1)) r hr0 hr1 v := by
  let F := numberDampedElectronFieldPreimage A z (pekarInteractionCutoffSmearing M hM) ψ r hr0 hr1 v
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [electronOperatorAmplification_cutoff_ae bF R hR (electronTranslationL2 y F),
    electronTranslationL2_ae y F,
    hp.ae (numberDampedElectronFieldPreimage_ae A z (pekarInteractionCutoffSmearing M hM) ψ r hr0 hr1 v),
    hp.ae pekarCenteredRepresentative_ae,
    numberDampedElectronFieldPreimage_ae A (z+y) (pekarInteractionCutoffSmearing M hM)
      ((pekarTranslatedCutoffElectron R hR (-y)).val (SobolevMultiIndex.zero 1)) r hr0 hr1 v,
    pekarTranslatedCutoffElectron_ae R hR (-y)] with x hC hT hF hψ hG hχ
  change electronOperatorAmplification bF _ (electronTranslationL2 y F) x=_
  rw [hC,hT,hF,hG,hχ]
  change (spatialCutoff R x:ℂ) • (ψ (x+y) • _)=_
  rw [hψ,pekarTranslatedCutoffRepresentative,sub_neg_eq_add,smul_smul]
  have he : transformedTranslatedSmearing A z (pekarInteractionCutoffSmearing M hM) (x+y)=
      transformedTranslatedSmearing A (z+y) (pekarInteractionCutoffSmearing M hM) x := by
    unfold transformedTranslatedSmearing
    congr 2
    abel
  rw [he]

/-- Exact rewriting of the localized preimage in terms of χ_{R,-y}. -/
theorem pekarLocalizedSquareRootFieldDampingPreimage_eq_product
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) :
    pekarLocalizedSquareRootFieldDampingPreimage bF A R hR y z M hM r hr0 hr1 v=
      pekarSquareRootFieldProductDampingPreimage bF A (z+y) M hM
        (pekarTranslatedCutoffElectron R hR (-y)) r hr0 hr1 v := by
  rw [pekarLocalizedSquareRootFieldDampingPreimage,
    pekarLocalizedSquareRootOperator_amplification,pekarTranslatedCutoffDampedFieldProduct]
  rfl

/-- Uniform exterior decay, with harmless exponential growth in the
localization radius. At R=α the exterior physical Gaussian absorbs it. -/
theorem pekarLocalizedSquareRootFieldDampingPreimage_exterior_bound
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (y z : Spatial.EuclideanSpace3)
      (M : ℝ) (hM : 0<M),1≤M → ∀ v : Spatial.Bosons.BosonicFockSpace,
      ‖pekarLocalizedSquareRootFieldDampingPreimage bF A R hR y z M hM r hr0 hr1 v‖≤
        C*Real.exp (pekarElectronDecayRate*R)*Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*‖v‖ := by
  obtain ⟨C,hC,hχ⟩ := pekarTranslatedCutoffElectron_exponential_envelope
  let B := (r+r⁻¹)*pekarSquareRootFieldProductConstant A*numberDampingHalfConstant r
  have hB : 0≤B := by
    dsimp only [B]
    positivity [pekarSquareRootFieldProductConstant_nonneg A,numberDampingHalfConstant_nonneg r]
  refine ⟨B*C,mul_nonneg hB hC,fun bF R hR hR1 y z M hM hM1 v => ?_⟩
  rw [pekarLocalizedSquareRootFieldDampingPreimage_eq_product]
  have h := pekarSquareRootFieldProductDampingPreimage_norm bF A (z+y) M hM hM1
    (pekarTranslatedCutoffElectron R hR (-y)) r hr0 hr1 v
  have hb := hχ R hR hR1 (-y)
  rw [norm_neg] at hb
  exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hB)
    (norm_nonneg v)).trans_eq (by ring))

end Spatial.Analysis
