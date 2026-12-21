import ExcitationUpperBound.Energy.Correction.CorrectionDamping
import ExcitationUpperBound.Trial.Electron.ElectronWeylBounds

/-! Global Gaussian localization for the actual correction coefficients,
including arbitrary scalar electron operators and every first derivative. -/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory
namespace Spatial
open Analysis Bosons

theorem pekarCorrection_component_damping_bound {I J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (A : OnePhonon →L[ℂ] OnePhonon)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (L : ℝ) (hL : 0<L),1≤L →
      ∀ (v : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph),
      numberDomainEmbedding 1 zero_le_one Γ=
        numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v →
      ∀ (β γ : SobolevMultiIndex 1) (α : ℝ) (P y z t : Spatial.EuclideanSpace3),
      let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
      ‖electronUnitaryPairing
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b z))
        (electronOperatorAmplification bF A (U.val β)) (electronTranslationL2 t (U.val γ))‖≤
        ‖A‖*(pekarCorrectionDampingBound r)^2*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖v‖^2 := by
  have hr : |r|<1 := by rwa [abs_of_pos hr0]
  obtain ⟨c,hc,h⟩ := pekarElectronWeyl_damping_bound b r hr
  refine ⟨c,hc,?_⟩
  intro bF A R hR hR1 L hL hL1 v Γ hΓ β γ α P y z t
  dsimp only
  let Z := pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 v
  let U := electronOperatorAmplification bF A (Z.val β)
  let V := electronTranslationL2 t (Z.val γ)
  have hU : (numberDamping r hr.le).compLpL 2 volume U=
      electronOperatorAmplification bF A
        ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val β) := by
    have hn := DFunLike.congr_fun (electronOperatorAmplification_naturality bF bF A
      (numberDamping r hr.le)) (Z.val β)
    change electronOperatorAmplification bF A ((numberDamping r hr.le).compLpL 2 volume (Z.val β))=
      (numberDamping r hr.le).compLpL 2 volume U at hn
    rw [← hn,pekarCorrectionDampingPreimage_component bF R hR L hL r hr0 hr1 v Γ hΓ β]
  have hV : (numberDamping r hr.le).compLpL 2 volume V=
      electronTranslationL2 t ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val γ) := by
    rw [electronTranslationL2_map,
      pekarCorrectionDampingPreimage_component bF R hR L hL r hr0 hr1 v Γ hΓ γ]
  have hZ (δ : SobolevMultiIndex 1) : ‖Z.val δ‖≤pekarCorrectionDampingBound r*‖v‖ :=
    (PiLp.norm_apply_le Z.val δ).trans
      (pekarCorrectionDampingPreimage_sobolev_norm bF R hR hR1 L hL hL1 r hr0.le hr1 v)
  have hUnorm : ‖U‖≤‖A‖*(pekarCorrectionDampingBound r*‖v‖) :=
    (electronOperatorAmplification_apply_norm_le bF A (Z.val β)).trans
      (mul_le_mul_of_nonneg_left (hZ β) (norm_nonneg A))
  have hVnorm : ‖V‖≤pekarCorrectionDampingBound r*‖v‖ := by
    rw [LinearIsometry.norm_map]
    exact hZ γ
  have hb := h α P y z U V
  rw [hU,hV] at hb
  exact hb.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hUnorm (Real.exp_pos _).le) hVnorm
    (norm_nonneg V) (by positivity [pekarCorrectionDampingBound_nonneg hr0.le])).trans_eq
    (by ring))

end Spatial
