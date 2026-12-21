import ExcitationUpperBound.Energy.Correction.CorrectionDamping

/-! Strict number damping gives a uniform number-half norm for every
actual electron Sobolev component of the correction. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial
open Analysis Bosons
variable {I : Type*}

/-- The actual correction graph agrees with the canonical damping graph lift. -/
theorem pekarCorrectionSobolevSection_damping_half_component
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace)
    (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    (β : SobolevMultiIndex 1) :
    (pekarCorrectionSobolevSection bF R hR L hL Γ).val β=
      (numberDampingHalfMap r hr0.le hr1).compLpL 2 volume
        ((pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z).val β) := by
  let U := (pekarCorrectionSobolevSection bF R hR L hL Γ).val β
  let Z := (pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z).val β
  have he := (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U
  have hd := (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).coeFn_compLpL Z
  change (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U =ᵐ[volume]
    fun x => numberDomainEmbedding (1/2) (by norm_num) (U x) at he
  rw [pekarCorrectionSobolevSection_component_ambient] at he
  rw [pekarCorrectionDampingPreimage_component bF R hR L hL r hr0 hr1 z Γ hΓ β] at hd
  apply Lp.ext
  filter_upwards [he,hd,(numberDampingHalfMap r hr0.le hr1).coeFn_compLpL Z]
    with x he hd hhalf
  apply numberFormGraph_embedding_injective
  rw [hhalf,numberDampingHalfMap_ambient]
  exact he.symm.trans hd

/-- Uniform number-half control, including every actual first electron derivative. -/
theorem pekarCorrectionSobolevSection_component_number_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace)
    (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    (β : SobolevMultiIndex 1) :
    ‖(pekarCorrectionSobolevSection bF R hR L hL Γ).val β‖≤
      numberDampingHalfConstant r * pekarCorrectionDampingBound r * ‖z‖ := by
  rw [pekarCorrectionSobolevSection_damping_half_component bF R hR L hL r hr0 hr1 z Γ hΓ β]
  let Z := (pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z).val β
  have hd : ‖(numberDampingHalfMap r hr0.le hr1).compLpL 2 volume Z‖≤
      numberDampingHalfConstant r * ‖Z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(numberDampingHalfMap r hr0.le hr1).coeFn_compLpL Z] with x hx
    rw [hx]
    exact numberDampingHalfMap_norm r hr0.le hr1 (Z x)
  have hZ : ‖Z‖≤pekarCorrectionDampingBound r * ‖z‖ :=
    (PiLp.norm_apply_le
      (pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z).val β).trans
      (pekarCorrectionDampingPreimage_sobolev_norm bF R hR hR1 L hL hL1 r hr0.le hr1 z)
  exact hd.trans ((mul_le_mul_of_nonneg_left hZ
    (numberDampingHalfConstant_nonneg r)).trans_eq (by ring))

end Spatial
