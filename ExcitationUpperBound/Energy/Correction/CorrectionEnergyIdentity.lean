import ExcitationUpperBound.Trial.Projection.CompactElectronCenteredEnergy
import ExcitationUpperBound.Energy.Correction.CorrectionCenteredKernel
import ExcitationUpperBound.Energy.Correction.CorrectionSupports

/-! The correction kernel is exactly the original centered singular
fiber energy, and has the compact support used in its error estimates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace
variable {I J : Type*} [Countable I]

theorem pekarCorrectionCenteredKernel_eq_compact (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3) :
    let G:=pekarCorrectionSobolevSection bF R hR L hL Γ
    pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y=
      pekarCompactCenteredEnergyKernel b (electronNumberGraphBasis bF) bF α hα P G G y :=
  pekarCorrectionCenteredKernel_weightedSobolev b bF R hR L hL Γ α hα P y

theorem pekarCorrectionCenteredKernel_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) :
    Integrable (pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P) := by
  have hs:=pekarCorrectionSobolevSection_component_support bF R hR L hL Γ
  apply (pekarCompactCenteredEnergyKernel_integrable b (electronNumberGraphBasis bF) bF
    α hα P _ _ (2*R) hs hs).congr
  exact Filter.Eventually.of_forall (fun y =>
    (pekarCorrectionCenteredKernel_eq_compact b bF R hR L hL Γ α hα P y).symm)

/-- The completed kernel vanishes beyond twice the electron support radius. -/
theorem pekarCorrectionCenteredKernel_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3)
    (hy : 4*R<‖y‖) :
    pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y=0 := by
  rw [pekarCorrectionCenteredKernel_eq_compact]
  exact pekarCompactCenteredEnergyKernel_zero b (electronNumberGraphBasis bF) bF
    α hα P _ _ (2*R)
    (pekarCorrectionSobolevSection_component_support bF R hR L hL Γ)
    (pekarCorrectionSobolevSection_component_support bF R hR L hL Γ) y (by linarith)

theorem pekarCorrectionCenteredKernel_integral_eq (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) :
    let u:=pekarCorrectionFiberFormInput b bF α P R hR L hL Γ
    fiberHamiltonianForm b α hα P u u-
      ((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass):ℝ):ℂ)*⟪u.val,u.val⟫_ℂ=
      ∫ y,pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y := by
  have hs:=pekarCorrectionSobolevSection_component_support bF R hR L hL Γ
  have h:=compactElectronFiberFormInput_centered_pairing b (electronNumberGraphBasis bF) bF
    α hα P _ _ (2*R) hs hs
  apply h.trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y =>
    (pekarCorrectionCenteredKernel_eq_compact b bF R hR L hL Γ α hα P y).symm)

/-- Exact real energy identity for the actual correction trial. -/
theorem pekarCorrectionCenteredEnergy_integral (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) :
    let u:=pekarCorrectionFiberFormInput b bF α P R hR L hL Γ
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-
      (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2=
      ∫ y,(pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y).re := by
  dsimp only
  have h:=congrArg Complex.re (pekarCorrectionCenteredKernel_integral_eq b bF R hR L hL Γ α hα P)
  have hu : (⟪(pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val,
      (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val⟫_ℂ).re=
      ‖(pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ)
      (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val)
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hu] at h
  change _=(∫ y,pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y).re at h
  have hi : (∫ y,pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y).re=
      ∫ y,(pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y).re := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re
      (pekarCorrectionCenteredKernel_integrable b bF R hR L hL Γ α hα P)).symm
  exact h.trans hi

end Spatial
