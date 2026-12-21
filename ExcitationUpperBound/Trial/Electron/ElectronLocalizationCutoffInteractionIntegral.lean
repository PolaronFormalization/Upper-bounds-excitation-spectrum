import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCutoffInteractionCovariance
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCenterInner

/-! Exact averaged finite-cutoff interaction form on the original
electron-phonon carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform SpatialInteraction.Model

/-- A total choice of the localized free-form input, with zero on the null
exceptional set where the momentum domain is unavailable. -/
def electronLocalizationFormAt (L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.FreeFormDomain) : Spatial.Bosons.FreeFormDomain := by
  classical
  exact if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
    ⟨electronLocalization L y u.val, h⟩ else 0

theorem electronLocalizationFormAt_ae (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalizationFormAt L y u).val = electronLocalization L y u.val := by
  classical
  filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
  change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
    (⟨electronLocalization L y u.val, h⟩ : Spatial.Bosons.FreeFormDomain) else 0).val = _
  rw [dif_pos hy]

/-- The finite-cutoff form diagonal at a regular localization center is the
physical inner product of the two localized original-space vectors. -/
theorem electronLocalization_uvFieldForm_diagonal (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    uvFieldForm f
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain) =
      ⟪electronLocalization L y u.val,
        electronLocalization L y (grossFormFieldMap f (grossFormRootMap u))⟫_ℂ := by
  let uy : Spatial.Bosons.FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  calc
    uvFieldForm f uy uy =
        ⟪Spatial.Bosons.freeFormDomainInclusion uy,
          grossFormFieldMap f (grossFormRootMap uy)⟫_ℂ :=
      uvFieldForm_apply f uy uy
    _ = _ := by
      rw [freeFormDomainInclusion_apply]
      exact congrArg (fun w : Spatial.Bosons.ElectronPhononSpace => ⟪electronLocalization L y u.val, w⟫_ℂ)
        (electronLocalization_form_field_action L y f u hy)

/-- Exact averaged interaction at every finite ultraviolet cutoff. -/
theorem electronLocalization_uvCutoff_integral
    (L : ℝ) (hL : 0 < L) (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      uvCutoffForm α R hα hR (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      uvCutoffForm α R hα hR (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume) =
      uvCutoffForm α R hα hR u u := by
  classical
  let f := cutoffL2 α R hα hR
  let field := grossFormFieldMap f (grossFormRootMap u)
  have hpoint :
      (fun y : Spatial.EuclideanSpace3 =>
        uvCutoffForm α R hα hR (electronLocalizationFormAt L y u)
          (electronLocalizationFormAt L y u)) =ᵐ[volume]
      (fun y : Spatial.EuclideanSpace3 =>
        ⟪electronLocalization L y u.val, electronLocalization L y field⟫_ℂ) := by
    filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
    have hat : electronLocalizationFormAt L y u =
        (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain) := by
      apply Subtype.ext
      change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
        (⟨electronLocalization L y u.val, h⟩ : Spatial.Bosons.FreeFormDomain) else 0).val = _
      rw [dif_pos hy]
    change uvFieldForm f (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u) = _
    rw [hat, electronLocalization_uvFieldForm_diagonal L y f u hy]
  have hc := electronLocalizationCenterMass_ae L hL u.val
  have hf := electronLocalizationCenterMass_ae L hL field
  have hinner : Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪electronLocalization L y u.val, electronLocalization L y field⟫_ℂ) volume := by
    have hi := L2.integrable_inner (𝕜 := ℂ)
      (electronLocalizationCenterMass L hL u.val)
      (electronLocalizationCenterMass L hL field)
    apply hi.congr
    exact (hc.and hf).mono (fun y hy => by
      change ⟪electronLocalizationCenterMass L hL u.val y,
        electronLocalizationCenterMass L hL field y⟫_ℂ = _
      rw [hy.1, hy.2])
  constructor
  · exact hinner.congr hpoint.symm
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          ⟪electronLocalization L y u.val, electronLocalization L y field⟫_ℂ ∂volume :=
        integral_congr_ae hpoint
      _ = ⟪u.val, field⟫_ℂ := electronLocalization_inner_resolution L hL u.val field
      _ = uvCutoffForm α R hα hR u u := by
        have hp : uvFieldForm f u u = ⟪u.val, field⟫_ℂ := by
          rw [uvFieldForm_apply, freeFormDomainInclusion_apply]
        exact hp.symm

end Spatial.Analysis
