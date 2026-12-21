import ExcitationUpperBound.Trial.Projection.FiberProjectionNumberOperator
import ExcitationUpperBound.Energy.Product.ProductFormInput

/-! Exact original number pairing with the projected Pekar product on the left. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

theorem originalFiberNumber_pairing_of_strong_left
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u v : (jointMomentumNumber b).domain)
    (U : PhononNumberGraph) (hU : numberDomainEmbedding 1 zero_le_one U = u.val) :
    ⟪Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u),
      Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b v)⟫_ℂ =
      ⟪numberDomainNumber U, v.val⟫_ℂ := by
  let V := numberHalfGraphInput (originalFiberNumberInput b v)
  have hi : numberHalfWeightedInput (numberGraphFormInclusion U) =
      originalFiberNumberInput b u := by
    apply Subtype.ext
    exact (numberGraphToFormGraph_embedding U).trans hU
  have h := numberGraph_form_pairing U V
  have he : numberDomainEmbedding (1 / 2) (by norm_num) V = v.val :=
    numberHalfGraphInput_embedding (originalFiberNumberInput b v)
  have hv : numberHalfMap V = Spatial.Bosons.phononNumberPower (1 / 2)
      (originalFiberNumberInput b v) :=
    numberHalfGraphInput_value (originalFiberNumberInput b v)
  change ⟪Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2)
    (numberHalfWeightedInput (numberGraphFormInclusion U)), numberHalfMap V⟫_ℂ = _ at h
  rw [hi, hv, he] at h
  exact h

theorem pekarProductFiberFormInput_number_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) (v : (jointMomentumNumber b).domain) :
    ⟪Spatial.Bosons.phononNumberPower (1 / 2)
        (originalFiberNumberInput b (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ))),
      Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b v)⟫_ℂ =
      ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (pekarElectronProductL1 [] (conjugatedNumberOperator (pekarCoherentDisplacement α P) Γ)),
        v.val⟫_ℂ := by
  let g := pekarCoherentDisplacement α P
  let F := pekarElectronProductL1 [] Γ
  let U := fiberTrialNumberOperatorProjection b P g F
  have he : numberDomainEmbedding 1 zero_le_one U =
      (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val := by
    rw [fiberTrialNumberOperatorProjection_embedding b P g (L1.integrable_coeFn F),
      pekarProductFiberFormInput_val, numberGraphFormInclusion_apply,
      numberGraphToFormGraph_embedding]
    apply fiberTrialProjection_congr
    filter_upwards [pekarElectronProductL1_ae [] Γ] with x hx
    change numberDomainEmbedding 1 zero_le_one (F x) = _
    rw [hx, map_smul]
    rfl
  rw [originalFiberNumber_pairing_of_strong_left b _ v U he]
  congr 1
  rw [fiberTrialNumberOperatorProjection_number b P g (L1.integrable_coeFn F),
    fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  filter_upwards [pekarElectronProductL1_ae [] Γ,
    pekarElectronProductL1_ae [] (conjugatedNumberOperator g Γ)] with x hx hy
  change conjugatedNumberOperator g (F x) = _
  rw [hx, map_smul, hy]

end Spatial
