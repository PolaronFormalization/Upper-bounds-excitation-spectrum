import ExcitationUpperBound.Trial.PhysicalTrialMap

/-! Exact centered energy of the actual corrected physical trial. -/

noncomputable section
set_option autoImplicit false
namespace Spatial
open Bosons Analysis
open scoped InnerProductSpace
variable {I J : Type*}

theorem correctedPekarTrialMap_centered_energy_expansion
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (e : ℝ) :
    let u:=pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    let v:=pekarCorrectionFiberFormInput b bF α P R hR L hL Γ
    let S:=correctedPekarTrialMap b bF α P R hR L hL Γ
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) S-e*‖S.val‖^2=
      (SpatialVariational.energy (fiberHamiltonianForm b α hα P) u-e*‖u.val‖^2)-
      2*α⁻¹*((fiberHamiltonianForm b α hα P u v).re-e*(⟪u.val,v.val⟫_ℂ).re)+
      α⁻¹^2*(SpatialVariational.energy (fiberHamiltonianForm b α hα P) v-e*‖v.val‖^2) :=
  hermitianForm_centered_energy_sub_real_smul (fiberHamiltonianForm b α hα P)
    (fiberHamiltonianForm_hermitian b α hα P) _ _ α⁻¹ e

end Spatial
