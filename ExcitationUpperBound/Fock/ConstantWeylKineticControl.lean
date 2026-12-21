import ExcitationUpperBound.Fock.ConstantWeylFormDomains
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- ORIGINAL constant fiber Weyl action, with actual full form membership. -/
def constantWeylFreeInput (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) : freeFormOperator.domain :=
  ⟨fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val,
    fiberWeyl_const_freeForm_mem f u⟩

theorem constantWeylFreeInput_value (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    (constantWeylFreeInput f u).val =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val := rfl

/-- Exact original electron kinetic action; no photon regularity of f is
required and no momentum/electron-domain packet is supplied. -/
theorem constantWeylFreeInput_momentum (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    freeMomentumModulus ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩ =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
        (freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) := by
  have h := fiberWeyl_const_radial_graph f
    ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩
  exact freeMomentumModulus.mem_graph_snd_inj
    (freeMomentumModulus.mem_graph ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩) h rfl

theorem constantWeylFreeInput_momentum_norm (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    ‖freeMomentumModulus ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩‖ =
      ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ := by
  rw [constantWeylFreeInput_momentum, LinearIsometryEquiv.norm_map]

end Spatial.Analysis
