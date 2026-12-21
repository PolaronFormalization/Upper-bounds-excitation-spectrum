import ExcitationUpperBound.Fiber.ConfigurationFullSpaceSlices
import ExcitationUpperBound.Fock.ConstantWeylKineticControl
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual displaced state in the original complete full form domain. -/
def constantWeylFormInput (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) : Spatial.Bosons.FreeFormDomain :=
  ⟨fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val,
    fiberWeyl_const_freeForm_mem f u⟩

@[simp] theorem constantWeylFormInput_value (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    (constantWeylFormInput f u).val =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val := rfl

/-- Exact covariance of the ORIGINAL constructed number-graph slices. -/
theorem originalNumberGraphFamily_weyl_ae (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    originalNumberGraphFamily (constantWeylFormInput f u) =ᵐ[volume]
      (fun x => weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f
        (originalNumberGraphFamily u x)) := by
  have hu := originalNumberGraphFamily_embedding_ae u
  have hv := originalNumberGraphFamily_embedding_ae (constantWeylFormInput f u)
  have hw := fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u.val
  filter_upwards [hu, hv, hw] with x hux hvx hwx
  apply Subtype.ext
  have he : numberDomainEmbedding (1 / 2) (by norm_num)
      (originalNumberGraphFamily (constantWeylFormInput f u) x) =
      numberDomainEmbedding (1 / 2) (by norm_num)
        (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f (originalNumberGraphFamily u x)) := by
    calc
      _ = (constantWeylFormInput f u).val x := hvx
      _ = Spatial.Bosons.weylUnitary f (u.val x) := hwx
      _ = Spatial.Bosons.weylUnitary f (numberDomainEmbedding (1 / 2) (by norm_num)
          (originalNumberGraphFamily u x)) := congrArg (Spatial.Bosons.weylUnitary f) hux.symm
      _ = _ := (weylWeightedInput_embedding (1 / 2) (by norm_num) (by norm_num) f
          (originalNumberGraphFamily u x)).symm
  rw [numberDomainEmbedding_apply, numberDomainEmbedding_apply] at he
  exact he

end Spatial.Analysis
