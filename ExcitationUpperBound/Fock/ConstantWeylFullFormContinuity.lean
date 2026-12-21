import ExcitationUpperBound.Analysis.StrongFamilyBochnerContinuity
import ExcitationUpperBound.Fock.ConstantWeylNumberGraphFamily
import ExcitationUpperBound.Fiber.FreeFormRadialNumberGraph
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

theorem continuous_constantWeyl_Bochner (U : Spatial.Bosons.ElectronPhononSpace) :
    Continuous (fun f : Spatial.Bosons.OneBoson => fiberWeylUnitary (fun _ => f) stronglyMeasurable_const U) := by
  simp_rw [fiberWeyl_const_eq_amplify]
  apply continuous_electron_compLp_strong_family
    (fun f => (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace))
  · intro u
    exact Spatial.Bosons.weylUnitary_strong_continuous u
  · intro f₀
    refine ⟨1, zero_le_one, ?_⟩
    intro f hf u
    exact (LinearIsometryEquiv.norm_map (Spatial.Bosons.weylUnitary f) u).le.trans_eq (one_mul _).symm

theorem continuous_constantWeyl_numberGraph
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun f : Spatial.Bosons.OneBoson =>
      (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f).compLpL 2 volume U) := by
  apply continuous_electron_compLp_strong_family
  · intro u
    exact weylWeightedMap_strong_continuous (1 / 2) (by norm_num) (by norm_num) u
  · intro f₀
    refine ⟨(2 + ‖f₀‖) ^ 2, sq_nonneg _, ?_⟩
    intro f hf u
    exact weylWeightedMap_local_bound (1 / 2) (by norm_num) (by norm_num) f₀ f hf u

theorem continuous_originalNumberGraphFamily_weyl (u : Spatial.Bosons.FreeFormDomain) :
    Continuous (fun f : Spatial.Bosons.OneBoson => originalNumberGraphFamily (constantWeylFormInput f u)) := by
  have he (f : Spatial.Bosons.OneBoson) : originalNumberGraphFamily (constantWeylFormInput f u) =
      (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f).compLpL 2 volume
        (originalNumberGraphFamily u) := by
    apply Lp.ext
    filter_upwards [originalNumberGraphFamily_weyl_ae f u,
      (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f).coeFn_compLpL
        (originalNumberGraphFamily u)] with x hl hr
    exact hl.trans hr.symm
  simp_rw [he]
  exact continuous_constantWeyl_numberGraph _

theorem constantWeylFormInput_radial (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    freeFormRadialMap (constantWeylFormInput f u) =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (freeFormRadialMap u) :=
  constantWeylFreeInput_momentum f u

/-- Strong continuity in the displacement on the ORIGINAL full energy form
graph, needed to remove the temporary band assumption in the Weyl identity. -/
theorem continuous_constantWeylFormInput (u : Spatial.Bosons.FreeFormDomain) :
    Continuous (fun f : Spatial.Bosons.OneBoson => constantWeylFormInput f u) := by
  have hK : Continuous (fun f : Spatial.Bosons.OneBoson => freeFormRadialMap (constantWeylFormInput f u)) := by
    simp_rw [constantWeylFormInput_radial]
    exact continuous_constantWeyl_Bochner _
  have hN : Continuous (fun f : Spatial.Bosons.OneBoson => originalNumberGraphFamilyCLM (constantWeylFormInput f u)) :=
    continuous_originalNumberGraphFamily_weyl u
  apply continuous_iff_continuousAt.mpr
  intro f₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hs := (((hK.tendsto f₀).sub_const (freeFormRadialMap (constantWeylFormInput f₀ u))).norm).add
    (((hN.tendsto f₀).sub_const (originalNumberGraphFamilyCLM (constantWeylFormInput f₀ u))).norm)
  have hs' : Tendsto (fun f : Spatial.Bosons.OneBoson =>
      ‖freeFormRadialMap (constantWeylFormInput f u) - freeFormRadialMap (constantWeylFormInput f₀ u)‖ +
      ‖originalNumberGraphFamilyCLM (constantWeylFormInput f u) -
        originalNumberGraphFamilyCLM (constantWeylFormInput f₀ u)‖) (𝓝 f₀) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, zero_add] using hs
  exact squeeze_zero (fun f => norm_nonneg _)
    (fun f => freeForm_radial_number_dist_bound (constantWeylFormInput f u) (constantWeylFormInput f₀ u)) hs'

end Spatial.Analysis
