import ExcitationUpperBound.Fock.Weyl.WeylNumberForms
import StrongCoupling.Spatial.Fock.FiberWeyl
import ExcitationUpperBound.Fock.FullSpaceFourierDomains
import ExcitationUpperBound.Analysis.Coherent.CoherentElectronFrameContinuity

/-! The EXISTING fiberwise Weyl unitary with a constant phonon parameter
preserves the original full form domain and commutes with actual weak electron
derivatives. No momentum regularity of the phonon parameter is required. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

theorem fiberWeyl_const_eq_amplify (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.ElectronPhononSpace) :
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u =
      amplify volume (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) u := by
  apply Lp.ext
  filter_upwards [fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u,
    amplify_ae volume (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) u] with x hw ha
  exact hw.trans ha.symm

theorem fiberWeyl_const_electronFourier (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.ElectronPhononSpace) :
    physicalFourierUnitary (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (physicalFourierUnitary u) := by
  simp_rw [fiberWeyl_const_eq_amplify]
  exact smoothProduct_fourier_postcomp (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) u

/-- This single original multiplier-graph identity covers radial momentum and
all three coordinate momenta. -/
theorem fiberWeyl_const_fourierMultiplier_graph (f : Spatial.Bosons.OneBoson)
    (m : Spatial.EuclideanSpace3 → ℝ) (u v : Spatial.Bosons.ElectronPhononSpace)
    (hu : (u,v) ∈ (fourierMultiplier m).graph) :
    (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u,
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const v) ∈ (fourierMultiplier m).graph := by
  apply (fourierMultiplier_graph_iff_ae m _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae m u v).mp hu
  rw [fiberWeyl_const_electronFourier,fiberWeyl_const_electronFourier]
  filter_upwards [h,fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const (physicalFourierUnitary u),
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const (physicalFourierUnitary v)] with p hp hx hy
  rw [hx,hy,← hp,map_smul]

theorem fiberWeyl_const_radial_graph (f : Spatial.Bosons.OneBoson) (u : freeMomentumModulus.domain) :
    (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val,
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (freeMomentumModulus u)) ∈
      freeMomentumModulus.graph := by
  have hs := freeMomentumModulus.mem_graph u
  have he := congrArg (fun A : Spatial.Bosons.ElectronPhononSpace →ₗ.[ℂ] Spatial.Bosons.ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at hs ⊢
  exact fiberWeyl_const_fourierMultiplier_graph f (fun p => ‖p‖^(1:ℝ)) _ _ hs

theorem fiberWeyl_const_freeForm_mem (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val ∈ freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  refine ⟨freeMomentumModulus.mem_domain_of_mem_graph
    (fiberWeyl_const_radial_graph f ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),?_⟩
  have hb : eLpNormEssSup (fun _ : Spatial.EuclideanSpace3 => f) volume ≤ ENNReal.ofReal ‖f‖ :=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun _ => le_rfl))
  exact (fiberWeyl_number_domain_iff (1/2) (by norm_num) (by norm_num)
    (fun _ => f) stronglyMeasurable_const (hb.trans_lt ENNReal.ofReal_lt_top) u.val).mpr (uniformRootInput u).property

/-- The preserved original weak H¹ graph records commutation for every weak
component, including the zeroth component and all first electron derivatives. -/
theorem fiberWeyl_const_weak_electron_graph (f : Spatial.Bosons.OneBoson)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    ∃ H : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace,
      ∀ β : SobolevMultiIndex 1, H.val β =
        fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (G.val β) := by
  refine ⟨residualElectronSobolevFrame (Spatial.Bosons.weylUnitary f) G,?_⟩
  intro β
  change amplify volume (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) (G.val β) = _
  exact (fiberWeyl_const_eq_amplify f (G.val β)).symm

/-- Domain equality, using the EXISTING inverse Weyl unitary, not a separate
operator constructed for the proof. -/
theorem fiberWeyl_const_freeFormDomain_iff (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.ElectronPhononSpace) :
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u ∈ freeFormOperator.domain ↔
      u ∈ freeFormOperator.domain := by
  constructor
  · intro hu
    have hb := fiberWeyl_const_freeForm_mem (-f)
      (⟨fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u,hu⟩ : Spatial.Bosons.FreeFormDomain)
    have he : fiberWeylUnitary (fun _ => -f) stronglyMeasurable_const
        (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) = u := by
      calc
        _ = (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const).symm
            (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) :=
          (fiberWeylUnitary_symm_apply (fun _ => f) stronglyMeasurable_const _).symm
        _ = u := LinearIsometryEquiv.symm_apply_apply _ _
    exact he ▸ hb
  · intro hu
    exact fiberWeyl_const_freeForm_mem f ⟨u,hu⟩

end Spatial.Analysis
