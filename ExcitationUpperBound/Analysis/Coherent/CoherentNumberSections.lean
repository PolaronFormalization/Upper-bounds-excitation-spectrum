import ExcitationUpperBound.Analysis.Coherent.CoherentJointResolutions
import ExcitationUpperBound.Analysis.Coherent.CoherentElectronFrameContinuity
import StrongCoupling.Spatial.Coherent.FiniteModeComplementNumberResolution
import StrongCoupling.Spatial.Fock.BochnerGraph

/-! Actual Bochner number-graph coefficients and finite coherent sections.
All output maps are the original number-domain inclusion and root-number map. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The physical root-number domain admits a representative in the original
complete pointwise number graph, through its existing Bochner unitary. -/
theorem exists_electronNumberGraph_lift (u : Spatial.Bosons.ElectronPhononSpace)
    (hu : u ∈ (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) :
    ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = u := by
  have he : (bochnerNumberPower (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2 : ℝ)).domain =
      (bochnerShiftedNumberPower (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2 : ℝ)).domain := by
    rw [bochnerNumberPower_domain_map,bochnerShiftedNumberPower_domain_map,
      Spatial.Bosons.numberPower_domain_eq _ _ (by norm_num)]
  let V : PhysicalNumberDomain (1/2) (by norm_num) :=
    show (bochnerShiftedNumberPower (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2 : ℝ)).domain from
      ⟨u,he ▸ hu⟩
  let U := (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).symm V
  refine ⟨U,?_⟩
  have h := numberGraphBochnerUnitary_inclusion (volume : Measure Spatial.EuclideanSpace3)
    Spatial.Bosons.Sector (1/2) (by norm_num) U
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change u = (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).compLpL 2 volume U at h
  calc
    _ = (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).compLpL 2 volume U := by
      apply Lp.ext
      filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
        (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).coeFn_compLpL U] with x ha hb
      rw [ha,hb,numberDomainEmbedding_apply,numberDomainInclusion_apply]
      rfl
    _ = u := h.symm

/-- Residual occupation coefficient in the actual electron L²(number graph). -/
def finiteModeElectronNumberCoefficient (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (p : Fin d → ℕ) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (finiteModeNumberGraphCoefficientCLM b p).compLpL 2 volume

theorem finiteModeElectronNumberCoefficient_embedding
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (p : Fin d → ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (finiteModeElectronNumberCoefficient b p U) =
    (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 volume
      ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)) := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL
      (finiteModeElectronNumberCoefficient b p U),
    (finiteModeNumberGraphCoefficientCLM b p).coeFn_compLpL U,
    (complementOccupationFock b).toSubmodule.subtypeL.coeFn_compLpL
      ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)),
    (finiteModeElectronCoefficientCLM b p).coeFn_compLpL
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x he hc hs hp hu
  change (finiteModeElectronNumberCoefficient b p U) x =
    finiteModeNumberGraphCoefficient b p (U x) at hc
  rw [he,hc,hs,hp,hu]
  exact finiteModeNumberGraphCoefficient_embedding b p (U x)

/-- Finite coherent section valued in the original electron number graph. -/
def finiteCoherentElectronNumberSection (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (z : Fin d → ℂ) : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  finiteCoherentExpansion (finiteModeHardOccupations d N)
    (fun p => finiteModeElectronNumberCoefficient b p U) (α • z)

/-- Exact Gaussian resolution of the genuine residual root-number output. -/
theorem finiteCoherentElectronNumberSection_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun z : Fin d → ℂ => ‖numberHalfMap.compLpL 2 volume
      (finiteCoherentElectronNumberSection b α N U z)‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖numberHalfMap.compLpL 2 volume
      (finiteCoherentElectronNumberSection b α N U z)‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N,
        ‖numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U)‖^2 :=
  finiteCoherentExpansion_operator_resolution_scaled α hα (finiteModeHardOccupations d N)
    (fun p => finiteModeElectronNumberCoefficient b p U) (numberHalfMap.compLpL 2 volume)

end Spatial.Analysis
