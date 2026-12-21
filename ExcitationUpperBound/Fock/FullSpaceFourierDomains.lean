import ExcitationUpperBound.Fock.FullSpaceFourierFields
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationRadialDomain
import StrongCoupling.Spatial.Interaction.GrossTransform.UniformFormBound

/-! Original unscaled number and electron momentum graphs under the actual
pointwise Fock Fourier unitary. These are the concrete domain transports
needed to reuse the existing phase-field projection estimates. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis SpatialInteraction.GrossTransform
variable {J : Type*}

/-- The unscaled physical number-half domain is invariant in this direction. -/
theorem fullSpaceFockFourier_numberHalf_mem (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) :
    fullSpaceFockFourier b u.val ∈ (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain := by
  apply (bochnerDiagonal_domain_iff_coordinates volume Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2)) _).mpr
  refine ⟨fullSpaceFockFourier b (Spatial.Bosons.physicalNumberPower (1/2) u),?_⟩
  filter_upwards [fullSpaceFockFourier_ae b u.val,
    fullSpaceFockFourier_ae b (Spatial.Bosons.physicalNumberPower (1/2) u),
    bochnerDiagonal_coordinates volume Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2)) u] with x hu hv hn
  change ∀ n, Spatial.Bosons.physicalNumberPower (1/2) u x n =
    (Spatial.Bosons.numberPowerCoefficient (1/2) n : ℂ) • u.val x n at hn
  intro n
  rw [hv,hu]
  change secondQuantization b physicalFourierUnitary (Spatial.Bosons.physicalNumberPower (1/2) u x) n = _
  rw [secondQuantization_sector,hn n]
  change _ = (Spatial.Bosons.numberPowerCoefficient (1/2) n : ℂ) •
    secondQuantization b physicalFourierUnitary (u.val x) n
  rw [secondQuantization_sector,map_smul]

def fullSpaceFockFourierNumberHalfInput (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) : (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain :=
  ⟨fullSpaceFockFourier b u.val,fullSpaceFockFourier_numberHalf_mem b u⟩

/-- Exact original Nhalf action, with no rescaling of the number operator. -/
theorem fullSpaceFockFourier_numberHalf_action (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) :
    Spatial.Bosons.physicalNumberPower (1/2) (fullSpaceFockFourierNumberHalfInput b u) =
      fullSpaceFockFourier b (Spatial.Bosons.physicalNumberPower (1/2) u) := by
  apply Lp.ext
  filter_upwards [bochnerDiagonal_coordinates volume Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2))
      (fullSpaceFockFourierNumberHalfInput b u),
    bochnerDiagonal_coordinates volume Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2)) u,
    fullSpaceFockFourier_ae b u.val,
    fullSpaceFockFourier_ae b (Spatial.Bosons.physicalNumberPower (1/2) u)] with x ht hn hu hv
  change ∀ n, Spatial.Bosons.physicalNumberPower (1/2) (fullSpaceFockFourierNumberHalfInput b u) x n =
    (Spatial.Bosons.numberPowerCoefficient (1/2) n : ℂ) • fullSpaceFockFourier b u.val x n at ht
  change ∀ n, Spatial.Bosons.physicalNumberPower (1/2) u x n =
    (Spatial.Bosons.numberPowerCoefficient (1/2) n : ℂ) • u.val x n at hn
  apply lp.ext
  funext n
  rw [ht n,hv]
  change (Spatial.Bosons.numberPowerCoefficient (1/2) n : ℂ) •
    (fullSpaceFockFourier b u.val x n) = secondQuantization b physicalFourierUnitary
      (Spatial.Bosons.physicalNumberPower (1/2) u x) n
  rw [hu]
  change (Spatial.Bosons.numberPowerCoefficient (1/2) n : ℂ) •
    secondQuantization b physicalFourierUnitary (u.val x) n =
    secondQuantization b physicalFourierUnitary (Spatial.Bosons.physicalNumberPower (1/2) u x) n
  rw [secondQuantization_sector,secondQuantization_sector,hn n,map_smul]

private theorem fullSpaceFockFourier_electronFourier (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.ElectronPhononSpace) :
    physicalFourierUnitary (fullSpaceFockFourier b u) =
      fullSpaceFockFourier b (physicalFourierUnitary u) :=
  smoothProduct_fourier_postcomp (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u

/-- Electron radial momentum commutes with Fock Fourier on its actual graph. -/
theorem fullSpaceFockFourier_radial_graph (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : freeMomentumModulus.domain) :
    (fullSpaceFockFourier b u.val,fullSpaceFockFourier b (freeMomentumModulus u)) ∈ freeMomentumModulus.graph := by
  have hs := freeMomentumModulus.mem_graph u
  have he := congrArg (fun A : Spatial.Bosons.ElectronPhononSpace →ₗ.[ℂ] Spatial.Bosons.ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at hs ⊢
  apply (fourierMultiplier_graph_iff_ae (fun p => ‖p‖^(1:ℝ)) _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae (fun p => ‖p‖^(1:ℝ)) _ _).mp hs
  rw [fullSpaceFockFourier_electronFourier,fullSpaceFockFourier_electronFourier]
  filter_upwards [h,fullSpaceFockFourier_ae b (physicalFourierUnitary u.val),
    fullSpaceFockFourier_ae b (physicalFourierUnitary (freeMomentumModulus u))] with p hp hu hv
  rw [hu,hv,← hp,map_smul]

/-- The transported vector lies in the original fixed physical form domain. -/
def fullSpaceFockFourierFormInput (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) : Spatial.Bosons.FreeFormDomain :=
  ⟨fullSpaceFockFourier b u.val,by
    change fullSpaceFockFourier b u.val ∈ freeFormOperator.domain
    rw [freeForm_domain_intersection]
    exact ⟨freeMomentumModulus.mem_domain_of_mem_graph
      (fullSpaceFockFourier_radial_graph b ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),
      fullSpaceFockFourier_numberHalf_mem b (uniformRootInput u)⟩⟩

/-- Original kinetic output under this exact form-domain transport. -/
theorem fullSpaceFockFourierFormInput_momentum (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    freeMomentumModulus ⟨(fullSpaceFockFourierFormInput b u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from fullSpaceFockFourierFormInput b u)⟩ =
      fullSpaceFockFourier b (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) :=
  freeMomentumModulus.mem_graph_snd_inj
    (freeMomentumModulus.mem_graph _) (fullSpaceFockFourier_radial_graph b _) rfl

/-- Original number output under this exact form-domain transport. -/
theorem fullSpaceFockFourierFormInput_number (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput (fullSpaceFockFourierFormInput b u)) =
      fullSpaceFockFourier b (Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)) := by
  have he : uniformRootInput (fullSpaceFockFourierFormInput b u) =
      fullSpaceFockFourierNumberHalfInput b (uniformRootInput u) := Subtype.ext rfl
  rw [he,fullSpaceFockFourier_numberHalf_action]

/-- The verified original form-graph norm is preserved as well as the ambient
norm. This norm is used for continuity estimates, never min-max normalization. -/
theorem fullSpaceFockFourierFormInput_norm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    ‖fullSpaceFockFourierFormInput b u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hv := uniformFreeEnergy_norm (fullSpaceFockFourierFormInput b u)
  have hu := uniformFreeEnergy_norm u
  rw [uniformFreeEnergy,freeFormDomainInclusion_apply,
    fullSpaceFockFourierFormInput_momentum,fullSpaceFockFourierFormInput_number] at hv
  have hp : ‖fullSpaceFockFourier b
      (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)‖ =
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ :=
    (fullSpaceFockFourier b).norm_map _
  have hn : ‖fullSpaceFockFourier b (Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u))‖ =
      ‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)‖ := (fullSpaceFockFourier b).norm_map _
  rw [hp,hn] at hv
  have ha : ‖(fullSpaceFockFourierFormInput b u).val‖ = ‖u.val‖ :=
    (fullSpaceFockFourier b).norm_map u.val
  rw [ha] at hv
  rw [uniformFreeEnergy,freeFormDomainInclusion_apply] at hu
  linarith

end Spatial.Bosons
