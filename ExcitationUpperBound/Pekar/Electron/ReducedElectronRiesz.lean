import ExcitationUpperBound.Pekar.Electron.ElectronEnergyHilbert
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual reduced inverse is the adjoint of the genuine L² inclusion
of the verified energy Hilbert space. Its values lie in the original H¹ graph. -/
noncomputable section
open MeasureTheory
open scoped ContDiff Topology InnerProductSpace
namespace Spatial.Analysis

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

/-- The actual zeroth-coordinate inclusion of the energy-normed orthogonal subspace. -/
def pekarElectronEnergyInclusion :
    letI : SeminormedAddCommGroup (pekarElectronOrthogonal u) :=
      (pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu).toSeminormedAddCommGroup
    (pekarElectronOrthogonal u) →L[ℂ] Spatial.OnePhonon := by
  letI : SeminormedAddCommGroup (pekarElectronOrthogonal u) :=
    (pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu).toSeminormedAddCommGroup
  refine ⟨(sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).toLinearMap.comp
    (pekarElectronOrthogonal u).subtype, ?_⟩
  exact (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous.comp continuous_subtype_val

/-- The Hilbert representation map, with values in the original H¹ space.
It is defined for all L² inputs; orthogonal inputs give the reduced inverse. -/
def pekarReducedInverseH1 : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 := by
  let N := pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := pekarElectronEnergyInner u hmass henergy r hr hpos hu
  letI : NormedAddCommGroup (pekarElectronOrthogonal u) := N
  letI : SeminormedAddCommGroup (pekarElectronOrthogonal u) := N.toSeminormedAddCommGroup
  letI : Norm (pekarElectronOrthogonal u) := N.toNorm
  letI : UniformSpace (pekarElectronOrthogonal u) := N.toMetricSpace.toUniformSpace
  letI : Inner ℂ (pekarElectronOrthogonal u) := I.toInner
  letI : InnerProductSpace ℂ (pekarElectronOrthogonal u) := I
  letI : CompleteSpace (pekarElectronOrthogonal u) := pekarElectronEnergy_complete u hmass henergy r hr hpos hu
  let J := pekarElectronEnergyInclusion u
  let L : (pekarElectronOrthogonal u) →L[ℂ] SobolevWeakSpace 1 :=
    ⟨(pekarElectronOrthogonal u).subtype, continuous_subtype_val⟩
  exact L.comp J.adjoint

lemma pekarReducedInverseH1_mem (f : Spatial.OnePhonon) :
    pekarReducedInverseH1 u hmass henergy r hr hpos hu f ∈ pekarElectronOrthogonal u := by
  let N := pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := pekarElectronEnergyInner u hmass henergy r hr hpos hu
  letI : NormedAddCommGroup (pekarElectronOrthogonal u) := N
  letI : SeminormedAddCommGroup (pekarElectronOrthogonal u) := N.toSeminormedAddCommGroup
  letI : Norm (pekarElectronOrthogonal u) := N.toNorm
  letI : UniformSpace (pekarElectronOrthogonal u) := N.toMetricSpace.toUniformSpace
  letI : Inner ℂ (pekarElectronOrthogonal u) := I.toInner
  letI : InnerProductSpace ℂ (pekarElectronOrthogonal u) := I
  letI : CompleteSpace (pekarElectronOrthogonal u) := pekarElectronEnergy_complete u hmass henergy r hr hpos hu
  exact ((pekarElectronEnergyInclusion u).adjoint f).property

/-- The exact source Riesz equation, with the conjugate-first convention. -/
theorem pekarReducedInverseH1_spec (f : Spatial.OnePhonon) (x : SobolevWeakSpace 1)
    (hx : x ∈ pekarElectronOrthogonal u) :
    pekarElectronSesq u hmass henergy x (pekarReducedInverseH1 u hmass henergy r hr hpos hu f) =
      ⟪x.val (SobolevMultiIndex.zero 1), f⟫_ℂ := by
  let N := pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := pekarElectronEnergyInner u hmass henergy r hr hpos hu
  letI : NormedAddCommGroup (pekarElectronOrthogonal u) := N
  letI : SeminormedAddCommGroup (pekarElectronOrthogonal u) := N.toSeminormedAddCommGroup
  letI : Norm (pekarElectronOrthogonal u) := N.toNorm
  letI : UniformSpace (pekarElectronOrthogonal u) := N.toMetricSpace.toUniformSpace
  letI : Inner ℂ (pekarElectronOrthogonal u) := I.toInner
  letI : InnerProductSpace ℂ (pekarElectronOrthogonal u) := I
  letI : CompleteSpace (pekarElectronOrthogonal u) := pekarElectronEnergy_complete u hmass henergy r hr hpos hu
  let J := pekarElectronEnergyInclusion u
  let x' : pekarElectronOrthogonal u := ⟨x, hx⟩
  exact J.adjoint_inner_right x' f

/-- The reduced inverse viewed as an actual bounded L² operator. -/
def pekarReducedInverseL2 : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp
    (pekarReducedInverseH1 u hmass henergy r hr hpos hu)

@[simp] lemma pekarReducedInverseL2_apply (f : Spatial.OnePhonon) :
    pekarReducedInverseL2 u hmass henergy r hr hpos hu f =
      (pekarReducedInverseH1 u hmass henergy r hr hpos hu f).val (SobolevMultiIndex.zero 1) := rfl

end Spatial.Analysis
