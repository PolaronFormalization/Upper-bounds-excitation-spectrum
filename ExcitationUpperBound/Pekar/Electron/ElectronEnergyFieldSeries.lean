import ExcitationUpperBound.Pekar.Electron.ElectronEnergyFieldMap
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => pekarElectronOrthogonal pekarCenteredMinimizer

private abbrev chosenElectronEnergyNorm :=
  pekarElectronEnergyNormedGroup pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
private abbrev chosenElectronEnergyInner :=
  pekarElectronEnergyInner pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
private local instance energySeriesNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energySeriesSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energySeriesNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energySeriesUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energySeriesInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energySeriesInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energySeriesCompleteSpace : CompleteSpace E :=
  pekarElectronEnergy_complete pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae



lemma pekarResponseTensorIsometry_weighted {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (i : Fin 3 ⊕ ℕ) (v : Spatial.Bosons.BosonicFockSpace) :
    pekarResponseTensorIsometry b i (((Real.sqrt (responseEigenvalueWeight i):ℝ):ℂ) • v)=
      pekarElectronFockEnergyTensor b (responseColumn i) v := by
  have hc : (((Real.sqrt (responseEigenvalueWeight i))⁻¹:ℝ):ℂ)*
      ((Real.sqrt (responseEigenvalueWeight i):ℝ):ℂ)=1 := by
    rw [←Complex.ofReal_mul,inv_mul_cancel₀ (Real.sqrt_pos.2 (responseEigenvalueWeight_pos i)).ne']
    rfl
  apply Subtype.ext
  funext ν
  change (((Real.sqrt (responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
    ((b.repr (((Real.sqrt (responseEigenvalueWeight i):ℝ):ℂ) • v) ν) • responseColumn i)=
    (b.repr v ν) • responseColumn i
  rw [map_smul]
  change (((Real.sqrt (responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
    ((((Real.sqrt (responseEigenvalueWeight i):ℝ):ℂ)*b.repr v ν) • responseColumn i)=_
  rw [smul_smul,←mul_assoc,hc,one_mul]

private lemma pekarResponseEnergyEmbedding_fields_hasSum (u : PhononNumberFormGraph) :
    HasSum (fun i : Fin 3 ⊕ ℕ =>
      pekarElectronFockEnergyTensor (occupationFockHilbertBasis pekarHessianComplexBasis)
        (responseColumn i) (ordinaryFieldHalfMap (pekarHessianComplexBasis i) u))
      (pekarResponseEnergyEmbedding (weightedFieldVector pekarHessianComplexBasis responseEigenvalueWeight
        (fun i => (responseEigenvalueWeight_pos i).le) responseEigenvalueWeight_hasSum.summable u)) := by
  let V := weightedFieldVector pekarHessianComplexBasis responseEigenvalueWeight
    (fun i => (responseEigenvalueWeight_pos i).le) responseEigenvalueWeight_hasSum.summable u
  have hs : HasSum (fun i => pekarResponseTensorIsometry
      (occupationFockHilbertBasis pekarHessianComplexBasis) i (V i))
      (pekarResponseEnergyEmbedding V) :=
    (pekarResponseTensorIsometry_orthogonal
      (occupationFockHilbertBasis pekarHessianComplexBasis)).hasSum_linearIsometry V
  exact hs.congr_fun (fun i =>
    (pekarResponseTensorIsometry_weighted (occupationFockHilbertBasis pekarHessianComplexBasis)
      i (ordinaryFieldHalfMap (pekarHessianComplexBasis i) u)).symm)

/-- The defining series is the literal original unnormalized response-column
series, with exact sign and factor, converging in the complete energy norm. -/
theorem pekarElectronEnergyFieldMap_hasSum (u : PhononNumberFormGraph) :
    HasSum (fun i : Fin 3 ⊕ ℕ => (-1/2:ℂ) •
      pekarElectronFockEnergyTensor (occupationFockHilbertBasis pekarHessianComplexBasis)
        (responseColumn i) (ordinaryFieldHalfMap (pekarHessianComplexBasis i) u))
      (pekarElectronEnergyFieldMap u) :=
  HasSum.const_smul (-1/2:ℂ) (pekarResponseEnergyEmbedding_fields_hasSum u)

end Spatial.Analysis
