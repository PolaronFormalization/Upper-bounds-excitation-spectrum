import ExcitationUpperBound.Pekar.Electron.ElectronFockEnergyTensor
noncomputable section
open MeasureTheory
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
private local instance energyCoefficientNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energyCoefficientSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energyCoefficientNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energyCoefficientUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energyCoefficientInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energyCoefficientInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energyCoefficientCompleteSpace : CompleteSpace E :=
  pekarElectronEnergy_complete pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae


/-- Export the coefficient-space normed group directly, so generic series
and scalar lemmas do not reconstruct an incompatible global H1 norm on its
energy coefficients. These instances affect ONLY the specified lp space. -/
instance (priority := 1100) pekarEnergyCoefficientsNormedGroup (J : Type*) :
    NormedAddCommGroup (PekarElectronFockEnergySpace J) := inferInstance
instance (priority := 1100) pekarEnergyCoefficientsAddGroup (J : Type*) :
    AddCommGroup (PekarElectronFockEnergySpace J) :=
  (pekarEnergyCoefficientsNormedGroup J).toAddCommGroup
instance (priority := 1100) pekarEnergyCoefficientsAddMonoid (J : Type*) :
    AddCommMonoid (PekarElectronFockEnergySpace J) :=
  (pekarEnergyCoefficientsNormedGroup J).toAddCommGroup.toAddCommMonoid
instance (priority := 1100) pekarEnergyCoefficientsTopology (J : Type*) :
    TopologicalSpace (PekarElectronFockEnergySpace J) :=
  (pekarEnergyCoefficientsNormedGroup J).toMetricSpace.toUniformSpace.toTopologicalSpace

lemma pekarEnergyCoefficients_smul_smul {J : Type*} (c d : ℂ) (U : PekarElectronFockEnergySpace J) :
    c • (d • U)=(c*d) • U := smul_smul c d U

end Spatial.Analysis
