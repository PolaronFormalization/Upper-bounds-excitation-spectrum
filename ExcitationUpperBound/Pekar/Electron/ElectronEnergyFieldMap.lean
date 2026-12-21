import ExcitationUpperBound.Pekar.Electron.ElectronEnergyCoefficientStructures
import ExcitationUpperBound.Pekar.Hessian.ResponseTensorIsometry
import ExcitationUpperBound.Fock.WeightedFieldVector
import ExcitationUpperBound.Pekar.Hessian.HessianTrace
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual source energy-column embedding, using the FIXED original Fock
occupation basis associated with the fixed original Hessian field basis. -/
def pekarResponseEnergyEmbedding :
    lp (fun _ : Fin 3 ⊕ ℕ => Spatial.Bosons.BosonicFockSpace) 2 →ₗᵢ[ℂ]
      PekarElectronFockEnergySpace ((Fin 3 ⊕ ℕ) →₀ ℕ) :=
  (pekarResponseTensorIsometry_orthogonal (occupationFockHilbertBasis pekarHessianComplexBasis)).linearIsometry

/-- SOURCE Rcal=-1/2 sum Te_j tensor Phi(e_j), as an actual complex-linear
continuous map from the ORIGINAL complete number graph to the specified
complete ORIGINAL electron-energy coefficient Hilbert sum. -/
def pekarElectronEnergyFieldMap : PhononNumberFormGraph →L[ℂ]
    PekarElectronFockEnergySpace ((Fin 3 ⊕ ℕ) →₀ ℕ) :=
  (-1/2:ℂ) • (pekarResponseEnergyEmbedding.toContinuousLinearMap.comp
    (weightedFieldVectorMap pekarHessianComplexBasis responseEigenvalueWeight
      (fun i => (responseEigenvalueWeight_pos i).le) responseEigenvalueWeight_hasSum.summable))

/-- Exact source norm identity; neither a truncation nor a norm-bound packet. -/
theorem pekarElectronEnergyFieldMap_norm_sq (u : PhononNumberFormGraph) :
    ‖pekarElectronEnergyFieldMap u‖^2=
      (1/4:ℝ)*weightedFieldEnergy pekarHessianComplexBasis responseEigenvalueWeight u := by
  change ‖(-1/2:ℂ) • pekarResponseEnergyEmbedding
    (weightedFieldVector pekarHessianComplexBasis responseEigenvalueWeight
      (fun i => (responseEigenvalueWeight_pos i).le) responseEigenvalueWeight_hasSum.summable u)‖^2=_
  rw [norm_smul,mul_pow,pekarResponseEnergyEmbedding.norm_map,weightedFieldVector_norm_sq]
  norm_num

end Spatial.Analysis
