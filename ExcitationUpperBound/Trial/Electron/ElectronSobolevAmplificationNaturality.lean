import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplificationLaws

/-! Bounded maps on the fiber commute with every actual weak electron
derivative of an amplified scalar Sobolev operator. -/

noncomputable section
set_option autoImplicit false

namespace Spatial.Analysis

open MeasureTheory

variable {I J H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Exact componentwise naturality on the original Bochner L² carriers. -/
theorem electronSobolevAmplification_component_map
    (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ K)
    (T : OnePhonon →L[ℂ] SobolevWeakSpace 1) (A : H →L[ℂ] K)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (β : SobolevMultiIndex 1) :
    A.compLpL 2 volume ((electronSobolevAmplification b T F).val β) =
      (electronSobolevAmplification c T (A.compLpL 2 volume F)).val β := by
  rw [electronSobolevAmplification_component, electronSobolevAmplification_component]
  exact (DFunLike.congr_fun
    (electronOperatorAmplification_naturality b c ((sobolevCoordinateCLM 1 β).comp T) A)
    F).symm

end Spatial.Analysis
