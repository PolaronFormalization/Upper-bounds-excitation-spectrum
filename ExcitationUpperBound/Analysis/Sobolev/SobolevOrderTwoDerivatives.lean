import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakDerivatives

/-! The narrow order-two prerequisite for the H¹ translation generator:
each original first coordinate of an H² graph is itself an actual H¹
graph element, with its original second coordinates as weak derivatives. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The coordinate-one multiindex in the existing order-two index set. -/
def sobolevOrderTwoFirstIndex (j : Fin 3) : SobolevMultiIndex 2 :=
  (SobolevMultiIndex.zero 2).increment j (by
    simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero])

@[simp] lemma sobolevOrderTwoFirstIndex_degree (j : Fin 3) :
    (sobolevOrderTwoFirstIndex j).degree = 1 := by
  unfold sobolevOrderTwoFirstIndex
  rw [SobolevMultiIndex.degree_increment]
  simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]

/-- The actual H¹ graph of a first weak derivative of an H² vector. -/
def sobolevOrderTwoDerivative (g : SobolevWeakSpace 2) (j : Fin 3) :
    SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives
    (g.val (sobolevOrderTwoFirstIndex j))
    (fun k => g.val ((sobolevOrderTwoFirstIndex j).increment k (by simp)))
    (fun k φ => sobolevWeakSpace_adjacent_identity g
      (sobolevOrderTwoFirstIndex j) k (by simp) φ)

@[simp] lemma sobolevOrderTwoDerivative_zero (g : SobolevWeakSpace 2) (j : Fin 3) :
    (sobolevOrderTwoDerivative g j).val (SobolevMultiIndex.zero 1) =
      g.val (sobolevOrderTwoFirstIndex j) :=
  sobolevOrderOneCoordinates_zero _ _

@[simp] lemma sobolevOrderTwoDerivative_first (g : SobolevWeakSpace 2) (j k : Fin 3) :
    (sobolevOrderTwoDerivative g j).val (sobolevFirstIndex k) =
      g.val ((sobolevOrderTwoFirstIndex j).increment k (by simp)) :=
  sobolevOrderOneCoordinates_first _ _ _

end Spatial.Analysis
