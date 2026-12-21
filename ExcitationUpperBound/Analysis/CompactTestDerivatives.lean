module
public import ExcitationUpperBound.Analysis.CompactSchwartzTests

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis.CompactSchwartzTest

/-- Ordered coordinate differentiation, restricted from the Schwartz operator. -/
def iteratedCoordinateDerivative {n : ℕ} (j : Fin n → Fin 3)
    (f : CompactSchwartzTest) : CompactSchwartzTest :=
  ⟨LineDeriv.iteratedLineDerivOp (fun i => momentumAxis (j i)) f.val,
    f.property.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _)⟩

/-- This identifies ordered derivatives with the multilinear derivative used in estimates. -/
theorem iteratedCoordinateDerivative_apply {n : ℕ} (j : Fin n → Fin 3)
    (f : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (iteratedCoordinateDerivative j f).val x =
      iteratedFDeriv ℝ n f.val x (fun i => momentumAxis (j i)) :=
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

theorem tsupport_iteratedCoordinateDerivative_subset {n : ℕ} (j : Fin n → Fin 3)
    (f : CompactSchwartzTest) :
    tsupport (iteratedCoordinateDerivative j f).val ⊆ tsupport f.val :=
  SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _

end Spatial.Analysis.CompactSchwartzTest
