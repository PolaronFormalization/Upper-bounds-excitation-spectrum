import ExcitationUpperBound.Pekar.PhysicalResidualDensityField
import ExcitationUpperBound.Pekar.Electron.ElectronFormNonnegative
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The original electron excitation form on a square-summable H1 family. -/
def pekarResidualElectronForm {I : Type*} (u : SobolevWeakSpace 1)
    (v : lp (fun _ : I => SobolevWeakSpace 1) 2) : ℝ :=
  pekarResidualKineticEnergy v - 3 * pekarMassEnergy 1 * pekarResidualMassSq v -
    2 * ⟪pekarDensityField u, pekarResidualDensityField v⟫_ℝ

/-- Literal sum of the actual scalar electron forms, with convergence proved. -/
theorem pekarResidualElectronForm_hasSum {I : Type*} (u : SobolevWeakSpace 1)
    (v : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    HasSum (fun i => pekarElectronForm u (v i)) (pekarResidualElectronForm u v) := by
  have hp := (pekarResidualDensityField_hasSum v).mapL (innerSL ℝ (pekarDensityField u))
  exact ((pekarResidualKinetic_summable v).hasSum.sub
    ((pekarResidualMass_summable v).hasSum.mul_left (3 * pekarMassEnergy 1))).sub
      (hp.mul_left 2)

theorem pekarResidualElectronForm_nonneg {I : Type*} (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (v : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    0 ≤ pekarResidualElectronForm u v :=
  hasSum_le (fun i => pekarElectronForm_nonneg u hmass henergy (v i))
    (hasSum_zero) (pekarResidualElectronForm_hasSum u v)

/-- The actual residual Bochner weak graph form; its zeroth and derivative
components are the original physical ones, not a supplied coordinate packet. -/
def pekarPhysicalElectronForm {I R : Type*} [Countable I] [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [CompleteSpace R] (b : HilbertBasis I ℂ R)
    (u : SobolevWeakSpace 1) (G : ResidualElectronSobolevSpace R) : ℝ :=
  (∑ j : Fin 3, ‖G.val (sobolevFirstIndex j)‖ ^ 2) -
    3 * pekarMassEnergy 1 * ‖G.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
    2 * ⟪pekarDensityField u, pekarPhysicalResidualDensityField b G⟫_ℝ

theorem pekarPhysicalElectronForm_eq_coordinates {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (u : SobolevWeakSpace 1)
    (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalElectronForm b u G =
      pekarResidualElectronForm u (residualElectronGraphCoordinates b G) := by
  have hm := pekarResidualGraphComponent_mass b.orthonormal (residualElectronGraphCoordinates b G)
  have hk := pekarResidualGraphComponent_kinetic b.orthonormal (residualElectronGraphCoordinates b G)
  simp_rw [residualElectronGraphCoordinates_component] at hm hk
  unfold pekarPhysicalElectronForm pekarResidualElectronForm pekarPhysicalResidualDensityField
  rw [hm, hk]

theorem pekarPhysicalElectronForm_nonneg {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (G : ResidualElectronSobolevSpace R) : 0 ≤ pekarPhysicalElectronForm b u G := by
  rw [pekarPhysicalElectronForm_eq_coordinates]
  exact pekarResidualElectronForm_nonneg u hmass henergy _

end Spatial.Analysis
