import ExcitationUpperBound.Analysis.KernelFiniteFamilyBound
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The exact orthonormal-column summability consequence of the previously
verified square-integrable kernel estimate. This is the column estimate used
in the trace estimate for the Pekar response operator K. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

local notation "E" => Spatial.EuclideanSpace3

/-- Every orthonormal sequence of actual one-phonon states has summable
squared images under the operator of an actual L² kernel. -/
theorem kernelSectionOperator_column_summable
    (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    Summable (fun j => ‖kernelSectionOperator L (f j)‖ ^ 2) := by
  apply summable_of_sum_range_le (c := ‖L‖ ^ 2) (fun j => sq_nonneg _)
  intro n
  have hfin : Orthonormal ℂ (fun j : Fin n => f j) := by
    exact hf.comp Fin.val Fin.val_injective
  have hb := kernelSectionOperator_finiteFamily_bound L (fun j : Fin n => f j) hfin
  calc
    (∑ i ∈ Finset.range n, ‖kernelSectionOperator L (f i)‖ ^ 2) =
        ∑ j : Fin n, ‖kernelSectionOperator L (f j)‖ ^ 2 := by
          exact (Fin.sum_univ_eq_sum_range
            (fun j : ℕ => ‖kernelSectionOperator L (f j)‖ ^ 2) n).symm
    _ ≤ ‖L‖ ^ 2 := hb

/-- The corresponding trace-column bound, with no assumed Schatten class. -/
theorem kernelSectionOperator_column_tsum_le
    (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑' j, ‖kernelSectionOperator L (f j)‖ ^ 2) ≤ ‖L‖ ^ 2 := by
  apply Real.tsum_le_of_sum_range_le (fun j => sq_nonneg _)
  intro n
  have hfin : Orthonormal ℂ (fun j : Fin n => f j) := by
    exact hf.comp Fin.val Fin.val_injective
  have hb := kernelSectionOperator_finiteFamily_bound L (fun j : Fin n => f j) hfin
  calc
    (∑ i ∈ Finset.range n, ‖kernelSectionOperator L (f i)‖ ^ 2) =
        ∑ j : Fin n, ‖kernelSectionOperator L (f j)‖ ^ 2 := by
          exact (Fin.sum_univ_eq_sum_range
            (fun j : ℕ => ‖kernelSectionOperator L (f j)‖ ^ 2) n).symm
    _ ≤ ‖L‖ ^ 2 := hb

end Spatial.Analysis
