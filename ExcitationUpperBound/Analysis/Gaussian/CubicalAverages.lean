import ExcitationUpperBound.Analysis.Gaussian.CubicalPartition
import ExcitationUpperBound.Analysis.FiniteLpRestriction
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Actual finite cubical averaging operators on global `OnePhonon`.
The half-open geometry gives genuine disjoint cell values and support. No
global approximation error or norm estimate is asserted here. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

variable (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
include hab hN

lemma isFiniteMeasure_cubicalCell (i : Fin 3 → Fin N) :
    IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict (cubicalCell a b N i)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cubicalCell a b N hab hN i]
      exact ENNReal.ofReal_lt_top⟩

lemma real_volume_cubicalCell_pos (i : Fin 3 → Fin N) :
    0 < (volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i) := by
  change 0 < ((volume : Measure Spatial.EuclideanSpace3) (cubicalCell a b N i)).toReal
  rw [volume_cubicalCell a b N hab hN i, ENNReal.toReal_ofReal
    (pow_nonneg (cubicalMesh_pos a b N hab hN).le 3)]
  exact pow_pos (cubicalMesh_pos a b N hab hN) 3

/-- The global L² class of the actual cell indicator. -/
def cubicalCellIndicator (i : Fin 3 → Fin N) : Spatial.OnePhonon :=
  indicatorConstLp 2 (measurableSet_cubicalCell a b N i)
    (by rw [volume_cubicalCell a b N hab hN i]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

lemma cubicalCellIndicator_ae (i : Fin 3 → Fin N) :
    cubicalCellIndicator a b N hab hN i =ᵐ[volume]
      (cubicalCell a b N i).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

/-- Literal normalized ordinary cell integral, as a bounded functional. -/
def cubicalCellMean (i : Fin 3 → Fin N) : Spatial.OnePhonon →L[ℂ] ℂ := by
  letI := isFiniteMeasure_cubicalCell a b N hab hN i
  exact ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i))⁻¹ •
    Lp.finiteSetIntegralCLM (volume : Measure Spatial.EuclideanSpace3) 2 (by norm_num)
      (cubicalCell a b N i)

lemma cubicalCellMean_apply (i : Fin 3 → Fin N) (u : Spatial.OnePhonon) :
    cubicalCellMean a b N hab hN i u =
      ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i))⁻¹ •
        (∫ x in cubicalCell a b N i, u x) := by
  letI := isFiniteMeasure_cubicalCell a b N hab hN i
  exact congrArg (fun z : ℂ =>
    ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i))⁻¹ • z)
      (Lp.finiteSetIntegralCLM_apply volume 2 (by norm_num) (cubicalCell a b N i) u)

/-- Finite sum of rank-one operators, with output in the original global L² space. -/
def cubicalAverages : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  ∑ i : Fin 3 → Fin N,
    (ContinuousLinearMap.toSpanSingleton ℂ (cubicalCellIndicator a b N hab hN i)).comp
      (cubicalCellMean a b N hab hN i)

lemma cubicalAverages_apply (u : Spatial.OnePhonon) :
    cubicalAverages a b N hab hN u = ∑ i : Fin 3 → Fin N,
      cubicalCellMean a b N hab hN i u • cubicalCellIndicator a b N hab hN i := by
  simp only [cubicalAverages, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- Global AE agreement with the literal finite piecewise-constant function. -/
theorem cubicalAverages_ae (u : Spatial.OnePhonon) :
    cubicalAverages a b N hab hN u =ᵐ[volume]
      fun x => ∑ i : Fin 3 → Fin N,
        (cubicalCell a b N i).indicator (fun _ => cubicalCellMean a b N hab hN i u) x := by
  have ht (i : Fin 3 → Fin N) :
      (cubicalCellMean a b N hab hN i u • cubicalCellIndicator a b N hab hN i :
        Spatial.OnePhonon) =ᵐ[volume]
      (cubicalCell a b N i).indicator (fun _ => cubicalCellMean a b N hab hN i u) := by
    filter_upwards [Lp.coeFn_smul (cubicalCellMean a b N hab hN i u)
      (cubicalCellIndicator a b N hab hN i), cubicalCellIndicator_ae a b N hab hN i]
      with x hs he
    rw [hs]
    change cubicalCellMean a b N hab hN i u * cubicalCellIndicator a b N hab hN i x = _
    rw [he]
    by_cases hx : x ∈ cubicalCell a b N i
    · simp only [Set.indicator_of_mem hx, mul_one]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
  have hall : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ∀ i : Fin 3 → Fin N,
      (cubicalCellMean a b N hab hN i u • cubicalCellIndicator a b N hab hN i :
        Spatial.OnePhonon) x =
        (cubicalCell a b N i).indicator (fun _ => cubicalCellMean a b N hab hN i u) x := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ht i] with x hx
    exact hx
  rw [cubicalAverages_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin 3 → Fin N => cubicalCellMean a b N hab hN i u •
      cubicalCellIndicator a b N hab hN i), hall] with x hs hx
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => hx i)

/-- On each actual half-open cell the output equals that cell's actual mean. -/
theorem cubicalAverages_ae_cell (u : Spatial.OnePhonon) (i : Fin 3 → Fin N) :
    ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      x ∈ cubicalCell a b N i → cubicalAverages a b N hab hN u x =
        ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i))⁻¹ •
          (∫ y in cubicalCell a b N i, u y) := by
  filter_upwards [cubicalAverages_ae a b N hab hN u] with x hx
  intro hxi
  rw [hx, ← cubicalCellMean_apply a b N hab hN]
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hxi _
  · intro k _ hki
    have hxk : x ∉ cubicalCell a b N k := by
      intro hxk
      exact Set.disjoint_left.mp (pairwise_disjoint_cubicalCell a b N hab hN hki) hxk hxi
    exact Set.indicator_of_notMem hxk _
  · simp

/-- Outside the outer half-open cube the global output vanishes. -/
theorem cubicalAverages_ae_outside (u : Spatial.OnePhonon) :
    ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      (¬ ∀ j : Fin 3, x j ∈ Ico a b) → cubicalAverages a b N hab hN u x = 0 := by
  filter_upwards [cubicalAverages_ae a b N hab hN u] with x hx
  intro hout
  rw [hx]
  apply Finset.sum_eq_zero
  intro i _
  apply Set.indicator_of_notMem
  intro hxi
  apply hout
  change x ∈ {z : Spatial.EuclideanSpace3 | ∀ j : Fin 3, z j ∈ Ico a b}
  rw [← iUnion_cubicalCell a b N hab hN]
  exact Set.mem_iUnion.mpr ⟨i, hxi⟩

/-- The actual finite-dimensional space containing the range. -/
def cubicalAverageSpan : Submodule ℂ Spatial.OnePhonon :=
  Submodule.span ℂ (Set.range (cubicalCellIndicator a b N hab hN))

theorem finiteDimensional_cubicalAverageSpan :
    FiniteDimensional ℂ (cubicalAverageSpan a b N hab hN) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem cubicalAverages_mem_span (u : Spatial.OnePhonon) :
    cubicalAverages a b N hab hN u ∈ cubicalAverageSpan a b N hab hN := by
  rw [cubicalAverages_apply]
  apply Submodule.sum_mem
  intro i _
  exact (cubicalAverageSpan a b N hab hN).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

theorem range_cubicalAverages_le_span :
    (cubicalAverages a b N hab hN).toLinearMap.range ≤ cubicalAverageSpan a b N hab hN := by
  rintro _ ⟨u, rfl⟩
  exact cubicalAverages_mem_span a b N hab hN u

end Spatial.Analysis
