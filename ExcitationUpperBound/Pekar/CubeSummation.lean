import ExcitationUpperBound.Pekar.VanishingCubes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact lattice summation and the proved overlap constant 27, for the
actual cubes in the nonvanishing argument. -/
noncomputable section
open MeasureTheory Filter Set
open Classical
namespace Spatial.Analysis

private lemma measurableSet_pekarEnlargedLatticeCube (a : Fin 3 → ℤ) :
    MeasurableSet (pekarEnlargedLatticeCube a) := by
  have he : pekarEnlargedLatticeCube a = ⋂ j : Fin 3,
      (fun x : Spatial.EuclideanSpace3 => x j) ⁻¹' Ico ((a j : ℝ) - 1) ((a j : ℝ) + 2) := by
    ext x
    simp only [pekarEnlargedLatticeCube, mem_setOf_eq, mem_iInter, mem_preimage, mem_Ico]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous.measurable)

/-- The exact finite overlap estimate, with no unproved summability premise. -/
theorem sum_integral_pekarEnlargedLatticeCube_le
    (s : Finset (Fin 3 → ℤ)) {f : Spatial.EuclideanSpace3 → ℝ}
    (hf : Integrable f volume) (hpos : ∀ᵐ x ∂volume, 0 ≤ f x) :
    (∑ a ∈ s, ∫ x in pekarEnlargedLatticeCube a, f x) ≤ 27 * ∫ x, f x := by
  have hi (a : Fin 3 → ℤ) : Integrable ((pekarEnlargedLatticeCube a).indicator f) volume :=
    hf.indicator (measurableSet_pekarEnlargedLatticeCube a)
  calc
    _ = ∫ x, ∑ a ∈ s, (pekarEnlargedLatticeCube a).indicator f x := by
      rw [integral_finsetSum s (fun a _ => hi a)]
      apply Finset.sum_congr rfl
      intro a _
      exact (integral_indicator (measurableSet_pekarEnlargedLatticeCube a)).symm
    _ ≤ ∫ x, (27 : ℝ) * f x := by
      apply integral_mono_ae (integrable_finsetSum s (fun a _ => hi a)) (hf.const_mul 27)
      filter_upwards [hpos] with x hx
      calc
        (∑ a ∈ s, (pekarEnlargedLatticeCube a).indicator f x) =
            (∑ a ∈ s, if x ∈ pekarEnlargedLatticeCube a then (1 : ℝ) else 0) * f x := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : x ∈ pekarEnlargedLatticeCube a
          · rw [Set.indicator_of_mem ha, if_pos ha, one_mul]
          · rw [Set.indicator_of_notMem ha, if_neg ha, zero_mul]
        _ ≤ 27 * f x := mul_le_mul_of_nonneg_right (pekarEnlargedLatticeCube_overlap s x) hx
    _ = _ := integral_const_mul _ _

theorem summable_integral_pekarEnlargedLatticeCube
    {f : Spatial.EuclideanSpace3 → ℝ} (hf : Integrable f volume)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ f x) :
    Summable (fun a : Fin 3 → ℤ => ∫ x in pekarEnlargedLatticeCube a, f x) := by
  apply summable_of_sum_le
    (fun a => integral_nonneg_of_ae (ae_restrict_of_ae hpos))
  intro s
  exact sum_integral_pekarEnlargedLatticeCube_le s hf hpos

theorem tsum_integral_pekarEnlargedLatticeCube_le
    {f : Spatial.EuclideanSpace3 → ℝ} (hf : Integrable f volume)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ f x) :
    (∑' a : Fin 3 → ℤ, ∫ x in pekarEnlargedLatticeCube a, f x) ≤ 27 * ∫ x, f x := by
  apply Real.tsum_le_of_sum_le (fun a => integral_nonneg_of_ae (ae_restrict_of_ae hpos))
  intro s
  exact sum_integral_pekarEnlargedLatticeCube_le s hf hpos

/-- The disjoint half-open lattice cubes decompose the global integral exactly. -/
theorem integral_eq_tsum_pekarLatticeCube
    {f : Spatial.EuclideanSpace3 → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∑' a : Fin 3 → ℤ, ∫ x in pekarLatticeCube a, f x := by
  have h := integral_iUnion measurableSet_pekarLatticeCube
    pairwiseDisjoint_pekarLatticeCube hf.integrableOn
  simpa only [iUnion_pekarLatticeCube, setIntegral_univ] using h

theorem summable_integral_pekarLatticeCube
    {f : Spatial.EuclideanSpace3 → ℝ} (hf : Integrable f volume) :
    Summable (fun a : Fin 3 → ℤ => ∫ x in pekarLatticeCube a, f x) :=
  (hasSum_integral_iUnion measurableSet_pekarLatticeCube
    pairwiseDisjoint_pekarLatticeCube hf.integrableOn).summable

end Spatial.Analysis
