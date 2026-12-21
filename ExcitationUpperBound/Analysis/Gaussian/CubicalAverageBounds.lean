import ExcitationUpperBound.Analysis.Gaussian.CubicalAverages
import StrongCoupling.Spatial.Analysis.L2Quotient
import ExcitationUpperBound.Analysis.CoordinateIntervalPoincare

/-! Exact global squared norm and contraction for the actual cubical averaging
operator. All cell masses and finite-measure hypotheses come from the geometry. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis
variable (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
include hab hN

private lemma cubical_indicator_sum_of_mem {E : Type*} [AddCommMonoid E]
    (c : (Fin 3 → Fin N) → E) (i : Fin 3 → Fin N)
    (x : Spatial.EuclideanSpace3) (hxi : x ∈ cubicalCell a b N i) :
    (∑ k : Fin 3 → Fin N, (cubicalCell a b N k).indicator (fun _ => c k) x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hxi _
  · intro k _ hki
    apply Set.indicator_of_notMem
    intro hxk
    exact Set.disjoint_left.mp (pairwise_disjoint_cubicalCell a b N hab hN hki) hxk hxi
  · simp

/-- Exact decomposition in the original global L² norm. -/
theorem cubicalAverages_norm_sq (u : Spatial.OnePhonon) :
    ‖cubicalAverages a b N hab hN u‖ ^ 2 =
      ∑ i : Fin 3 → Fin N,
        (volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i) *
          ‖cubicalCellMean a b N hab hN i u‖ ^ 2 := by
  classical
  let c := fun i : Fin 3 → Fin N => cubicalCellMean a b N hab hN i u
  have he : (fun x => ‖cubicalAverages a b N hab hN u x‖ ^ 2) =ᵐ[volume]
      fun x => ∑ i : Fin 3 → Fin N,
        (cubicalCell a b N i).indicator (fun _ => ‖c i‖ ^ 2) x := by
    filter_upwards [cubicalAverages_ae a b N hab hN u] with x hx
    rw [hx]
    change ‖∑ i : Fin 3 → Fin N,
      (cubicalCell a b N i).indicator (fun _ => c i) x‖ ^ 2 = _
    by_cases hmem : ∃ i : Fin 3 → Fin N, x ∈ cubicalCell a b N i
    · obtain ⟨i, hi⟩ := hmem
      rw [cubical_indicator_sum_of_mem a b N hab hN c i x hi,
        cubical_indicator_sum_of_mem a b N hab hN (fun k => ‖c k‖ ^ 2) i x hi]
    · have hn (i : Fin 3 → Fin N) : x ∉ cubicalCell a b N i :=
        fun hi => hmem ⟨i, hi⟩
      have hc : (∑ i : Fin 3 → Fin N,
          (cubicalCell a b N i).indicator (fun _ => c i) x) = 0 :=
        Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hn i) _)
      have hr : (∑ i : Fin 3 → Fin N,
          (cubicalCell a b N i).indicator (fun _ => ‖c i‖ ^ 2) x) = 0 :=
        Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hn i) _)
      rw [hc, hr]
      norm_num
  have hi (i : Fin 3 → Fin N) : Integrable
      ((cubicalCell a b N i).indicator (fun _ => ‖c i‖ ^ 2)) volume := by
    have hf : (volume : Measure Spatial.EuclideanSpace3) (cubicalCell a b N i) ≠ ⊤ := by
      rw [volume_cubicalCell a b N hab hN i]
      exact ENNReal.ofReal_ne_top
    exact (integrableOn_const hf).integrable_indicator (measurableSet_cubicalCell a b N i)
  rw [l2_norm_sq (𝕜 := ℂ), integral_congr_ae he,
    integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (measurableSet_cubicalCell a b N i), integral_const]
  simp only [measureReal_restrict_apply_univ, smul_eq_mul, c]

/-- Cellwise Cauchy--Schwarz with the literal mean and actual positive mass. -/
lemma cubicalCellMean_energy_le (u : Spatial.OnePhonon) (i : Fin 3 → Fin N) :
    (volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i) *
      ‖cubicalCellMean a b N hab hN i u‖ ^ 2 ≤
        ∫ x in cubicalCell a b N i, ‖u x‖ ^ 2 := by
  let μ : Measure Spatial.EuclideanSpace3 := volume.restrict (cubicalCell a b N i)
  letI : IsFiniteMeasure μ := isFiniteMeasure_cubicalCell a b N hab hN i
  have hm := real_volume_cubicalCell_pos a b N hab hN i
  have hu : MemLp u 2 μ := (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hcs := norm_integral_sq_le_real_measure_mul_integral_norm_sq μ hu
  rw [measureReal_restrict_apply_univ] at hcs
  rw [cubicalCellMean_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hm.le), mul_pow]
  calc
    _ = ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i))⁻¹ *
        ‖∫ x in cubicalCell a b N i, u x‖ ^ 2 := by
      field_simp [hm.ne']
      <;> ring
    _ ≤ ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i))⁻¹ *
        ((volume : Measure Spatial.EuclideanSpace3).real (cubicalCell a b N i) *
          (∫ x in cubicalCell a b N i, ‖u x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]

/-- The finite averaging operator is a genuine contraction on global OnePhonon. -/
theorem cubicalAverages_norm_le (u : Spatial.OnePhonon) :
    ‖cubicalAverages a b N hab hN u‖ ≤ ‖u‖ := by
  classical
  have hu : Integrable (fun x => ‖u x‖ ^ 2) (volume : Measure Spatial.EuclideanSpace3) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hb : ‖cubicalAverages a b N hab hN u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [cubicalAverages_norm_sq, l2_norm_sq (𝕜 := ℂ)]
    calc
      _ ≤ ∑ i : Fin 3 → Fin N, ∫ x in cubicalCell a b N i, ‖u x‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => cubicalCellMean_energy_le a b N hab hN u i)
      _ = ∫ x in ⋃ i : Fin 3 → Fin N, cubicalCell a b N i, ‖u x‖ ^ 2 :=
        (integral_iUnion_fintype (fun i => measurableSet_cubicalCell a b N i)
          (pairwise_disjoint_cubicalCell a b N hab hN) (fun _ => hu.integrableOn)).symm
      _ ≤ ∫ x, ‖u x‖ ^ 2 :=
        setIntegral_le_integral hu (Eventually.of_forall (fun x => sq_nonneg ‖u x‖))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb

end Spatial.Analysis
