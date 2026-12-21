import ExcitationUpperBound.Analysis.HalfSpaceBoundaryProfile
import StrongCoupling.Spatial.Analysis.L2Domination

/-! The actual boundary cutoff converges to positive-half-space restriction,
including its zero value on the boundary plane. No unit-normal hypothesis is needed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

lemma halfSpaceBoundaryCutoff_tendsto (n x : Spatial.EuclideanSpace3)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => halfSpaceBoundaryCutoff n (ε k) x) atTop
      (𝓝 (if 0 < ⟪n, x⟫_ℝ then (1 : ℝ) else 0)) := by
  by_cases hx : 0 < ⟪n, x⟫_ℝ
  · rw [if_pos hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hx))] with k hk
    exact (halfSpaceBoundaryCutoff_eq_one n x (hε k) (by linarith)).symm
  · rw [if_neg hx]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun k =>
      (halfSpaceBoundaryCutoff_eq_zero n x (hε k)
        ((le_of_not_gt hx).trans (hε k).le)).symm)

private lemma measurableSet_positiveNormal (n : Spatial.EuclideanSpace3) :
    MeasurableSet {x : Spatial.EuclideanSpace3 | 0 < ⟪n, x⟫_ℝ} :=
  isOpen_lt continuous_const (innerSL ℝ n).continuous |>.measurableSet

lemma halfSpaceBoundaryCutoff_smul_memLp (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (u : Spatial.OnePhonon) :
    MemLp (fun x => halfSpaceBoundaryCutoff n ε x • u x) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => halfSpaceBoundaryCutoff n ε x • u x) volume := by
    simpa only [Pi.smul_def'] using
      (halfSpaceBoundaryCutoff_contDiff n ε).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable u)
  apply (Lp.memLp u).of_le hm
  exact Eventually.of_forall (fun x => by
    rw [norm_smul, Real.norm_of_nonneg (halfSpaceBoundaryCutoff_nonneg n x ε)]
    exact mul_le_of_le_one_left (norm_nonneg _) (halfSpaceBoundaryCutoff_le_one n x ε))

def halfSpaceBoundaryCutoffLp (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (u : Spatial.OnePhonon) : Spatial.OnePhonon :=
  (halfSpaceBoundaryCutoff_smul_memLp n ε u).toLp
    (fun x => halfSpaceBoundaryCutoff n ε x • u x)

def positiveHalfSpaceLp (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    Spatial.OnePhonon :=
  (MemLp.indicator (measurableSet_positiveNormal n).nullMeasurableSet (Lp.memLp u)).toLp
    ({x : Spatial.EuclideanSpace3 | 0 < ⟪n, x⟫_ℝ}.indicator u)

lemma halfSpaceBoundaryCutoffLp_ae (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (u : Spatial.OnePhonon) :
    halfSpaceBoundaryCutoffLp n ε u =ᵐ[volume]
      (fun x => halfSpaceBoundaryCutoff n ε x • u x) :=
  (halfSpaceBoundaryCutoff_smul_memLp n ε u).coeFn_toLp

lemma positiveHalfSpaceLp_ae (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    positiveHalfSpaceLp n u =ᵐ[volume]
      {x : Spatial.EuclideanSpace3 | 0 < ⟪n, x⟫_ℝ}.indicator u :=
  (MemLp.indicator (measurableSet_positiveNormal n).nullMeasurableSet (Lp.memLp u)).coeFn_toLp

/-- Full-space L² convergence is to the indicator restriction, not to the
original unrestricted vector. -/
theorem halfSpaceBoundaryCutoffLp_tendsto (n : Spatial.EuclideanSpace3)
    (u : Spatial.OnePhonon) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => halfSpaceBoundaryCutoffLp n (ε k) u) atTop
      (𝓝 (positiveHalfSpaceLp n u)) := by
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun x => halfSpaceBoundaryCutoff n (ε k) x • u x) volume :=
    (halfSpaceBoundaryCutoff_smul_memLp n (ε k) u).aestronglyMeasurable
  have hl : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      Tendsto (fun k => halfSpaceBoundaryCutoff n (ε k) x • u x) atTop
        (𝓝 ({x : Spatial.EuclideanSpace3 | 0 < ⟪n, x⟫_ℝ}.indicator u x)) := by
    apply Eventually.of_forall
    intro x
    have h := (halfSpaceBoundaryCutoff_tendsto n x ε hε ht).smul_const (u x)
    simpa only [Set.indicator_apply, ite_smul, one_smul, zero_smul, Set.mem_setOf_eq] using h
  have hi : Integrable (fun x => ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hb (k : ℕ) : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      ‖halfSpaceBoundaryCutoff n (ε k) x • u x‖ ≤ ‖u x‖ :=
    Eventually.of_forall (fun x => by
      rw [norm_smul, Real.norm_of_nonneg (halfSpaceBoundaryCutoff_nonneg n x (ε k))]
      exact mul_le_of_le_one_left (norm_nonneg _) (halfSpaceBoundaryCutoff_le_one n x (ε k)))
  obtain ⟨hs, hf, hconv⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl
    (Lp.stronglyMeasurable u).norm.measurable hi hb
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hconv

end Spatial.Analysis
