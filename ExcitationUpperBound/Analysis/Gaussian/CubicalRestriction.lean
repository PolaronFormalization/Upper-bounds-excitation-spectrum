import ExcitationUpperBound.Analysis.Gaussian.CubicalApproximation
import ExcitationUpperBound.Analysis.Gaussian.CubicalAverageBounds
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! Canonical restriction of the actual global cubical averages. The error is
measured on the outer cube; the finite-dimensional target subspace is the
actual image of the already constructed averaging span. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

/-- The actual outer region partitioned by the half-open cubical cells. -/
def cubicalOuterCube (a b : ℝ) : Set Spatial.EuclideanSpace3 :=
  {x | ∀ j : Fin 3, x j ∈ Ico a b}

/-- Standard restriction on canonical L² classes, without changing the carrier. -/
def cubicalRestriction (a b : ℝ) : Spatial.OnePhonon →L[ℂ]
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict (cubicalOuterCube a b)) :=
  LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (cubicalOuterCube a b)

lemma cubicalRestriction_ae (a b : ℝ) (u : Spatial.OnePhonon) :
    cubicalRestriction a b u =ᵐ[(volume : Measure Spatial.EuclideanSpace3).restrict
      (cubicalOuterCube a b)] u :=
  LpToLpRestrictCLM_coeFn ℂ _ _

lemma cubicalRestriction_norm_le (a b : ℝ) (u : Spatial.OnePhonon) :
    ‖cubicalRestriction a b u‖ ≤ ‖u‖ :=
  norm_Lp_toLp_restrict_le _ _

/-- Actual first-coordinate energy on the outer cube is bounded by the H¹ graph norm. -/
lemma cubicalOuterCube_gradient_energy_le (a b : ℝ) (g : SobolevWeakSpace 1) :
    (∫ x in cubicalOuterCube a b, ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖^2) ≤ ‖g‖^2 := by
  have hi (j : Fin 3) : Integrable (fun x => ‖g.val (sobolevFirstIndex j) x‖^2)
      (volume : Measure Spatial.EuclideanSpace3) := by
    have hm : MemLp (g.val (sobolevFirstIndex j)) 2 volume := Lp.memLp _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hn := sobolevOrderOne_norm_sq g
  calc
    _ ≤ ∫ x : Spatial.EuclideanSpace3, ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖^2 :=
      setIntegral_le_integral hsum (Eventually.of_forall (fun x =>
        Finset.sum_nonneg (fun j _ => sq_nonneg ‖g.val (sobolevFirstIndex j) x‖)))
    _ = ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖^2 := by
      rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
      exact Finset.sum_congr rfl (fun j _ => (l2_norm_sq (𝕜 := ℂ) _).symm)
    _ = sobolevGradientNorm g ^ 2 := by
      unfold sobolevGradientNorm
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    _ ≤ ‖g‖^2 := by linarith [sq_nonneg ‖g.val (SobolevMultiIndex.zero 1)‖]

/-- The localized finite-rank approximation has the precise squared source bound. -/
theorem cubicalRestriction_approximation_sq (g : SobolevWeakSpace 1)
    (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    ‖cubicalRestriction a b (g.val (SobolevMultiIndex.zero 1) -
      cubicalAverages a b N hab hN (g.val (SobolevMultiIndex.zero 1)))‖^2 ≤
      (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 * ‖g‖^2 := by
  let u := g.val (SobolevMultiIndex.zero 1)
  let v := cubicalAverages a b N hab hN u
  have he : ‖cubicalRestriction a b (u - v)‖^2 =
      ∫ x in cubicalOuterCube a b, ‖u x - v x‖^2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    have hs := ae_restrict_of_ae (s := cubicalOuterCube a b) (Lp.coeFn_sub u v)
    filter_upwards [cubicalRestriction_ae a b (u - v), hs] with x hr hx
    simp only [Pi.sub_apply] at hx
    rw [hr, hx]
  change ‖cubicalRestriction a b (u - v)‖^2 ≤ _
  rw [he]
  exact (cubicalAverages_approximation_sq g a b N hab hN).trans
    (mul_le_mul_of_nonneg_left (cubicalOuterCube_gradient_energy_le a b g)
      (mul_nonneg (by norm_num) (sq_nonneg _)))

/-- The actual image subspace under canonical restriction. -/
def cubicalRestrictedAverageSpan (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    Submodule ℂ (Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict (cubicalOuterCube a b))) :=
  (cubicalAverageSpan a b N hab hN).map (cubicalRestriction a b).toLinearMap

theorem finiteDimensional_cubicalRestrictedAverageSpan (a b : ℝ)
    (N : ℕ) (hab : a < b) (hN : 0 < N) :
    FiniteDimensional ℂ (cubicalRestrictedAverageSpan a b N hab hN) := by
  letI := finiteDimensional_cubicalAverageSpan a b N hab hN
  exact inferInstanceAs (FiniteDimensional ℂ
    ((cubicalAverageSpan a b N hab hN).map (cubicalRestriction a b).toLinearMap))

theorem cubicalRestriction_averages_mem_span (a b : ℝ)
    (N : ℕ) (hab : a < b) (hN : 0 < N) (u : Spatial.OnePhonon) :
    cubicalRestriction a b (cubicalAverages a b N hab hN u) ∈
      cubicalRestrictedAverageSpan a b N hab hN := by
  exact ⟨cubicalAverages a b N hab hN u, cubicalAverages_mem_span a b N hab hN u, rfl⟩

end Spatial.Analysis
