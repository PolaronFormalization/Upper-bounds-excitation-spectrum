import ExcitationUpperBound.Analysis.Translation.MomentumCubeWeights
import ExcitationUpperBound.Analysis.Translation.MomentumCubePhase

/-! Exact lattice coverage and the source cell-center phase error. -/
noncomputable section
open Set
open scoped BigOperators
namespace Spatial.Analysis

def momentumCubeCenter (h : ℝ) (a : Fin 3 → ℤ) : Spatial.EuclideanSpace3 :=
  momentumCubeCorner h a + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)

lemma momentumCubeCell_floor (h : ℝ) (hh : 0 < h) (k : Spatial.EuclideanSpace3) :
    k ∈ momentumCubeCell h (fun j => ⌊k j / h⌋) := by
  change ∀ j, k j ∈ Ico (h * (⌊k j / h⌋ : ℝ)) (h * (⌊k j / h⌋ : ℝ) + h)
  intro j
  have hl := Int.floor_le (k j / h)
  have hu := Int.lt_floor_add_one (k j / h)
  constructor
  · have he := (le_div_iff₀ hh).mp hl
    nlinarith
  · have he := (div_lt_iff₀ hh).mp hu
    nlinarith

/-- The literal side-h half-open cells partition all momentum space. -/
theorem iUnion_momentumCubeCell (h : ℝ) (hh : 0 < h) :
    (⋃ a : Fin 3 → ℤ, momentumCubeCell h a) = univ := by
  apply eq_univ_of_forall
  intro k
  exact mem_iUnion.mpr ⟨fun j => ⌊k j / h⌋, momentumCubeCell_floor h hh k⟩

lemma momentumCubeCell_unique (h : ℝ) (hh : 0 < h) (k : Spatial.EuclideanSpace3)
    (a b : Fin 3 → ℤ) (ha : k ∈ momentumCubeCell h a) (hb : k ∈ momentumCubeCell h b) :
    a = b := by
  by_contra hab
  exact Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hab) ha hb

/-- The source uses the harmless bound √3 h (the true radius is √3 h/2). -/
theorem momentumCubeCell_center_distance (h : ℝ) (hh : 0 < h)
    (a : Fin 3 → ℤ) (k : Spatial.EuclideanSpace3) (hk : k ∈ momentumCubeCell h a) :
    ‖k - momentumCubeCenter h a‖ ≤ Real.sqrt 3 * h := by
  have hc (j : Fin 3) : |(k - momentumCubeCenter h a) j| ≤ h := by
    change ∀ i, k i ∈ Ico (h * (a i : ℝ)) (h * (a i : ℝ) + h) at hk
    change |k j - (h * (a j : ℝ) + h / 2)| ≤ h
    exact abs_le.mpr ⟨by linarith [(hk j).1], by linarith [(hk j).2]⟩
  have hs : ‖k - momentumCubeCenter h a‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ)]
    calc
      _ ≤ ∑ _j : Fin 3, h ^ 2 := Finset.sum_le_sum (fun j _ => by
        have he : ‖(k - momentumCubeCenter h a) j‖ ≤ h := by
          simpa only [Real.norm_eq_abs] using hc j
        exact pow_le_pow_left₀ (norm_nonneg _) he 2)
      _ = _ := by simp
  have hr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3 * h := mul_nonneg (Real.sqrt_nonneg _) hh.le
  nlinarith [norm_nonneg (k - momentumCubeCenter h a)]

/-- Exact per-cell squared phase error, before weighting by the cutoff. -/
theorem momentumCubeCell_phase_error_sq (h : ℝ) (hh : 0 < h)
    (a : Fin 3 → ℤ) (k x y : Spatial.EuclideanSpace3) (hk : k ∈ momentumCubeCell h a) :
    ‖physicalPhase k (x - y) - physicalPhase (momentumCubeCenter h a) (x - y)‖ ^ 2 ≤
      3 * h ^ 2 * ‖x - y‖ ^ 2 := by
  have he := momentumCube_physicalPhase_difference_of_radius k (momentumCubeCenter h a) x y h
    (momentumCubeCell_center_distance h hh a k hk)
  have hs := pow_le_pow_left₀
    (norm_nonneg (physicalPhase k (x - y) - physicalPhase (momentumCubeCenter h a) (x - y))) he 2
  have hr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    _ ≤ (Real.sqrt 3 * h * ‖x - y‖) ^ 2 := hs
    _ = _ := by rw [mul_pow, mul_pow, hr]

end Spatial.Analysis
