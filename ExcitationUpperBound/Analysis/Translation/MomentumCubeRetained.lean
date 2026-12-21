import ExcitationUpperBound.Analysis.Gaussian.CubicalPartition
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring

/-! Literal half-open momentum cells and the finite positive-measure retained family.
The counting constant is the blueprint's (2Λ/h+3)³. -/
noncomputable section
open MeasureTheory Set
open Classical
namespace Spatial.Analysis

/-- Lower corner of a side-h momentum lattice cell. -/
def momentumCubeCorner (h : ℝ) (a : Fin 3 → ℤ) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 (fun j => h * (a j : ℝ))

def momentumCubeCell (h : ℝ) (a : Fin 3 → ℤ) : Set Spatial.EuclideanSpace3 :=
  halfOpenCoordinateCube (momentumCubeCorner h a) h

def momentumCubeIndexBox (Λ h : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋)

/-- Exactly those lattice cells whose cutoff-ball intersection has positive volume. -/
def momentumCubeRetained (Λ h : ℝ) : Finset (Fin 3 → ℤ) :=
  (momentumCubeIndexBox Λ h).filter (fun a =>
    0 < (volume : Measure Spatial.EuclideanSpace3)
      (momentumCubeCell h a ∩ Metric.closedBall 0 Λ))

lemma momentumCube_intersection_index_mem (Λ h : ℝ) (hh : 0 < h)
    (a : Fin 3 → ℤ)
    (hne : (momentumCubeCell h a ∩ Metric.closedBall 0 Λ).Nonempty) :
    a ∈ momentumCubeIndexBox Λ h := by
  obtain ⟨k, hk, hball⟩ := hne
  have hnorm : ‖k‖ ≤ Λ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  change ∀ j, k j ∈ Ico (h * (a j : ℝ)) (h * (a j : ℝ) + h) at hk
  simp only [momentumCubeIndexBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have hj : |k j| ≤ Λ := by
    calc
      |k j| = ‖k j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖k‖ := PiLp.norm_apply_le k j
      _ ≤ Λ := hnorm
  constructor
  · apply Int.floor_le_iff.mpr
    have hl : -Λ < h * (a j : ℝ) + h := lt_of_le_of_lt (abs_le.mp hj).1 (hk j).2
    rw [← neg_div]
    apply (div_lt_iff₀ hh).2
    nlinarith
  · apply Int.le_floor.mpr
    apply (le_div_iff₀ hh).2
    nlinarith [(hk j).1, (abs_le.mp hj).2]

lemma momentumCube_mem_retained_iff (Λ h : ℝ) (hh : 0 < h) (a : Fin 3 → ℤ) :
    a ∈ momentumCubeRetained Λ h ↔
      0 < (volume : Measure Spatial.EuclideanSpace3)
        (momentumCubeCell h a ∩ Metric.closedBall 0 Λ) := by
  constructor
  · intro ha
    exact (Finset.mem_filter.mp ha).2
  · intro ha
    exact Finset.mem_filter.mpr ⟨momentumCube_intersection_index_mem Λ h hh a
      (nonempty_of_measure_ne_zero ha.ne'), ha⟩

private lemma momentumCube_interval_card_bound (R : ℝ) (hR : 0 ≤ R) :
    ((Finset.Icc ⌊-R⌋ ⌊R⌋ : Finset ℤ).card : ℝ) ≤ 2 * R + 3 := by
  have hi : ⌊-R⌋ ≤ ⌊R⌋ := Int.floor_mono (by linarith)
  have hc := Int.card_Icc_of_le (a := ⌊-R⌋) (b := ⌊R⌋) (by omega)
  have he : ((Finset.Icc ⌊-R⌋ ⌊R⌋ : Finset ℤ).card : ℝ) =
      (⌊R⌋ : ℝ) + 1 - (⌊-R⌋ : ℝ) := by exact_mod_cast hc
  rw [he]
  have hu := Int.floor_le R
  have hl := Int.lt_floor_add_one (-R)
  linarith

/-- The sharp elementary cell-count bound used for the projection rank. -/
theorem momentumCubeRetained_card_le (Λ h : ℝ) (hΛ : 0 ≤ Λ) (hh : 0 < h) :
    ((momentumCubeRetained Λ h).card : ℝ) ≤ (2 * Λ / h + 3) ^ 3 := by
  have hc : (momentumCubeRetained Λ h).card ≤ (momentumCubeIndexBox Λ h).card :=
    Finset.card_filter_le _ _
  have he : (momentumCubeIndexBox Λ h).card =
      (Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋ : Finset ℤ).card ^ 3 := by
    exact Fintype.card_piFinset_const _ 3
  have hb := momentumCube_interval_card_bound (Λ / h) (div_nonneg hΛ hh.le)
  have hp := pow_le_pow_left₀
    (Nat.cast_nonneg (Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋ : Finset ℤ).card) hb 3
  calc
    _ ≤ ((momentumCubeIndexBox Λ h).card : ℝ) := by exact_mod_cast hc
    _ = (((Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋ : Finset ℤ).card : ℝ) ^ 3) := by
      rw [he, Nat.cast_pow]
    _ ≤ (2 * (Λ / h) + 3) ^ 3 := hp
    _ = _ := by ring

end Spatial.Analysis
