import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
noncomputable section
namespace Spatial.Analysis

/-- A bounded monotone one-Lipschitz coordinate test. -/
def centeredUnitClip (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem centeredUnitClip_lipschitz : LipschitzWith 1 centeredUnitClip :=
  (LipschitzWith.id.const_min 1).const_max (-1)

theorem centeredUnitClip_monotone : Monotone centeredUnitClip := by
  intro s t h
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem centeredUnitClip_abs_le (t : ℝ) : |centeredUnitClip t| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem centeredUnitClip_eq (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) : centeredUnitClip t=t := by
  rw [centeredUnitClip,min_eq_right hu,max_eq_right hl]

theorem centeredUnitClip_increment_nonneg (t a : ℝ) (ha : 0 ≤ a) :
    0 ≤ centeredUnitClip (t+a)-centeredUnitClip t :=
  sub_nonneg.mpr (centeredUnitClip_monotone (le_add_of_nonneg_right ha))

theorem centeredUnitClip_increment_lower (t a : ℝ)
    (hl : -(1/2:ℝ) ≤ t) (hu : t ≤ (1/2:ℝ)) :
    min a (1/2) ≤ centeredUnitClip (t+a)-centeredUnitClip t := by
  rw [centeredUnitClip_eq t (by linarith) (by linarith)]
  have h1 : t+min a (1/2) ≤ 1 := by linarith only [hu,min_le_right a (1/2:ℝ)]
  have h2 : t+min a (1/2) ≤ t+a := add_le_add le_rfl (min_le_left _ _)
  have h3 := (le_min h1 h2).trans (le_max_right (-1:ℝ) (min 1 (t+a)))
  change min a (1/2) ≤ max (-1) (min 1 (t+a))-t
  linarith only [h3]

end Spatial.Analysis
