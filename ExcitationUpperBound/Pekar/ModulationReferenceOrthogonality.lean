import ExcitationUpperBound.Pekar.Orbit.OrbitGramOrthogonality

/-! The exact reference orthogonality needed by the local modulation
equation. Radial reflection supplies the spatial pairings on actual L²
classes; no integration-by-parts or representative regularity is assumed. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma pekarCenteredMinimizer_value_gradient_inner_eq_zero (j : Fin 3) :
    ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      pekarCenteredMinimizer.val (sobolevFirstIndex j)⟫_ℂ = 0 := by
  let U := normalReflection (momentumAxis j)
  have ha : U (momentumAxis j) = -momentumAxis j := by
    change normalReflection (momentumAxis j) (momentumAxis j) = -momentumAxis j
    rw [normalReflection_apply _ (momentumAxis_norm j)]
    rw [real_inner_self_eq_norm_sq, momentumAxis_norm]
    norm_num
    module
  have hd := pekarCenteredMinimizer_gradient_covariance U j
  rw [ha] at hd
  simp only [PiLp.neg_apply, momentumAxis, EuclideanSpace.single, PiLp.single_apply,
    neg_smul, ite_smul, one_smul, zero_smul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
  have hd' : orthogonalPullback U (pekarCenteredMinimizer.val (sobolevFirstIndex j)) =
      -pekarCenteredMinimizer.val (sobolevFirstIndex j) := neg_eq_iff_eq_neg.mp hd
  have he := (orthogonalPullback U).inner_map_map
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
    (pekarCenteredMinimizer.val (sobolevFirstIndex j))
  rw [pekarCenteredMinimizer_orthogonal_zeroth, hd', inner_neg_right] at he
  linear_combination (-1 / 2 : ℂ) * he

/-- All four generators are real-orthogonal to the chosen reference. -/
theorem pekarModulation_reference_orthogonality (i : Option (Fin 3)) :
    (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (pekarOrbitGenerator i).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0 := by
  cases i with
  | none =>
    change (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      Complex.I • pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (Complex.I * (‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ : ℂ) ^ 2).re = 0
    rw [← Complex.ofReal_pow, pekarCenteredMinimizer_mass]
    norm_num
  | some j =>
    change (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0
    rw [pekarOrbitSpatialGenerator_zeroth, inner_neg_right,
      pekarCenteredMinimizer_value_gradient_inner_eq_zero]
    rfl

/-- The actual phase-translation action preserves the original L² pairing. -/
lemma pekarOrbitAction_zeroth_inner (y : ℝ × Spatial.EuclideanSpace3)
    (u v : SobolevWeakSpace 1) :
    ⟪(pekarOrbitAction y u).val (SobolevMultiIndex.zero 1),
      (pekarOrbitAction y v).val (SobolevMultiIndex.zero 1)⟫_ℂ =
        ⟪u.val (SobolevMultiIndex.zero 1), v.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  let c := Complex.exp ((y.1 : ℂ) * Complex.I)
  change ⟪c • lpTranslation 2 y.2 (u.val (SobolevMultiIndex.zero 1)),
    c • lpTranslation 2 y.2 (v.val (SobolevMultiIndex.zero 1))⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc]
  have hc : (starRingEnd ℂ) c * c = 1 := by
    calc
      _ = (‖c‖ : ℂ) ^ 2 := Complex.conj_mul' c
      _ = 1 := by simp only [c, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  rw [hc, one_mul, (lpTranslation 2 y.2).inner_map_map]

theorem pekarModulation_orbit_reference_orthogonality
    (y : ℝ × Spatial.EuclideanSpace3) (i : Option (Fin 3)) :
    (⟪(pekarOrbitAction y pekarCenteredMinimizer).val (SobolevMultiIndex.zero 1),
      (pekarOrbitAction y (pekarOrbitGenerator i)).val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0 := by
  rw [pekarOrbitAction_zeroth_inner]
  exact pekarModulation_reference_orthogonality i

end Spatial.Analysis
