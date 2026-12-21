import ExcitationUpperBound.Pekar.PolarizationQuadrants
import ExcitationUpperBound.Pekar.PolarizationKinetic

/-! The exact finite ordinary Coulomb interaction difference under density
polarization. Integrability precedes subtraction; diagonal totalization is
handled by the vanishing sign defect, not a false kernel inequality there. -/
noncomputable section
open Classical
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace Spatial.Analysis

lemma halfSpacePolarization_memLp (n : Spatial.EuclideanSpace3) (b : ℝ)
    {ρ : Spatial.EuclideanSpace3 → ℝ} (hρ : Measurable ρ)
    {p : ℝ≥0∞} (hp : MemLp ρ p volume) :
    MemLp (halfSpacePolarization n b ρ) p volume := by
  have hr : MemLp (fun x => ρ (halfSpaceReflection n b x)) p volume :=
    hp.comp_measurePreserving (measurePreserving_halfSpaceReflection n b)
  apply (hp.norm.add hr.norm).mono' (measurable_halfSpacePolarization n b hρ).aestronglyMeasurable
  filter_upwards [] with x
  change ‖halfSpacePolarization n b ρ x‖ ≤ ‖ρ x‖ + ‖ρ (halfSpaceReflection n b x)‖
  unfold halfSpacePolarization
  split_ifs <;> rcases le_total (ρ x) (ρ (halfSpaceReflection n b x)) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg _)

lemma halfSpacePolarization_reflected_pair_difference (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (b : ℝ) (ρ : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ affinePositiveHalfSpace n b) :
    halfSpacePolarization n b ρ x - halfSpacePolarization n b ρ (halfSpaceReflection n b x) =
      |ρ x - ρ (halfSpaceReflection n b x)| := by
  have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
  have hnot : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
    change ¬ b < inner ℝ n (halfSpaceReflection n b x)
    change inner ℝ n (halfSpaceReflection n b x) < b at hs
    linarith
  simp only [halfSpacePolarization, if_pos hx, if_neg hnot,
    halfSpaceReflection_involutive n b x]
  rw [min_comm]
  simpa only [abs_sub_comm] using
    (max_sub_min_eq_abs (ρ x) (ρ (halfSpaceReflection n b x)))

def pekarPolarizationInteractionDefect (n : Spatial.EuclideanSpace3) (b : ℝ)
    (ρ : Spatial.EuclideanSpace3 → ℝ)
    (q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℝ :=
  (‖q.1 - q.2‖⁻¹ - ‖q.1 - halfSpaceReflection n b q.2‖⁻¹) *
    (|ρ q.1 - ρ (halfSpaceReflection n b q.1)| *
      |ρ q.2 - ρ (halfSpaceReflection n b q.2)| -
      (ρ q.1 - ρ (halfSpaceReflection n b q.1)) *
        (ρ q.2 - ρ (halfSpaceReflection n b q.2)))

theorem pekarCoulombQuadrantIntegrand_polarization_difference
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    (ρ : Spatial.EuclideanSpace3 → ℝ) (x y : Spatial.EuclideanSpace3)
    (hx : x ∈ affinePositiveHalfSpace n b) (hy : y ∈ affinePositiveHalfSpace n b) :
    pekarCoulombQuadrantIntegrand n b (halfSpacePolarization n b ρ) (x, y) -
      pekarCoulombQuadrantIntegrand n b ρ (x, y) =
        (1 / 2 : ℝ) * pekarPolarizationInteractionDefect n b ρ (x, y) := by
  unfold pekarCoulombQuadrantIntegrand
  rw [pekar_twoPointPolarization_identity, pekar_twoPointPolarization_identity]
  rw [halfSpacePolarization_reflected_pair_sum n hn b ρ x,
    halfSpacePolarization_reflected_pair_sum n hn b ρ y,
    halfSpacePolarization_reflected_pair_difference n hn b ρ x hx,
    halfSpacePolarization_reflected_pair_difference n hn b ρ y hy]
  unfold pekarPolarizationInteractionDefect
  ring

theorem integrableOn_pekarPolarizationInteractionDefect
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : Spatial.EuclideanSpace3 → ℝ} (hρ : Measurable ρ)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    IntegrableOn (pekarPolarizationInteractionDefect n b ρ)
      (affinePositiveHalfSpace n b ×ˢ affinePositiveHalfSpace n b)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hi := (integrable_pekarCoulombQuadrantIntegrand n b
    (halfSpacePolarization_memLp n b hρ h₁) (halfSpacePolarization_memLp n b hρ h₃)).sub
      (integrable_pekarCoulombQuadrantIntegrand n b h₁ h₃)
  apply (hi.integrableOn.const_mul 2).congr
  filter_upwards [ae_restrict_mem ((isOpen_affinePositiveHalfSpace n b).measurableSet.prod
    (isOpen_affinePositiveHalfSpace n b).measurableSet)] with q hq
  have he := pekarCoulombQuadrantIntegrand_polarization_difference n hn b ρ q.1 q.2 hq.1 hq.2
  change 2 * (pekarCoulombQuadrantIntegrand n b (halfSpacePolarization n b ρ) q -
    pekarCoulombQuadrantIntegrand n b ρ q) = _
  nlinarith [he]

theorem real_coulombPairing_polarization_difference
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : Spatial.EuclideanSpace3 → ℝ} (hρ : Measurable ρ)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫ x, halfSpacePolarization n b ρ x *
      ∫ y, ‖x - y‖⁻¹ * halfSpacePolarization n b ρ y) -
      (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      (1 / 2 : ℝ) * ∫ x in affinePositiveHalfSpace n b,
        ∫ y in affinePositiveHalfSpace n b, pekarPolarizationInteractionDefect n b ρ (x, y) := by
  let H := affinePositiveHalfSpace n b
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  have hiP : Integrable (pekarCoulombQuadrantIntegrand n b (halfSpacePolarization n b ρ))
      (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact (integrable_pekarCoulombQuadrantIntegrand n b
      (halfSpacePolarization_memLp n b hρ h₁) (halfSpacePolarization_memLp n b hρ h₃)).integrableOn
  have hi : Integrable (pekarCoulombQuadrantIntegrand n b ρ) (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact (integrable_pekarCoulombQuadrantIntegrand n b h₁ h₃).integrableOn
  have hd : Integrable (pekarPolarizationInteractionDefect n b ρ) (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact integrableOn_pekarPolarizationInteractionDefect n hn b hρ h₁ h₃
  rw [real_coulombPairing_eq_halfSpace_quadrants n hn b
      (halfSpacePolarization_memLp n b hρ h₁) (halfSpacePolarization_memLp n b hρ h₃),
    real_coulombPairing_eq_halfSpace_quadrants n hn b h₁ h₃]
  change (∫ x, ∫ y, pekarCoulombQuadrantIntegrand n b (halfSpacePolarization n b ρ) (x, y) ∂ν ∂ν) -
    (∫ x, ∫ y, pekarCoulombQuadrantIntegrand n b ρ (x, y) ∂ν ∂ν) =
    (1 / 2 : ℝ) * ∫ x, ∫ y, pekarPolarizationInteractionDefect n b ρ (x, y) ∂ν ∂ν
  rw [← integral_prod _ hiP, ← integral_prod _ hi, ← integral_sub hiP hi,
    ← integral_prod _ hd, ← integral_const_mul]
  apply integral_congr_ae
  rw [show ν.prod ν = ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
    from Measure.prod_restrict H H]
  filter_upwards [ae_restrict_mem ((isOpen_affinePositiveHalfSpace n b).measurableSet.prod
    (isOpen_affinePositiveHalfSpace n b).measurableSet)] with q hq
  exact pekarCoulombQuadrantIntegrand_polarization_difference n hn b ρ q.1 q.2 hq.1 hq.2

lemma pekarPolarizationInteractionDefect_nonneg
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    (ρ : Spatial.EuclideanSpace3 → ℝ) (x y : Spatial.EuclideanSpace3)
    (hx : x ∈ affinePositiveHalfSpace n b) (hy : y ∈ affinePositiveHalfSpace n b) :
    0 ≤ pekarPolarizationInteractionDefect n b ρ (x, y) := by
  by_cases hxy : x = y
  · subst y
    dsimp only [pekarPolarizationInteractionDefect]
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    simp only [sub_self, mul_zero, le_refl]
  · exact mul_nonneg (halfSpaceReflection_coulomb_kernel_gap_pos n hn b hx hy hxy).le
      (pekar_polarization_sign_defect_nonneg _ _)

theorem real_coulombPairing_le_polarization
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : Spatial.EuclideanSpace3 → ℝ} (hρ : Measurable ρ)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) ≤
      ∫ x, halfSpacePolarization n b ρ x *
        ∫ y, ‖x - y‖⁻¹ * halfSpacePolarization n b ρ y := by
  have hnested : 0 ≤ ∫ x in affinePositiveHalfSpace n b,
      ∫ y in affinePositiveHalfSpace n b, pekarPolarizationInteractionDefect n b ρ (x, y) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with x hx
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with y hy
    exact pekarPolarizationInteractionDefect_nonneg n hn b ρ x y hx hy
  have he := real_coulombPairing_polarization_difference n hn b hρ h₁ h₃
  linarith

end Spatial.Analysis
