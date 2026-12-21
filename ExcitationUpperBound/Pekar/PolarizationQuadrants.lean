import ExcitationUpperBound.Pekar.PolarizationKernel
import ExcitationUpperBound.Analysis.HalfSpaceReflectionIntegral
import ExcitationUpperBound.Analysis.Potential.CoulombPairingSymmetry

/-! The full ordinary Coulomb integral split into four reflected quadrants.
Every term is absolutely integrable on the actual product volume before
addition or subtraction; no truncated-kernel limit is assumed. -/
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

def pekarCoulombQuadrantIntegrand (n : Spatial.EuclideanSpace3) (b : ℝ)
    (ρ : Spatial.EuclideanSpace3 → ℝ)
    (q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℝ :=
  ‖q.1 - q.2‖⁻¹ * (ρ q.1 * ρ q.2 +
      ρ (halfSpaceReflection n b q.1) * ρ (halfSpaceReflection n b q.2)) +
    ‖q.1 - halfSpaceReflection n b q.2‖⁻¹ *
      (ρ q.1 * ρ (halfSpaceReflection n b q.2) + ρ (halfSpaceReflection n b q.1) * ρ q.2)

private lemma reflection_norm_sub (n : Spatial.EuclideanSpace3) (b : ℝ)
    (x y : Spatial.EuclideanSpace3) :
    ‖halfSpaceReflection n b x - halfSpaceReflection n b y‖ = ‖x - y‖ := by
  simpa only [dist_eq_norm] using (halfSpaceReflection n b).isometry.dist_eq x y

private lemma reflection_cross_norm (n : Spatial.EuclideanSpace3) (b : ℝ)
    (x y : Spatial.EuclideanSpace3) :
    ‖halfSpaceReflection n b x - y‖ = ‖x - halfSpaceReflection n b y‖ := by
  have he := reflection_norm_sub n b x (halfSpaceReflection n b y)
  rw [halfSpaceReflection_involutive] at he
  exact he

theorem integrable_pekarCoulombQuadrantIntegrand (n : Spatial.EuclideanSpace3)
    (b : ℝ) {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Integrable (pekarCoulombQuadrantIntegrand n b ρ)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let F : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun q => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)
  have hi : Integrable F ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    integrable_real_coulombPairing h₁ h₁ h₃
  have hs := measurePreserving_halfSpaceReflection n b
  have hid := MeasurePreserving.id (volume : Measure Spatial.EuclideanSpace3)
  have hleft := (hs.prod hid).integrable_comp_of_integrable hi
  have hright := (hid.prod hs).integrable_comp_of_integrable hi
  have hboth := (hs.prod hs).integrable_comp_of_integrable hi
  apply (hi.add (hboth.add (hright.add hleft))).congr
  filter_upwards [] with q
  change F q + (F (halfSpaceReflection n b q.1, halfSpaceReflection n b q.2) +
    (F (q.1, halfSpaceReflection n b q.2) + F (halfSpaceReflection n b q.1, q.2))) = _
  simp only [F, pekarCoulombQuadrantIntegrand]
  rw [reflection_norm_sub n b q.1 q.2, reflection_cross_norm n b q.1 q.2]
  ring

/-- The source's four reflected quadrants, on the original volume and with
ordinary finite integrals, for the same actual L¹/L³ representative. -/
theorem real_coulombPairing_eq_halfSpace_quadrants
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ x in affinePositiveHalfSpace n b, ∫ y in affinePositiveHalfSpace n b,
        pekarCoulombQuadrantIntegrand n b ρ (x, y) := by
  let F : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun q => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)
  have hi : Integrable F ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    integrable_real_coulombPairing h₁ h₁ h₃
  have hrow (x : Spatial.EuclideanSpace3) : Integrable (fun y => F (x, y)) volume :=
    (integrable_real_coulombIntegrand h₁ h₃ x).const_mul (ρ x)
  have he : (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) = ∫ x, ∫ y, F (x, y) := by
    simp only [F, integral_const_mul]
  rw [he, integral_halfSpaceReflection_pair n hn b hi.integral_prod_left]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n b).measurableSet
  intro x _
  change (∫ y, F (x, y)) + (∫ y, F (halfSpaceReflection n b x, y)) =
    ∫ y in affinePositiveHalfSpace n b, pekarCoulombQuadrantIntegrand n b ρ (x, y)
  rw [integral_halfSpaceReflection_pair n hn b (hrow x),
    integral_halfSpaceReflection_pair n hn b (hrow (halfSpaceReflection n b x))]
  have hpair (z : Spatial.EuclideanSpace3) : IntegrableOn
      (fun y => F (z, y) + F (z, halfSpaceReflection n b y))
      (affinePositiveHalfSpace n b) volume :=
    (integrable_halfSpaceReflection_pair n b (hrow z)).integrableOn
  rw [← integral_add (hpair x) (hpair (halfSpaceReflection n b x))]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n b).measurableSet
  intro y _
  simp only [F, pekarCoulombQuadrantIntegrand]
  rw [reflection_norm_sub n b x y, reflection_cross_norm n b x y]
  ring

end Spatial.Analysis
