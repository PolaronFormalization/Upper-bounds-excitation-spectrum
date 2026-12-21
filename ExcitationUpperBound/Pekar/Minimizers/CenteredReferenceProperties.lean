import ExcitationUpperBound.Pekar.Minimizers.CenteredReference
import ExcitationUpperBound.Pekar.Orbit.OrbitInvariance
import ExcitationUpperBound.Pekar.Orbit.OrbitCompactness
import ExcitationUpperBound.Pekar.Decay.ExponentialDecay
import ExcitationUpperBound.Pekar.ExteriorThreshold

/-! The electron properties and exact orbit attached to the single derived
centered reference. No field-tail estimate is asserted here. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace Spatial.Analysis

lemma pekarCenteredRepresentative_contDiff : ContDiff ℝ ∞ pekarCenteredRepresentative := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_contDiff

lemma pekarCenteredRepresentative_axis_strictAnti :
    StrictAntiOn (fun r : ℝ => (pekarCenteredRepresentative (r • momentumAxis 2)).re) (Ici 0) := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_axis_strictAnti

lemma pekarCenteredRepresentative_strict_radial {x y : Spatial.EuclideanSpace3}
    (hxy : ‖x‖ < ‖y‖) : (pekarCenteredRepresentative y).re < (pekarCenteredRepresentative x).re := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_strict_radial hxy

theorem pekarCenteredRepresentative_exponential_decay {a : ℝ} (ha : 0 < a)
    (haμ : a < Real.sqrt (-3 * pekarMassEnergy 1)) :
    (∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Spatial.EuclideanSpace3,
      ‖coordinateWordDerivative w pekarCenteredRepresentative x‖ ≤ B * Real.exp (-a * ‖x‖)) ∧
    ∀ n : ℕ, Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖x‖ ^ n * ‖pekarCenteredRepresentative x‖ ^ 2) volume :=
  pekar_real_minimizer_exponential_decay pekarCenteredRealMinimizer pekarCenteredRealMinimizer_mass
    pekarCenteredMinimizer_energy pekarCenteredRealMinimizer_nonneg_ae ha haμ

/-- The centered real nonnegative normalized reference is unique on the
original graph, when centering is specified by the actual barycenter. -/
theorem pekarCenteredRealMinimizer_unique (v : SobolevRealWeakSpace 1)
    (hmass : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re)
    (hcenter : pekarMinimizerBarycenter v = 0) : v = pekarCenteredRealMinimizer := by
  rw [ExcitationUpperBound.electronEnergy_eq, ExcitationUpperBound.massEnergy_eq] at henergy
  rw [pekarMinimizerBarycenter_eq] at hcenter
  exact StrongCoupling.Pekar.centeredRealMinimizer_unique v hmass henergy hpos hcenter

/-- The exact complete orbit of the single centered reference. -/
theorem pekarCenteredMinimizer_orbit_iff (v : SobolevWeakSpace 1) :
    (‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧ pekarElectronEnergy v = pekarMassEnergy 1) ↔
      ∃ (θ : ℝ) (a : Spatial.EuclideanSpace3),
        v = Complex.exp ((θ : ℂ) * Complex.I) • sobolevTranslation 1 a pekarCenteredMinimizer :=
  pekar_minimizer_iff_translation_phase pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy v

lemma pekarCenteredPotential_continuous : Continuous (pekarCoulombPotential pekarCenteredMinimizer) :=
  pekarCoulombPotential_continuous _

lemma pekarCenteredPotential_vanishes : Tendsto (pekarCoulombPotential pekarCenteredMinimizer)
    (cocompact Spatial.EuclideanSpace3) (𝓝 0) := pekarCoulombPotential_tendsto_zero _

private local instance centeredFactThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

lemma pekarCenteredPotential_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, ‖pekarCoulombPotential pekarCenteredMinimizer x‖ ≤ C := by
  let ρ : Spatial.EuclideanSpace3 → ℂ := fun x => (sobolevCoulombDensity pekarCenteredMinimizer x : ℂ)
  have h₁ : MemLp ρ 1 volume := (sobolevCoulombDensity_memLp_one pekarCenteredMinimizer).ofReal
  have h₃ : MemLp ρ 3 volume := (sobolevCoulombDensity_memLp_three pekarCenteredMinimizer).ofReal
  let B : ℝ := (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖h₃.toLp ρ‖ + ‖h₁.toLp ρ‖
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * B, by dsimp only [B]; positivity, ?_⟩
  intro x
  unfold pekarCoulombPotential
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [mul_one, inv_one, one_mul] using norm_coulombPotential_le h₁ h₃ 1 (by norm_num) x

end Spatial.Analysis
