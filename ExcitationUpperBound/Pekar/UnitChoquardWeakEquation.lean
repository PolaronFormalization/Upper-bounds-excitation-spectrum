import ExcitationUpperBound.Pekar.UnitChoquardEquation
import ExcitationUpperBound.Analysis.Radial.RadialVolterraCrossTesting

/-! The derived unit-Choquard equation packaged on the original L² carrier.
The potential bound is obtained from the original centered potential. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma pekarUnitChoquardPotential_continuous : Continuous pekarUnitChoquardPotential := by
  have hs : Continuous (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardScale⁻¹ • x) :=
    by
      have hfun : ((fun _ : Spatial.EuclideanSpace3 => pekarUnitChoquardScale⁻¹) •
          (id : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3)) =
          (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardScale⁻¹ • x) := by
        funext x
        rfl
      rw [← hfun]
      exact continuous_const.smul continuous_id
  have hh : Continuous (fun x : Spatial.EuclideanSpace3 =>
      ((-3 * pekarMassEnergy 1)⁻¹ : ℂ) *
        pekarCoulombPotential pekarCenteredMinimizer (pekarUnitChoquardScale⁻¹ • x)) :=
    continuous_const.mul (pekarCenteredPotential_continuous.comp hs)
  have he : pekarUnitChoquardPotential = fun x =>
      ((-3 * pekarMassEnergy 1)⁻¹ : ℂ) *
        pekarCoulombPotential pekarCenteredMinimizer (pekarUnitChoquardScale⁻¹ • x) :=
    funext pekarUnitChoquardPotential_eq
  rw [he]
  exact hh

lemma exists_pekarUnitChoquardPotential_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Spatial.EuclideanSpace3,
      ‖pekarUnitChoquardPotential x‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := pekarCenteredPotential_bounded
  refine ⟨‖((-3 * pekarMassEnergy 1)⁻¹ : ℂ)‖ * C,
    mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro x
  rw [pekarUnitChoquardPotential_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- Both sides of the normalized equation are genuine original L² classes.
No domain or PDE premise is added to the construction. -/
theorem exists_pekarUnitChoquard_weak_solution :
    ∃ f : Spatial.OnePhonon,
      f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x * pekarUnitChoquardRepresentative x) ∧
      WeakLaplacianEquation 1 (pekarUnitChoquard.val (SobolevMultiIndex.zero 1)) f := by
  obtain ⟨B, hB, hb⟩ := exists_pekarUnitChoquardPotential_bound
  have hm := pekarUnitChoquardPotential_continuous.measurable
  have hba : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖pekarUnitChoquardPotential x‖ ≤ B := Eventually.of_forall hb
  let f : Spatial.OnePhonon := boundedMultiplier pekarUnitChoquardPotential hm hba
    (pekarUnitChoquard.val (SobolevMultiIndex.zero 1))
  have hf : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x *
      pekarUnitChoquardRepresentative x) := by
    filter_upwards [(boundedMultiplier_ae pekarUnitChoquardPotential hm hba
      (pekarUnitChoquard.val (SobolevMultiIndex.zero 1))).symm,
      pekarUnitChoquard_zeroth_ae] with x hx hy
    change f x = pekarUnitChoquardPotential x *
      pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x at hx
    rw [hx, hy]
  refine ⟨f, hf, ?_⟩
  apply weakLaplacianEquation_of_classical 1 _ f pekarUnitChoquardRepresentative
    (fun x => pekarUnitChoquardPotential x * pekarUnitChoquardRepresentative x)
    pekarUnitChoquardRepresentative_contDiff pekarUnitChoquard_zeroth_ae hf
  intro x
  simpa only [Complex.ofReal_one, one_mul] using pekarUnitChoquard_classical_equation x

end Spatial.Analysis
