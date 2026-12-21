import ExcitationUpperBound.Analysis.Potential.CoulombEnergyContinuity
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity
import Mathlib.MeasureTheory.Integral.Prod

/-! Genuine absolute integrability and Fubini symmetry of the real Coulomb
pairing. The existing L¹/L³ potential bound controls the absolute double
integral before its order is changed. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem integrable_real_coulombPairing {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ : MemLp ρ 1 volume) (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    Integrable (fun q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ρ q.1 * (‖q.1 - q.2‖⁻¹ * σ q.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hk : Measurable (fun q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖q.1 - q.2‖⁻¹) := (measurable_fst.sub measurable_snd).norm.fun_inv
  have hm : AEStronglyMeasurable (fun q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ρ q.1 * (‖q.1 - q.2‖⁻¹ * σ q.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    have h := hρ.aestronglyMeasurable.aemeasurable.comp_fst.mul
      (hk.aemeasurable.mul hσ₁.aestronglyMeasurable.aemeasurable.comp_snd)
    simpa only [Pi.mul_def] using h.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Eventually.of_forall (fun x =>
      (integrable_real_coulombIntegrand hσ₁ hσ₃ x).const_mul (ρ x))
  change Integrable (fun x : Spatial.EuclideanSpace3 =>
    ∫ y : Spatial.EuclideanSpace3, ‖ρ x * (‖x - y‖⁻¹ * σ y)‖) volume
  let τ := fun y : Spatial.EuclideanSpace3 => ‖σ y‖
  have hτ₁ : MemLp (fun y => (τ y : ℂ)) 1 volume := hσ₁.norm.ofReal
  have hτ₃ : MemLp (fun y => (τ y : ℂ)) 3 volume := hσ₃.norm.ofReal
  let T := fun x : Spatial.EuclideanSpace3 => ∫ y, ‖x - y‖⁻¹ * τ y
  have heT (x : Spatial.EuclideanSpace3) :
      T x = (coulombPotential (fun y => (τ y : ℂ)) x).re := by
    rw [coulombPotential_ofReal, Complex.ofReal_re]
  let C := (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖hτ₃.toLp (fun y => (τ y : ℂ))‖ +
    ‖hτ₁.toLp (fun y => (τ y : ℂ))‖
  have hTbound (x : Spatial.EuclideanSpace3) : ‖T x‖ ≤ C := by
    rw [heT, Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    simpa only [mul_one, inv_one, one_mul] using
      norm_coulombPotential_le hτ₁ hτ₃ 1 (by norm_num) x
  have hTm : AEStronglyMeasurable T volume := by
    have h : AEStronglyMeasurable
        (fun x : Spatial.EuclideanSpace3 => (coulombPotential (fun y => (τ y : ℂ)) x).re)
        volume := (Complex.continuous_re.comp
      (coulombPotential_continuous_vanishes hτ₁ hτ₃).1).aestronglyMeasurable
    exact h.congr (Eventually.of_forall (fun x => (heT x).symm))
  have hi : Integrable (fun x => ‖ρ x‖ * T x) volume :=
    (memLp_one_iff_integrable.mp hρ).norm.mul_bdd hTm (Eventually.of_forall hTbound)
  have he : (fun x : Spatial.EuclideanSpace3 =>
      ∫ y, ‖ρ x * (‖x - y‖⁻¹ * σ y)‖) = (fun x => ‖ρ x‖ * T x) := by
    funext x
    calc
      _ = ∫ y, ‖ρ x‖ * (‖x - y‖⁻¹ * ‖σ y‖) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          change ‖ρ x * (‖x - y‖⁻¹ * σ y)‖ = _
          rw [norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)])
      _ = _ := integral_const_mul _ _
  simpa only [he] using hi

theorem real_coulombPairing_symmetric {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * σ y) =
      ∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  have hi := integrable_real_coulombPairing hρ₁ hσ₁ hσ₃
  calc
    _ = ∫ x, ∫ y, ρ x * (‖x - y‖⁻¹ * σ y) := by
      simp only [integral_const_mul]
    _ = ∫ y, ∫ x, ρ x * (‖x - y‖⁻¹ * σ y) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      calc
        _ = ∫ x, σ y * (‖y - x‖⁻¹ * ρ x) := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => by
            change ρ x * (‖x - y‖⁻¹ * σ y) = _
            rw [norm_sub_rev]
            ring)
        _ = _ := integral_const_mul _ _

end Spatial.Analysis
