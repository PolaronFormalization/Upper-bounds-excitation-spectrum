import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation
import ExcitationUpperBound.Analysis.FourierProduct
import Mathlib.MeasureTheory.Integral.Prod
import ExcitationUpperBound.Analysis.LpTranslations

/-! The absolutely convergent Fourier product identity needed for the
annular Hessian domain, with the original physical amplitude. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma phase_forward_inverse (p q x : E) :
    physicalPhase p x * physicalPhase (-x) q = physicalPhase (p - q) x := by
  have hn : physicalPhase (-x) q = physicalPhase (-q) x := by
    simp only [physicalPhase, inner_neg_right, neg_neg]
    rw [real_inner_comm q x]
  rw [hn, ← physicalPhase_add, sub_eq_add_neg]

lemma integrable_mul_physicalFourierInvIntegral (ψ g : E → ℂ)
    (hψ : Integrable ψ (volume : Measure E)) (hg : Integrable g (volume : Measure E)) :
    Integrable (fun x => ψ x * physicalFourierInvIntegral g x) (volume : Measure E) :=
  hψ.mul_bdd (physicalFourierInvIntegral_continuous g hg).aestronglyMeasurable
    (Eventually.of_forall (physicalFourierInvIntegral_norm_bound g hg))

/-- Insert the actual inverse integral and apply justified Fubini. No
pointwise Fourier transform of an arbitrary L² vector is used. -/
theorem physicalFourierIntegral_mul_inverseIntegral (ψ g : E → ℂ)
    (hψ : Integrable ψ (volume : Measure E)) (hg : Integrable g (volume : Measure E)) (p : E) :
    physicalFourierIntegral (fun x => ψ x * physicalFourierInvIntegral g x) p =
      (dilationAmplitude (2 * Real.pi) : ℂ) *
        ∫ q : E, physicalFourierIntegral ψ (p - q) * g q := by
  let A : ℂ := (dilationAmplitude (2 * Real.pi) : ℂ)
  let F : E × E → ℂ := fun z => physicalPhase (p - z.2) z.1 * (ψ z.1 * g z.2)
  have hphase : Continuous (fun z : E × E => physicalPhase (p - z.2) z.1) := by
    unfold physicalPhase
    fun_prop
  have hFi : Integrable F ((volume : Measure E).prod (volume : Measure E)) := by
    exact (hψ.mul_prod hg).bdd_mul (c := 1) hphase.aestronglyMeasurable
      (Eventually.of_forall (fun z => (physicalPhase_norm (p - z.2) z.1).le))
  have hx (x : E) : physicalPhase p x * (ψ x * physicalFourierInvIntegral g x) =
      A * ∫ q : E, F (x, q) := by
    have hi : (∫ q : E, F (x, q)) =
        (physicalPhase p x * ψ x) * ∫ q : E, physicalPhase (-x) q * g q := by
      calc
        _ = ∫ q : E, (physicalPhase p x * ψ x) * (physicalPhase (-x) q * g q) := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro q
          dsimp only [F]
          rw [← phase_forward_inverse]
          ring
        _ = _ := integral_const_mul _ _
    rw [hi, physicalFourierInvIntegral]
    change physicalPhase p x * (ψ x * (A * ∫ q : E, physicalPhase (-x) q * g q)) = _
    ring
  have hq (q : E) : physicalFourierIntegral ψ (p - q) * g q =
      A * ∫ x : E, F (x, q) := by
    have hi : (∫ x : E, F (x, q)) = (∫ x : E, physicalPhase (p - q) x * ψ x) * g q := by
      calc
        _ = ∫ x : E, (physicalPhase (p - q) x * ψ x) * g q := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => by dsimp only [F]; ring)
        _ = _ := integral_mul_const _ _
    rw [hi, physicalFourierIntegral]
    change (A * ∫ x : E, physicalPhase (p - q) x * ψ x) * g q = _
    ring
  change A * (∫ x : E, physicalPhase p x * (ψ x * physicalFourierInvIntegral g x)) = _
  simp_rw [hx, hq]
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (fun z : ℂ => A * (A * z)) (integral_integral_swap hFi)

end Spatial.Analysis
