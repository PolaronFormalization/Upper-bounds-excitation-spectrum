import ExcitationUpperBound.Analysis.Sobolev.SobolevDerivativeRepresentatives
import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation
import ExcitationUpperBound.Analysis.NullSetRepresentatives

/-! All finite Sobolev orders give one actual smooth inverse-Fourier
representative. Every coordinate-word derivative is continuous, bounded, and
vanishes at infinity. Continuous representatives of the same class coincide. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace Spatial.Analysis

theorem exists_smooth_representative_of_all_sobolev_orders (u : Spatial.OnePhonon)
    (hreg : ∀ m : ℕ, ∃ g : SobolevWeakSpace m, g.val (SobolevMultiIndex.zero m) = u) :
    ∃ φ : Spatial.EuclideanSpace3 → ℂ,
      φ =ᵐ[volume] (u : Spatial.EuclideanSpace3 → ℂ) ∧ ContDiff ℝ ∞ φ ∧
      ∀ w : List (Fin 3), Continuous (coordinateWordDerivative w φ) ∧
        Tendsto (coordinateWordDerivative w φ) (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
        Bornology.IsBounded (range (coordinateWordDerivative w φ)) := by
  let F : Spatial.OnePhonon := physicalFourierUnitary u
  let φ : Spatial.EuclideanSpace3 → ℂ := physicalFourierInvIntegral F
  have hmoment (r j : ℕ) (hjr : j ≤ r) :
      Integrable (fun k => ‖k‖ ^ j * ‖F k‖) volume := by
    obtain ⟨g, hg⟩ := hreg (r + 2)
    have hi := integrable_fourier_norm_moment hjr g
    rw [hg] at hi
    exact hi
  have hFnorm : Integrable (fun k => ‖F k‖) volume := by
    simpa only [pow_zero, one_mul] using hmoment 0 0 le_rfl
  have hF : Integrable F volume := (integrable_norm_iff (Lp.aestronglyMeasurable F)).mp hFnorm
  have hφae : φ =ᵐ[volume] (u : Spatial.EuclideanSpace3 → ℂ) := by
    obtain ⟨g, hg⟩ := hreg 2
    have ha := sobolevClassicalRepresentative_ae (r := 0) g
    change physicalFourierInvIntegral (physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2)))
      =ᵐ[volume] (g.val (SobolevMultiIndex.zero 2) : Spatial.EuclideanSpace3 → ℂ) at ha
    rw [hg] at ha
    exact ha
  have hφsmooth : ContDiff ℝ ∞ φ := by
    apply contDiff_infty.mpr
    intro r
    exact physicalFourierInvIntegral_contDiff r F (fun j hj => hmoment r j hj)
  refine ⟨φ, hφae, hφsmooth, ?_⟩
  intro w
  have hm : ∀ j : ℕ, j ≤ w.length → Integrable (fun k => ‖k‖ ^ j * ‖F k‖) volume :=
    fun j hj => hmoment w.length j hj
  have hc := coordinateWordDerivative_inverse_continuous_vanishes w F hF hm
  refine ⟨hc.1, hc.2, ?_⟩
  change Bornology.IsBounded (range (coordinateWordDerivative w (physicalFourierInvIntegral F)))
  rw [coordinateWordDerivative_physicalFourierInvIntegral w F hF hm]
  exact physicalFourierInvIntegral_bounded _ (integrable_fourierCoordinateWord w F hF (hm w.length le_rfl))

/-- The previously chosen continuous representative acquires all regularity
and decay; no replacement of its pointwise values is needed. -/
theorem continuous_representative_smooth_of_all_sobolev_orders (u : Spatial.OnePhonon)
    (hreg : ∀ m : ℕ, ∃ g : SobolevWeakSpace m, g.val (SobolevMultiIndex.zero m) = u)
    {φ : Spatial.EuclideanSpace3 → ℂ} (hφ : Continuous φ)
    (hφae : φ =ᵐ[volume] (u : Spatial.EuclideanSpace3 → ℂ)) :
    ContDiff ℝ ∞ φ ∧ ∀ w : List (Fin 3), Continuous (coordinateWordDerivative w φ) ∧
      Tendsto (coordinateWordDerivative w φ) (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
      Bornology.IsBounded (range (coordinateWordDerivative w φ)) := by
  obtain ⟨ψ, hψae, hψ, hwords⟩ := exists_smooth_representative_of_all_sobolev_orders u hreg
  have he : φ = ψ := continuous_eq_of_ae_eq_volume hφ hψ.continuous (hφae.trans hψae.symm)
  rw [he]
  exact ⟨hψ, hwords⟩

end Spatial.Analysis
