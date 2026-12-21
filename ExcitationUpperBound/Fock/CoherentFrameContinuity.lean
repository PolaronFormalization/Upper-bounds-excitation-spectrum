import StrongCoupling.Spatial.Fourier.RealMultiplierPhase
import ExcitationUpperBound.Analysis.LpTranslations

/-! The moving coherent frame on the original Fock and number-half graphs.
All strong continuity is transported from the verified translation theorem. -/
noncomputable section
open scoped Topology
namespace Spatial.Bosons
variable {J : Type*}

/-- Fourier-side modulation is the original Fourier conjugate of translation. -/
theorem continuous_secondQuantization_modulation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 => secondQuantization b (oneBosonModulation y) u) := by
  have hc := (fockPhysicalFourier b).continuous.comp
    (fockTranslation_strong_continuous b ((fockPhysicalFourier b).symm u))
  exact hc.congr (fun y => by
    change fockPhysicalFourier b (fockTranslation b y ((fockPhysicalFourier b).symm u)) = _
    rw [fockPhysicalFourier_translation,LinearIsometryEquiv.apply_symm_apply])

private theorem continuous_inverse_unitary_family {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Spatial.EuclideanSpace3 → E ≃ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u)) (u : E) :
    Continuous (fun y => (T y).symm u) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hT ((T y₀).symm u)).continuousAt ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have ht := hnear hy
  rw [← (T y).dist_map,LinearIsometryEquiv.apply_symm_apply]
  simpa only [LinearIsometryEquiv.apply_symm_apply,dist_comm] using ht

/-- Exactly the inverse frame used to define the coherent coefficient. -/
theorem continuous_secondQuantization_modulation_inverse (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 => (secondQuantization b (oneBosonModulation y)).symm u) :=
  continuous_inverse_unitary_family (fun y => secondQuantization b (oneBosonModulation y))
    (continuous_secondQuantization_modulation b) u

/-- The complete original number-half graph uses the already verified
reciprocal-number coordinate isometry. -/
theorem continuous_secondQuantizationNumberGraph_modulation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      secondQuantizationNumberGraph b (oneBosonModulation y) u) := by
  have hc := phononNumberFormGraphCoordinates.symm.continuous.comp
    (continuous_secondQuantization_modulation b (phononNumberFormGraphCoordinates u))
  exact hc

theorem continuous_secondQuantizationNumberGraph_modulation_inverse (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      (secondQuantizationNumberGraph b (oneBosonModulation y)).symm u) :=
  continuous_inverse_unitary_family (fun y => secondQuantizationNumberGraph b (oneBosonModulation y))
    (continuous_secondQuantizationNumberGraph_modulation b) u

end Spatial.Bosons
