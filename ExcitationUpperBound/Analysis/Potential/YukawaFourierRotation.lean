import ExcitationUpperBound.Analysis.Potential.YukawaFourier
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Actual orthogonal changes of variables reduce the Yukawa Fourier integral
to the already verified polar-axis angular identity. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma physicalPhase_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (k x : Spatial.EuclideanSpace3) : physicalPhase (U k) (U x) = physicalPhase k x := by
  unfold physicalPhase
  rw [U.inner_map_map]

/-- This is an equality of the ordinary integrals under an actual volume-preserving map. -/
lemma physicalFourierIntegral_radial_orthogonal (f : Spatial.EuclideanSpace3 → ℂ)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (hf : ∀ x, f (U x) = f x) (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral f (U k) = physicalFourierIntegral f k := by
  unfold physicalFourierIntegral
  apply congrArg (fun z : ℂ => (dilationAmplitude (2 * Real.pi) : ℂ) • z)
  have he := (measurePreserving_spatialOrthogonal U).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun x : Spatial.EuclideanSpace3 => physicalPhase (U k) x • f x)
  calc
    _ = ∫ y : Spatial.EuclideanSpace3, physicalPhase (U k) (U y) • f (U y) := he.symm
    _ = _ := integral_congr_ae (Eventually.of_forall (fun y => by
      change physicalPhase (U k) (U y) • f (U y) = physicalPhase k y • f y
      rw [physicalPhase_orthogonal, hf]))

lemma physicalFourierIntegral_yukawa_orthogonal (μ : ℝ)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral (fun x => (yukawaKernel μ x : ℂ)) (U k) =
      physicalFourierIntegral (fun x => (yukawaKernel μ x : ℂ)) k := by
  apply physicalFourierIntegral_radial_orthogonal _ U _ k
  intro x
  simp only [yukawaKernel, U.norm_map]

/-- An actual reflection sends k to its length times the third coordinate axis. -/
theorem physicalFourierIntegral_yukawa_eq_axis (μ : ℝ) (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral (fun x => (yukawaKernel μ x : ℂ)) k =
      physicalFourierIntegral (fun x => (yukawaKernel μ x : ℂ)) (‖k‖ • momentumAxis 2) := by
  have hn : ‖k‖ = ‖‖k‖ • momentumAxis 2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), momentumAxis_norm, mul_one]
  let U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
    (ℝ ∙ (k - ‖k‖ • momentumAxis 2))ᗮ.reflection
  have hk : U k = ‖k‖ • momentumAxis 2 := Submodule.reflection_sub hn
  have he := physicalFourierIntegral_yukawa_orthogonal μ U k
  rw [hk] at he
  exact he.symm

end Spatial.Analysis
