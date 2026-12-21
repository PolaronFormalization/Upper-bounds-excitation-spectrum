import ExcitationUpperBound.Fiber.ConfigurationFullInteractionIMS
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import ExcitationUpperBound.Fiber.PhysicalFullSpaceLocalization
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem weightedFullAlphaAnnihilationForm_original (α : ℝ) (hα : 1 ≤ α)
    (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)=
      ((α⁻¹:ℝ):ℂ)*weightedFullAnnihilationForm m hm hr hb hp g u u := by
  have he : alphaFullToFreeForm α hα (alphaFullFormGraphMap α (by linarith) u)=u :=
    (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u
  rw [weightedFullAlphaAnnihilationForm_transport,he]

theorem weightedFullAlphaSingularAnnihilationForm_value_tendsto
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : Spatial.Bosons.FreeFormDomain) :
    Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c
        (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u))) := by
  exact ((boundedFormEvaluation_continuous (alphaFullFormGraphMap α (by linarith) u)
    (alphaFullFormGraphMap α (by linarith) u)).tendsto _).comp
      (weightedFullAlphaSingularAnnihilationForm_tendsto m hm hr hb hp α hα c)

end Spatial.Analysis
