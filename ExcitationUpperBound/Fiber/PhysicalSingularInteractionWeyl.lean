import ExcitationUpperBound.Fiber.PhysicalSingularInteractionWeylBand
import ExcitationUpperBound.Fock.ConstantWeylFullFormContinuity
import ExcitationUpperBound.Pekar.BandApproximation
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Remove the temporary band assumption on the ACTUAL Weyl displacement
using original full-form strong continuity and the pinned physical band cutoff. -/
theorem physicalSingularInteraction_weyl {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : G.val (SobolevMultiIndex.zero 1) = u.val) (f : Spatial.Bosons.OneBoson) :
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u)) =
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
      ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f := by
  let fn : ℕ → Spatial.Bosons.OneBoson := fun n => physicalFourierUnitary.symm
    (weakCutoffL2 (weakCutoffStep n) (physicalFourierUnitary f))
  have hn : Tendsto fn atTop (𝓝 f) := by
    have h := (physicalFourierUnitary (H := ℂ)).symm.continuous.tendsto (physicalFourierUnitary f)
    have ht := h.comp (weakCutoffL2_tendsto (physicalFourierUnitary f))
    rw [LinearIsometryEquiv.symm_apply_apply] at ht
    exact ht
  let B := S α ha (dilationAmplitude (2 * Real.pi))
  let W (g : Spatial.Bosons.OneBoson) := alphaFullFormGraphMap α (by linarith) (constantWeylFormInput g u)
  have hW : Continuous W := (alphaFullFormGraphMap α (by linarith)).continuous.comp
    (continuous_constantWeylFormInput u)
  have hleft : Continuous (fun g : Spatial.Bosons.OneBoson => B (W g) (W g)) :=
    (B.continuous.comp hW).clm_apply hW
  have hright : Continuous (fun g : Spatial.Bosons.OneBoson =>
      B (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
        ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) g) :=
    continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id))
  have he (n : ℕ) : B (W (fn n)) (W (fn n)) =
      B (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
        ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) (fn n) := by
    obtain ⟨L, hL, hband⟩ := weakCutoffL2_eventually_inverseNorm
      (weakCutoffStep n) (weakCutoffStep_pos n) (physicalFourierUnitary f)
    apply physicalSingularInteraction_weyl_band b α ha u G hG (fn n) L hL
    intro Λ hΛ
    simpa only [fn, LinearIsometryEquiv.apply_symm_apply] using hband Λ hΛ
  exact tendsto_nhds_unique ((hleft.tendsto f).comp hn)
    (((hright.tendsto f).comp hn).congr' (Filter.EventuallyEq.symm (Eventually.of_forall he)))

end Spatial.Analysis
