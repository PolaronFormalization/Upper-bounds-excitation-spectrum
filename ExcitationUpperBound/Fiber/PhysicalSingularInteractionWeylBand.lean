import ExcitationUpperBound.Fiber.PhysicalCutoffInteractionWeyl
import ExcitationUpperBound.Fiber.PhysicalDensityCutoffPairing
import ExcitationUpperBound.Fiber.OriginalAlphaInteractionTransport
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "C" => weightedFullAlphaAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Actual singular Weyl covariance for a band-limited displacement, obtained
by the original ultraviolet form limit and original correlated-state density. -/
theorem physicalSingularInteraction_weyl_band {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : G.val (SobolevMultiIndex.zero 1) = u.val) (f : Spatial.Bosons.OneBoson) (L : ℝ) (hL : 0 < L)
    (hf : ∀ Λ : ℝ, L ≤ Λ → ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹ : ℝ) : ℂ) * physicalFourierUnitary f k =
        (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) * physicalFourierUnitary f k) :
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u)) =
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
      ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f := by
  have hu := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi)) u
  have hv := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi)) (constantWeylFormInput f u)
  have he : ∀ᶠ ℓ : PositiveCutoff in atTop,
      C α ha (physicalInverseNormCutoffSmearing (dilationAmplitude (2 * Real.pi)) ℓ.val ℓ.property)
        (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u))
        (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u)) =
      C α ha (physicalInverseNormCutoffSmearing (dilationAmplitude (2 * Real.pi)) ℓ.val ℓ.property)
        (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
      ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f := by
    filter_upwards [eventually_ge_atTop (⟨L, hL⟩ : PositiveCutoff)] with ℓ hℓ
    have hp := pekarPhysicalDensityField_cutoff_pairing b G f ℓ.val ℓ.property (hf ℓ.val hℓ)
    rw [hG] at hp
    have hI : (∫ x : Spatial.EuclideanSpace3,
        inner ℂ (lpTranslation 2 x (physicalInverseNormCutoffSmearing
          (dilationAmplitude (2 * Real.pi)) ℓ.val ℓ.property)) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) =
        inner ℂ (pekarPhysicalResidualDensityField b G) f := by
      rw [hp]
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    rw [weightedFullAlphaAnnihilationForm_original, weightedFullAlphaAnnihilationForm_original,
      unitFullAnnihilationForm_weyl, hI, mul_add]
  exact tendsto_nhds_unique hv
    ((hu.add_const (((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f)).congr'
      (Filter.EventuallyEq.symm he))

end Spatial.Analysis
