import ExcitationUpperBound.Fiber.ConfigurationFullSpaceSlices
import StrongCoupling.Spatial.Energy.ConfigurationCutoffs
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem configurationWeightedTranslatedAnnihilation_ae (g : Spatial.Bosons.OneBoson)
    (U : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)) :
    configurationWeightedTranslatedAnnihilation m hm hr hb hp g U =ᵐ[volume]
      (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (lpTranslation 2 x g)
        ((numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1/2) (by norm_num)).symm U x)) := by
  have hg : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => lpTranslation 2 x g) volume :=
    ((continuous_lpTranslation 2 (by norm_num)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hG : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖lpTranslation 2 x g‖ ≤ ‖g‖ :=
    ae_of_all _ (fun x => (lpTranslation 2 x).norm_map g |>.le)
  exact configurationWeightedFullAnnihilation_ae m hm hr hb hp _ hg hG U

/-- The actual original full-space interaction pairing as an integral of
actual native number-graph slices. Integrability is derived from original L2
vectors, before any partition algebra is integrated. -/
theorem weightedFullAnnihilationForm_slices (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun x => ⟪numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily u x),
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (lpTranslation 2 x g) (originalNumberGraphFamily u x)⟫_ℂ) volume ∧
    weightedFullAnnihilationForm m hm hr hb hp g u u=
      ∫ x, ⟪numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily u x),
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (lpTranslation 2 x g) (originalNumberGraphFamily u x)⟫_ℂ := by
  let V := configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap u)
  have he : (fun x => ⟪u.val x,V x⟫_ℂ) =ᵐ[volume]
      (fun x => ⟪numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily u x),
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (lpTranslation 2 x g) (originalNumberGraphFamily u x)⟫_ℂ) := by
    filter_upwards [originalNumberGraphFamily_embedding_ae u,
      configurationWeightedTranslatedAnnihilation_ae m hm hr hb hp g (freeFormNumberMap u)] with x hx hy
    exact congrArg₂ (fun v w : Spatial.Bosons.BosonicFockSpace => ⟪v,w⟫_ℂ) hx.symm hy
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u.val V).congr he,?_⟩
  rw [weightedFullAnnihilationForm_apply,freeFormDomainInclusion_apply,L2.inner_def]
  exact integral_congr_ae he

end Spatial.Analysis
