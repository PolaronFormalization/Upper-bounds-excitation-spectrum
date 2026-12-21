import ExcitationUpperBound.Analysis.Coherent.CoherentNumberSections
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationGraphContinuity

/-! Localization and moving-frame continuity in the original electron
number-half graph, with the original physical vector under its inclusion. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem exists_continuous_localized_electronNumberGraph (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ∃ V : Spatial.EuclideanSpace3 → Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      Continuous V ∧ ∀ y,
        (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (V y) =
          electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) ∧
        V y =ᵐ[volume] (fun x => (electronLocalizationCoefficient L y x:ℂ) • U x) := by
  obtain ⟨C,D,hC0,hD0,hC,hD⟩ := exists_electronLocalization_graph_bounds L
  let c (y x : Spatial.EuclideanSpace3) : ℂ := electronLocalizationCoefficient L y x
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => c p.1 p.2) :=
    Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L)
  let V (y : Spatial.EuclideanSpace3) := boundedMultiplier (c y)
    (hc.comp (continuous_const.prodMk continuous_id)).measurable
    (Eventually.of_forall (hC y)) U
  refine ⟨V,continuous_electron_boundedMultiplier_parameter c hc hC0 hC U,fun y => ⟨?_,?_⟩⟩
  · apply Lp.ext
    filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL (V y),
      boundedMultiplier_ae (c y) (hc.comp (continuous_const.prodMk continuous_id)).measurable
        (Eventually.of_forall (hC y)) U,
      electronLocalization_ae L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
      (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x he hv hl hu
    change c y x • U x = V y x at hv
    rw [he,← hv,map_smul,hl,hu]
  · exact (boundedMultiplier_ae (c y) (hc.comp (continuous_const.prodMk continuous_id)).measurable
      (Eventually.of_forall (hC y)) U).symm

def localizedElectronNumberGraph (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :=
  Classical.choose (exists_continuous_localized_electronNumberGraph L U)

theorem continuous_localizedElectronNumberGraph (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (localizedElectronNumberGraph L U) :=
  (Classical.choose_spec (exists_continuous_localized_electronNumberGraph L U)).1

theorem localizedElectronNumberGraph_embedding (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (localizedElectronNumberGraph L U y) =
      electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :=
  ((Classical.choose_spec (exists_continuous_localized_electronNumberGraph L U)).2 y).1

theorem localizedElectronNumberGraph_ae (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    localizedElectronNumberGraph L U y =ᵐ[volume]
      (fun x => (electronLocalizationCoefficient L y x:ℂ) • U x) :=
  ((Classical.choose_spec (exists_continuous_localized_electronNumberGraph L U)).2 y).2

/-- The moving inverse frame uses the same original graph unitary already
verified on the physical Fock carrier. -/
def inverseFrameLocalizedElectronNumberGraph (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L : ℝ) (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume (localizedElectronNumberGraph L U y)

theorem inverseFrameLocalizedElectronNumberGraph_embedding
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (inverseFrameLocalizedElectronNumberGraph b L U y) =
    inverseFrameLocalizedElectronState b L ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y := by
  let V := localizedElectronNumberGraph L U y
  have he := localizedElectronNumberGraph_embedding L U y
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL
      (inverseFrameLocalizedElectronNumberGraph b L U y),
    (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V,
    (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL V] with x hi hv hs hemb
  change inverseFrameLocalizedElectronNumberGraph b L U y x =
    (secondQuantizationNumberGraph b (oneBosonModulation y)).symm (V x) at hv
  change inverseFrameLocalizedElectronState b L ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y x =
    (secondQuantization b (oneBosonModulation y)).symm
      (electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) x) at hs
  rw [hi,hv,hs]
  rw [he] at hemb
  rw [hemb]
  apply (secondQuantization b (oneBosonModulation y)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← secondQuantizationNumberGraph_embedding,
    LinearIsometryEquiv.apply_symm_apply]

theorem continuous_inverseFrameLocalizedElectronNumberGraph
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (inverseFrameLocalizedElectronNumberGraph b L U) := by
  let T (y : Spatial.EuclideanSpace3) :
      Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℂ]
        Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
    { toLinearMap := ((secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume).toLinearMap
      norm_map' := fun V => electron_compLp_unitary_norm _ V }
  let V := localizedElectronNumberGraph L U
  have hV := continuous_localizedElectronNumberGraph L U
  have hT (W : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
      Continuous (fun y => T y W) := continuous_coherentInverseFrame_electronNumberGraph b W
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousAt_iff.mp (hV.continuousAt (x := y₀)) (ε/2) (by linarith)
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuousAt_iff.mp ((hT (V y₀)).continuousAt (x := y₀)) (ε/2) (by linarith)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun y hy => ?_⟩
  have hi := h₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have ht := h₂ (lt_of_lt_of_le hy (min_le_right _ _))
  change dist (T y (V y)) (T y₀ (V y₀)) < ε
  calc
    _ ≤ dist (T y (V y)) (T y (V y₀)) + dist (T y (V y₀)) (T y₀ (V y₀)) := dist_triangle _ _ _
    _ = dist (V y) (V y₀) + dist (T y (V y₀)) (T y₀ (V y₀)) := by rw [(T y).dist_map]
    _ < ε := by linarith

def localizedFiniteCoherentElectronNumberSection (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) :=
  finiteCoherentElectronNumberSection b α N (inverseFrameLocalizedElectronNumberGraph b L U p.1) p.2

theorem continuous_localizedFiniteCoherentElectronNumberSection
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (localizedFiniteCoherentElectronNumberSection b L α N U) :=
  continuous_finiteCoherentExpansion_parameters α (finiteModeHardOccupations d N)
    (fun y p => finiteModeElectronNumberCoefficient b p (inverseFrameLocalizedElectronNumberGraph b L U y))
    (fun p => (finiteModeElectronNumberCoefficient b p).continuous.comp
      (continuous_inverseFrameLocalizedElectronNumberGraph b L U))

/-- The number-graph section is the original coherent vector under the
original residual Fock inclusion; hard cutoff is the only truncation premise. -/
theorem localizedFiniteCoherentElectronNumberSection_embedding
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U (y,z)) =
    (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 volume
      (originalLocalizedCoherentSection b L α
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y z) := by
  let A := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 (volume : Measure Spatial.EuclideanSpace3)
  let S := (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)
  let V := inverseFrameLocalizedElectronNumberGraph b L U y
  let Y := inverseFrameLocalizedElectronState b L (A U) y
  have hv : A V = Y := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hY : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y = Y :=
    inverseFrameLocalizedElectronState_cutoff b L N (A U) hU y
  change A (finiteCoherentExpansion (finiteModeHardOccupations d N)
    (fun p => finiteModeElectronNumberCoefficient b p V) (α • z)) = _
  rw [map_finiteCoherentExpansion]
  calc
    _ = finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun p => S ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y)) (α • z) := by
      congr 1
      funext p
      change (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (finiteModeElectronNumberCoefficient b p V) = _
      rw [finiteModeElectronNumberCoefficient_embedding]
      rw [show (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V = Y from hv]
    _ = S (finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun p => (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y) (α • z)) :=
      (map_finiteCoherentExpansion S _ _ _).symm
    _ = _ := by
      rw [← finiteModeCoherentEvaluation_electron_eq_finite b N α z Y hY]
      rfl

/-- Fixed-center number resolution of the actual localized section. -/
theorem localizedFiniteCoherentElectronNumberSection_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U (y,z))‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U (y,z))‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
        (finiteModeElectronNumberCoefficient b p (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2 :=
  finiteCoherentElectronNumberSection_resolution b α hα N (inverseFrameLocalizedElectronNumberGraph b L U y)

end Spatial.Analysis
