import ExcitationUpperBound.Energy.Correction.CorrectionIdentification
import ExcitationUpperBound.Trial.Translation.TranslationProjection
import ExcitationUpperBound.Fock.FieldVacuumDirections

/-! The actual correction and every weak electron derivative retain the
three translation vacuum directions. The proof passes through the original
number-half graph, the original maximal fields and actual Bochner L² maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter
open scoped InnerProductSpace

namespace Spatial.Analysis
open Bosons

theorem numberWeightedElectronField_vacuum_direction
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g ψ f : Spatial.Bosons.OneBoson)
    (hf : ∀ x : Spatial.EuclideanSpace3, ⟪f,transformedTranslatedSmearing A y g x⟫_ℂ=0)
    (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0) :
    (ordinaryAnnihilationHalfMap f).compLpL 2 volume
      (numberWeightedElectronField A y g ψ Γ)=0 := by
  apply Lp.ext
  filter_upwards [(ordinaryAnnihilationHalfMap f).coeFn_compLpL
      (numberWeightedElectronField A y g ψ Γ),
    numberWeightedElectronField_ae A y g ψ Γ,
    (Lp.coeFn_zero Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))]
    with x hm hF hz
  rw [hm,hF,map_smul,numberFieldGraphMap_vacuum_direction f _ (hf x) Γ hΓ,
    smul_zero,hz]
  rfl

end Spatial.Analysis

namespace Spatial
open Analysis Bosons
variable {I : Type*}

theorem pekarInternalSmearing_vacuum_direction (f : Spatial.Bosons.OneBoson)
    (hf : pekarComplexInternalProjection f=0)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (x : Spatial.EuclideanSpace3) :
    ⟪f,transformedTranslatedSmearing pekarComplexInternalProjection y g x⟫_ℂ=0 := by
  have hs := pekarComplexInternalProjection_isPositive.isSymmetric f
    (lpTranslation 2 (x+y) g)
  change ⟪pekarComplexInternalProjection f,lpTranslation 2 (x+y) g⟫_ℂ=
    ⟪f,transformedTranslatedSmearing pekarComplexInternalProjection y g x⟫_ℂ at hs
  rw [hf,inner_zero_left] at hs
  exact hs.symm

theorem pekarCorrectionFieldSection_vacuum_direction
    (L : ℝ) (hL : 0<L) (f : Spatial.Bosons.OneBoson)
    (hf : pekarComplexInternalProjection f=0)
    (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0) :
    (ordinaryAnnihilationHalfMap f).compLpL 2 volume
      (pekarCorrectionFieldSection L hL Γ)=0 :=
  numberWeightedElectronField_vacuum_direction pekarComplexInternalProjection 0
    (pekarInteractionCutoffSmearing L hL)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) f
    (pekarInternalSmearing_vacuum_direction f hf 0 _) Γ hΓ

/-- Exact zero in L² for annihilation of every actual correction component. -/
theorem pekarCorrectionSobolevSection_vacuum_direction
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (f : Spatial.Bosons.OneBoson) (hf : pekarComplexInternalProjection f=0)
    (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0)
    (β : SobolevMultiIndex 1) :
    (ordinaryAnnihilationHalfMap f).compLpL 2 volume
      ((pekarCorrectionSobolevSection bF R hR L hL Γ).val β)=0 := by
  change (ordinaryAnnihilationHalfMap f).compLpL 2 volume
    ((electronSobolevAmplification (electronNumberGraphBasis bF)
      ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
      (pekarCorrectionFieldSection L hL Γ)).val β)=0
  rw [electronSobolevAmplification_component_map (electronNumberGraphBasis bF) bF,
    pekarCorrectionFieldSection_vacuum_direction L hL f hf Γ hΓ,map_zero]
  rfl

/-- Almost everywhere vacuum retention in the original number-half graph. -/
theorem pekarCorrectionSobolevSection_vacuum_direction_ae
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (f : Spatial.Bosons.OneBoson) (hf : pekarComplexInternalProjection f=0)
    (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0)
    (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume, ordinaryAnnihilationHalfMap f
      ((pekarCorrectionSobolevSection bF R hR L hL Γ).val β x)=0 := by
  have hm := (ordinaryAnnihilationHalfMap f).coeFn_compLpL
    ((pekarCorrectionSobolevSection bF R hR L hL Γ).val β)
  rw [pekarCorrectionSobolevSection_vacuum_direction bF R hR L hL f hf Γ hΓ β] at hm
  filter_upwards [hm,(Lp.coeFn_zero Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))]
    with x hx hz
  exact hx.symm.trans hz

theorem pekarComplexInternalProjection_translation_direction (c : ℂ) (g : Spatial.Bosons.OneBoson) :
    pekarComplexInternalProjection (c • pekarComplexTranslationProjection g)=0 := by
  rw [map_smul,pekarComplexTranslationProjection_apply,map_sub,
    pekarComplexInternalProjection_apply_twice,sub_self,smul_zero]

/-- The precise displacement direction needed in the local physical Gaussian
comparison, for the correction value and all its weak electron derivatives. -/
theorem pekarCorrectionSobolevSection_translation_vacuum_ae
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (c : ℂ) (g : Spatial.Bosons.OneBoson) (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap (c • pekarComplexTranslationProjection g)
      (numberGraphToFormGraph Γ)=0) (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume, ordinaryAnnihilationHalfMap (c • pekarComplexTranslationProjection g)
      ((pekarCorrectionSobolevSection bF R hR L hL Γ).val β x)=0 :=
  pekarCorrectionSobolevSection_vacuum_direction_ae bF R hR L hL _
    (pekarComplexInternalProjection_translation_direction c g) Γ hΓ β

end Spatial
