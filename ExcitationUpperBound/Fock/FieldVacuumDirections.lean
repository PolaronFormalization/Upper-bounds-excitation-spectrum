import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations
import ExcitationUpperBound.Fock.Number.NumberWeightedFieldMaps
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMatrixElements

/-! Ordinary fields with orthogonal smearing preserve a vacuum direction.
The proof uses the original maximal creation and annihilation graphs,
and the original complete number-operator domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem ordinaryAnnihilationHalfMap_graph (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    (numberDomainEmbedding (1/2) (by norm_num) u,ordinaryAnnihilationHalfMap f u)∈
      (Spatial.Bosons.ordinaryAnnihilation f).graph :=
  (Spatial.Bosons.ordinaryAnnihilation f).mem_graph (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))

private theorem annihilationHalf_choice_composition (f g : Spatial.Bosons.OneBoson) (a : Bool)
    (u : PhononNumberGraph) :
    ordinaryAnnihilationHalfMap f (numberFieldChoiceGraphValue a g u)=
      ccrTwoOutput false a f g (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u) := by
  have h := ccrTwoOutput_outer_graph false a f g (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)
  change (_,_)∈(Spatial.Bosons.ordinaryAnnihilation f).graph at h
  exact (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj
    (ordinaryAnnihilationHalfMap_graph f (numberFieldChoiceGraphValue a g u)) h (by
      rw [numberDomainEmbedding_apply]
      rfl)

private theorem annihilation_output_zero (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph)
    (hu : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph u)=0) :
    ccrOneOutput false f (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)=0 := by
  have h := ccrOneOutput_graph false f (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)
  change (_,_)∈(Spatial.Bosons.ordinaryAnnihilation f).graph at h
  have hx : (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u).val=
      numberDomainEmbedding (1/2) (by norm_num) (numberGraphToFormGraph u) := by
    rw [numberGraphToFormGraph_embedding,numberDomainEmbedding_apply]
    rfl
  exact ((Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj h
    (ordinaryAnnihilationHalfMap_graph f (numberGraphToFormGraph u)) hx).trans hu

private theorem annihilation_first_composition_zero (a : Bool) (f g : Spatial.Bosons.OneBoson)
    (u : PhononNumberGraph)
    (hu : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph u)=0) :
    ccrTwoOutput a false g f (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)=0 := by
  have h := ccrTwoOutput_outer_graph a false g f (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)
  rw [annihilation_output_zero f u hu] at h
  exact (sectorFieldChoice ordinarySectorKernel a (Spatial.Bosons.ordinaryKernel g)).mem_graph_snd_inj h
    ((sectorFieldChoice ordinarySectorKernel a (Spatial.Bosons.ordinaryKernel g)).graph.zero_mem) rfl

theorem numberFieldChoiceGraphValue_vacuum_direction (f g : Spatial.Bosons.OneBoson)
    (hfg : ⟪f,g⟫_ℂ=0) (u : PhononNumberGraph)
    (hu : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph u)=0) (a : Bool) :
    ordinaryAnnihilationHalfMap f (numberFieldChoiceGraphValue a g u)=0 := by
  rw [annihilationHalf_choice_composition]
  cases a with
  | false =>
    rw [ccrTwoOutput_annihilation_commute]
    exact annihilation_first_composition_zero false f g u hu
  | true =>
    rw [ccrTwoOutput_mixed,hfg,zero_smul,zero_add]
    exact annihilation_first_composition_zero true f g u hu

/-- Both ordinary creation and annihilation preserve a vacuum direction
orthogonal to the field parameter, including their actual Ng1→NgHalf sum. -/
theorem numberFieldGraphMap_vacuum_direction (f g : Spatial.Bosons.OneBoson)
    (hfg : ⟪f,g⟫_ℂ=0) (u : PhononNumberGraph)
    (hu : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph u)=0) :
    ordinaryAnnihilationHalfMap f (numberFieldGraphMap g u)=0 := by
  change ordinaryAnnihilationHalfMap f
    (numberFieldChoiceGraphValue false g u+numberFieldChoiceGraphValue true g u)=0
  rw [map_add,numberFieldChoiceGraphValue_vacuum_direction f g hfg u hu false,
    numberFieldChoiceGraphValue_vacuum_direction f g hfg u hu true,add_zero]

end Spatial.Bosons
