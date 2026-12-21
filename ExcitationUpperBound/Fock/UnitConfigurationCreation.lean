import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMatrixElements

/-! The unit-weight full-space creator is the original Fock creator. -/

noncomputable section

namespace Spatial.Bosons

open scoped InnerProductSpace

theorem unitConfigurationSectorCreation (g : Spatial.Bosons.OneBoson) (n : ℕ) :
    configurationWeightedSectorCreation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g n =
        Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel g) n := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [configurationWeightedSector_pairing, unitConfigurationSectorAnnihilation,
    Spatial.Bosons.sectorCreation_pairing]

theorem unitConfigurationCreationHalfMap_apply (g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedCreationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u =
        ordinaryCreationHalfMap g u := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [configurationWeightedCreationHalfMap_zero, ordinaryCreationHalfMap_apply,
      Spatial.Bosons.ordinaryCreation_zero]
  | succ n =>
    rw [configurationWeightedCreationHalfMap_succ, ordinaryCreationHalfMap_apply,
      Spatial.Bosons.ordinaryCreation_succ, unitConfigurationSectorCreation]
    change Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel g) n (u.val n) =
      Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel g) n
        ((numberDomainEmbedding (1/2) (by norm_num) u) n)
    rw [numberDomainEmbedding_apply]
    rfl

theorem unitConfigurationAnnihilationHalfMap_eq (g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u =
        ordinaryAnnihilationHalfMap g u :=
  unitConfigurationAnnihilationHalfMap_apply g u

end Spatial.Bosons
