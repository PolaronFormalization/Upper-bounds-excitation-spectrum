import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Spatial.Fourier.RealMultiplierPhase
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative

/-! Exact spatial/Fourier compatibility of the physical finite-cutoff field.
These identities retain the original Fock carrier, number domain and Fourier
amplitude; the old unit-amplitude cutoff is explicitly scaled. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis

/-- Spatial translation becomes precisely the existing phase convention. -/
theorem physicalFourier_lpTranslation_phaseAt (x : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) :
    physicalFourierUnitary (lpTranslation 2 x g) = phaseAt (physicalFourierUnitary g) x := by
  change physicalFourierUnitary (translation x g) = _
  rw [physicalFourier_translation]
  apply Lp.ext
  filter_upwards [modulation_ae x (physicalFourierUnitary g),
    phaseAt_ae (physicalFourierUnitary g) x] with k hm hp
  rw [hm,hp]
  change physicalPhase x k * physicalFourierUnitary g k =
    physicalPhase k x * physicalFourierUnitary g k
  rw [physicalPhase_comm x k]

end Spatial.Analysis
namespace Spatial.Bosons
open Spatial.Analysis
variable {J : Type*}
local notation "a" => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- The actual unit-weight annihilator intertwines with the existing Fock
Fourier unitary on its whole original number-form domain. -/
theorem unitConfigurationAnnihilation_fourier (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    fockPhysicalFourier b (a g u) =
      Spatial.Bosons.ordinaryAnnihilation (physicalFourierUnitary g)
        (Spatial.Bosons.ordinaryAnnihilationRootInput (physicalFourierUnitary g)
          (numberHalfWeightedInput (secondQuantizationNumberGraph b physicalFourierUnitary u))) := by
  rw [unitConfigurationAnnihilationHalfMap_apply]
  exact secondQuantization_annihilation b physicalFourierUnitary g u

/-- Exact finite-cutoff spatial-to-phase covariance with the actual smearing
coefficient, rather than a silent unit-amplitude replacement. -/
theorem unitConfigurationCutoffAnnihilation_fourier (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (c L : ℝ) (hL : 0 < L) (x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    fockPhysicalFourier b (a (lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) u) =
      Spatial.Bosons.ordinaryAnnihilation (phaseAt (SpatialInteraction.cutoffFormFactorL2 c L hL) x)
        (Spatial.Bosons.ordinaryAnnihilationRootInput (phaseAt (SpatialInteraction.cutoffFormFactorL2 c L hL) x)
          (numberHalfWeightedInput (secondQuantizationNumberGraph b physicalFourierUnitary u))) := by
  have hf : physicalFourierUnitary (lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) =
      phaseAt (SpatialInteraction.cutoffFormFactorL2 c L hL) x := by
    rw [physicalFourier_lpTranslation_phaseAt,physicalInverseNormCutoffSmearing,
      LinearIsometryEquiv.apply_symm_apply]
  have h := unitConfigurationAnnihilation_fourier b
    (lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) u
  rw [hf] at h
  exact h

/-- The legacy cutoff has amplitude one. The physical Fourier cutoff carries
exactly the real scalar c; at c_v this keeps the blueprint normalization. -/
theorem cutoffFormFactorL2_eq_real_smul_model (c L : ℝ) (hL : 0 < L) :
    SpatialInteraction.cutoffFormFactorL2 c L hL =
      (c : ℂ) • SpatialInteraction.Model.cutoffL2 1 L (by norm_num) hL := by
  apply Lp.ext
  filter_upwards [SpatialInteraction.cutoffFormFactorL2_ae c L hL,
    SpatialInteraction.Model.cutoffL2_ae 1 L (by norm_num) hL,
    Lp.coeFn_smul (c : ℂ) (SpatialInteraction.Model.cutoffL2 1 L (by norm_num) hL)] with k hf hm hs
  rw [hf,hs]
  simp only [Pi.smul_apply,smul_eq_mul,hm]
  by_cases hk : ‖k‖ ≤ L
  · simp [SpatialInteraction.cutoffFormFactor,SpatialInteraction.fiberFormFactor,
      SpatialInteraction.Model.cutoff,SpatialInteraction.Model.v,hk,Complex.ofReal_div,div_eq_mul_inv]
  · simp [SpatialInteraction.cutoffFormFactor,SpatialInteraction.Model.cutoff,hk]

end Spatial.Bosons
