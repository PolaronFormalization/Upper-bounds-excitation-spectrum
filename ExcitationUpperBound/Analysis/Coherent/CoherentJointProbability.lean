import ExcitationUpperBound.Analysis.Coherent.CoherentPhysicalResolutions
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! The blueprint's coherent parameter law and its physical-field pushforward.
The parameter reference measure is exactly dy dν_α, with the original alpha factor. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

def coherentParameterMeasure (m : ℕ) (α : ℝ) : Measure (Fin m → ℂ) :=
  ENNReal.ofReal ((α^2/Real.pi)^m) • volume

def localizedCoherentParameterLaw (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (u : Spatial.Bosons.ElectronPhononSpace) : Measure (Spatial.EuclideanSpace3 × (Fin d → ℂ)) :=
  ((volume : Measure Spatial.EuclideanSpace3).prod (coherentParameterMeasure d α)).withDensity
    (fun p => ENNReal.ofReal (‖originalLocalizedCoherentSection b L α u p.1 p.2‖^2))

theorem localizedCoherentParameterLaw_isProbability
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1))
    (hunit : ‖G.val (SobolevMultiIndex.zero 1)‖^2 = 1) :
    IsProbabilityMeasure (localizedCoherentParameterLaw b L α (G.val (SobolevMultiIndex.zero 1))) := by
  have hm := originalLocalizedCoherentSection_joint_mass_resolution b L α hL hα N G hG
  constructor
  unfold localizedCoherentParameterLaw coherentParameterMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hm.1 (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (α^2/Real.pi)^d),hm.2,hunit,ENNReal.ofReal_one]

/-- Physical classical field: the original Fourier-side frame is transported
back through the fixed physical Fourier unitary. No alpha is hidden in f. -/
def coherentClassicalField (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm
    (∑ j : Fin d, p.2 j • oneBosonModulation p.1 (b (Sum.inl j)))

private theorem continuous_oneBosonModulation_orbit (f : Spatial.Bosons.OneBoson) :
    Continuous (fun y : Spatial.EuclideanSpace3 => oneBosonModulation y f) := by
  change Continuous (fun y : Spatial.EuclideanSpace3 => physicalFourierUnitary
    (lpTranslation 2 y ((physicalFourierUnitary (H := ℂ)).symm f)))
  exact physicalFourierUnitary.continuous.comp (continuous_lpTranslation_orbit 2 (by norm_num) _)

theorem continuous_coherentClassicalField (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) :
    Continuous (coherentClassicalField b) := by
  apply (physicalFourierUnitary (H := ℂ)).symm.continuous.comp
  exact continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).comp continuous_snd).smul
      ((continuous_oneBosonModulation_orbit (b (Sum.inl j))).comp continuous_fst))

theorem coherentClassicalField_norm_sq (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    ‖coherentClassicalField b (y,z)‖^2 = ∑ j : Fin d, ‖z j‖^2 := by
  unfold coherentClassicalField
  rw [LinearIsometryEquiv.norm_map]
  have he : (∑ j : Fin d, z j • oneBosonModulation y (b (Sum.inl j))) =
      oneBosonModulation y (∑ j : Fin d, z j • b (Sum.inl j)) := by
    simp only [map_sum,map_smul]
  rw [he,LinearIsometryEquiv.norm_map]
  have hb := b.orthonormal.comp (fun j : Fin d => Sum.inl j) Sum.inl_injective
  exact hb.orthogonalFamily.norm_sum z Finset.univ

def localizedCoherentFieldLaw (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (u : Spatial.Bosons.ElectronPhononSpace) : Measure Spatial.OnePhonon :=
  (localizedCoherentParameterLaw b L α u).map (coherentClassicalField b)

/-- The actual field pushforward is a Borel probability measure. -/
theorem localizedCoherentFieldLaw_isProbability
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1))
    (hunit : ‖G.val (SobolevMultiIndex.zero 1)‖^2 = 1) :
    IsProbabilityMeasure (localizedCoherentFieldLaw b L α (G.val (SobolevMultiIndex.zero 1))) := by
  letI := localizedCoherentParameterLaw_isProbability b L α hL hα N G hG hunit
  exact (Measure.isProbabilityMeasure_map_iff (continuous_coherentClassicalField b).measurable.aemeasurable).mpr inferInstance

end Spatial.Analysis
